import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s37662 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3195139) (lf 155655) (lf 155655)) (node (lf 11342766243) (lf 810733704497758236) (lf 11342766243) (lf 11342766243)) (node (lf 96718788228421268288176160) (lf 1112492472791433248) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7047258181) (lf 1153006175592775706) (lf 7047258181) (lf 7047258181))) (node (node (lf 1204243) (lf 3178821) (lf 1204243) (lf 1204243)) (node (lf 91277957943850287122137102) (lf 138551888052348) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15570903236) (lf 999902483382517820) (lf 15570903236) (lf 15570903236)) (node (lf 1007723) (lf 8117360116132747804708) (lf 1007723) (lf 1007723))) (node (node (lf 6241361947) (lf 3539327) (lf 6241361947) (lf 6241361947)) (node (lf 466983) (lf 9371909845535072895004) (lf 466983) (lf 466983)) (node (lf 118211661586583) (lf 1071978769118249054) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859795) (lf 1044931877553176624) (lf 1859795) (lf 1859795))) (node (node (lf 106113677910173) (lf 1135014320159031342) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738221977645) (lf 9372062987713613070400) (lf 35738221977645) (lf 35738221977645)) (node (lf 8265136760400524181660) (lf 9445624756539425865742) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224768221) (lf 1153030364848586822) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1597603) (lf 3293453) (lf 1597603) (lf 1597603)) (node (lf 7046832169) (lf 1008893187614048286) (lf 7046832169) (lf 7046832169)) (node (lf 141300197695665) (lf 882803944261713956) (lf 141300197695665) (lf 141300197695665)) (node (lf 1099004218327990436) (lf 9445471644047699640352) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 14295670941) (lf 3211601) (lf 14295670941) (lf 14295670941)) (node (lf 131404458745999) (lf 1144052853481914492) (lf 131404458745999) (lf 131404458745999)) (node (lf 1925339) (lf 107760126132292) (lf 1925339) (lf 1925339)) (node (lf 1957999) (lf 8191237164420267802660) (lf 1957999) (lf 1957999))) (node (node (lf 14832607389) (lf 126456924602470) (lf 14832607389) (lf 14832607389)) (node (lf 2023575) (lf 8265096200508301541416) (lf 2023575) (lf 2023575)) (node (lf 8120967193) (lf 6051252710184853962766) (lf 8120967193) (lf 8120967193)) (node (lf 16712114357) (lf 8191237177614407335996) (lf 16712114357) (lf 16712114357))) (node (node (lf 123708011454609) (lf 954870336271843392) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557187741) (lf 9150621013826612281444) (lf 106115557187741) (lf 106115557187741)) (node (lf 123710025162911) (lf 6493974574551758274586) (lf 123710025162911) (lf 123710025162911)) (node (lf 115457138711701987074490430) (lf 1153049056546455632) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 13356032135) (lf 3457315) (lf 13356032135) (lf 13356032135)) (node (lf 12550791341) (lf 837764098355052588) (lf 12550791341) (lf 12550791341)) (node (lf 1859779) (lf 846775148047990832) (lf 1859779) (lf 1859779)) (node (lf 9076843046387410583718) (lf 9445579730438756728864) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14429642887) (lf 3391845) (lf 14429642887) (lf 14429642887)) (node (lf 106114751783057) (lf 7896161310237346398232) (lf 106114751783057) (lf 106114751783057)) (node (lf 16040714439) (lf 999907980940656710) (lf 16040714439) (lf 16040714439)) (node (lf 909417) (lf 8560280132286187012132) (lf 909417) (lf 909417))) (node (node (lf 122606352326811) (lf 109964250284060) (lf 122606352326811) (lf 122606352326811)) (node (lf 16711622837) (lf 9298023798844391161900) (lf 16711622837) (lf 16711622837)) (node (lf 16846151899) (lf 8191093037137563779086) (lf 16846151899) (lf 16846151899)) (node (lf 2039929) (lf 9445723861019995635772) (lf 2039929) (lf 2039929))) (node (node (lf 29140078370853) (lf 139651400097918) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100905906333) (lf 135799216144398) (lf 139100905906333) (lf 139100905906333)) (node (lf 6510338081) (lf 8781388854094412939290) (lf 6510338081) (lf 6510338081)) (lf 70927023808609))) (node (node (node (lf 87420906365063) (lf 3359031) (lf 87420906365063) (lf 87420906365063)) (node (lf 4094042157) (lf 109963646206010) (lf 4094042157) (lf 4094042157)) (node (lf 12027736546106338197510) (lf 1071953475719815216) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108608659625) (lf 1071944679627030560) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10404369013426501156891) (lf 3375481) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1482931) (lf 6862963500321660567580) (lf 1482931) (lf 1482931)) (node (lf 7852499029) (lf 127555362160720) (lf 7852499029) (lf 7852499029)) (node (lf 13577380159482652917808) (lf 9445579739234849751088) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 8191210140077751713934) (lf 864783491928686632) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138001394393243) (lf 9297996781644673400884) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492374438441811996) (lf 8117414147233648443406) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980599003) (lf 1071964470836330564) (lf 16980599003) (lf 16980599003))) (node (node (lf 125906229469349) (lf 1135043458626453624) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575599) (lf 891811142845382682) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490593) (lf 9445579727140221845530) (lf 141302345490593) (lf 141302345490593)) (lf 141304359002337)))) (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (node (lf 11745419427) (lf 954848892573876252) (lf 11745419427) (lf 11745419427)) (node (lf 106115691421857) (lf 98417028759584) (lf 106115691421857) (lf 106115691421857)) (node (lf 6778560549) (lf 8560289133987883630618) (lf 6778560549) (lf 6778560549))) (node (node (lf 1728659) (lf 3293509) (lf 1728659) (lf 1728659)) (node (lf 16040468655) (lf 1144030863249358932) (lf 16040468655) (lf 16040468655)) (node (lf 745539) (lf 1071960073394044988) (lf 745539) (lf 745539)) (node (lf 1925347) (lf 9445525689442251440164) (lf 1925347) (lf 1925347))) (node (node (lf 51131384602653) (lf 107213659177000) (lf 51131384602653) (lf 51131384602653)) (node (lf 1564857) (lf 7895981169550786134046) (lf 1564857) (lf 1564857)) (node (lf 1108003719927611542) (lf 1071984262649856104) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007157) (lf 8560280138883256778800) (lf 2007157) (lf 2007157))) (node (node (lf 123705863954585) (lf 1026927929504596020) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723839311917) (lf 1117010368754810966) (lf 68723839311917) (lf 68723839311917)) (node (lf 9298167940976408625308) (lf 1071934784022380558) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224719037) (lf 8781650087062056714310) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13221798021) (lf 3244303) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289447) (lf 774711504548495400) (lf 128104984289447) (lf 128104984289447)) (node (lf 9445602264933595545776) (lf 90165322604580) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029808365639) (lf 792721500716531744) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 954862087519273106) (lf 3277145) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 3288719405) (lf 8412471985918548705304) (lf 3288719405) (lf 3288719405)) (node (lf 1695823) (lf 999906881429028932) (lf 1695823) (lf 1695823)) (node (lf 61030076833839) (lf 891802891542118436) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 18144022454287) (lf 878287699444989976) (lf 18144022454287) (lf 18144022454287)) (node (lf 3825639465) (lf 9150593959243499175976) (lf 3825639465) (lf 3825639465)) (node (lf 1794139) (lf 7305631307199385174030) (lf 1794139) (lf 1794139)) (node (lf 16443547861) (lf 891816085681651772) (lf 16443547861) (lf 16443547861))) (node (node (lf 8265006124671624773776) (lf 1026927930309902400) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 103916399599773) (lf 140749501890679) (lf 103916399599773) (lf 103916399599773)) (node (lf 8265145767599913156766) (lf 720660608143589402) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358887615) (lf 9445732885811436437596) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 17717067782) (lf 3424553) (lf 17717067782) (lf 17717067782)) (node (lf 15772115119) (lf 1008900884195442732) (lf 15772115119) (lf 15772115119)) (node (lf 1459221260487139394) (lf 96762392371248) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7047274597) (lf 8191237162221244547104) (lf 7047274597) (lf 7047274597))) (node (node (lf 270361) (lf 3309933) (lf 270361) (lf 270361)) (node (lf 106114751733905) (lf 9150548914451132366872) (lf 106114751733905) (lf 106114751733905)) (node (lf 16040714383) (lf 1112519963132674118) (lf 16040714383) (lf 16040714383)) (node (lf 8657952873) (lf 8781650068370359042084) (lf 8657952873) (lf 8657952873))) (node (node (lf 122606352326799) (lf 1008892084880957468) (lf 122606352326799) (lf 122606352326799)) (node (lf 12416524441) (lf 9371909854331165917228) (lf 12416524441) (lf 12416524441)) (node (lf 1810525) (lf 6936768483318561112078) (lf 1810525) (lf 1810525)) (node (lf 136905641238713) (lf 8781695117560772362300) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10773132750418941878306) (lf 1008923977362178134) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 9298023808194401632412) (lf 1044933529370951694) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6510321745) (lf 7305703371390492999706) (lf 6510321745) (lf 6510321745)) (lf 70927023611969))) (node (node (node (lf 783713206245908614) (lf 3522871) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 368677) (lf 1135009370343440442) (lf 368677) (lf 368677)) (node (lf 118210990497927) (lf 1153019922709741616) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835899593) (lf 8781641058972081029152) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 102815008776339) (lf 3539321) (lf 102815008776339) (lf 102815008776339)) (node (lf 1482805) (lf 9297933718055750565916) (lf 1482805) (lf 1482805)) (node (lf 14295916741) (lf 130853897093200) (lf 14295916741) (lf 14295916741)) (node (lf 2023669) (lf 8191237171017337569328) (lf 2023669) (lf 2023669))) (node (node (lf 35736342749209) (lf 1026927928699289640) (lf 35736342749209) (lf 35736342749209)) (node (lf 9224227824150620029082) (lf 9298167918430513791028) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766813) (lf 9445579720543152078862) (lf 139103053766813) (lf 139103053766813)) (node (lf 17114816699) (lf 8781641078763290329156) (lf 17114816699) (lf 17114816699))) (node (node (lf 125906229436549) (lf 756688309945958424) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819325087) (lf 135800021450778) (lf 12819325087) (lf 12819325087)) (node (lf 1153045214564941984) (lf 8191237158922709663770) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304358772929)))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 1204357) (lf 1204357)) (node (lf 15503515783) (lf 1116978479159509020) (lf 15503515783) (lf 15503515783)) (node (lf 141300197744801) (lf 1112510064977739808) (lf 141300197744801) (lf 141300197744801)) (node (lf 125909316706469) (lf 6493992592248802672672) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 12147957907) (lf 3227975) (lf 12147957907) (lf 12147957907)) (node (lf 131404458762415) (lf 1117015862554853472) (lf 131404458762415) (lf 131404458762415)) (node (lf 1679555) (lf 1153024867290767420) (lf 1679555) (lf 1679555)) (node (lf 876589) (lf 8117414159328276348964) (lf 876589) (lf 876589))) (node (node (lf 103914654638235) (lf 105562780491840) (lf 103914654638235) (lf 103914654638235)) (node (lf 1564851) (lf 1008916278297755678) (lf 1564851) (lf 1564851)) (node (lf 8120885333) (lf 6936669404126758780942) (lf 8120885333) (lf 8120885333)) (node (lf 8121131061) (lf 8781650074967428808752) (lf 8121131061) (lf 8121131061))) (node (node (lf 88521223381137) (lf 864793387533336634) (lf 88521223381137) (lf 88521223381137)) (node (lf 68723570810909) (lf 1117019164847833190) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690001951) (lf 9445723835731228196878) (lf 53332690001951) (lf 53332690001951)) (node (lf 1153060609606975676) (lf 999920069864292432) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 319495) (lf 3195163) (lf 319495) (lf 319495)) (node (lf 128105521225897) (lf 109962438246440) (lf 128105521225897) (lf 128105521225897)) (node (lf 9445602263833815416992) (lf 999897534573559844) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108608643271) (lf 8781442900588476366880) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 2080579607) (lf 3342685) (lf 2080579607) (lf 2080579607)) (node (lf 3288703017) (lf 9150359763266782461976) (lf 3288703017) (lf 3288703017)) (node (lf 5436465167) (lf 1071964471440556100) (lf 5436465167) (lf 5436465167)) (node (lf 140203773485231) (lf 8781541981979301953572) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 17044242358287) (lf 963877532842246168) (lf 17044242358287) (lf 17044242358287)) (node (lf 4362543129) (lf 9150620980841263448104) (lf 4362543129) (lf 4362543129)) (node (lf 8255168603) (lf 8781370833098833657870) (lf 8255168603) (lf 8255168603)) (node (lf 991351) (lf 9445624781828193304636) (lf 991351) (lf 991351))) (node (node (lf 10699552943005363372067) (lf 1144021520621748288) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 106115557138589) (lf 1112479277443743758) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371950412022486253726) (lf 6493992588950267789338) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445881521099734106302) (lf 8781695136252470034526) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2195500) (lf 3457327) (lf 2195500) (lf 2195500)) (node (lf 128655344124076) (lf 837765197866680366) (lf 128655344124076) (lf 128655344124076)) (node (lf 8412670172896167502018) (lf 990888681219186736) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274537) (lf 891800692518862880) (lf 7047274537) (lf 7047274537))) (node (node (lf 101165808427158) (lf 3441009) (lf 101165808427158) (lf 101165808427158)) (node (lf 864788446912544912) (lf 7895918118056491204636) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107603027) (lf 120958292295760) (lf 6107603027) (lf 6107603027)) (node (lf 7449747505) (lf 9445804912619148918820) (lf 7449747505) (lf 7449747505))) (node (node (lf 122606218076303) (lf 1116999920441557020) (lf 122606218076303) (lf 122606218076303)) (node (lf 11585104751533025091634) (lf 963880283097710638) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 68725987057749) (lf 8117360104038119899150) (lf 68725987057749) (lf 68725987057749)) (node (lf 1121531563521933496) (lf 8117459212916736180292) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 95119098552483) (lf 1135030264486920288) (lf 95119098552483) (lf 95119098552483)) (node (lf 4362592303) (lf 1112519959374577678) (lf 4362592303) (lf 4362592303)) (node (lf 53332555735073) (lf 8560081968405024210970) (lf 53332555735073) (lf 53332555735073)) (lf 8658067553))) (node (node (node (lf 927837191354310790) (lf 3309885) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12684992677) (lf 1135012668878323776) (lf 12684992677) (lf 12684992677)) (node (lf 7896134315035445444742) (lf 1112496872717058108) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117020816129425608) (lf 9445732852826087604256) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 981886983952629915) (lf 3391869) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916265447589) (lf 7084360458003596869660) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443416773) (lf 140746079264848) (lf 16443416773) (lf 16443416773)) (node (lf 2007219) (lf 891809488611885104) (lf 2007219) (lf 2007219))) (node (node (lf 53330676293661) (lf 878300894926897196) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738222026781) (lf 8486457139288823463994) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218701) (lf 8191237152325639897102) (lf 139103322218701) (lf 139103322218701)) (node (lf 8389615709) (lf 9445732872617296904260) (lf 8389615709) (lf 8389615709))) (node (node (lf 8412526037914533249156) (lf 109961364504600) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325151) (lf 1071941381091909658) (lf 17114325151) (lf 17114325151)) (node (lf 7181459491) (lf 891797393983979546) (lf 7181459491) (lf 7181459491)) (lf 141303956119745)))) (node (node (node (node (lf 1335431) (lf 3178765) (lf 1335431) (lf 1335431)) (node (lf 3288670247) (lf 774706006990356510) (lf 3288670247) (lf 3288670247)) (node (lf 106115557105825) (lf 1071955128343183392) (lf 106115557105825) (lf 106115557105825)) (node (lf 134705543946405) (lf 738678305187987488) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 12147990681) (lf 3195211) (lf 12147990681) (lf 12147990681)) (node (lf 12819226767) (lf 1117018061578109028) (lf 12819226767) (lf 12819226767)) (node (lf 1794255) (lf 891820486345408580) (lf 1794255) (lf 1794255)) (node (lf 827437) (lf 9445579732637779984420) (lf 827437) (lf 827437))) (node (node (lf 121508719730843) (lf 116561319952468) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564823) (lf 1026930677478359080) (lf 1564823) (lf 1564823)) (node (lf 8120885273) (lf 8117261024846317568014) (lf 8120885273) (lf 8120885273)) (node (lf 7852433461) (lf 9445804919216218685488) (lf 7852433461) (lf 7852433461))) (node (node (lf 123708011454621) (lf 1008913531397734458) (lf 123708011454621) (lf 123708011454621)) (node (lf 95509714816837451367415836) (lf 9150593984532266614870) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 105785658228184424664186958) (lf 8781695092272004923406) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1153060609204125884) (lf 1044957166320730192) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 10134610055) (lf 3211553) (lf 10134610055) (lf 10134610055)) (node (lf 1044936279962468516) (lf 1116985076229275688) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 811075) (lf 1112516662316040228) (lf 811075) (lf 811075)) (node (lf 131407143526599) (lf 846764696245076000) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10671546515) (lf 3277151) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783085) (lf 963880281621315608) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449862223) (lf 108857020432435) (lf 7449862223) (lf 7449862223)) (node (lf 1076488969238724782) (lf 1044925280483409956) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 86441664369572614550798358) (lf 810733699330375708) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8120639513) (lf 9297969755648862617644) (lf 8120639513) (lf 8120639513)) (node (lf 14832853203) (lf 7231862345302922264590) (lf 14832853203) (lf 14832853203)) (node (lf 2040055) (lf 1071960072789819452) (lf 2040055) (lf 2040055))) (node (node (lf 1368227) (lf 125357748936804) (lf 1368227) (lf 1368227)) (node (lf 139101174472861) (lf 1112492471583473678) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010329693) (lf 738675006653104154) (lf 70925010329693) (lf 70925010329693)) (lf 70927023841401))) (node (node (node (lf 1215997190170861574) (lf 3375413) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 33538393350181) (lf 837768496401563700) (lf 33538393350181) (lf 33538393350181)) (node (lf 8412670172895966150788) (lf 999897535378866224) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500738601) (lf 9445624766435030515744) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 50029859676187) (lf 3391859) (lf 50029859676187) (lf 50029859676187)) (node (lf 434227) (lf 7084306414808068325404) (lf 434227) (lf 434227)) (node (lf 8043744303020015894674) (lf 122057803939920) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1056849) (lf 8117414165925346115632) (lf 1056849) (lf 1056849))) (node (node (lf 8191075032088930599054) (lf 878307491057238046) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105016045559963) (lf 9150593962542034059310) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839492374438441861204) (lf 9445525677347623534606) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389615675) (lf 9445624786226239815748) (lf 8389615675) (lf 8389615675))) (node (node (lf 125906229436579) (lf 1135032463510175844) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523341883) (lf 738675009270349850) (lf 8523341883) (lf 8523341883)) (node (lf 8657838113) (lf 846761397710192666) (lf 8657838113) (lf 8657838113)) (lf 8658034753))) (node (node (node (lf 11812348046) (lf 3440961) (lf 11812348046) (lf 11812348046)) (node (lf 61026184060943) (lf 123158725263456) (lf 61026184060943) (lf 61026184060943)) (node (lf 13490503876) (lf 103362079621180) (lf 13490503876) (lf 13490503876)) (node (lf 1117020815994978472) (lf 6936768495413189017636) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 2214830107) (lf 3383707) (lf 2214830107) (lf 2214830107)) (node (lf 16443220149) (lf 1008916278163537948) (lf 16443220149) (lf 16443220149)) (node (lf 6376054855) (lf 1071977664975962163) (lf 6376054855) (lf 6376054855)) (node (lf 2023603) (lf 8781541988576371720240) (lf 2023603) (lf 2023603))) (node (node (lf 10625756967207516225564) (lf 1026927928967725100) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723570860085) (lf 9150593972437638709312) (lf 68723570860085) (lf 68723570860085)) (node (lf 121510330736797) (lf 891790796914212878) (lf 121510330736797) (lf 121510330736797)) (node (lf 8389566557) (lf 990900775847329862) (lf 8389566557) (lf 8389566557))) (node (node (lf 3154452519) (lf 711654512695427100) (lf 3154452519) (lf 3154452519)) (node (lf 70922862567457) (lf 806234503990509600) (lf 70922862567457) (lf 70922862567457)) (node (lf 15504007331) (lf 990876586591518746) (lf 15504007331) (lf 15504007331)) (lf 1157564759124213952))))) (node (node (node (node (node (lf 286727) (lf 3227907) (lf 286727) (lf 286727)) (node (lf 11745435815) (lf 837755302262030364) (lf 11745435815) (lf 11745435815)) (node (lf 96718788228421268019740704) (lf 882803943993278496) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7047258149) (lf 8191345245313766752282) (lf 7047258149) (lf 7047258149))) (node (node (lf 1812127763) (lf 3195205) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 139651399680126) (lf 11879702695) (lf 11879702695)) (node (lf 647235) (lf 1112511166368432188) (lf 647235) (lf 647235)) (node (lf 16040943843) (lf 8191147092427720228900) (lf 16040943843) (lf 16040943843))) (node (node (lf 51131384569883) (lf 85771571191836) (lf 51131384569883) (lf 51131384569883)) (node (lf 516135) (lf 9371954881531346681884) (lf 516135) (lf 516135)) (node (lf 122609976533143) (lf 1153043562411065438) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859763) (lf 1071953475720052784) (lf 1859763) (lf 1859763))) (node (node (lf 123705863954589) (lf 878307492533633076) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738221977629) (lf 9372081002112122585152) (lf 35738221977629) (lf 35738221977629)) (node (lf 9298167940976811344028) (lf 990869989521752078) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224768189) (lf 8191345269503022563398) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 873787397950718084) (lf 3326221) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826477860678582308) (lf 1116979578671136798) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 141300197695649) (lf 882795694904606756) (lf 141300197695649) (lf 141300197695649)) (node (lf 1099005867796758692) (lf 6936768493214165762080) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 14295670917) (lf 3244369) (lf 14295670917) (lf 14295670917)) (node (lf 8781505959783715618958) (lf 900805697581842456) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1053962173398220994) (lf 135802840023108) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 8523735143) (lf 8560172045895129923620) (lf 8523735143) (lf 8523735143))) (node (node (lf 990895282853224602) (lf 136352529252472) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9076653869361316282518) (lf 9150539916047970631720) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1549304248956272724) (lf 6493974567954688507918) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16980549861) (lf 8560172059089269456956) (lf 16980549861) (lf 16980549861))) (node (node (lf 7084274890716363292816) (lf 963877535526600768) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 139101174472891) (lf 9372081032898448162936) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202833862815) (lf 6936696432321592819738) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358985967) (lf 1153052355081388112) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 891803995751956615) (lf 3227941) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 12550774947) (lf 864785696119324716) (lf 12550774947) (lf 12550774947)) (node (lf 1613893) (lf 1112492473865175088) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 7305793446681575456800) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7895918115861830975622) (lf 3359079) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751766697) (lf 8265096191712208519192) (lf 106114751766697) (lf 106114751766697)) (node (lf 13893165199) (lf 1071965570347876403) (lf 13893165199) (lf 13893165199)) (node (lf 1056879) (lf 8781641061171104284708) (lf 1056879) (lf 1056879))) (node (node (lf 88521357582479) (lf 954848888547205148) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953526441) (lf 8265096202707324796972) (lf 12953526441) (lf 12953526441)) (node (lf 14967070875) (lf 8560027918612425900046) (lf 14967070875) (lf 14967070875)) (node (lf 8658034793) (lf 8560289152679581302844) (lf 8658034793) (lf 8658034793))) (node (node (lf 55528357437477) (lf 963886881576763476) (lf 55528357437477) (lf 55528357437477)) (node (lf 7084401006900703232156) (lf 1112510063769780238) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 70925010329681) (lf 9445471640749164757018) (lf 70925010329681) (lf 70925010329681)) (lf 70927023808577))) (node (node (node (lf 96216999387271) (lf 3408183) (lf 96216999387271) (lf 96216999387271)) (node (lf 401453) (lf 954865385248292922) (lf 401453) (lf 401453)) (node (lf 12027736550504384708614) (lf 1071955129416925232) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835915977) (lf 1153009474127659040) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10404369013426366930962) (lf 3408249) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1532083) (lf 7084324429206577840156) (lf 1532083) (lf 1532083)) (node (lf 7852433477) (lf 127551335628880) (lf 7852433477) (lf 7852433477)) (node (lf 1007733) (lf 7305793455477668479024) (lf 1007733) (lf 1007733))) (node (node (lf 1318945) (lf 878307491728326696) (lf 1318945) (lf 1318945)) (node (lf 12819325083) (lf 8265006135112823734324) (lf 12819325083) (lf 12819325083)) (node (lf 123709890978005) (lf 8191201123528620867598) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980598971) (lf 1153029265336959044) (lf 16980598971) (lf 16980598971))) (node (node (lf 125905424130181) (lf 1144050657881211000) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575583) (lf 84667764465690) (lf 12953575583) (lf 12953575583)) (node (lf 141302345474209) (lf 7305793443383040573466) (lf 141302345474209) (lf 141302345474209)) (lf 141304359002305)))) (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 15503515811) (lf 963856091828633628) (lf 15503515811) (lf 15503515811)) (node (lf 141300197744829) (lf 87968916832288) (lf 141300197744829) (lf 141300197744829)) (node (lf 107598678058756990325784612) (lf 8781695098869074690074) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 10403111059) (lf 3342661) (lf 10403111059) (lf 10403111059)) (node (lf 97318524477583) (lf 1008923973939626070) (lf 97318524477583) (lf 97318524477583)) (node (lf 876635) (lf 1112519962461585468) (lf 876635) (lf 876635)) (node (lf 2056427) (lf 7231970443788607258660) (lf 2056427) (lf 2056427))) (node (node (lf 6241624093) (lf 94567664214060) (lf 6241624093) (lf 6241624093)) (node (lf 1515687) (lf 8264916051025648255006) (lf 1515687) (lf 1515687)) (node (lf 1108007568553853078) (lf 1112519965414375528) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389599349) (lf 8781641067768174051376) (lf 8389599349) (lf 8389599349))) (node (node (lf 106113677910161) (lf 1135006070465912884) (lf 106113677910161) (lf 106113677910161)) (node (lf 68723839311901) (lf 1117015866312949856) (lf 68723839311901) (lf 68723839311901)) (node (lf 1826911) (lf 1152999578523009038) (lf 1826911) (lf 1826911)) (node (lf 141304224522429) (lf 9445732873716808532038) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1105927) (lf 3260687) (lf 1105927) (lf 1105927)) (node (lf 101716705222821) (lf 783718703803252776) (lf 101716705222821) (lf 101716705222821)) (node (lf 9445602264933595545760) (lf 98417297195044) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 108203214782563847118798918) (lf 8117360113933724549152) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 954862087250788484) (lf 3178845) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 35737416622121) (lf 9150341748868272947224) (lf 35737416622121) (lf 35737416622121)) (node (lf 5436465223) (lf 1112516664463523908) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324271) (lf 8117459195324550135844) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 34636831121435) (lf 878307490654584856) (lf 34636831121435) (lf 34636831121435)) (node (lf 3825639449) (lf 9298167911833444024360) (lf 3825639449) (lf 3825639449)) (node (lf 6376104027) (lf 720654011073822734) (lf 6376104027) (lf 6376104027)) (node (lf 16443547829) (lf 8117459208518689669180) (lf 16443547829) (lf 16443547829))) (node (node (lf 8265006124671624741008) (lf 1116999922857476160) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 139100906021037) (lf 806232303759261710) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371954918371161194654) (lf 8117288053041151606810) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358756543) (lf 8781695135152958406748) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 145138219417606) (lf 3457321) (lf 145138219417606) (lf 145138219417606)) (node (lf 15772115107) (lf 1116987275252531244) (lf 15772115107) (lf 15772115107)) (node (lf 125908377215173) (lf 98418102501424) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755045) (lf 8560172043696106668064) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 466969) (lf 3342701) (lf 466969) (lf 466969)) (node (lf 7084346957107568115856) (lf 9150593950447406153752) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6510223439) (lf 1153030368271532102) (lf 6510223439) (lf 6510223439)) (node (lf 7449944145) (lf 9445732855025110859812) (lf 7449944145) (lf 7449944145))) (node (node (lf 122608365609119) (lf 1008913529384468508) (lf 122608365609119) (lf 122608365609119)) (node (lf 16711622825) (lf 9150593961442522431532) (lf 16711622825) (lf 16711622825)) (node (lf 53332555817045) (lf 7231916388498450808846) (lf 53332555817045) (lf 53332555817045)) (node (lf 141303956185273) (lf 9445777904215524180028) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10773348923201055662114) (lf 1144031966183538774) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 9298010295745849426076) (lf 1112516660839645198) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8657838173) (lf 792718202181648410) (lf 8657838173) (lf 8657838173)) (lf 8658067577))) (node (node (node (lf 927828394321764486) (lf 3359035) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 499757) (lf 1144016569598197818) (lf 499757) (lf 499757)) (node (lf 127007083520135) (lf 1153018270221000752) (lf 127007083520135) (lf 127007083520135)) (node (lf 136904835899561) (lf 9445723845626832846880) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 120409073901723) (lf 3187075) (lf 120409073901723) (lf 120409073901723)) (node (lf 93091568025198314593337380) (lf 7084333436405832597532) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007206597) (lf 135805658841168) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056437) (lf 8560172052492199690288) (lf 2056437) (lf 2056437))) (node (node (lf 53328528793625) (lf 1035935127954047016) (lf 53328528793625) (lf 53328528793625)) (node (lf 1548349) (lf 8265006138411358617658) (lf 1548349) (lf 1548349)) (node (lf 123709890928845) (lf 7305793436785970806798) (lf 123709890928845) (lf 123709890928845)) (node (lf 16846119099) (lf 9445723865418042146884) (lf 16846119099) (lf 16846119099))) (node (node (lf 6641602578041397330052) (lf 774702708455473176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325179) (lf 1112510064575086618) (lf 17114325179) (lf 17114325179)) (node (lf 140752589668512) (lf 8560172040397571784730) (lf 140752589668512) (lf 140752589668512)) (lf 141304224751841)))) (node (node (node (node (lf 1335429) (lf 3260681) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 1134992877669023772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115557171377) (lf 999897534305124384) (lf 106115557171377) (lf 106115557171377)) (node (lf 134705812644037) (lf 6936714450018637217824) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 14295441555) (lf 3260743) (lf 14295441555) (lf 14295441555)) (node (lf 131403519221903) (lf 1135030261064368224) (lf 131403519221903) (lf 131403519221903)) (node (lf 1794253) (lf 1153057306910392380) (lf 1794253) (lf 1794253)) (node (lf 7181475885) (lf 8191201135623248773156) (lf 7181475885) (lf 7181475885))) (node (node (lf 121506840682651) (lf 107215269789760) (lf 121506840682651) (lf 121506840682651)) (node (lf 1466535) (lf 9150539910550412492830) (lf 1466535) (lf 1466535)) (node (lf 5839167513) (lf 7231817309306648477710) (lf 5839167513) (lf 5839167513)) (node (lf 8389566549) (lf 9445732861622180626480) (lf 8389566549) (lf 8389566549))) (node (node (lf 106113677893785) (lf 878307492936286266) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570745373) (lf 8265105231896812109908) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332689936415) (lf 8560289127390813863950) (lf 53332689936415) (lf 53332689936415)) (node (lf 9445872513900345000124) (lf 1044956066809086032) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 581639) (lf 3277083) (lf 581639) (lf 581639)) (node (lf 828759099802173604) (lf 1008898685172187176) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 565315) (lf 1112511164757819428) (lf 565315) (lf 565315)) (node (lf 131407277777095) (lf 9445525687243228184608) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5838675991) (lf 3162463) (lf 5838675991) (lf 5838675991)) (node (lf 4362477613) (lf 8264925054926368129048) (lf 4362477613) (lf 4362477613)) (node (lf 6375989319) (lf 1112519962998456388) (lf 6375989319) (lf 6375989319)) (node (lf 140203773452463) (lf 9445624768634053771300) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 34636696870927) (lf 1008913529116033048) (lf 34636696870927) (lf 34636696870927)) (node (lf 8120705081) (lf 6862999537914772619308) (lf 8120705081) (lf 8120705081)) (node (lf 6376087579) (lf 9445453619753585475598) (lf 6376087579) (lf 6376087579)) (node (lf 1040503) (lf 990895278289190972) (lf 1040503) (lf 1040503))) (node (node (lf 11208532131) (lf 116561655914580) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472885) (lf 806241099852414990) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843297) (lf 6936714446720102334490) (lf 1843297) (lf 1843297)) (node (lf 9445881521099733975230) (lf 9445777922907221852254) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 17985536028) (lf 3506479) (lf 17985536028) (lf 17985536028)) (node (lf 128655344107682) (lf 109962840899630) (lf 128655344107682) (lf 128655344107682)) (node (lf 7822338331541218279556) (lf 990890336124108848) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500754985) (lf 8117459193125526880288) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1269787) (lf 3457393) (lf 1269787) (lf 1269787)) (node (lf 864788446912512144) (lf 8264852999531353325596) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14430150867) (lf 120954265763920) (lf 14430150867) (lf 14430150867)) (node (lf 1056873) (lf 7231970450385677025328) (lf 1056873) (lf 1056873))) (node (node (lf 122606218043535) (lf 1135014318951071772) (lf 122606218043535) (lf 122606218043535)) (node (lf 94905178124558541550665754) (lf 1026930677881012270) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555767837) (lf 8191147080333092323342) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153058410315186360) (lf 8191246189211708604484) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 99517145063587) (lf 1144037463741677664) (lf 99517145063587) (lf 99517145063587)) (node (lf 4362592287) (lf 1153019920428040206) (lf 4362592287) (lf 4362592287)) (node (lf 70925010313249) (lf 8781442897289941483546) (lf 70925010313249) (lf 70925010313249)) (lf 8658067521))) (node (node (node (lf 97317584773263) (lf 3350935) (lf 97317584773263) (lf 97317584773263)) (node (lf 103915728511141) (lf 1144019868133081152) (lf 103915728511141) (lf 103915728511141)) (node (lf 8486430125394151096454) (lf 1112497972228702268) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129425576) (lf 8781695102167609573408) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 981886983818403986) (lf 3416479) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12685090997) (lf 7084387479601361141788) (lf 12685090997) (lf 12685090997)) (node (lf 1098999269653364932) (lf 140754065293392) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056439) (lf 8117459201921619902512) (lf 2056439) (lf 2056439))) (node (node (lf 53330676293657) (lf 864785690951942188) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723839311931) (lf 9150539925943575281722) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709890863261) (lf 8560172033800502018062) (lf 123709890863261) (lf 123709890863261)) (node (lf 8658067549) (lf 8781695121958818873412) (lf 8658067549) (lf 8658067549))) (node (node (lf 8412526040113556504708) (lf 954846693550620696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 1071955127940530202) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 8117459189826991996954) (lf 15504023779) (lf 15504023779)) (lf 1157564759124410592)))) (node (node (node (node (lf 1597575) (lf 3195149) (lf 1597575) (lf 1597575)) (node (lf 3288670245) (lf 783713206245113886) (lf 3288670245) (lf 3288670245)) (node (lf 141300197728433) (lf 1112519960582537248) (lf 141300197728433) (lf 141300197728433)) (node (lf 1099005867797004484) (lf 8191093047033168429088) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 12147957893) (lf 3244363) (lf 12147957893) (lf 12147957893)) (node (lf 16040583343) (lf 1117019161089736806) (lf 16040583343) (lf 16040583343)) (node (lf 1925327) (lf 1112497972765573188) (lf 1925327) (lf 1925327)) (node (lf 1024045) (lf 7305793448880598712356) (lf 1024045) (lf 1024045))) (node (node (lf 12684894365) (lf 117660831580246) (lf 12684894365) (lf 12684894365)) (node (lf 2023615) (lf 1035937876733116456) (lf 2023615) (lf 2023615)) (node (lf 8120967253) (lf 8559982882616152113166) (lf 8120967253) (lf 8120967253)) (node (lf 16980582645) (lf 7305793462074738245692) (lf 16980582645) (lf 16980582645))) (node (node (lf 106113677861009) (lf 1116999922454822970) (lf 106113677861009) (lf 106113677861009)) (node (lf 95509714830349899516968988) (lf 9298194964217533874272) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 105784551419033653416149022) (lf 9445777878926756741134) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2089087) (lf 1071978764487606352) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208351879) (lf 3244321) (lf 11208351879) (lf 11208351879)) (node (lf 1044936280432255142) (lf 1134999474738790440) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1614019) (lf 1071946878650048548) (lf 1614019) (lf 1614019)) (node (lf 131407143297191) (lf 8117414157129253093408) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14429642899) (lf 3318163) (lf 14429642899) (lf 14429642899)) (node (lf 97318524526737) (lf 1008916277895102488) (lf 97318524526737) (lf 97318524526737)) (node (lf 6375989263) (lf 108863664291910) (lf 6375989263) (lf 6375989263)) (node (lf 1144045712696787118) (lf 1071946878650286116) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 88521357615255) (lf 878300893853155356) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953526453) (lf 7084387488397454164012) (lf 12953526453) (lf 12953526453)) (node (lf 16846135515) (lf 7305649321597894688782) (lf 16846135515) (lf 16846135515)) (node (lf 2089207) (lf 1153024867290447932) (lf 2089207) (lf 2089207))) (node (node (lf 1859747) (lf 126457260564582) (lf 1859747) (lf 1859747)) (node (lf 103915996946589) (lf 882803942785318926) (lf 103915996946589) (lf 103915996946589)) (node (lf 53332690051105) (lf 8117306067439661121562) (lf 53332690051105) (lf 53332690051105)) (lf 8658083965))) (node (node (node (lf 1216014782356905990) (lf 3391797) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 3288703013) (lf 864790094165835828) (lf 3288703013) (lf 3288703013)) (node (lf 1630279) (lf 1044931877552939056) (lf 1630279) (lf 1630279)) (node (lf 8121032745) (lf 990879885126402080) (lf 8121032745) (lf 8121032745))) (node (node (lf 50029725442067) (lf 3473779) (lf 50029725442067) (lf 50029725442067)) (node (lf 483379) (lf 900812294920142876) (lf 483379) (lf 483379)) (node (lf 1744981) (lf 122053777408080) (lf 1744981) (lf 1744981)) (node (lf 1056817) (lf 8191201142220318539824) (lf 1056817) (lf 1056817))) (node (node (lf 8191210140627843104918) (lf 109964250300446) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 138001528627387) (lf 9298167915131978907694) (lf 138001528627387) (lf 138001528627387)) (node (lf 12839366271999406669852) (lf 7231970431693979353102) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8523833403) (lf 990899676335702084) (lf 8523833403) (lf 8523833403))) (node (node (lf 99517413531813) (lf 1144039662764933220) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228243487) (lf 806241100657721370) (lf 4228243487) (lf 4228243487)) (node (lf 70925010214945) (lf 8117414153830718210074) (lf 70925010214945) (lf 70925010214945)) (lf 70926620958785))) (node (node (node (lf 96767761850510) (lf 3473729) (lf 96767761850510) (lf 96767761850510)) (node (lf 61026049777679) (lf 125357748519012) (lf 61026049777679) (lf 61026049777679)) (node (lf 127556839325892) (lf 135802303152188) (lf 127556839325892) (lf 127556839325892)) (node (lf 1925227) (lf 7231916400593078714404) (lf 1925227) (lf 1925227))) (node (node (lf 33537319477275) (lf 3408255) (lf 33537319477275) (lf 33537319477275)) (node (lf 16443154597) (lf 1026930676673052700) (lf 16443154597) (lf 16443154597)) (node (lf 5839052823) (lf 1071977669606621276) (lf 5839052823) (lf 5839052823)) (node (lf 2056419) (lf 9445624775231123537968) (lf 2056419) (lf 2056419))) (node (node (lf 10625756967207516209176) (lf 1135014320024813612) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 33539064438813) (lf 9298167925027583557696) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053717661) (lf 8117459183229922230286) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727329235005) (lf 999907975236288582) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6912548903) (lf 756690508969213980) (lf 6912548903) (lf 6912548903)) (node (lf 70922862469153) (lf 792721498770374688) (lf 70922862469153) (lf 70922862469153)) (node (lf 8634112179769926238370) (lf 999883785980477466) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 1157564758855778496))))) (node (node (node (node (node (lf 548871) (lf 3252619) (lf 548871) (lf 548871)) (node (lf 11342766215) (lf 864776900026302492) (lf 11342766215) (lf 11342766215)) (node (lf 96718788228420168508112928) (lf 891811143248035872) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 57731139018789) (lf 8560280126788628873242) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1237139) (lf 3227973) (lf 1237139) (lf 1237139)) (node (lf 12819243183) (lf 1008922874427998292) (lf 12819243183) (lf 12819243183)) (node (lf 745551) (lf 1112516663926652988) (lf 745551) (lf 745551)) (node (lf 16846282987) (lf 8560081973902582349860) (lf 16846282987) (lf 16846282987))) (node (node (lf 4093911069) (lf 107212853870620) (lf 4093911069) (lf 4093911069)) (node (lf 93696104730989123072213014) (lf 7822176178857304195102) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1108007568553951430) (lf 1071984262045827123) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1728691) (lf 1153018270220681264) (lf 1728691) (lf 1728691))) (node (node (lf 88521357598865) (lf 109964250480692) (lf 88521357598865) (lf 88521357598865)) (node (lf 68723839311925) (lf 1008923977697722454) (lf 68723839311925) (lf 68723839311925)) (node (lf 9298167940976811278492) (lf 999877188910710798) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 139105067049149) (lf 8781641079862801956934) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1351813) (lf 3162383) (lf 1351813) (lf 1351813)) (node (lf 97318121824421) (lf 1134993977180651550) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197630113) (lf 891811143516471332) (lf 141300197630113) (lf 141300197630113)) (node (lf 1892455) (lf 7231916398394055458848) (lf 1892455) (lf 1892455))) (node (node (lf 810733705035399300) (lf 3342673) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1450033) (lf 6346436649659320827928) (lf 1450033) (lf 1450033)) (node (lf 14832738501) (lf 990899682174271556) (lf 14832738501) (lf 14832738501)) (node (lf 7449927727) (lf 8781532974780047196196) (lf 7449927727) (lf 7449927727))) (node (node (lf 1302559) (lf 138551552508028) (lf 1302559) (lf 1302559)) (node (lf 1515577) (lf 8265105207707556298792) (lf 1515577) (lf 1515577)) (node (lf 1549291054145634328) (lf 6936696425724523053070) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980549845) (lf 8781532987974186729532) (lf 16980549845) (lf 16980549845))) (node (node (lf 8264866511433774596240) (lf 1008913531800387648) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 103916399665309) (lf 98417029079072) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699579551) (lf 7231844337501482516506) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358985951) (lf 8560289170271767347292) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 145138219417606) (lf 3309861) (lf 145138219417606) (lf 145138219417606)) (node (lf 15772115117) (lf 109962706681900) (lf 15772115117) (lf 15772115117)) (node (lf 178126521409602) (lf 882803945067020336) (lf 178126521409602) (lf 178126521409602)) (node (lf 9076870067985174806694) (lf 882793493264105504) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1253401) (lf 3408231) (lf 1253401) (lf 1253401)) (node (lf 97318390276241) (lf 9150539907251877609496) (lf 97318390276241) (lf 97318390276241)) (node (lf 16040845519) (lf 1071965574978715718) (lf 16040845519) (lf 16040845519)) (node (lf 909393) (lf 9445723847825856102436) (lf 909393) (lf 909393))) (node (node (lf 122606352326807) (lf 954870333855924252) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953526425) (lf 9150539918246993887276) (lf 12953526425) (lf 12953526425)) (node (lf 14698569883) (lf 8781388847497343172622) (lf 14698569883) (lf 14698569883)) (node (lf 113643749955258445950943288) (lf 8781650081564498575420) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 55528894308389) (lf 1008922877850550356) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808194401697964) (lf 999897533097164814) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 53332689952801) (lf 6936768489915630878746) (lf 53332689952801) (lf 53332689952801)) (lf 8658083937))) (node (node (node (lf 96217938927759) (lf 3424567) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094009381) (lf 1008908580776837178) (lf 4094009381) (lf 4094009381)) (node (lf 98531217821735768159698950) (lf 1112519961656279088) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835915945) (lf 8191345248612301635616) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10404369013426501148690) (lf 3424633) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1466531) (lf 900814493943431196) (lf 1466531) (lf 1466531)) (node (lf 121510330785989) (lf 135805256138832) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007715) (lf 882802289357127728) (lf 1007715) (lf 1007715))) (node (node (lf 18144022470681) (lf 109964250382376) (lf 18144022470681) (lf 18144022470681)) (node (lf 16845889723) (lf 9298023803242437673012) (lf 16845889723) (lf 16845889723)) (node (lf 139103053766869) (lf 8560136005003482988558) (lf 139103053766869) (lf 139103053766869)) (node (lf 17114816747) (lf 8191345268403510935620) (lf 17114816747) (lf 17114816747))) (node (node (lf 125906229502117) (lf 1144052856904466556) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114341567) (lf 98416626106394) (lf 17114341567) (lf 17114341567)) (node (lf 140752589668572) (lf 882790194729222170) (lf 140752589668572) (lf 140752589668572)) (lf 141304358969569)))) (node (node (node (node (lf 1161964990027153414) (lf 3178761) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 11745419399) (lf 1008892088102420508) (lf 11745419399) (lf 11745419399)) (node (lf 106115691323553) (lf 135800424103968) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108474425541) (lf 9445777885523826507802) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 14161207443) (lf 3162439) (lf 14161207443) (lf 14161207443)) (node (lf 131403519221927) (lf 1144031962760986710) (lf 131403519221927) (lf 131403519221927)) (node (lf 1486246157188972610) (lf 1153024867290284083) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 876645) (lf 7305757420083579682852) (lf 876645) (lf 876645))) (node (node (lf 10478164998020239958042) (lf 107213927612460) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1515671) (lf 9371720695450234617886) (lf 1515671) (lf 1515671)) (node (lf 9076798001593970114710) (lf 6051225688587089690638) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131109) (lf 9445723854422925869104) (lf 8121131109) (lf 8121131109))) (node (node (lf 123705863954577) (lf 1135014320561684532) (lf 123705863954577) (lf 123705863954577)) (node (lf 33538661785629) (lf 1035953272043389028) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332690034775) (lf 8560280120191559106574) (lf 53332690034775) (lf 53332690034775)) (node (lf 139104664395965) (lf 8781695123058330501190) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 122887) (lf 3326223) (lf 122887) (lf 122887)) (node (lf 128104984289445) (lf 837761899331797032) (lf 128104984289445) (lf 128104984289445)) (node (lf 9445602264933595480224) (lf 90167940087844) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 108203214782563847118798886) (lf 8191147090228696973344) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 954862087519223940) (lf 3195229) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 3288719401) (lf 7822194189957278826520) (lf 3288719401) (lf 3288719401)) (node (lf 6376005711) (lf 1071964470836232243) (lf 6376005711) (lf 6376005711)) (node (lf 69826438291503) (lf 8191246171619522560036) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 52229017165851) (lf 109964250251288) (lf 52229017165851) (lf 52229017165851)) (node (lf 8120639541) (lf 8486529186987256873000) (lf 8120639541) (lf 8120639541)) (node (lf 8255152219) (lf 8117288046444081840142) (lf 8255152219) (lf 8255152219)) (node (lf 16443416757) (lf 8191246184813662093372) (lf 16443416757) (lf 16443416757))) (node (node (lf 8265006124671490523280) (lf 1135012667535679552) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 139100906021021) (lf 1112477078420455438) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371954918371161129118) (lf 8560009910810986151962) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 140204578824415) (lf 9445777921807710224476) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 17717067800) (lf 3359023) (lf 17717067800) (lf 17717067800)) (node (lf 102266259734690) (lf 1135001673762045996) (lf 102266259734690) (lf 102266259734690)) (node (lf 125907571875973) (lf 96765009854512) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273498665) (lf 8781532972581023940640) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10805780631) (lf 3285391) (lf 10805780631) (lf 10805780631)) (node (lf 864788446912544936) (lf 9298167903037351002136) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 184724396580942) (lf 1153057307581481030) (lf 184724396580942) (lf 184724396580942)) (node (lf 7449944113) (lf 8781695104366632828964) (lf 7449944113) (lf 7449944113))) (node (node (lf 87421577519247) (lf 1026927927893983260) (lf 87421577519247) (lf 87421577519247)) (node (lf 16711622809) (lf 9298167914032467279916) (lf 16711622809) (lf 16711622809)) (node (lf 68725718605909) (lf 7305703364793423233038) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445854497302812360888) (lf 9445804925813288452156) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10773348927599370608674) (lf 1026943873429831776) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 9298023808193998979228) (lf 1071934784022142990) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510321697) (lf 8117360110635189665818) (lf 6510321697) (lf 6510321697)) (lf 70926889590881))) (node (node (node (lf 927837190414786694) (lf 3522875) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11879686309) (lf 1008911879311720512) (lf 11879686309) (lf 11879686309)) (node (lf 127008023044231) (lf 1153057306105086000) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108474212521) (lf 8560289137286418513952) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 837756402579759250) (lf 3219847) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363716799950966136882) (lf 900815593455075356) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14832804037) (lf 140746078945331) (lf 14832804037) (lf 14832804037)) (node (lf 2007267) (lf 8781532981377116962864) (lf 2007267) (lf 2007267))) (node (node (lf 53330676293663) (lf 1116999921246863400) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738222026805) (lf 9298023806540972556346) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218709) (lf 882783597659455502) (lf 139103322218709) (lf 139103322218709)) (node (lf 9372081034554964132026) (lf 8560289157077627813956) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8412526040113757855906) (lf 810731505474502680) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819226783) (lf 999897533902471194) (lf 12819226783) (lf 12819226783)) (node (lf 140752589652128) (lf 8781532969282489057306) (lf 140752589652128) (lf 140752589652128)) (lf 141304224751809)))) (node (node (node (node (lf 1597573) (lf 3293449) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 1144000076923781148) (lf 1384489) (lf 1384489)) (node (lf 106115557171361) (lf 1044933530578911264) (lf 106115557171361) (lf 106115557171361)) (node (lf 134705812644005) (lf 7231862355198526914592) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 12147990675) (lf 3342663) (lf 12147990675) (lf 12147990675)) (node (lf 11745419407) (lf 1144037460319125600) (lf 11745419407) (lf 11745419407)) (node (lf 1925325) (lf 891820483057057843) (lf 1925325) (lf 1925325)) (node (lf 8389484589) (lf 8560136017098110894116) (lf 8389484589) (lf 8389484589))) (node (node (lf 12684861595) (lf 13422952515) (lf 12684861595) (lf 12684861595)) (node (lf 1466519) (lf 9150548917749667250206) (lf 1466519) (lf 1466519)) (node (lf 8120967255) (lf 7305604285601620901902) (lf 8120967255) (lf 8120967255)) (node (lf 8389566517) (lf 8781695110963702595632) (lf 8389566517) (lf 8389566517))) (node (node (lf 106113677893777) (lf 109964250529850) (lf 106113677893777) (lf 106113677893777)) (node (lf 95507501207548606221221916) (lf 9150548947436481200212) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 69825498701855) (lf 8781650056275731136526) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153060609606779068) (lf 1071977664975962192) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 4764852231) (lf 3522845) (lf 4764852231) (lf 4764852231)) (node (lf 8560118009301034123428) (lf 1026913083681701928) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 581699) (lf 1044925280483172388) (lf 581699) (lf 581699)) (node (lf 131407277777063) (lf 7231970441589584003104) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10671562903) (lf 3211615) (lf 10671562903) (lf 10671562903)) (node (lf 4362477609) (lf 8264952076524132401176) (lf 4362477609) (lf 4362477609)) (node (lf 7449731143) (lf 1153029268759904324) (lf 7449731143) (lf 7449731143)) (node (lf 1144045712696983758) (lf 990882084149657636) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 52228882915343) (lf 756690503801831452) (lf 52228882915343) (lf 52228882915343)) (node (lf 3825541145) (lf 7084360466799689891884) (lf 3825541145) (lf 3825541145)) (node (lf 8255135771) (lf 6493992582353198022670) (lf 8255135771) (lf 8255135771)) (node (lf 974951) (lf 999902477678149692) (lf 974951) (lf 974951))) (node (node (lf 1351843) (lf 117661167542358) (lf 1351843) (lf 1351843)) (node (lf 106115557073053) (lf 1112485874513608718) (lf 106115557073053) (lf 106115557073053)) (node (lf 6510338141) (lf 7231862351899992031258) (lf 6510338141) (lf 6510338141)) (node (lf 9408965512754617893054) (lf 9445804950002544263272) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 17985536028) (lf 3522863) (lf 17985536028) (lf 17985536028)) (node (lf 128655344124066) (lf 1008901983707070510) (lf 128655344124066) (lf 128655344124066)) (node (lf 8412634141899923931268) (lf 990888683031461936) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121032805) (lf 8191246169420499304480) (lf 8121032805) (lf 8121032805))) (node (node (lf 17044376608787) (lf 3482023) (lf 17044376608787) (lf 17044376608787)) (node (lf 864788446778294416) (lf 9371657643955939688476) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14698602707) (lf 135804450734160) (lf 14698602707) (lf 14698602707)) (node (lf 860241) (lf 7305757426680649449520) (lf 860241) (lf 860241))) (node (node (lf 122608365592719) (lf 1144000075715338268) (lf 122608365592719) (lf 122608365592719)) (node (lf 11585104750433446281242) (lf 1035937877135769646) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 68725987057693) (lf 8560081961807954444302) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056315) (lf 8560181070686570725444) (lf 2056315) (lf 2056315))) (node (node (lf 125905424130211) (lf 1035953271707844708) (lf 125905424130211) (lf 125905424130211)) (node (lf 8523358271) (lf 1153057303823384590) (lf 8523358271) (lf 8523358271)) (node (lf 8657838161) (lf 9445525683944693301274) (lf 8657838161) (lf 8657838161)) (lf 70926889394241))) (node (node (node (lf 96767761850510) (lf 3375425) (lf 96767761850510) (lf 96767761850510)) (node (lf 103365905588388) (lf 116561655496788) (lf 103365905588388) (lf 103365905588388)) (node (lf 8486466157489704943750) (lf 103359462211635) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1049465172316979368) (lf 9445777888822361391136) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 981886983952621714) (lf 3539325) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416622757) (lf 900822190524940316) (lf 12416622757) (lf 12416622757)) (node (lf 1761367) (lf 1112511168515915868) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 8191246178216592326704) (lf 2023651) (lf 2023651))) (node (node (lf 10625612834976808796184) (lf 878307491996762156) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 33539064504365) (lf 9298167921729048674362) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103322218653) (lf 8781532962685419290638) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067517) (lf 9445777908613570691140) (lf 8658067517) (lf 8658067517))) (node (node (lf 8412526040113757855876) (lf 1008889889079164952) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35738356260897) (lf 1071941381696372762) (lf 35738356260897) (lf 35738356260897)) (node (lf 15772459235) (lf 8191246166121964421146) (lf 15772459235) (lf 15772459235)) (lf 1157564759124410560)))) (node (node (node (node (lf 1335443) (lf 3244301) (lf 1335443) (lf 1335443)) (node (lf 3825541157) (lf 954849992085504030) (lf 3825541157) (lf 3825541157)) (node (lf 141300197728417) (lf 806241101328810020) (lf 141300197728417) (lf 141300197728417)) (node (lf 1099005867797004452) (lf 8560027928508030550048) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 14295441541) (lf 3342667) (lf 14295441541) (lf 14295441541)) (node (lf 16040452239) (lf 1135043455203901560) (lf 16040452239) (lf 16040452239)) (node (lf 1794243) (lf 107757508788275) (lf 1794243) (lf 1794243)) (node (lf 8389435437) (lf 882795692287361060) (lf 8389435437) (lf 8389435437))) (node (node (lf 14832378013) (lf 123158389719136) (lf 14832378013) (lf 14832378013)) (node (lf 1368215) (lf 1117002670025932840) (lf 1368215) (lf 1368215)) (node (lf 6510256153) (lf 8781343811501069385742) (lf 6510256153) (lf 6510256153)) (node (lf 16712114405) (lf 882808886426894396) (lf 16712114405) (lf 16712114405))) (node (node (lf 123705863905425) (lf 1144021520219095098) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115557187765) (lf 9298276029010826690656) (lf 106115557187765) (lf 106115557187765)) (node (lf 105785658228184424664121374) (lf 9445804900524521013262) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023726687) (lf 1153043558988234832) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 13355835527) (lf 3277089) (lf 13355835527) (lf 13355835527)) (node (lf 1044936280432255140) (lf 783720902826508332) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1630403) (lf 1071955128611618852) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266394310) (lf 8560136014899087638560) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10671546503) (lf 3342687) (lf 10671546503) (lf 10671546503)) (node (lf 106114751783081) (lf 1035937875659374616) (lf 106114751783081) (lf 106114751783081)) (node (lf 7449731087) (lf 108859637760070) (lf 7449731087) (lf 7449731087)) (node (lf 1144045712428351662) (lf 1153011673150914596) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 88521357615247) (lf 864776894858919964) (lf 88521357615247) (lf 88521357615247)) (node (lf 12416622761) (lf 9297996777246626889772) (lf 12416622761) (lf 12416622761)) (node (lf 14832853147) (lf 738668409583337486) (lf 14832853147) (lf 14832853147)) (node (lf 2023655) (lf 8560280145480326545468) (lf 2023655) (lf 2023655))) (node (node (lf 1351717) (lf 136352865214584) (lf 1351717) (lf 1351717)) (node (lf 139100905971885) (lf 98415820800014) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510338129) (lf 8191093043734633545754) (lf 6510338129) (lf 6510338129)) (lf 70927023841345))) (node (node (node (lf 1216014783430647814) (lf 3424565) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 3288703013) (lf 1008905282241953844) (lf 3288703013) (lf 3288703013)) (node (lf 12027736550504854511682) (lf 1044931878560006192) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136904835916005) (lf 999887084515360800) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10404224882845128286226) (lf 3539315) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 417827) (lf 6420241642551826022428) (lf 417827) (lf 417827)) (node (lf 5704933445) (lf 135804584968272) (lf 5704933445) (lf 5704933445)) (node (lf 663601) (lf 8560136023695180660784) (lf 663601) (lf 663601))) (node (node (lf 8191210140627843104910) (lf 1116999920575774750) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12685107355) (lf 7084387492795500675124) (lf 12685107355) (lf 12685107355)) (node (lf 12839492374438441861148) (lf 7305757407988951777294) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114833147) (lf 999906875724660804) (lf 17114833147) (lf 17114833147))) (node (node (lf 95119098552453) (lf 1117019164512288870) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523341871) (lf 1112492472388780058) (lf 8523341871) (lf 8523341871)) (node (lf 141302345490653) (lf 8560136011600552755226) (lf 141302345490653) (lf 141302345490653)) (lf 8657838145))) (node (node (node (lf 96767761850510) (lf 3522881) (lf 96767761850510) (lf 96767761850510)) (node (lf 61027123585039) (lf 126457260146790) (lf 61027123585039) (lf 61027123585039)) (node (lf 127556839325892) (lf 990895284127760444) (lf 127556839325892) (lf 127556839325892)) (node (lf 909419) (lf 7305703376888051138596) (lf 909419) (lf 909419))) (node (node (lf 51129505521691) (lf 3441023) (lf 51129505521691) (lf 51129505521691)) (node (lf 9002857885867424759972) (lf 1135017067730141212) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976631495) (lf 1071977665580089436) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056403) (lf 990888681219424304) (lf 2056403) (lf 2056403))) (node (node (lf 88521357631641) (lf 109964250431534) (lf 88521357631641) (lf 88521357631641)) (node (lf 68723570860077) (lf 9371954901322555981888) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103053652125) (lf 8191246159524894654478) (lf 139103053652125) (lf 139103053652125)) (node (lf 8389369917) (lf 1044943972181082182) (lf 8389369917) (lf 8389369917))) (node (node (lf 3154436131) (lf 774704907478728732) (lf 3154436131) (lf 3154436131)) (node (lf 96718788228421268288241712) (lf 806241101060374560) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876069) (lf 1044919782925271066) (lf 1876069) (lf 1876069)) (lf 1157563659344150720))))) (node (node (node (node (node (lf 286739) (lf 3326211) (lf 286739) (lf 286739)) (node (lf 15503532199) (lf 109961632940060) (lf 15503532199) (lf 15503532199)) (node (lf 106115691421873) (lf 87966299349024) (lf 106115691421873) (lf 106115691421873)) (node (lf 7852564549) (lf 8781641055673546145818) (lf 7852564549) (lf 7852564549))) (node (node (lf 1269907) (lf 3260741) (lf 1269907) (lf 1269907)) (node (lf 11879702671) (lf 1135023663994601556) (lf 11879702671) (lf 11879702671)) (node (lf 876623) (lf 1071960072789655603) (lf 876623) (lf 876623)) (node (lf 1958123) (lf 8781442902787499622436) (lf 1958123) (lf 1958123))) (node (node (lf 6241394717) (lf 86871082819614) (lf 6241394717) (lf 6241394717)) (node (lf 1515699) (lf 8412471989217083588638) (lf 1515699) (lf 1515699)) (node (lf 1108007568553951382) (lf 1071984266676387944) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9224480056518695862450) (lf 8191345257408394657840) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 106113677910169) (lf 1008913530995081268) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738221912093) (lf 1035945575461994582) (lf 35738221912093) (lf 35738221912093)) (node (lf 9298154428528259072156) (lf 1044913185855504398) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304224719069) (lf 9445723866517553774662) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1613957) (lf 3211535) (lf 1613957) (lf 1613957)) (node (lf 128104447402149) (lf 1144001176435408926) (lf 128104447402149) (lf 128104447402149)) (node (lf 7121298999747529801888) (lf 1112497970618089508) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 61029942616135) (lf 7305703374689027883040) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 954848893111255172) (lf 3227993) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 26941189365801) (lf 900812294651707416) (lf 26941189365801) (lf 26941189365801)) (node (lf 14765629636) (lf 1112510067393658948) (lf 14765629636) (lf 14765629636)) (node (lf 8523735087) (lf 9445615761434799013924) (lf 8523735087) (lf 8523735087))) (node (node (lf 18144022454295) (lf 139651064135806) (lf 18144022454295) (lf 18144022454295)) (node (lf 4362543157) (lf 9150548923247225389096) (lf 4362543157) (lf 4362543157)) (node (lf 1549304248956272664) (lf 7231844330904412749838) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16980549813) (lf 9445615774628938547260) (lf 16980549813) (lf 16980549813))) (node (node (lf 8265006124671624773784) (lf 1026926274868174912) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139100906021045) (lf 135805658841139) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918371161194702) (lf 7305631313796454940698) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358887647) (lf 8781650099156684619868) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 17716936710) (lf 3375401) (lf 17716936710) (lf 17716936710)) (node (lf 12550791331) (lf 954857688666898476) (lf 12550791331) (lf 12550791331)) (node (lf 178127595151426) (lf 891811144321777712) (lf 178127595151426) (lf 178127595151426)) (node (lf 1908841) (lf 8117450185926272122912) (lf 1908841) (lf 1908841))) (node (node (lf 204823) (lf 3244397) (lf 204823) (lf 204823)) (node (lf 106114751766673) (lf 8265105198911463276568) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966972559) (lf 1071965570952183878) (lf 14966972559) (lf 14966972559)) (node (lf 909361) (lf 8560289139485441769508) (lf 909361) (lf 909361))) (node (node (lf 105014166282383) (lf 963877533110681628) (lf 105014166282383) (lf 105014166282383)) (node (lf 16711688377) (lf 8265105209906579554348) (lf 16711688377) (lf 16711688377)) (node (lf 16846119067) (lf 9445471634152094990350) (lf 16846119067) (lf 16846119067)) (node (lf 141303956283625) (lf 9445732868219250393148) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 55528894341157) (lf 1135023667417153620) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298023808194401697948) (lf 1112511163281424398) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010329633) (lf 7231916395095520575514) (lf 70925010329633) (lf 70925010329633)) (lf 8658083905))) (node (node (node (lf 96217938911367) (lf 3473719) (lf 96217938911367) (lf 96217938911367)) (node (lf 4094009381) (lf 1116994971833925690) (lf 4094009381) (lf 4094009381)) (node (lf 127008023060679) (lf 1153018270220443696) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608430249) (lf 8560280130087163756576) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 102815008792731) (lf 3449251) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466515) (lf 9150359765465805717532) (lf 1466515) (lf 1466515)) (node (lf 14832804051) (lf 130849266335795) (lf 14832804051) (lf 14832804051)) (node (lf 111830139851395718072385586) (lf 8117450194722365145136) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 53328528793629) (lf 1008913530189774888) (lf 53328528793629) (lf 53328528793629)) (node (lf 16845856923) (lf 1026930678283665460) (lf 16845856923) (lf 16845856923)) (node (lf 121510733455517) (lf 8781496933888400261134) (lf 121510733455517) (lf 121510733455517)) (node (lf 17114816731) (lf 8560280149878373056580) (lf 17114816731) (lf 17114816731))) (node (node (lf 125905692565637) (lf 702645114417414168) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819325103) (lf 84670381948954) (lf 12819325103) (lf 12819325103)) (node (lf 123709958095008) (lf 8117450182627737239578) (lf 123709958095008) (lf 123709958095008)) (lf 141304358969537)))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 1106053) (lf 1106053)) (node (lf 15503581351) (lf 1026906486611935260) (lf 15503581351) (lf 15503581351)) (node (lf 141300197744817) (lf 990890335050367008) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108474425509) (lf 9445804907121590779930) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 14161240211) (lf 3211591) (lf 14161240211) (lf 14161240211)) (node (lf 105015240155279) (lf 1026943870007279712) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695949) (lf 1153024870713393212) (lf 1695949) (lf 1695949)) (node (lf 1024107) (lf 846766895268331556) (lf 1024107) (lf 1024107))) (node (node (lf 10805813403) (lf 107214061830190) (lf 10805813403) (lf 10805813403)) (node (lf 2023609) (lf 900815593589293086) (lf 2023609) (lf 2023609)) (node (lf 6510272597) (lf 6493947546356924235790) (lf 6510272597) (lf 6510272597)) (node (lf 8121131093) (lf 8560289146082511536176) (lf 8121131093) (lf 8121131093))) (node (node (lf 123708011454623) (lf 1144021519816441908) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570810925) (lf 1117018065336205412) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701911) (lf 8781641049076476379150) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153060609606975708) (lf 9445804931310846591046) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 188423) (lf 3162395) (lf 188423) (lf 188423)) (node (lf 128105521160357) (lf 864783497096069160) (lf 128105521160357) (lf 128105521160357)) (node (lf 9445602264933327044768) (lf 135800692539428) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407277777123) (lf 8560081971703559094304) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 954862087519273092) (lf 3277149) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 4362477615) (lf 8264916047727113371672) (lf 4362477615) (lf 4362477615)) (node (lf 7449747535) (lf 1071964475467087940) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994799) (lf 8560181053094384680996) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 52229017165839) (lf 954870333587488792) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362543145) (lf 9150611973642008690728) (lf 4362543145) (lf 4362543145)) (node (lf 6241869851) (lf 8560009904213916385294) (lf 6241869851) (lf 6241869851)) (node (lf 2023543) (lf 8781541995173441486908) (lf 2023543) (lf 2023543))) (node (node (lf 1335331) (lf 1135014321366990912) (lf 1335331) (lf 1335331)) (node (lf 106115557138605) (lf 806234502782550030) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371954918370892693662) (lf 8781370839695903424538) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 140203773386943) (lf 9445804943405474496604) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 2195484) (lf 3440943) (lf 2195484) (lf 2195484)) (node (lf 128654538801314) (lf 1144008873016803372) (lf 128654538801314) (lf 128654538801314)) (node (lf 125908377247941) (lf 135801497845808) (lf 125908377247941) (lf 125908377247941)) (node (lf 8121032807) (lf 9445615759235775758368) (lf 8121032807) (lf 8121032807))) (node (node (lf 12416458905) (lf 3375473) (lf 12416458905) (lf 12416458905)) (node (lf 797232803100295312) (lf 6346391615862070296604) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5839167571) (lf 120952453726259) (lf 5839167571) (lf 5839167571)) (node (lf 8657952849) (lf 9445777891021384646692) (lf 8657952849) (lf 8657952849))) (node (node (lf 105014032031887) (lf 1116978477548462108) (lf 105014032031887) (lf 105014032031887)) (node (lf 1531963) (lf 9371954890327439704108) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 792711605111881742) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410315284664) (lf 891820483728162884) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10773348927599370633253) (lf 1117015865977405536) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 4362592315) (lf 1071955127135223822) (lf 4362592315) (lf 4362592315)) (node (lf 70925010313297) (lf 8191147086930162090010) (lf 70925010313297) (lf 70925010313297)) (lf 70926889590849))) (node (node (node (lf 927837191354318991) (lf 3277117) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685025453) (lf 1116998270368809024) (lf 12685025453) (lf 12685025453)) (node (lf 8486466157489772093634) (lf 882808893070671932) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835670185) (lf 8781650066171335786528) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 981871590655615122) (lf 3375485) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363716797751741530148) (lf 6862999529118679597084) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16443482325) (lf 140749501890640) (lf 16443482325) (lf 16443482325)) (node (lf 2007251) (lf 9445615768031868780592) (lf 2007251) (lf 2007251))) (node (node (lf 53328528777241) (lf 1135014319756378152) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738222026797) (lf 1008916280176803898) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709890928797) (lf 8117450176030667472910) (lf 123709890928797) (lf 123709890928797)) (node (lf 2072701) (lf 8781650085962545086532) (lf 2072701) (lf 2072701))) (node (node (lf 8412490009117514285188) (lf 864774701003046936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325167) (lf 1112516661644951578) (lf 17114325167) (lf 17114325167)) (node (lf 6913040483) (lf 9445615755937240875034) (lf 6913040483) (lf 6913040483)) (lf 141304224555201)))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 1204359) (lf 1204359)) (node (lf 2751782949) (lf 756691608480841758) (lf 2751782949) (lf 2751782949)) (node (lf 141300197728441) (lf 1071944679626792992) (lf 141300197728441) (lf 141300197728441)) (node (lf 128108474179749) (lf 7305649331493499338784) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14295474323) (lf 3162443) (lf 14295474323) (lf 14295474323)) (node (lf 16040452263) (lf 1035953268285292644) (lf 16040452263) (lf 16040452263)) (node (lf 1695939) (lf 891820490371940420) (lf 1695939) (lf 1695939)) (node (lf 1024101) (lf 8781496945983028166692) (lf 1024101) (lf 1024101))) (node (node (lf 14832345243) (lf 13423370384) (lf 14832345243) (lf 14832345243)) (node (lf 1564839) (lf 7822257249148155150376) (lf 1564839) (lf 1564839)) (node (lf 6510272537) (lf 693632413309550606) (lf 6510272537) (lf 6510272537)) (node (lf 7852564533) (lf 9445777897618454413360) (lf 7852564533) (lf 7852564533))) (node (node (lf 123705863938193) (lf 954870335869190202) (lf 123705863938193) (lf 123705863938193)) (node (lf 95509714830349899919622172) (lf 9150593983432754987092) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 69825364418591) (lf 9445732842930482954254) (lf 69825364418591) (lf 69825364418591)) (node (lf 1139548161054572732) (lf 1153042459476590672) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4765048839) (lf 3490079) (lf 4765048839) (lf 4765048839)) (node (lf 1044931881915957412) (lf 1035920282936459304) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 680003) (lf 1044925281490239524) (lf 680003) (lf 680003)) (node (lf 128108608413863) (lf 7305757417884556427296) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14429659287) (lf 3244383) (lf 14429659287) (lf 14429659287)) (node (lf 11215908654132681343016) (lf 8265006119719660945432) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5302181903) (lf 1153057307447263300) (lf 5302181903) (lf 5302181903)) (node (lf 1144045712696983726) (lf 999889283538616356) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 52228882882575) (lf 774704902311346204) (lf 52228882882575) (lf 52228882882575)) (node (lf 8120639529) (lf 8264952087519248678956) (lf 8120639529) (lf 8120639529)) (node (lf 14967087323) (lf 6936714440123032567822) (lf 14967087323) (lf 14967087323)) (node (lf 974935) (lf 1044938474622943292) (lf 974935) (lf 974935))) (node (node (lf 15235063971) (lf 123158725681248) (lf 15235063971) (lf 15235063971)) (node (lf 139101174472877) (lf 846775145766289422) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332690051153) (lf 7305649328194964455450) (lf 53332690051153) (lf 53332690051153)) (lf 2105473))) (node (node (node (lf 1171471) (lf 3309873) (lf 1171471) (lf 1171471)) (node (lf 1417261) (lf 1135002773273673774) (lf 1417261) (lf 1417261)) (node (lf 8412670170696942895236) (lf 1112510066051481648) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258153) (lf 8781541979780278698016) (lf 7047258153) (lf 7047258153))) (node (node (lf 32437673631771) (lf 3539313) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466419) (lf 6420223628153316507676) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 122052099571763) (lf 14430134419) (lf 14430134419)) (node (lf 860209) (lf 846773492338098224) (lf 860209) (lf 860209))) (node (node (lf 7010483411371519295630) (lf 1144021518205829148) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819341499) (lf 1144024268192858158) (lf 12819341499) (lf 12819341499)) (node (lf 68725718556701) (lf 8781442890692871716878) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523849851) (lf 8781541999571487998020) (lf 8523849851) (lf 8523849851))) (node (node (lf 99517413499043) (lf 1117018065000661092) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228341791) (lf 738675004706947098) (lf 4228341791) (lf 4228341791)) (node (lf 6510223393) (lf 7231970438291049119770) (lf 6510223393) (lf 6510223393)) (lf 8658034785))) (node (node (node (lf 10738606222) (lf 3408193) (lf 10738606222) (lf 10738606222)) (node (lf 1433647) (lf 117661167124566) (lf 1433647) (lf 1433647)) (node (lf 128106595147973) (lf 103366106153020) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020816129196200) (lf 9445804910420125663264) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1286173) (lf 3359103) (lf 1286173) (lf 1286173)) (node (lf 12685058213) (lf 963880281889751068) (lf 12685058213) (lf 12685058213)) (node (lf 5839151175) (lf 1112516666074136668) (lf 5839151175) (lf 5839151175)) (node (lf 2023635) (lf 8560181059691454447664) (lf 2023635) (lf 2023635))) (node (node (lf 10625756950164884652056) (lf 109964250415148) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 33539064504349) (lf 1026930679088971840) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103053717709) (lf 9445615749340171108366) (lf 139103053717709) (lf 139103053717709)) (node (lf 70926889361469) (lf 9445804930211334963268) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 2751782947) (lf 1116976280136253464) (lf 2751782947) (lf 2751782947)) (node (lf 35738221944865) (lf 1112519960179884058) (lf 35738221944865) (lf 35738221944865)) (node (lf 15772475619) (lf 8781541976481743814682) (lf 15772475619) (lf 15772475619)) (lf 9482770506747171569856)))) (node (node (node (node (lf 1597587) (lf 3260685) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 963857191340261406) (lf 7046766629) (lf 7046766629)) (node (lf 106115288670369) (lf 882795691481915428) (lf 106115288670369) (lf 106115288670369)) (node (lf 1044961022799544484) (lf 8781388857392947822624) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 14295670937) (lf 3178833) (lf 14295670937) (lf 14295670937)) (node (lf 131403384938639) (lf 1144050654458658936) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925315) (lf 107764152664132) (lf 1925315) (lf 1925315)) (node (lf 1639378441198141484) (lf 8117450188125295378468) (lf 1639378441198141484) (lf 1639378441198141484))) (node (node (lf 121508719763613) (lf 125353990062147) (lf 121508719763613) (lf 121508719763613)) (node (lf 2023591) (lf 7896161319033439420456) (lf 2023591) (lf 2023591)) (node (lf 8120868889) (lf 9445426598155821203470) (lf 8120868889) (lf 8120868889)) (node (lf 16712114389) (lf 8117450201319434911804) (lf 16712114389) (lf 16712114389))) (node (node (lf 123708011454617) (lf 109964250579008) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557187757) (lf 9372063005305799114848) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202833862871) (lf 6051252716781923729434) (lf 140202833862871) (lf 140202833862871)) (node (lf 115457138711704186634747966) (lf 1071984262045827152) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13355901063) (lf 3391779) (lf 13355901063) (lf 13355901063)) (node (lf 11745468579) (lf 810742500590780460) (lf 11745468579) (lf 11745468579)) (node (lf 1728707) (lf 1071946879254511652) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266394278) (lf 8781496943784004911136) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14429708439) (lf 3514795) (lf 14429708439) (lf 14429708439)) (node (lf 97318524493969) (lf 1117002668952191000) (lf 97318524493969) (lf 97318524493969)) (node (lf 14966972615) (lf 135802974240838) (lf 14966972615) (lf 14966972615)) (node (lf 9372022478413690945710) (lf 8191345250811324891172) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 105014166282395) (lf 878307490923020316) (lf 105014166282395) (lf 105014166282395)) (node (lf 12416622745) (lf 8265006130714777223212) (lf 12416622745) (lf 12416622745)) (node (lf 14967070931) (lf 8117306060842591354894) (lf 14967070931) (lf 14967070931)) (node (lf 2023639) (lf 8781641074365243818044) (lf 2023639) (lf 2023639))) (node (node (lf 24741763391523) (lf 138551888470140) (lf 24741763391523) (lf 24741763391523)) (node (lf 139100905971869) (lf 78073312182286) (lf 139100905971869) (lf 139100905971869)) (node (lf 8657838175) (lf 8560027925209495666714) (lf 8657838175) (lf 8657838175)) (lf 8658083961))) (node (node (node (lf 1216014783430770703) (lf 3473717) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4094042157) (lf 864793392700719162) (lf 4094042157) (lf 4094042157)) (node (lf 12027664488512300269574) (lf 1112516663121346608) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 128108608659657) (lf 1044923081460154400) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10404368998033204142098) (lf 3252619) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 417811) (lf 6641602571436743295004) (lf 417811) (lf 417811)) (node (lf 6241820741) (lf 127550328799283) (lf 6241820741) (lf 6241820741)) (node (lf 8657707057) (lf 8781496952580097933360) (lf 8657707057) (lf 8657707057))) (node (node (lf 8191210140627843072142) (lf 1144021518340046878) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16845873339) (lf 8264979113515059462196) (lf 16845873339) (lf 16845873339)) (node (lf 12839492372788973043740) (lf 846754800640425998) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980599019) (lf 1044942872669454404) (lf 16980599019) (lf 16980599019))) (node (node (lf 125905692598437) (lf 1135033563021803622) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575611) (lf 882803943590625306) (lf 12953575611) (lf 12953575611)) (node (lf 123710025212065) (lf 8781496940485470027802) (lf 123710025212065) (lf 123710025212065)) (lf 141304359002361))) (node (node (node (lf 11812470929) (lf 3547567) (lf 11812470929) (lf 11812470929)) (node (lf 11142328850567662002214) (lf 136352864796792) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 15570903238) (lf 1112510066856788028) (lf 15570903238) (lf 15570903238)) (node (lf 876643) (lf 792723699739787300) (lf 876643) (lf 876643))) (node (node (lf 4093878299) (lf 3473791) (lf 4093878299) (lf 4093878299)) (node (lf 516153) (lf 8265105201110486532124) (lf 516153) (lf 516153)) (node (lf 122609976631447) (lf 1071978764487606323) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056371) (lf 999895880608383024) (lf 2056371) (lf 2056371))) (node (node (lf 88521357631633) (lf 1116999921649516590) (lf 88521357631633) (lf 88521357631633)) (node (lf 68723570860061) (lf 9298276011418640646208) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298167940976811344076) (lf 8781541969884674048014) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 114852675792889672658288700) (lf 1071965570347958342) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6912598055) (lf 783712106733486108) (lf 6912598055) (lf 6912598055)) (node (lf 96718788228421268288241696) (lf 792721503333777440) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6778806341) (lf 1071941381092147226) (lf 6778806341) (lf 6778806341)) (lf 3162371))))))
set_option maxRecDepth 524288 in
private def p37662 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41628acc43b22b215fa8b0c4eb09ca45228afc4ed22b710ec8ad500f816a403a8aec81f21fe05ea8adc02708b1456627584e52295415e39f9056a1eb434c2d4806b09a643d28abc1b503e1455622086890945454e345914ea2a306ec011514f8d121c1a8a6c29d21ed420629b9080a297452425150558e7e41528a4c6850d061c1a8a3c149216545163be8f78a2870fdc0bc514184aa0064038513fa14e0c8c3a587fca27b3f3c12a513b85ea0c8a89cd1371efe12e47bd5137895e12b47c451358a6e43a482085aca267150434284a2a263007c251512f8a8603c2896c1bb04a942ce2f090b28f5f1ebc2d6512b8f4e1aea894c7f90b5a1fec3b091278e361e5a892c5df2033129480c512388821c1a890c53721e1447e00e80a4a23b06d4126511b8b824466064817aa22f06d40f55115868a109a889c5b90ab9444625490f2a21f136c2af510d919a21ba885c8731045442626d80a7018a011a883c0ff00a5441617480c50149440e14e868704aa006403651018f461aea87fc8cd107943f61a790fb8d0e095485b8250a1f323b445650f78d0e1aea87ac0390a1143ce14e806ea1e31a1c25150ef8a6e16b2876c07f00dd43a629b87a721d143ae29b90e98bba16b2873c29d21cb1a1c55850e38e4a1e42870c7230ce5437e0438798a1bb0d3c86dc68704a943660828052a1af021c86ac54301dd434e39f873b0b614346249848f219f1cfc39d85a6a19b125414a81b9049d432e0aa83ef00e143260da8022a18f0c4c381863ea18b125424790c38c661ae2860c04f1032206c47588ed105e203c06f8001009142fe03990bd852601b285dc149213d1d263a48706a1730d740784833919a20ca85bc1b504e942d60da8254a1671e9c2d650b18f061e2438350af892a123c856c6330d6942ae13881b503dd42a613982caa14f10442118322a14b0b9c1728022a14717242eb8e64a14318cc23b8472a13f0a74038509d853a01b284dc8bb10ad42660a485a8a12f229445884cd090a156a2dfc5bf212e16f42e48fa8a12f16fc7cb85b51f3916fe2df85d50b963e4284ac027094a13b422950938286051c191509183f63eda847c8bb1191423601484568b5f0d2406845ab8b5e12642d5508b8176141a430c73b07d621823d9c73b0f650eae1d587630f2142263ab87330f761a9c3cf5087808e209641288eb101942160808e2aa1070c341848160a103177c2c2489d913a123283fc433099a111483ec883114141ee0289079899a41de4118873114941d61a080a4a0e70f942144b278e722c9a838c02d20df0144836c81d009241ae46f88108ea71ce43a94fe58e723f9243bc87705d941a61a68fe4a0cf041c6e6435385b60d4a832c30d0612055a831c87511ef23e447b50618a6604d406f505fa0a2014282ec827110723b4441505b9faa206282cc43320a7414c0274b278cde2c9a82bc0bf20ab134c2845053888a414641188731115413e44888df10512176473885c90d723e4435504d840e1902825d03f05d9412639c866b0e99411e1f786b89fbf088c1828fdf108d0bb616c82ec9097235442550459fc20bb2821c87911cb239c47250418eba1e4281fc85b11c505761f8815682b3056418c815ca07b05dc81dc81b11da20e243ec7270f252026404887ca0730f9421750379c0a03e473350358e721c841a0874ca06717cc320487790ee216e479885a90c31da43d9480b90162184182503190f221264738848918723e446148d391aa234a817c6ff064540b63ae8706a0570a34191502985c61cec3b4870685fb0b8417e435185b60d42813c8c311f2211a812c75d0f612ac60da824e955b2ac428d8aaca04706cc10947998a7a03ba3cac7990dd61e52810c73f016e134c283501f8e4a1e5a80ec3d108062c7e1828fdf10e9188e39c8b1e8c3f1cf410585f90c7d10c630f86ed0c4510b621883090859406e18483170471406608e84ed0b01405e0a09015810e03ba809c7290c3540461a4823aa01f0d140c380d0a01b10842078322918f231c442c8df1109402e1a38752a0130a04182884f11ce2192239c43d08e5401e39c8b2786961d4a592c343069206aa591c6eb0dfa13ca3d0c73307ba1e8414088ff10a323544284b2186922b2605b80d0847b081c3214237846e0c2c11e4ac586961d42561cac3158a2b242878aca963f0d343a84ac7958e2c9c594850f16452b1e5638b250a222c82563c5150a362c7a561cac1158e14445614ac18a2a146c5605005841e17cc31f500385121ae2800c4330c02111a402c051103a201444284469fff0cec2154ffd903e3fee46688ae9ff310cc30484469fef087c0244ff59112211645d88449fe714fc3834ff1819a029a7f7c359027e03b27f6c27900b93fae2a184a29087210c0284fe984363f9e01980489fcb1c6c3a74fe3850e01b2446c8eb11193f8618288591fbf23e44304fdd8042006431984729fb700d402e4fd990323f5e47588249fab23ac41748438396207446f88429fa7131435e4fd18e7a081c1914fcf87d61da41b441e3899201c20eac1d503c6008a7e6c3d302da100a7e5c345033603427e4c73b0d663f1e10786449663192432b8b309f8b081c31f4fc3858a09d27e0c32705b2071c1c082ea9f7f02dc2834fbd846208a41914fbb807e11d27dcc32706da0ff27dbc5ef0c5907460e881dd0045) (ReplayFast.packedGroup 6 0x1a5c028882310e6222c89c81130a7a45642c18f5d22f3136c224514599b212a4881cfcf220543ce3918796915b0d14052482f8d621b7441790f3096639741fb8f9110de042445650f38dba21bc13084851ef639447bc85bb02121574457d1ff115d232e0a6832290df4514259877d1f2120be35886dd10ae476c465882f21e612cc72e83f7024a0984152917b020a208440d88bb11da21c441c839722860d3c2d9918f149a290c1f1886e905f232c35886dd10ae43cc34b876f024a0a74417513d8a721c1a879c8cb0d6243ca89cccd9225312a489e4fcf9f9e4532417c4b31cba337466c8261054a12a4241917b020a206440d88eb11da20bc41c91430b6643d46fd853d22b220147ae50f5890a03841a7918f233543ce36e82611ca23dec09290d9020a206c4768839164b17048a148cb8d621b748c28857a27212cc25a8f9a8d6312a442b81491196477425586b100de12d414e91e4919712a43588857029201ac01c803b00de47cc465829d0bc212a48ec84b519d233ac85386d71f3e44a42f090a703561eac3d28323227e2c941a687970dda1c8c7e3867291971784254814900d600e401d802b0a6e43a487585a921a647643d584f5096a33a419190a704c21b5c0288b2503563e7c411834d227e21cc3b788ca90af215c8ee86b121e612a425584b5229a4792879c4ab096a479413091e107ee0a9421684a90f5a43cc0a88369236d215e254917710ad22fe8a486b490af47cc42b91d9096a47b242bc857095245da437c9fd148629242bd8427068a291c28e89ea90af479c25a91f30d6212a4730885701ee03ec8e18dfe90af098442b8125096a39841fb9179103623b441c80c902e921a6182887f10d1215e25a86d71f3e098473083f719d233ac2ee8537095201bc03590eb0b5209dc1f7802b007600e427a83230e9621bc8bc8821104622ec43988572306232a437c4b50952177429b84830ede1a5c87a88050afe12947b046b1854a1ac445f814923ee1e548ee84ab096a47c48c491e50efa09848fd91fd231e0d3c1cb886f23ff233440f8052a3fb2ba40ca8b40a3f71df424282b500a600cc411881b10e623b4458880f0aba157c8fcc51d008947de45f81490d6212a48f9918923ce45dc8fb51278ff2449c3fd51f7896a121c7ca82610efa014c410881b117623b44648871101e1a7c2fe8fe7042a0ad410d839b1d760ba48fac02522ad479e25491e6a3e712a425591e7a2ee476245fc6b1054a12a48f391dd095612d48f091e507ee09848f88109117d47c636d8f96917f10b445f815102462b8c8c791c92299479e25491e722ef1e9c8a6483191da20c241ed177107947be00e80aaa3cf479c25a84ab0d6247b67ca8e6102120fdc3be88aca25b1a2489651e9864600ec14a8070915b12142e688aca34319e433b85f30c89232e2438483119622548d051e78d6212a424291d90f4e1b7472891451ef20fdc08491e723d216b42d988ad8aba22b406488ed107205ea8f4c4a900ca43da8f3c4a909420a7435d5183842a0ada358d1db0292177c8f491dd095612d48f28261095214dc2d485ad21a61b6c36b8cef23063e840298823103621cc476888b112a203c8f3843b094a456425191350d621c943918071001e11628f3c4ab006613d42418f63088e118c02485fd0c4a08548f351e9895214dc8ed85df029216a427a85ad090e120c8a391d9095612d4019825f0dae01447cf88211046206c45d887311da232444a880f1fce08548f4876f0fbe468634f85fd234219ca8f4c5df095214dc8a384ab096a014440d88ed101e3f9c10a882310e622544458ce9029216b43d285a921a647a4840857f22aa0654269870723d71d1c3fe51e9895214dc8a384b5095600cc2ef81490b5213d424184a51ec2111c23185fd0c4a479e23c8674a3cb1b6c7d151e389ce1c1a8f0c6db1cc5477e38d8790a3bb1b6c36e8f80a3b70a9403f51d98d8e1b747bf51c38a8605448e14e3b9c7603e40838dda9c7738ec0808da2a3af088402651d5901e474e476881aa3a331f463f8322a39f10ec0148454a39b3c7c3b98f26a39700cc8d151c985c63f3a8e3c8af119a221a8e2c51d0abd470e07791c1802e01aa701c0ff0216380a8dfc13d21bd1d9e3b387b2a37b0a6419151bb8f520a8435d51b9901e011a8d3c3e3234e057a8dbd18f14850da617183e906d146d601991a4a27b0a74343913c9b5704146d551b3802e46c614e81e29b57042c07f8daa94e71bec34286410d7d29be5398a6d0f8229ba8d7c5d30ab946b61718368a3570a748d4c687049d469e18684268a131cfc28451a5903623b440791a38192011a86bc10121ae37628d0c62508c5467e0da8252a33b463c14e919b8d0e09428ccd18902163e428c4c0f701fe042c8c4518381ee03fc8c1519789a61c1a8cac11d034d464e3a587f4a32308847f3518f84ea0a748c6c6872169236646c86e6a3171e9c87b5189a1ae37e28c3c01903dd450614e86872281461615284a9117f0a748764837917e20da8c1d0df1c01460609290eca2ff1c948a4517da2aa1c1a8bdc4b30956436472e5179896a12ac86c8e60a27b01c435d8019227945de4668812a2eb180440251738bb205e28b8c0c9009945be07c916d825a45ae2e09169819205da8b3c15121ad456625291589023237c408804ca2cb03140d5516389be)) (q (ReplayFast.packedGroup 6 0x21cc2628f3b0b52482c3698f291e6e18cc27e90c50d7242048bf8580a4233b5c40e906b1e721b0c79d84250352069c03980c51abe483e0168046a41b00b402e51c3898600f484e51bb805600f479491c308bd46ce8dd91b30f3146ee446829d1bb2132415281e3005600f4794843524163cd4299889d0cf643ec8e491baa41714dc2d484f508bd4826261803d00e147de04380a6a37f14e429d86110e0d44de1a791370a66016c00080e4a3771afc31284f908c945e631a8212a2eb00d48a6c4f908bd418609a90610002016a8a3d0df1bb144de09280d3026a472479a85df0a6e13142d6513584ae0b52880c63308e543a621984351e3a3ca4859c03d10fd428601a845ea123130c01e806a9f73095c13482631d1e3b5c0da882f1e721b0c3608f3b1e6e109411682cd04ee0a1c6af804f1f6f00b440c8fd700b92b06264914094e712a4039806f00d60a4c01e8f39096a3ca247cc4c5226923ce3798a7291e310cc8ba48ed84da4822475c43322f1239e26491ba91bf1a1488048dd898a42ca46dc4c9228d1ebe26287ae91b31cd484848d58a422b023a2c7351f6d18ae39a862a8c5b1cd4316444588661112224c4330891111e21984468e631cc43a2479f8e661e7a232c43508c90d5616d835488bb10d422e4463886a118a230c43508c10bae16c82ea85df0b64177445f886a117a466c3cf1f7122ee08791be90af22ec42b48c18992453245dc4ab226d21fe26090a090e71314874486d90fe21b242ac87f10a920d643f88349083239c420480790e6201a416c873105921964768864801b23b400641b191aa06c2459c8f311b120064798800915323cc47848a791e62302426c8f9109921c645d887091372334454480391be200a44cc8df114d224646f889090c723ac43147ff91d61ffa44bc8eb11651b9e46e86e690cf236c373448d91361232432c8990919218e44b848c860b219c182484190ca0c1241fc863060906c642081b0900320fc0d8400d90020032403c8070019200e401800c8fff1ffc0064fdb896e3f6a834c73920d142261ee9088a09b1cf4826508b89ae422a812c73b204941261a59048a11b10ec84650338e7a40ca805c73920152b1639c8ac4a00b1cf4802423d8e7a08f223ac43d08e911be21e846e9f7710f47dd47b58e761ed23d8c73b0f61136621f84d88ea31ce43a8474d8e721d32229c43b08a51d3e39c874e8c831cf43204fc78e7a3f1a322c73d0c8918f639e863c9f831c5c7e04fc58e7a3f1231fc73d0c7d190e39e864288e310f423845fb888217ea228c43b08a1116621d845888af10ec22b4455887611527eec4c11fb93efe39f8fbe8a0b1cfc282450d8e7e1432283c73f0a0d142e39f850aa30710ec8fb50c78992460a37cc6f9218d48260398287027a01bc24d8ab0a40f136c2c0520580e6480e01e84c31fc522e646688b8a40309b455851ff8646033c17a80a4a3fb220c40751fb84da07ba8fcc6310e0d46e611681ee9037014440d88ed237147de01484a509d6186422c51f38982128a89ec53b227947c63ae87230c1a1c1a8f6c4f9091a117c44c88ed111d479e24784990b0147961458322a3b3095c8ec51e18c1a184c38351dd887611fc22a51db84da476614381b5049a2ac424d868b06d201ba84ac43b2129470e27a84f91e6a426626385370bbe42628dbc4c923330a4c35c50bd899242f28c4c1b5230b00940f740b3806a10d44078827111e011c024805b00ba117c05983db22f707e4894517984d2182440251778ec6094a8a2c80f104e011c02d80c5024a069284ac47f212944e6206829105a544a60248047066a3f7a888c30510ca239c427827ea207131429b85df0b51409e813822295bb06d44174acf8876425240bc873102d2326089879890df1c8c3c8482f8d0e0a241274823890a1ac63be855c8b2703242e6817a83eb07d436e84a91e5212d479c86db1e7612cc8bb8f3483eb1ac436e81f523ba12cc36d8f9c83eb1ac436e8857095220bc0fa8593096632ec411813d2205208e35886dd10ae07d48884593a22204f48a241f590de20bc35886dd10ae098415284a903ea12cc65d86d71efa164c032817f027a062c7e78df1231e2b722c9c4870966014441088bb11921a7c2fe882310e622c44388cbf197612a4242912922f23de4085855d0b262b3c8c78275053a0d8c1a780710732003c01d803905d2455c87ac22f06452b3e0878ace83eb20bc43786b10dba215c13082a51ef600cc0fa812500ca04f487a41f5890e098402888211176232434f85fd103623b4407882310e622c443882a5090a44e48bc91991f2215742af91f9042a0ad410d839b072e3adc174834f231e07b60fa801303d945e625481130f32005c84f486f905e1ac436e885709521dbc43785e322f2460c8c284b3197632fc36b917b1ef946168c18cd919ba1b5c7cc917ba2f6051c0a1913ea30700ec14f806ca2f701bc035829f054200e489f5179854a1ac436e8857105e21bc2f1876f04c245e4092806502fe04f40c587f90f460da48c790f5096637c456ec0ff15c60abc56e50f59bf6441c07f881f106643d28bcc82f09521ac436e885710de178c3b78261090645ec2598cbb197e1a5c028882310e6222c89481130a7a45642c191791e9d44a665d9128a2f720bc25486b10dba215c43785e30ede09842418cd919ba) (q (ReplayFast.packedGroup 6 0x442c76b8f3b084a058c63b8c7518f231ec90690e104fa3ca4020803f10d2227421c84370dce21b440483550802264449e891106c6065c89f486998ee31ec294852b01ea3cd41b185e1227d15364028f331f7221a42a647478dfa1422224c821211e357c79c86c71dae1b0c79d86c11e6e19f44028f331f72112434f85fd0e8e207c7fd88192216438479489a7113a157c21984db1e3a11dc0138456934f31dc63d85290a563cd42f085ad0b52140c3d58fbd22c63c7423b84730cf218dc3ef913e8e8f11242a6c49b091e3ce433e88051e663ee4410908f0d3e17f440f8ffb10323f5c6af86c11e6e1b1c76b920d04ee480474786091e3a489479484bf08ee3cd4228852b221d11266af8f390d8e1b0c3608f370cfa20147998fb90d2e1dc43bc88690ede207444288191fae442c76b8f3b084a058c63a8c79241a09f48708f29089222742198439086e3c743738477101211cc200893d1222269c0cb865d0ff911263b78c7718f614a4295854d1e6a11242f085ad0b523c743fe87a509fa11dc3a387070c6211ca434c8051e661de43b8869710323f5c6af8f390d8e3b5c33e886924b309dc9064869893620647eb8821108a442c6af8f3918ea31e490c802d00ba09ec13e92011d1e489479484bf1e6a14ac09b889d001610e421b81cb0dce087443452259abe3ce4870c035111a3f5c02e86a508c104ce40c921b026643827dcc69104c6476476b8d5f1f7203dc08090d71bb23cd42959224a1fb04f46ec812510323f54070829d217e43f28ecc26323b23b5a92bc8051e6604047ea921b01c219f41a78f39053a436c26490fb003242fa92ac6bf0b56189427a8464a4a7189423052518932493e143806ea49b442c143806900de00f42638f291e6a10d4295889ca3b301cc1348e8f11da4762925c0f721ad492626f8444a45b1dcc91685e11e75491e0d98022a48b14bc070524389d21c1a920c42505a52406436890095bb098c56e8ed6a47f136c053523d8c7217ea91dc48b0ab948e608791f6a46f184430c8706a46b150c46e52338e3a19742f9861ca4631894917c4611e5148b63b787731e761094915c7a70ff148a6294852b11ba3cd2913c0f718ee31ec12b82691d1e00940da91ff05062ac424f80230056010402d8f29104e10d443251ff804a47fa90dcfd50a5e486c06f5225a02a128424e808701da31dc63d825704d23a3c01281b506c62ac4016802304ee0a0c02e9147104e029443282f5086a0c8c01f8f28a43f3f5429780e32437002443152178c4e11828bfc2150091438e0dc8212a1c33f5429788630872002421b80e30dce21b41a84fcfa02a3762402cc7718f604747e78483095243848718ed70db6098c36b86c71e763cdc79c85e322fe357c0a4814303ea00f4319887f08ea3c7428384d509ce16042c1880511d6125485787df0bfa3a3c35c8673053e08bc849517f8bc612a463b8c7b096e12ec7948f350c6614dc3d385a7215e1ad427e90810f0e4522871d0e11f9e12a48718d5f02923cd425c84b31e723ca401e90bea1c73f3c25e8f3915ba01447e784bb1e6a14dc2ef84bd1e72438409290191e3a12dc79484a9023a206440e8fd7110a00b480080591e6e09dc31990c50d723f4c84085810d0a1e9c87150e19f9e12a48708ed70db61b1c79d8f3910e63cd425d84b31abe3ca401e909ea26f009401150e19f9e12a408e8c7718f629cc6af84bd096e12ec79c8f291e6a177c29b88730f5e16a48bf8f3b0a06207436988851e6e3ef4319913711f21c6c870515f894a457a89bd0810b06129426d84451e393f3e63b8c7b226e3f3c0c685e3031e3cec36986c30db63cdc79c8ed7242e357c0a3814305263ef416952179f9e178c79d86db1dae1b0c79c8add226e0494909d2192377209c8ced1d300a13f3e7e79217226e047463b8c7b233a357c0a3807323763ce48639093083e451c0d651bb80e6050c0a38c7718f61b0c3608f3b1e6e10947de81ad05a60a2c8a3519d9f9e484c7e791371e721b0c3608f3b1e6e109479c867d024a31dc63d921900a2209c12b82691d1e06d411682cd07da0a0c8ce8dd9244a009443281eb0a660bd479a8145064546760a0813b064644fc3a587810f6a1fea7e7d13718ee20647eb921f1e72486c6af84c9027a46ec7e7919ca44b10cc21a8f1d1e52488e23b8acea37720647eb921f1e72486c6af84c9111a01cc14991bb00d9488634390c38982430a90fcc7718f61b0c36386c11e763b5c79b8425243a357c039814702863ef414382d2a43b20647eb921b824a4866016805aa26f047489b917f0bc63cec36186db1e72484c76b517fa2fe485e76b921584c601428bfd17f1e72484e0288add84ae09a456e8e8ea2ff31dc63d86c30d8e1b0479d8ed71e6e10940d3805104ae09a4747822d059a0a141419147819a033c1915137823a20647eb8897226e178c79d86d30d861b6c79b8f391dae484c2ef8f350b6645fc8a351b3898211c28bfc1350a66166c27a84f91e52130431984750056016a89bc819221604748bf86c71e7244dc8d98d5ea26f45fc3638f390db63cec4398f35023a206489b9146a423183c31785faa26f0a947ea8fd7226e04d402f827721f545fe08e8ed7242245fc909cd5f241701cc14984c900dd45fe08e9147242220644468fd718ee31ec016805b00ba04d413b8f350a6e) (ReplayFast.packedGroup 6 0x20cc06f52b58f4e17b2959c85104fd4ac6092805a90574ab40bb90ff105547de08b91f6a55f010419152ad897604bc02d52ab806a12dc954c12901f24a7602d8fd9009d47ee0da91faa4ef03e46ec853d1f9f021c95390149e73087c7f34add826638e493b8f29087a4a7407b80f91bb214f480a8087254e3c744758e8f004a2b7401590c895bb04cc94e80f71c720324023880f1f9e474c25e805115ba3ce2953c02709da029c05680b5254b0cfc06852a38192483a94ec02d25394a86300929fa50a013a94ec1331c724a6e8d2804ea4ef12dc01a929b1f9e04cc8e58e389f9f20347eb81331c7249dc02d812502523f3a4b0c68712c14a6e07b84b7026638e402788191fae486409481171bb144062609100a5332094024529784b6014294ac1bb0bf549ce3909272a5270a0c1275291897604d402f528f810e02940e98022a51b029439680a6a517178457c509d89924272944c4c9217d4a1e0289285a0a2111a941c0a5014e1cb417e528188c209dc31286b8a4ff442c44e526da4da376293ec81d20d63f9a93dc29d04a90d9e2a3836701e549e625d920ca4ef14dc29e8f351bb2493625d924ca4eb06dc31885faa4e70d043a7527181121362937c079046e28c2827c461209e3f6a89fd13f008d49b604390c8a4d7096c10d805110422074422906b110a012402684450006031426d80af83920ba4054c0af002202a2934c25b043641ba933c0031085181610f860523fb47f40245265827a01c248fc10109b6247a931c5450e0d4986039920b0526431c0a3814321263ef420f82d2a4bf04f41aa525d804a07bc00e80a6a4b704f49288354a4af4644929d1d500a1493609a805aa497131435c5231a3a6014a917c02d009148b640c8054a4531ff43fd875d0f69489e036817f00e148961f587690f6948762f9863ea42301ac01c8322a3b3134c283454d897a153289fd1fd0889038e04080e2a20b14bc07150fd8a56156a48fc52b123d43a6885804ea1c3206402750d7911a2202302c605088d0f9e1f391aca08b166c45c88929fd7223c46ed1d3009d215646e87a710a93ee63d385a69daf1dac1b44c79817202f40114c75824a2204539cfd700b520ce419882b00b5269e3b7869e932318cc2374961898a3faa48fc5b50ab5244625088dc90db086c0244805a3fa111a3b8c4f9101a223422f454d805a3fb2099c8051e6604cc24284a90a9a21b479c8add0ee2357c0a4813d1e6a376425981011e5200f487e80548ee321b479c8add024a121c24284b709763ca479a81411bb2040402988190ee23f5c7ea8ed701be1b6c36b80011e763cdc02c87a70c6609dc7e9486d897212f479a81491abd1536099854d1e722b7402881330a9a3ce44028f33103a22144368d5f24163b5c36b81f51e6e00f443f92491e3921b62a68f390952121c24284b709763ca479a886d1dae492c3b8486d8db61b5c79d8f370f4e2374319885589421ad23b8c81f1ff620748358821211e2b74916869f0abe136c016877122c63c722a6c6c7097a3b5c5398d5e8267153456e813300a107f614482d2826704cc09288051e66206490e81fc8a9b04cc4028f330a9a206442a8d5f23b204f46ec810100a5215679c854d10321b1c76b867d026604944028f33009e04046ec8141027e04ec0438f350a56489c028454d826604944028f331fae48640fecd5f029204f479a8dd90a56495a099c8051e663ee409981fd0992482c76b86db0dae014479d8f37103248a444690e910c619ec14e81e30d7200ac01e923083fb20147998fb903fa014221bc1b7242107f66af8133100a3ccc7dc88211032207440f88451fae223483588851ff610dc33d868d03fa03dc0808dd9202a021c24c802d241a09dc35c86250a9a3cdc319922e8a9b1b5c8008ed71e3a48040138e8f043e011488281ce83fb1a3c346867b091615740fe855e86571e9c14486ba83fb3ee463a8c79005a483490c827707b6153435d86b924a63ca43198f370da61b5c79d8ed70f4e480479a8e8f026e087c0e781cb008a0cac38c81fd2089153601684c509823cd4794859108bd112645988c4886f207c7fd881d20d620848478819026620147998fb90a9a3ca422488630866001478e84370d3e1dc426d855f0ab203dc86b85b51e691dc62fe86e708723cda373c87f08ee003c22b44398cae012221bc6971032201479981331abe112443184331e3a3f5c7dc920d24320f6c21b8ed700f21b5c485891f1e6e185c13a443798f231d421b84390ee21de4373880910aa1dcc79d86a102c60a942128401122225cc162896110d307e413f454d900a3ccc40c843510c61126294852f1bb20d560879014826720147998fb918ee31ec79c86c30cfa1b1c79d8ed7084a04cc039924d00aa03dc08081a31bb2405424c806b00de00ec1479146826720147998fb900a23ce43608f370cfa20147998c7718f6442c09980f70202435c6ec8f35202a14ac24985450a8e227421984351e3a3ca423b802723c21152099c821211e357c79c86c31e761b0479b867d100a3ccc7dc84490a9a04cc34f85fd001e207c7fd8819221643847948355113a157c21984db1e3a11a623b845686ab00fc02080170a5214bc2958dd91e6a21a42f085ad0b521f7c234846d0ce104ce36386c30d823cdc33e8c7518f21dbc3b887790266376400b88191fae)))) (q (q (ReplayFast.packedGroup 6 0x42407e936b1d291a4e29584ad10c9017e02f93651d81017e75c805f0ae31b64767405f9d721254249848f00be12c425684af0956350c7638ecd1d5e236c2ee88731f721e9c70e81511b7e03e42eb8a0d15f2019423386be80bf3ae4349878b1d2a09ac02891d30dba1b144508e851d9a133402f85bd1d8d017e3c58e9504d6014440c8fd70f0e15c424a848f11f21e9c09286bb04ee0a4c02f8d428d273ae43628ecd0db23b3c36e8e85094a3a8c24a848f05121a4c35d87a71d8d4df601a8460a6df095c135936f1d291a4e2568693114216262de84cc8b07160c24985888d2710cc8e98883009e0144223844501ee095c135869309b63a5443285290a66161c9b78dbea6f7172426653799ff615823cec79d0b394dde143841905a14dd68e3855ea6e711148e3855aa2f700b4906805b0092011c1ed80b1054e45ea9b8c2f3014941fe2de907ea6df1254249835d01e64db600e8252a6d74d7c6df536989be15629b3c03308bd4d962e484df20fd4d8e080804ea6c31b74742535f810e4d761ae80f2a6b71bac3a74ac58cde2b12818c20f0c7d082601190a504120c8a3b0d03108051d7e3af876109454d661a680d087bb0f743cf5357801e00640f953558542051c03753538876129425153518ff61fe438d8ac4a69f1a1c900534d8eba1f843c7534b8e020c742808644a6930f7c8d65347807a130c0364b918eae1e7a58dc38505d90ffe1e983fe8c972e4458e8b1b0c962c625c8cb910cb2194c5c64b91972219345c753458eba1eca889c52b22254ba609a853325d2016a996c81d23a622147fc932d088d4d0e29b84c5094546e601481b50c2e46e29a0c4c521e14cfe1348050a67b014499dc00320d94ce6134860310852b7621a8adca66f0a1c34384c92512482c2518019027a4cd27e9c7a71fa54cd676b90daa3b723b48ed533384da06d4250853d0a762ac4129828523594cc61f887b4a65f1124316532d8066203c44780470092118419a9026a657212c42f526da4da4052994c53725f14c9e089853d0b014ac695881a6a64b12842c053238d32111a990c03920194c7e398904307f94c762ee8fb8a48713c4921531ba62e4c6683b9216a62f041c0275315a5fe1332989c53d01e53ee62628fb8a62329cc406530f820214bc2ad5017821e405a986c7390ce5200e401881ca617131c0a4806aa61305240d453078052185c22c5305824a21ca981d1d32606228426653038066206440e888d20d6117c28b8046a60312c498084cc914b20b44525301913e3f5c90c52178ba2133256ecadd242d4bfe40b88a4a5fb1e9c2d552f789564bda71bc4b11c6d4bd6255919d25e94bee44888a2a5eb00cc407888f25e94be626385a8a5ef00cc0278819103a223483592f588c219447f352f38a5e219271bc4ab095a12bc71b8f2f1daa357479692f18292482a977d28d0e0d4b5621e92d4a5db3f5c96e52eb8a86057a974c82d1139417682e8446a5af1cac96b527b8d0e49ea973c08506454b960018048a5c71d8c8d64ff59fea072a04ac023012a07ca970c15300d547962a091e4a5bf0cf405552dd806a12dc02d52db91221232884d10908894b6641692aca5af079417e52d58982452a7f6c4bd1fd94b3e1968730a58f16142c087250ebe1c1a1f5c76907d61ec2942c3f305a549b61f480f2a47f04940bb4b1f963e0ff241ec83d02ed479634584a2a37b143c22f50fd82524862829c61703e13f3e91f90529e6f05548764f358e46187245bc4b910c522d607c8533025a166c45a88b71062224406f800108bd37660358dd900d93cce9428054853f0a7c150832281bb04941a780dc9e530a548de4f1d80e23a3e0a98e3982aa0c8a6ecc3ed23c9135e26b85089abf16ec87e4add911e19f44324aa3822e021c079413395ba357c0998e3901922a8c79981070b9a013c40e881f20d643fc8e581771e520494261803d258d2a8e5518e8f1e6e49b263bd2cb23952a8e0998e3915ba357c55180f701f2376429e8087202a00940a88f350ee23ca421e803d21911dc68e5803309661dc2551cc77026638e40648add1abe3cdc78e9059009e136c40e802520d6472c7948fcf1bb214f408b8087202a2a8c93bc0ad029a4a9279bcacf18ef31dc79b926d91d63c7279bc1331c723cdc07b92769e6f04cc71c80c918ee49b423b8f37043e0134965c8dd101d49b60998e3915ba357c79484792396203c8e9804f01ee03e46ec853d010e40542768027029a029c95280ac98ef2b746af8e8f25963ca421e803d18ee3c74012926d1f9f04cc71c802515ba357c01e843d019203e4027881d20d622140268447219217f410a81331c7203e401280c9003a07bc0f88091012a279c136807e89ff13fc26c4c779d1e4b2c794813318ee31ee29e81171f9d31de8c184a515ba357c261843d026638e463b8c7b1bb203e4276915f0c2244f4251804f103220747ea906b234600049608f35259e4b4e04492d189fa1362967cc7718f61a2c91b52cd8ebe1e42965c45b08fe11e4964c61722bd4b1e8488071050e01fa003c081000e02b417481cca58b076401152c38612056a960c12d257f14cc06f52bd804a47da95dc03900760c8a95cc0290926151c2a2923708b1485e25a92169197053c465502783f6409c46c4add95ba3ccc0998e39256f041c8d2c04f005a4692419c52f0252) (ReplayFast.packedGroup 6 0x42945838274a27f196c51a4b0785c6047c9c44ac580c20b8c37880a305120a7413b85370a7a031456283150622058436e8b06958b2ecc62c8bdb104b011c4129290813b018406285390a7a14dc250849d09321ce41a693190656047406687511f7e4e4c2c184db09da0274049809f004600ac9ca9397008618cc4c886b9158a19a4144829b272207c40b08b07227e1b746224b07993e2ef466c8be51856312c10d81350c122c1a9cbc4a1053a239c5cc82e306454e5625084990c6a0a5c35c5393894212643f687df11821aec144829b02c201e40d45391852e0a6c191538f823e4e363c58582a717047c20e878b078d4cd6306862f25294c663c3871f216f04742c1506184a60a2413a4061823a01825cbcfd51fae12ec83047f7a3924d243fb46b3884a1ff2232c50708e90cae17281bb2279028e2328b9880c3028c19580a303ba10743c581ad034e160c030814309de1e2c137829d08ca095c5cc82e3227a42dc24c85390a6e160c2838abb09b61acc5cb50b789421264841c62f0d712e5e23f8acf26d63bac36e8f5e957718e423a46b38c8e160c26d847f26d62b3c36b86d51dc9119625084990e7a1cec35f41dd853a14e429e84a10932093c128801905ca06ec03681e303163b5c3c583cd0b061cb489e90290e721fda051c53d08ca077455d8ed7083a1e2c1e680a30d652aee0ee85370a7a119484184a104a6007400981b50d664a0a0f3c26b04d239e20eec1e70a6e14f42328abb03ba4c643c38b970b05077629b853d08ca079c55d90830026077486d8297051208ca55dd0831dae0fa4138826f02c20c7411941e788ca14f429b849d03ce2aec85b83e9048631e40b050b79576079c23293190f0e42dc2c153198a7a14dc24e938702c20c8405e80b9173208fc01150b788ca079c55d8565172f2e5c38f87fc972f14f429b849d083a10442128161017a02e485b80229577079c232853d0a6e128424c86b31dae094c12882e503760a6c0b08321017e44f43c3858309d61c7c5cb8fbb08f21462359c53d0a6e127420e878b079a0f242c182e10e5a0fa40b08321017a02e48a8913c83cf14f423284a10026079c1298ed7083a1e2c05183cc83cf004c232853d03ce09bc144933483cf079c20e80790359079e0f38abb08ca14dc29e80131572058405f8321062a128424c8ed721b61acc13a8fbb252a00a489e87870b061c7c339847b0a31079e23285370a7a004c55c816106420c54250849903ce4c6489e85f30d720a241208275271310743c583c70147028c2c153198f0e1ca42c14abb88ca14dc29e801315720584190831d062a420c25084990d760a2455d85650f16450413a4b85805a016255dc4a109321ad429b853d2106160c3f9871f263244f255cc3ed07d2436a28ccab90a322aec28a8abe8a33146428b8b8a95732e1455c852117114e1e18d83ed1731407615581f920392e563018b1888cb2e542c184ef08c94b3e7ae81351ad9239638892ce91a3239446848ef90d623ba9b5d05f08894cde2588d4ca427128424c8bed8e7a1cec35a4b11807e11ca232c1a708ca2c445ca853d0a7610749a484110846128424c87f30d721cec14b8bed2426094c99b936b0bf644f417382e127070094052536b834e2c4421184110fe61cec99b81e703ca4dac191936f810a02929b5c2e701494cde0d3841d084a09d25f6cb110fe61cec29e853b083a4d2421285390a6e128424e8bed0a1a0c5406080bb227a06ec12985fb0046079c13a4bed96221fcc39d85830a7a14ec20e9349084a14e429b84a1093a12645f6908b0a0e0c54060913d08e606ec12985fb0046112c0f3843097db14e429b84a10a0e0c5489e81bb086e2dbe13a82529623128424c87e70d6911965ca81a70a7a14ec20e9349084614e429b873d17322e5c23285050c661d42232c1a708462e5429e853b083a4d2439e8b99172e4dac13b8625084a14dc99b913d0ea218cc5f68b1119762ef466c8fdb096e00d427c882911221192588cb110b7a1b7462c4b1195f22c4406b8b6e97db2fb45f28be109f216f45c2536b8cc61d4299bc73d17322e5c98cc62f0ea142fe7eb8fda9733436c89682e522792e5e35987f2972b069c25084990aca1e1c3f687e30d6a42fc561cac311aa2e4e5c985170a262e5a5c9cb950a3a2e6246ac51f11aa14645c95213893a007400c8013018608228a0c0250152029c17092e6963b2c7432b865b171d2c7658e8655163142fe39e85390a6e141c18a913d0c721412195c53b0a7a124c24e8499053a4cdc1958ed721f50cae0d393492281017e02f8ea3094a3b0475c90bf1c3a174490993191d8e125424786d9065542fe75c936b23a622849b790bf09994dbe02f8ea3094a3b042e48eb8a6d7013c909c05f1d461294760849301ee4dac0808e1d1b7e4dbc80a8125270604f49098d4294e700b4539881886573b3c36286dd1d9a0cac742531980be3a8c2528ec10a563ae425690e90aba4c6434d8052a1d343a445853858d22218a02fc05f1d714e0e09e81411a8612ec763537f9ffa156a02fc05f095e3b342568ec70962350c24a848f0db23b3c3d386bb05264d8285fc4ab1d5e12c46a1803d095e3b342568ec70926123c46d90bf1d9e1b7c742405f80be03dc9bf88dd91ba22829c0c77d0a5e15729bfc05f26f61334760811d0bae38729b5c49301ee)) (q (ReplayFast.packedGroup 6 0x12cc431546d8d721adc1f8868528d7168c3d95469804e4772a33c04f02023784a32c543202d518e83588a326f55186019914ca8bf00cc40c888d22993b5e03993be81d703ac76b4ff59fea111aa2ec257049d516e2e284cca8b3021c07a54578962485aa27c4bb00b54cf626d8444916f14ac45b5339a67209a499e4901959e3d02415c12f105523ce47991ac8d7b061c9d043d987b21d6c1a889010f3d1ade35e849b0d6d40fea27903f11c94d3e04380eca48f10f40209246a29b12cc8a64e3b85124d3a3bfc7590efd36ae6d58e3a8cb31c3432c9455866e1cc242ec0bf02c11b8e43a886b10f2217417686e306a1514e385865b0e6151460fc8222a89f1c44175544d8676512e39382fca8931fb41a38fe4a88f047ca215007a00e07c2539c4b114e6013a831c8f70f3d0ffe83183fe91f723ec42d82eaa88b177c0d354438f161612a20c02d259601221a0c721068150eea1d80dea87f0f8c2154761865e1d84111434186821d42a1ec3410e420bf2940c4b725014436886881ea877121402d543984ee0b4aa1bc849044550d68358044a86710f421f939e923b247401154318fbe3f92839c3470fce41caa17c4a126bd50b638f8622a8571eac0a585ac917b20b445e5429876a10b2a13c10700a5509612b90e6a847089c31b9022a6bb14f49ae53fd8f16107408f93fca8431e343835299a532153285cc53d023242e2a0fc2f703d950761918f2906ae0932a0dd1c90b5550661ae80eca6bf04549af5417807a008aa0ac2f1045e07aaa09c0c900892eee25d8bbaa82310f4890540f808a0aac02c40e3869e038aa06c3f70b25502e1a48232a81341ac8b854078d0e1afaa02c49f0045500e1499346a803049406281a6a7ff021c1aa85450f324a3427980a6a7fb0bdc1e65187801e461a9fdc0190c3e11ca9fcc4b5279d1bee31e86430df644b48aa83170a8646b29fbc5f30c794fd6126801d01e54fce9eb835d010e128407953f1824a03140d1500987a240229f7c0f5003a09329f6c41d023606b29f5c08b027603ba9f4c10922854f9e17b81eaa7cb00f488053e3822a459a9f0c11b083a0f329efc071031a01b29eec4af095a3dba9edc02505ee07c400e82e5036647fa9ecc3b70f294f5e1ae8250a263151c1b09130a7ab175c0649398a50300d47eb888d2502017296cd175006a4b6444a5045806613e4822845e8d6304242dd852b0d614f4e2ea84cc889317bc300868108921d12302c02d0c094f460da835d04a54f3e0198460a79b111407b9206a797041c63b51c7888a471c2ac49f1819227c29e4c06b035600e401d90a6a78f04f484853c5820e43a6874855ca787150c27e808f09b14f061108048a77f0524848505ba0b6013a9ded05b01c14eee20982cca77342442d08a78a6ff4dfc02951cf88ee473a957c03f255d4ede0a880f4a76b14dc25f85a6a76703fc5cb53b18066011a8f7c01d002602aa5a5c02523de07ca5a1cb4b0a3e2d0a9d7c1b503e54eb68ab8274a75717640bd53a9895a13328f9c687087a47ca9d3c02d0962421e8439218a74b03e402753a3807a130c2384991898226429d0c34508554e7e05b850886130c6418480d0a73b070c0e2839aa26344c40794a0b942228242888a0aa73718cc3395399805a12c49cbd315008d206e016881aa72b284428d8a0ca727129422c538b824a078a9c4c5d709994e1e01280ab262300740f851eb86de296a850c4b72141426e2d9906189621332408c81110392eee09a9218973308540264b3d84ca015259dc4a508a12cce09080a895c31b7436c8ee094ff141c5614a75a46e21ee0148458902b0e1c1c6837b16b90cae195837715be0db4571437786560dc41bb8b348d6700b498880488acb12b42c4432b95c22ccc1c18b3a83bb0b8c170938a83a31e1c8f540a3823e0f2204ec09d16822ce41b68b3c813b027459d8379166902761b983851665018625081d10d661e1c1958061086e2e62030c6b30f0e159440a81d1013a018425084990146066c21187e324261ad435d913d0c724e4423d80b714ea29fc2888a7681470184359878b0f0e028c5dd8569018a12640d48079053a077403882570056206a051c53d0a6e3b5c9c380a3053a4182195c6b30f161e1c5dd853b0a7a128413a887b24260caa5ddc53d094212641448bc5014521ee5dd824e90a3214443d5061816a0582412c805008d1ace04e86b30fef10743fe46b380c20274359853d0a761fdc3fe841103a243ec14b9213228d2056276882510292b168e486be904b07443c39061271e14e429d853d0942124c24c882508b22b149099236a0c3128499a8b99a42644f2412c7870a7614f42508499002600a4412873d17762e645e2d1c90d752eee144829b04ea46b41294ac58c3a06ec2f988258d6a1ae48e49060902b0274030858303261ff20e8c2e705c2074415bc11d09da009c05641d18de20b8c0e885fd01460a7413b8061018a14f429b82b7177a33645f2802d10490ade98c8bbb178a12b42de844720fa13320e8cac5042a14dc18a853d06221bc417180a3053a058417284a104a6095c144827706260c1c1738061018a127411981d100f200ac0268815101a047484d8fd703520fcc15b8c4b176647d6258805c958b0b848fa8ac4a63312c4583c02d210e0172562c2e509420b8c12986f101460a2424e8ac50056) (q (ReplayFast.packedGroup 6 0x2a5e54b864f1531527e082810b1cb55276a2c8122a93704044579498a5c300e497054998a5e04042ae54978e761cfc0a485b0a92b0bdc08d9490a92710f423d8916a92310641e64dd980763762a47c73d0e7e00f423a4e07a91e03fc0858e06a91f377c0808f3ea0a301548288444a91b106421281be9ce316dc2e78e70a9171cf423a5489820e357a79dc4b526cd2e6679d945a969714cc43141ed85ee2d2c0f680c51731521e297852b1bf5519e09680e0a8a70b9c17180f29f5317142ed8fa8a89b04943cd859ca21b01548868394a857044c09e91c10f31506631393f8a7ff04842c353e78a7a4d7a9edc087022a009417b80aca7a3151c93143e784a60f9c12753af82a23a629c7c4ad26c94df600e80eca6e3046c09e8588a6ab009417b93ae827f04fc92391fea66b131c0a4806ea61b1cac17e5211a1264842985c73f017e0c8a974c3c501ce0f3296cc73d26194a5608d914703454a3e19d943ea0fb111c83e85f0a4b3043c9ff46e386ea1b8a80ec32f203948d625d92e8a42f009494748b5896622d2822c4b32089205625b92d886ef20541bb51db8956485a42ac4c510a90b6e13582daa07f0cb481f51b98bc250aa8cec7cb28a545d625b9174a20f09ac88341e784c6079a46ac0c511a901862f18060a28b01cc8ed41b185ba06c235ec3e30d79437e25b937ca19709c49e84abb89822aea845c689266941262f1938ea08f09b48dc5017816e4d627f7c4c926a923660a092348c9b193446c4fc5898e432a7a6c3b328993d2e34492949e8f02dc82a44378d0610da7a0c73f21152f3638e90488907120c5e64f3ba0fa111a793d2730ce53b8605a815e8d9f1b3c0994cff827e42e267cc3e10545339e45085d720c104ee0438c930832043c9af835d04de12849a782530786094409d801900260bcc1044cad804a3d0260bc257105d2fc614493d6974f12c49b24939a08e1ad2241c48319cd19862f986611f89200e8a393708b13021ca0c4483900633e479384b109062064440889f0b122fc449c93a5182d24e65d382d712724c8c65684a509da406429c853b14ea3cea2c4c53d2712305c80b858919fd24e62d984cc8907200c67c8939195a1294276802709062fc408b80870a7a4054053858103124a9a241c80319f224e465684ed094a3f5c258802d21fa120c60b8135023a33fc643c5371877177c2c0493985be0b7477048038962200c9b28cac906700949f348039066200c61d483384d23c9a401cf27100609ac643480389623d1c41386dd18c200b402d812505be200c07b811b022a20cc60b480385ee0b7c16e82d91e96013c49c88029e970bdc5d382d70202041c5f88c17010e40549a78c9327061dac2a280cd228e48dc11293da9e8f3c9c5d382df05ae0b748e98027005a013c98b800d01ee04040858c17086a2fc46438cc3010e324c1348c3b1e830bdc923914727053cee1348c3a9e4f46747934f318c2e4232793c8a109620b7c16e84cd0b6617242eb85bd19f2305c67f853700a2406440c8cad1dc310cc01687fe906720cc5f84e99822e437a16dc2db05b2042c3be83989c831fac834448385be0b747eb87ff0906016a6f0c4ab279d35a629e81190b0d324e0888fee991f05046474c9184de0d5c142824c991f150c08880ee991b0d343a74ae189624dea480c68d10c5226e25f84a2902712ec92c41bf837e3cea403c88111163f5c40b917a900300b48a246d1808e0f6c0fc80b1225106fe4808f27037e228444191d3088e01442fe825711d618041318e991e963b841169188891b024401141bf891a06fc0168d6900663cc4261802b102639040a4930b00e201cc77086d1053a3d320dfc9011e4e06fc4008d690962133444d881d20d62214023851d088920060df89011e4e204c7208c93191e18043628ae11e9649847a645f1895a16dc26641bf837e12362b28f46837f240479384471116442c4098e41037e519c7a041bf92023c9c41284471116205c024833522160144062929f01ee221444088131c8210cc6468c910bbe14dc80b8de1037e35a40a481a500e6098c77041bfa21601447eb84b1241a016c1ed81f90262036406a883f091a201c0df85f11001516e256945aa277491c89d481382664f540648d69290e522402391cb1026130c7985489a912521e4808f2702664f546b485d7088e4a7c44280f701f2228c6f084cd22ce12b47a348138192240409985d710261204a44804d042a17f40198f310056522c44c94870c661b147a654878ce611d43a09486a917207444d5489901e474c44dc69900a1204e2fe80331e6200ac09985d7019211c427a94891e96195c026881311361954293548980663cc401581330bae03248808f4d095e1334451906b1132013429382150e8219e2a43c4f50a4d521601692aca90749cc33c54818a561572a3fc26311e1448e21f9122a8fb0884a04d409103951ee11091fd200151e60159108a8eb1b740995473a50220328a5c0450006072a2b1c43b09ca158c8a5490182662b84099890128f20142480c13328ea3cc48e988a128e61b1436a8f4d1e964f946b484b1099a17244805475a8f63b8409984ab28ea51e612b826928f23a62a3dc6dd1e7551e671d91b91e9a1b2c7a55477895651d69818050a8e711dca3950038d0e400aa39c6d51e9546468c89471a3aa4852a37c4350a56) (ReplayFast.packedGroup 6 0x1a8479b913b1ef2334c6678fe7043205a289dd4650292132489d4f37a8ca485440e906b10322234131936b09b64a1c2ff86070bfa1a842198f371ef2334c6678df91fce00cca71951110c60bdc0fa4f37aa6a426427a86db1e6e3e0289dc5df0a6e16b4a5f91c9158143d687a9580a1933d0486450f58c0217f413180670dba1b1c6748ceb1f3e01449b58819103a136c26f888d20d644ec7cd94611efe10f401e90f52412460601281b52a6543d6261803d087a00940a3814321ea05fc794cf29268d44ee7ca811d19d633a426381492132177c29b84f50b5a1604248913b007a48242818fc521ea3ca289dcf7f1e6f4d9c01981f505ee5442794c025214a06d48ab802305ea3ca271cc5df216d05fe0bf8185031a4dac26d80a701123d0453f84750cc611c2408c21b10224a5a033c263250e1b7471c8f3700fe44ec033909ca27701fc8e186dd04c64dac26f84db0992485440f90ff103a22148358f37294252ec099829d020a4604ac14e398c121b74a8c80250dba485440f90ff103a22141318f3700fe4dac26d84df2b0e1b1c6748ceb1f2a3dfca5d913b212204cc71c8dfeab1300ac8d15587a36a485279bc6dd00fe09741319215250e4dac70c8819103a17f426d888d20d61b1c7308f372386394279bd0c7099230346049461006639749708f36a9cf539c79d55859f264f9c6fe556d891e126426391e72ada161aac1c3f702ea14748a1558184c64a1aabfc125025a3a646f8557d81f205daa40c5bb290152ee01282f729760484abdc085015955e69a38478aaef52fc09954ab8f1652aaaa2d5450a0d55d608b8582aae712b4ab8c5bd20f555be0489216aadb1e2c2f5538d82424e32aafc5d7095641eaa7ec8b70f5e3bf445d8dca81bb482406e824c947b01fc8e14a19810a53f20b4c60700662234243848b26ce133c2244067807200ac0078017242a2074442906b218e098c9b588eb0092011c88484db185630bc06280ab2abe28f403382a114320c8c0b4833b148528f61568a3caad75594943556989662d2aaaec8cb2411553675d954d1b71416e07c905b2ab9559e22081b70045559630486011d71558e3638f9aaac314f407a555f877609d2aaec0f92581556e0a883688a6309a4aad445f8e46188201bc6d50d8a10cc943805126d641ec30385ff0d1a2064431888d09a214c42c688b308be117446280370c59556ea128e7caab303e4950555789564cb2aaad1d3114253649968e2728b63bd20f6c4db0bfa07b2aa9c68b049d554609e80f0aa9f0cec191537589be4dd49244b239646407aaa6c67d0f5f12e45a547498bbe14dc3d746158e0e18543a4554ba1ea07c2aa4c4c7029201c2078d0cb06ba044425080f0aa8f12bc2558ef8aa8b134c0535543895e4d92aa0c125212154fe85381acaa7b01ac00b80a50676068aa9dd2fb229954e639f873b0b5554de45085f0aa6b0524439553385320a540118085064643d417a9156aa63451c0534ac5853a06d456290e6aa5f0474053552d829254ae14e92088e930c8c87a87490ce554a63be81030ab9549e8e490faa177131c85d552582221622a91c7e32049232609e88c8aa4343d48ab551f87c210a2a8ec0012345231e22388c70d3d538e242853529c61182a8dc88d28c154663638ebaaa2f049474c55158e5213ca224c433111a218c2248460aa2700749c14ff58cfa12d4431425d9ff2182412e821b11163fd440b92e4a9770094a5d94bcaa23011c02480c5042a4e1aa5dd4bb01a1543ea648132958b09c456290daaa1b009489d4f37899201240238215018a4e1c17a8f36aa171b1474355098d8a3c42a83c6c51e154de6a818e7c910f4de4443550588e211d43198480aa07175c2559501a62a472aa7fc4ab1142227c4518883111a41aca748444a9fb021c0ad54fba4923aaaa7cc01d010a5072a26c4c9053a2304a268070a99b12b4a664ac99e8202b4053833f159153de2eb9118a9eb06dc2fd54f38f5a1ad2a78c4db270d4e2e015938aa9df0d3c1cb54ed8c6611d2a75c0ad003a07caa74d36729cf144c9d854e5888e17f4a5f54e39166231432654bb82420bdc222844709b617f4a5e80ad06924c42a17d42f2195501e264873b0e7a0a74a0354b58dae1b1c7cf46bf8f361afa072c01d0102039271cc12507ee03eca5d851d02e90a7e14f81e3296a38e2a70c6c51c61537e30486011c3953763d385dd0ff5536e1c2903ea9b312ac2568ef4a9af0b9c17080aaa9ab0c5c0ad54d3810a4e0aa68c4ef0e0d533e08a80f2a99b19f45a554c9836a5322794c0851e51408e8118322a99701b424b849b098e008c12a8069294b02e4a5254c984e220caa63c12d2975531613890e6a9871b543628f14a9831b5436c8f168a47136c29154bf84e24d52a5ec2f7166552ee07d9142a277045c74c8087015a05340a7913aa91f130ca4751c1898e05448e080f4a1bb3d0401140e5a1ba03923ccc52f0f3152e63d388c08f3303f42ad408b816a022c3cc5179837245e2a5bc1b5296d43d611390f4a96f0d74138824ca96b18d481152e9882e4ba2a59c087022a4e0a79bc3231e523cdaa2cc54328b152c61ae83c8a95f185438354ada58e128aa55c1190b0552a61ae815aa94f0f8c21354a587d203a40ad4aa38a7a2a8aa51c5d307f205e2a50ce5b23963de2962c1e92589461e015917f230d))))) (q (q (q (ReplayFast.packedGroup 6 0x8b40fe8425235e52ec12b826b29b204cc078c2cd04ee07b489d920d170a111425e812511163e54078910b26c637fa0f6c8271052220c835844503da111aa5dd1af005a08b40fe842500a24dac40c881d23a63f5c83588a1008e4f4c89dd13b26f3137c7ca51af845a07f49bc826b2a1e53246b095431acd31d626f936a83fb07f4135826904ae178c21291af005a52eca6c813318ea018408f878b051216143fe82cd091e199480154d9805a095c82e8277059a524610a80490d32201263ac5e3084a04cc75d811f0f164124a4884bd09b6027c2228c75034d52ee1358257084a08b4166827720ba478c099505d8962483434c905ca3c71e2ca4a51af83fa09ac13482570bc610940e891af1c762ebc5d88d370f164124051882f0ff21da40dd91e2a35f07f413491af03fa09ac116950f29671b14a50d4c91acd51e63628d66a203130431991010cee2c44020874b06464ac614887a90d6d17ce33c86770be618820fec05111d64a1c9b585fd09b641240fe92b11c7650ee40e906b005a012410a804723a6228440c888d27a6031426d8513023a42840548ea9287a4e6aa1cc12504ee2e12958c81d20d600b402380c509b6412447591d3114220647eb85e3084a46249e98ebb097a047495853df805a207483588191fae32e465e8f7f097a016c906912981620f6c13d9128a3132074835802d0092085402380c523a6228440c918927a714748305189805a136c7ea8fd7026644ec08e80252472069c0538dff024a020407f943aa27712f4906850184ee46220fed2870bfa23ac028881d20d6178c21281d10c8e0a940fe93790d4244ec69e8baf1762555c69d84c10c664f4c10a82bf00921ae435b802b22921ea423a85011f794f4e33a8d3d26d6136c2f1844308f255cc6a0811d0f4e14dc8578580a6f323ac8d7913b845a109489d918984da0b3289dc22d250e17f40fe82bb231107f64758051103a41ac212913b26f207f410a8fe71a764f36260863320054de671d913b91d644ec8d7cd3d23031b146a2513b884a414287ac215287143268e98883279a0152828c22d1e6d3fc610682089e6f09b416a45319116442c02a8881086619f47fa854f118d138e01e84708893041c14fc773235d08662bf858509b603dc828417fa0023ec20b4c2f72965019e0b48067088623ac0bf821904ae079c14f811b089239f401e84c309c60a743439505213a4824aa4824f017e06147a080132a89138e033816902fe23aca85444991d612aca7f936527a61b142668e811d123a1c2de95351d050a7e475807f1c224de401e8ff0843305fc0b488eb00ce4dacab986c509be3a0c7438e81043254d436c8e88843305a4475817f00ce1b14743807f23863cda0bfc16900ce110c14f817f04ae09ac10c826b04ae138c8649365099a4f4c3628699088e2204445888d102e112429893b11717145c9b344499e163b7c9fe8f1882ff0a7c0b480670daa4a1cab985fd08922e2c012843d007a4294a47829d02fe55247874b8b804a112421e803d214a523c0b492870bfa1b1436a829f00ce05fc78a444982d2014440e906b26d61b14ab980671716175428e93b108923bd214fc16900ce110c14f825704d60864135807f0886138c23c9365219213349e9869b0bae38cc5408e2b0f16388a864c8a129fe220ca728ed4853f01fc86491c302d2014436286d500ce2e2caaa85d50bae0a7c22450c982d2014440e906b250e17f436295730daa01fc0338e311e223c546318c650bae468c2638b8b005601b421e91809fe34274a854f3791d63844aaf8e7c9e53111c22285fd29e12e2e0b486c500ce41ec36c84ab0892536210cc4c3007a439c10c8af78d8a3b7a330c8832645138ea1295468893019c77c94b91df50a7e0b4806700a2474c45084ab27a61b1471994b91c6105a6033816911d639fa0b4c067088610cc14f825704d604cca5f94c921ce17f410a86611e06111c33e88811116205c8b88e2929fa3bfc26381691fce0124778802b08e50a7e0128067189e312c9b58051250e23c426f8819103a17f47808efd111a41ac44284e3023a112414f8ef102ff130c21e8025036a46040119549268e01c4042817e853f009422484db189e312c01994e728c23f9c88495111e063bfc10a808505ea0a7a271cc4f1c5201fc06491a3239601340158ef1042a10f479444dd84d6543a057c003015d0866a5f94c90cc211cc0b4c66d0901019e03386dd02d2098c2218219007a130c12e936b11e23ae426d84df1d6a0474a8c95050c6642ec14e81e327be050c28384d50b02125435c421984c6110c23c825d00a24dac7548819103a136c26f8033111a41ac75a914d008e539c08e8eb7018a147c28e8ebb015254d42ef9273171505a60b490f50992110c0128219087a00f486495048433098c0288819111a4dac26f81690dba08647bc94611f2108661318051103a2214835802500ce047410c8449802e51e210cc06702d20094131936b09b6047422486dd043222ec6f890f5088611e494385fd297e132409980ff15ee143c14e93df15f111262858f411fe1086603388bb04c6014440e906b1032223436e90f5250e17fc2fe936b09ba138c0b486a128c23f9c0198cd719b637ec10c94e3297e07d4224416984c64dac26f84dd0dba43d403381492a56485440e906b1032098c94385fd26d6) (ReplayFast.packedGroup 6 0x35600e801301590036135825711d6191c1528433185230b475e8133005a106470380db1d764f34343882f17e20b3475481af1b72085425b80b3001a1acc06a944081b709ac09988eb185a30a4219867d097a44a402781b111062194223844509a2181c2ff80da8363203c413917a81b700b46168c2910ca14a49af8db901b2036c29a86b3001a219c0fb81b09c0f23ac1448d918d863aea676c901148a1064a6c4a4584d644d2480c26b045a543a2a5c22d2991063647580f1031a152c79b8d3c8a970a94323818d045a414436280f100a2555c40e888526d6136c94385fd2ae6492436c93eb1b2236046cb86331c7219cc8348f26831b03c499692870bfa08b4368805123a6228440c936b250e23ac32380f1054a10cc0c68a451c7633b425886c5099a24042a58fae948b06340288821103a41ac438936b09b64a1c2fe86d9026600b440d87751c76031401295110d8648e41748f951c0e37fc1cd87dd29350636116936b09b64a1c2fe818d1036031408e925c831b291402891d311424dac475864701e20a9415d881b031a4f4c7948cec831b03c452282bb005a0b1c028936b250e10cc36c8f292312177c0c686c30d1a3e6c91a8e991bfd3ca640d80c5045a4dac26d92870bfa3ca42608633218a524433986b9032e128434291df04313ca622184791e5152462608633218a19cc35c84a10d0a477c2c34ed191d63b42a41c26f059550eea898832a87309b4129541f80a212c401a881920f64dac44691bca7d71b146ce539b826644d636c81bea0bf17f48fd4a45948a417c9bc802d292209ac099841922694de613586d9291a536282fd05f148a09a46a3c0f11a8e1b6469e505f845a2914135950f045a09ac12b82d50db25232522c0f1148a417c996d141054a191c0168051103623ac943936b103220740628c29185a17f426d888d20d6137c289912900923ad48508ebb042a50ec5998ea924e64e6a93cc8eb1d79450602884b1103a41ec9b5906b22731474907505f948a03c479b8d8b1a7a3fe4440888b111a442c02a86c31b120a249e68d7928c23614a328d1701fe04cc20c91ae9e6f1b646a38609250d291652293791e6e45025e9c4b7265929168288f37045a03c45e984b120f64a1c9b58a450d2e16cc2fe84db04e62a0433c879520d204746784bd39e6e45045e99141019e009411680f120be111c2fe92d90cea19e4939874f03e21bc437681b3228e44e43225141845a03c4794d05f088e3ca42fe94829e6f03c479b914124f24de6062881a99e306b4a248582827f14f49f5813e99db33b46788fa326ab44a40285279804a110c23c822d054a201c099927926aa198c31984670d864dac26d9379247204746ff80ff14154d561168f27a50e4dac2fe84db1e4d49e60de864719da33c40289129250e4dac7d185fd09b618cc793cf27270d450679b9050827f0474012853d06aa021c09f505181e2408e6c58e3b0d86362279bc44308f24144062881b17a7417c06780cd17a5201e20c880697a708b407884470bfa4b6479b840d045a1b1436c91411b3a2f4c31992af2045450636286d917a640ac6ce5051a4f208b407890510332103420f905f088e17f48a05279a4f217f49435279845a03c482f84451e52136c939867308ce2b0a8a0d2d9088a3ca426d92732282478e31b8672986f1ce439d87fa8da309cca0f41ed9a860a243658d4481e307b43688c3701e25594223888b102e442c4408fd7084a00b402888eb0092095c75c821526aa0b342f0827724f23ada8bfc14102220d748975129897a00b440c881d1fae41ac02d805d2252011a280d495035903c60f686d1186e140430084471116205c21291e304ae09ac09994390bc638ec016917f01e150e621293558c02111c445881711023f5c01680472542012406280f7042a069ca1c82cca3c723c4280c50104d6095c212813323c63e4c08d935505ee17f41e1929f06ba542e0808dfca05744e48154501884a01440168819103a3f5c8358049042a38ec7cf84bd0a020172a7ec289235d30de3688c3729e323ac69e4c379c761b4461b86c11b11525605a81a8986f1b440f68d86986b09cca4a46d1884a53c4a6c94fd29e207b41528c350daa23ac3684c3580a2474c40c84b10daa0a9421988eb250e240461b8c3500be14a405991f31d5d53f6a7894fd084a5362a7ec1ed29e238ec0de86d5054a1b46028881d20d620647eb84b10d8a120c684802d241a016c3688048a9e307b4a7888eb0daa350aa78c1ed1c761b54a714d8f8d8a363aa72c8f129c71b146cc48898cfa10cc26f84451102218c45b852f1d6e51946dc454f91122204445908f10c6442c34f854f00a94406260863322022c449588fbca97720a44489174a27708b47e7d2870bfa2ebe0da826d2309201e13982d48be74cc40d341fd8be61c8c33c41ed83fa191c21281ed175e23ac7e7825704d653640998eb5185230b489d8ebb097a137c4038444a2770a2434382cd17e208546dc810128813f3e475802d00a24dac40e91d320d6228402393d309be3ad25d7c1ed03fa44ec12b826904d634fc69e8d37175e46025d8d4651a192ebe08d8bb1175e10cc41782890d0e007400981b904a22fc41ab8d0d228e04047e7513b83da07f489d51af84de0b4289dc8eb26d6137c69f41ed9c7607b2480c4b112012e163198fd283db)) (q (ReplayFast.packedGroup 6 0x36c75d42d5a9e208b426e8b568307100c13b800d00ee191c1528b0f03060b5436280512aae0a246bf42d591d609dc587825704d62d4c16a841b1c7651e2201c40f111209dc006807716ce00b42018051103220747eb906b241a12f40068289118d100e006807704ee22242078b5508052d9ea78822d16aa2d5e94385fd175e53c25aac25704d60b5420d8132881f003403b888916aa09dc587840f05124dac3628b0f001a01dc69885d72ae6137c6ca8d8f0bba09b4524440f887a095c13582d50842106c2078bb9176e06d414192af201a021489b4b5584ee2c3c4758b538d8a0a246a24b51a04653c2587c4b120ba29be7db80509113060c444822d04ee00344809023005a206c02880c5103220747eb906b241a12f446386331e4d231e8d18e60911309dc201c28908052146a78881b11d6032470c4183830609dc14488510d8a4dac02891d311421b646ce93d326312146116826b0db253240df41838dea09dc14481828deb450479b454f8f3629bc3e187c91521100e00688eb1d76386469e80c9097a2c1a0c1c8eb20ba460201bc13d01e90036006818325120064905813d00e60a4c01b842505a206ae14990db118209bc3b48368806f060c71d800d2312060c8ef803700e60a4c9a3844308f64a240078017218e482c0b182a5086244d42238b531116442c02a81ab05a62ddc11c833d06960f441928b67171e100c388838310ed06ae07b9278806f00340c19289003201cc1499347218e482c2218037248208b411893790a9d00de00681830992477c0398293266a4d1c7f7918924ba1a143d986b70e7a498416b8ccb19de340c5d484ab006d060e8c4948d030606ac006807328764d1c42884250dea09b416848519f6a3e8c97a8f8e8deb06ac221800d00e650ec9a3847b0306462402b8163054a10c48438ed116a610945bb83d10dea2c6411e8b8d03fe0a04426887508061004193833306d62d9ca1e8b8e8deb0f440fc832f0502214420141ab801a01cca1d81ab001a01cca1d8443268e46240c18ed106ca109416982290462153c034802b042a5234837454f88f21bd21b2c8eb1879060e0c1800d00e650ec9a394a1084a0d942a7827305a1153e0068073268e45141b2c44308f61b0421894b316a6111c36288811efa1a9444693f883070034039943b030606ae11690a8830750eca46800d00e64d1c99a885729361094169823104520854168826f03060d940d586c50a9e222475a454f8cfa10cc3048ff91102153c352888d27f23de237ac1470286424c7e886e90dea1ce4298c6210ce1086617182e504a906ae24c848f0cfa178c8648c370432203c3b788c70c12525484981aa86cb4cd4036806f002e003c5aa867d186e424c37f93310ff21dbc46386092929060ea1d800d00e652349a3933529361094168826f05a608c4114844329a6123c24c849b29ca0d9423c86c50266060c0348b0f003200e412a850b244a2d445ab85971d6e3dec7c886090a623fe20c1c13d03062bb43dac10b01fe37e21b2c073084a0b4413782d3046208a499a8c370f6a01a400c803904aa0b8c9128fbd06ca449aa72c215266a178c86487b5101e06ae03481ab0056031402554d3a66a01b40378017001e1ed45aac18903064a0a3dac147186e48a4849866f0cca1bfc5aa87b50d462d5aa4dd18929363fe436288811f3a546c7c054b38d8a5592a50c6c51e51526e3628ebca92b1b1461542d5845a0b52a46c00d00e650ec8c4825704d65232a48c6c51d715236a4682d0a8770a1c0065189a3121b64a1d94911c7655aaa48d1890db21b0c3698f9ea8771b6413581330832095c00693eb80e60a1c1685189a31208b4006880780e6201c8a250a9a28a1064854525d80e60a4c99a8fef17da497435d5189801a462494480190526501c930937985c6436a93cc419083e061c941525da4c21bfc3d95189801a1b0c93c91891ff22204446932d24ba1b64a308f7ea65b01cc973c287266949e6902800ca4bb1b647cd51df84ae4a2400c882ea3131b6475d51358c12180476750c58c12180402f50878c1218047664bf78c66264458886b51272141c37e87b297e72fcc5fb8322a0e309cc1665069851209bc166505184de20ba794c6c10d863e82703c22b044a4b9a6a3ce3b1d7133b637e878e979718c47a546cfa9ca36222b8d129009d0b2e957850308e903c61128283059500362b886cf001a4a1c2fe8025036a09b40f7821520e100362b880f1001a1b0471d86d31b3900362b8800d01e2366c3618bc99c763662367c571001a03c413586cf037e2f2436a8132979309ac71d86c31e911b3e3678571179238ec12b82f702361b0420c83c329b20b8c17b811b19d62f2ca644bc98ae238ec078800d0d9e1064a6c8fa10d863e7a367c26b0ae203c45e481bf1c761b3c6b34bc9801a15c41358bc904ae106408d82f707861b0471d82e305ee046ca508bd1179708ac112835719d92f265e48bcb1aca06d4a64811b05ee3244115822519db451ca69832290cf00b4843457181e200342b846078e761ada2b8c607250e15c4ab246078ae209a493c86d31d7117fe9af849d027515c647586d50ae106361798322801b00344758d470bfe08b4006818d04d638eca5945ff845a13740c6400d831a03c40064535913e228c268cfd720d645ea0fbc2f72875003667693790019) (q (ReplayFast.packedGroup 6 0x6d4344824d05c62d545b3860125421b2c5cc80f701f22d5c7a291671bbd2d9e12b81b5049a0b8c90086891c7609ac3628f4916af06d42218025297e0bdca6485fd2026186c112822b253e1ba4a0e80f72af52d5636a8e3b04d6538ca6c86c50db23d2420d8fb4948b003471d84138daa1b1473943f5801a09dc58783f504ee2c3c71d82870826231e6b286cb1acd104e1438e3b04ee2c3ca5f82f7299217f415e929f01ee041c1e68d8f0d8a1b643c58d9c87eb38ec1438d310d9634ba0f6c0db03da231c1fa826b11d6104c74a860125422e6407b80f91d26459c6d94413918e0fd412b8a53082629145a9c82f0032078a209c8c707ea095c4758125148a1324343882f280e0864128802103720d3c5a9929f173203e40838dbd1b761b647478dc308261e2c2ee922a96a718048628dbf21e203e429493bd009d29164758a45253e03e43628dc0948b1b1484348c787ea095c47588c714a64f544758d432ab23432463c26b0daa3a52201c3a1014907b647580db04ee2c3c14381ec87eb23ac00686d51c39036e463913b01b503a6900849b04da0a1c8c3807081b7100c4638051103a41ac47580e901b60a1c1fa8215045208c47f38a4524123aa21fac0db01d2100c463828711d6014440e906b07ea48248e58ea887eb049420188eb01d230b461488c700a2207c87f881d20d6191c1528b530266041406491a322e205d40178031065e0fd47ef4b5381b603a414388eb185e30ac13783651d7a2d4c26490030d0e2304834863504a2104c747886096a723ac6c848c7880623ac07480db04ae09ac09988c7042a08b41148231050e29149048ea91fce203c8e98a53009e03e46dc4a45985e30ac09288cb1d1e36e475b80f90a664302463c0e904d604cc06d8403299209ac099825711d630ac617828706ca231c26490030d0e20bc46090690c6a094400c84131e3a2182463c8eb1d7a0a1c135813304ae3aec52284c7118e48240388ea900323244127824d09421a2c1ae87b11b7216c407c84f5009e2d4679d888d1031231e47588c6948b09ac099825711d610cc75b8a4514a74d7c25093d6948b36e4aa6890181f24382463c12502a236e406485d910a303e40bb903b009d100e074800d080608b44758e18880703a420146f5850e4822201c00d11d638640068fcf05ab09a4135950f1c3106ae0d5882e81d303a406d88eb0d8a0a9432380512aae0b5420191d311421b64a2d913b0de91e863a58e8e8deb014440e88851d623ab41438eb30f4e1adc31a86f510e653ea37acc25184e05540a98323201a1d2ca6e94fa88070b540748051054a191c362955711d6003470b8e3b1cad0b56074913b01d201448e988a105aa516c06d803d291e130c40f90ff103a226436292870bfa23ac22182872412100c31995050d6e13d405f83f10b4a30c406485d71f7a149c3a086728807049476481510192175cabe8dc085ab036c07492870bfa1b14475800d05aa08b45d742d5807a130c2218e1f052618cc0f195050d6e55cc2d28e1a81d3036c12b826b05aa08b407484030d8a540c87394c91e5d100e116826b04ae1b1400690e7299238fa074c2d501b60a1c904803d087a095c2a59201036a1a2c126836901d244da16ac0db050e09ac47580db05aa100c36295031d623a3412b88eb0d0e2fc46db80f90d324a7a201c25711d6191c00682a51c2e00cc36295571c3e013c2649003105e03dc312801d0026378444788951106205c88442d584d623ac36282d5279a3a5a16ad3cd05a90d9620d82cc85ab036c90482d50d8a523c12b88eb06ca100c8e988a10db2516c7688ec90836054c0aa8fbd0599100e027931701f23b0c9f38dc085ab23ac00693cd0d8a387a0c1c257059d036e16a8183001a01dc32386f501b6206c20180c900a223ac00682a5180e302c728935517a5100e16a800d00ee060c37a80db080600b4028881d20d6012410a92870bfa23ac32382a50f422144444c0c9103521466038c0b26aa39823d0c633059e0b4c35b867304e624041f283470855100e006885081b7095c201826b0266095c4758647001a0a9470c80db1d764f343438ea917e24aac6dc46f596ce2d4216ac2d509621bd440d936b0a3a41ea37ac2d50306003403b82570f42100c1358257096223ac00686f529b20b3c20d82151c265104359816502ce418237ac4b1148a1bd498d81650db2516c7598ec51d964aac29b935f1b851e8612b8183001a01dc201826b05aa23ac3d094d908364f343628e968f431b1436c93cd1da1059625888a1113e228c8e98fd720d6013c90c8165241d1bd636c8e2085ab23ac0c1800d00ee191c152844305aa1b1402891d32aae228437a8d3b1a5235fc116945b0db235f46c087a708f228c45298a8303f21e8237ac2d500a2207c87f92870bfa1b1400686f5045a222416782d304e60fcc4808d31118e359a480c6330d6e1f9c339488985aa1bd41168051103e43fc0068889059e0b4c13983f30db206fc463c10529ed222636c8d328deb01448e988a10d8a23ac0068d211a8a516c3198d410d6e1e9c37a42d584ae0b5420188eb001a3484a818d3a881f106c16842d584ae23ac16a8403845a0b3a16ad3cd2301060e201818304ee191c15282d511d6103c40d805110323f5c7ed828927bd103e16a86471202103a26ec0c502d1103e47582a50512) (ReplayFast.packedGroup 6 0x481e7ea92070f5d52367cb86b11f39481e2198009258237927a6c4771e99149629b84f50b42481c29254838b9a3e4aa3cc5c10b9a3e422fbc5f70c7d50ee05f86f4a6ab173440f90ff26a95086027881f21fe50760649355a6aa05da9fbc72b0e0d4d5609286f4a45317347cb4fdf9f2e16ec7ce4f4d8c2e4d52147c03d0986523c8068f4d0e9648a43fd828f07e248223d0c7a10ff505ee0bd8177065e0f4c7ef53df82664f4e1438f8f84de3e3a916c12522d53d364658323051e01c26f3c0951e9d294e52986c5072a1b0472f4a538d8a379c1ca84351812303414390471c3209a49e9813304de4fe45298e5b1b523d340808ff524594f4e134867d006610d49e98e5b293e1df402a88211032207484788711fea51bc835869f0a5214bc72e8da9010e054407a834f0732071402453d384d219f46068c09004e10d4276915f094a17f43068613227a49dc6d4916710422064847869f0ede55a42bf8e5d0bba1b0c7315277810e3a6408b927723ed3d36295852f1cba4f8c6d44de78d8a0e5404a8e44847b08f49fb861f03dd2ea6143857096670a1c13793f8872b1b141ca4add81f2379a203c4e724e10e561ca8add080e2ccc143826f14a6444c21a804f103222347fa94191bfa14bc7c94b3388b64252203c407086a4f7c7fa852926be444c63b44078da22b3c276915f094a19b45d4828704de0b341b28407024210d435093df111a3fd479d852909ea161c2c08f4d204a17ac599900f0b612b76099810518ed0e5604a8add004a06d41368287049a0d3c1ca8133299208b49e94395820a09ac0278821103221c444694191ebe08b40f582cd05d20e529fcc02702422b3c276915f094a1834309866d227a0b342c383b30f0a4fd604480aca50b085494253df901a472a9ebc4990b0d4f4e7af9419111e22548e98817262e447c0908f5aa23f0bdc01280331fce011c10a80c5223e20ca368c22d0c2e1b429decacf22be185c23f537988fe114a9aec15100e14d5601484a508a94be62a1815125f14c663af8706a6070a1c137835d04994bd603882bf00d54bbe137840ea5c30d3c07a52db8bae5402950c54302a203ba94fc15128b149e610a804aa3bf14bc07e829e95bb02548ef44b5806612d456e51dfa3be391292ec4350a56485e96d9460a10f1dd484351dfa30e3a728edc337044546263be85609f1f14f408c8f8ea30f472c1349252a303474c4508564a2ef480c7ab51738daa39ca8b3c0ff16792ea62768ba892e325c40e28978a29f1bf43c8513b816e142a89bc26b04d23a2a89ac4c725c11be6143948288cb1c1437c8464a22703e40838df8961f2c3c8ed5109816a056a3c2c78528413ea62e88fa8a1ef174c7c850e184de093a817c6f3205d43261c28ae89a5b046c17b83c29a4b349469681051ac143162738089014d3eee17b80251f7542a61fc9172a10f0fe41cb439587e60e5209fc11d027d417697580f2a0770eec0555023884a0b427e7c4bd10cd3eee22384450bfa136ca754fb78d0e4d0a7dac4ab09993c769178277042a3c727c7c35d27e93cde1ae80f48f1b14f408f835d014603cc3c2878d003a023c8a782529e4f45dc1f34f1d859a06841674c3b8a6e047461d4d25820e042c6924ed1823610640d64ecb8eee444a762c12d1a2d377e25593029b8712bc6ca4cf199e22a426ddc1b904a936ce25d88669b2303e494d4d47820e458a694c087021e0292690c1bb016a4bba681c3a70159339e8e98ce69863150c9af416782ce05be0b78866984f213413f46f78dee13ca612c80d1fcd1e7625e8533026a1e725e9c50f21412ede191828d05a62ebe1f286ba85231e043fc428d851a0a425d4c1212ad92e3e08a9014971b1cf439c867696ef09dc5294b6785c20b940f54b57898e05440354b55a9223b32148c29106452c3e83b9316911704649ae46cf9fb61a9486f457184de294a0f6cfe50e9e1c7c2c341b785c2553a0bfc28921b5036e10a944081b3205c9074095812a40044458817221605fc06d800d088623ac95088f101ee095c135813301b24c5c07c80e9036e07b216ac287296d06de0db82f7042a0894115804d018a05a49c18be917ca53e20f6c0f700ee524c0db8215009a0124062802b005a485c68b40e984d604cc75a93e71b710366135813304ae4004440888d001a10cc6068c091c3238ec0da8e61192219f4a0c8e5101b234ac14382d509864824900822504561a24a0e930b0c7e3eea06ccfd7005a12f4431920d00b609dc06c94b71b5102560bf80db11d63ae40f6928700a217f440e906b0ae2361c13681b5050e461c900824d01d2127c34583e9036a09b401294bf012a47ec0f980232ade46b22b8c00d1112397a0f6c17f01b6003472f88eb1d723384152825704d6351c0998f9f03da361c14392010d122d5a0f6ccdf19c615c407c81072b0905fe58780db03da2d5402891d311422074442906b250e17f447886c5001a38ec13681b5240239cc126868b28b605ac0bf86cf297e556c0744b0f81b607b45aa86c504ee2c3c71d82870d9d2d5602891d311420a9436288f12aae4a1c475800d1d9a537c75786d928b613047678ec7148b1e9c1fa416b80a2474c45088191fae12c440d921902d641821fac28921ed07b606d83f503d906de01282f70da220cc00e81b7202602b21fac25704d60fd45228e3b2402)))) (q (q (ReplayFast.packedGroup 6 0xb8c17380ed25d6514a5d5d2ed10312e9628b84cc94b70b94170905285af1b540e3809518060b941708c1505ae2fe40148617045a07c216bc3b9175600b42588ba505ae4cfc40c881d1fae41ac906805b241e48bc1ed81f9066a02c4420884f0d8a09fa1dcc1c70772296c04a8c029733133497d946094b70b941718b99007a296a5ccc43b05ca0b9c60e4a5b980a294c52d8c1887730b9417383b9173210ec5f0803d183b009c0114be1aa0610ec01390a500560b8c660929f1b222f825ccc3b9038e2e6404a85d705ca0b8c5518bdf01f2013c8e988a1099a12bc52d8cae97fb169435b45698bae15a25ccc0e9173202546524b998de20c1c17185d1012a32a46579317253e041c1498819103e2f7c4468ffb0a5e526414f876f0efa32d4637841b0f4e1adc3fa86250ea237843198c968773071c1dc8311062a162c0ad84ad17322f6e82d80f900024a6a5ccc31306220c1c18a80e917e60a4c90492db17c10ee637183b9166712b498d4a5b8526436a371c2e3154515a683c804e8773071c2e284ad05ca133445091d3009e04149818c7c838f1b8c62c84ad0ad20ee42d98bfd14b610f459990a5004a009c60e8c4520f6071c5cc4b3397fa296c3718c59077216cc015803d17664ab4538cfd7113e418252dcc470dc631641dc85b317fa0b8c52d8c5315462f6c09685332089296e3718c59095a4c6c5fe46e397fa1b8c6298a5b161e311a52dcbfd0dc6314c52d803d17662976258931a94b710f48528bfd0dc6314c0138d47188927be2a191c093db0c9c1b6887711991b8e18383b90bba1bc43a78c69062210bc5fe831501a2032403f89ef0fb227da2bec119073115a603f8bfd060e0c5417080d1019227b21dccbfd00fe15a42eb8311060e10bc2138bfd07722a4c37183b50af91b8e506810701f2314c1cc8bda8afb1a6c52443b98f160ee46298107141915a65fe807f05c60b842b48c410afa296c62985d1020e299452e8a0d079e0c9c5388a930782292459986e311992cce37f86f10f6e1e3a538c2e114ba0c9c1718a6514e21f4c4664a718e2a21da52dcbfd00fe15a462082e305c2175c52d876f02420f1a52dca930f161b64634457d8bae29b22b4cbfd00fe0b8c170810514022ccc52f8a5b14da244c1bc85d10b8a29c46298c590afa15a4362934118c52cce5fe807f0bae0b8c1708a6506da2972500c2e305c2280c500836d1409138e06880a4873314f4a294361814e0cfc056429181d64822074c6c501d1073607c8df282f74ef46db412b807a130c21e84e327f64372093c50309fa18c431b829081d3294c0748361039a131c52980e9197632e465f8cbd054a05ec09993e31be203e4027881d103e41ac87f8de70da22ccc7548f790d8603242c985cd02ee04940958127050e01c40158045065e085c58f417b8c8e32e465e867d054a0414135804f1042207440f908f10e241ac87f8ffb0d863e046f391131ef21df434f80c90b9a05dca4c81251be251641a791a322e20e64018802f038a05ea889c4ed22be129429b85dd134f17f44d3857e839b294c0748de7039a0d863608f7c839b009c5298f7b0d42215c65d8cbf0cfa444c09986d116663aa47bc8269262e041c29585bb26fe208440c881f10c6136c42283611ff6002c6f8855d010e045405682e90d2e0732889cf7b020a444c0278f79103e55fc8c4d0ff22d5444e1358105115e1ac241ec83d009922de01e84c3291e089411588b6a1d713b48af84a5024214dc96993530b0e17d43c24f298bfa1e8626d845686c33f543d7800925810a3e0438361299d054e084918881d3054c074828f0f561e8245bce8f25e91e867949113009e207c87f86c12906507215dc2bb24110a3e79484c308ee138c33e86c3051e168437a428f8f56444c027881f1ff643fc410908f007a130c23b84730c6218dc27184fd0a0610f401390a5291e0a3c3d0922928391e8620d82d5a162101a147d113026609ac14792291f2e4e04700428f807a130c23b84730c6e138c281843d214a523c80684070ede1a7c2fe845708aa407c24987a50f4216b2074c1531e5219f414790eb01a622dc98b804f00a2041413480e905aa04ca45bc67d0d82207483588191f263e6445b800523450a3e0a98f2928f2179c1479113284149de9049207824a45a2147cba9026604140278ba902661a8440f8ffb0d86523421e803d004e130c23b84730c6e138c852943b051d3ca621e803d004e4294261948f159e13b48af84a508ee49dc903853726a617d49698f290a6e17742bf87872631481e56784770cfa43ae3608dfd1f3203e4299905b0972013c004927e82a7054c04a8f5b21c7032498b810726a91eae0a886f482a7054c04a86c11ebd054e9039493275e524407c804f103a41ac04a9171042a327c410908f007a19f43618f6302a61eac14590e28f5700f426184750a061774a47900d080e1dbc3d5878b0ce604cc2fe826b0d3d1eae261948f0e961f7c74790ea880f1ff43fc874b0f560c8a0a9c0950d863d8c2ee85370986523c23386370c6216a40a9840727bd524e903803d0986523c27184730a0613f431b863127bf1b0c04a8c9f1ec60a4680685dd03a21c1c3d28290a40f4f7ca4880f9009e481c40c5491812a3792903c67d012a3d749038de4a7bf524408293dea9233a64092804f103e43fc04a916b1eb9) (q (ReplayFast.packedGroup 6 0x23bc1c9838d16c923be1c58b4107222cd21c5c38707160e0c59c48d191a21b821a9c8ef06a52d1e19e944a880b197490e440185c20cf419142ff880a0bfc2004b0d871e0df45ae4b0b8e22412c4724b0996122d1c5858597169d2c265a48b090b1e2c325a4c5910b2a2d225b0c36f07120e045b052ed86160c7406848a5a8b62294956483d819220f2975c03d268e552403f52db8436088402f52d38c12017a1cac16307292d4e14e8b5281e309b407852c7886a55a2960c6dd296945e636e94c2852f0a5c8bc4e718dba53025c9c5d11ce1235646a8b92a4db021c93652558a7e4b4a3a4c1b52871052e0a5874897e31a1c5f8519d898e525a26bc337233902ee05d84d69813071c60440b3896e02ca2b5c4c524a9158e2b58562995b046c656529b89424b1a94bd33b10854a4610d9297108620740019434a4f713a48f05277a6c649068e988a126f548ee09e8073212148ae6ef804ea44314f401384ed1d3240640c4923897a722345e951f38b22320283bc0350f4e1314827c6bb0d6a09dc312904e9feb09dc9104f45896248aa7a1c4b3006616f491d4f2d886a3fd2790c101097a04a490d8819262d3b6e83b8ae09d2751946eb4c818266320413182691db63a4c71d86c51e89320e0449236990304cc6418c8100a21b7436c86d50d8a3b6c0df8f431e8a02547908f2d220311dc88051a5812a019a075c4c901d5467e85e90c726413cb66ef8f2ca13f12ac9cb50798d6a24e43b343fb87f606fa075d09d0d0e0a7400c801b094601bc07590daa0b706d47934ecd81f24692763c3fb01924eaa760d51710cd3ae658891d89d5f12ac9b24d638b92519475790611ac53abea32813d26f612ac2578f2d2a563d125f8c26f17e13a8e138919e9d2b28bc0554e859d0a3bac3698eee9d0b1b6c36b8f749c3b49cc0524b3d82162cf26dfc3b51a870e841294ba38fb22e8a5bfc7bf0f8e1eec5bf4d0387da0a8a5d1c7d3174530e618a87050a0d29c615e83432a3d291613482631cf51abe40e88852491017e02f8eb88d5701ac037800f041a451ca9e92108b3b1abc10785f68277442c98b405f8d562914763805f1d8217c445091d30b3a3a8c21d8c39262e48549b18e1d1d0a04ec6df46ab948a3b1c02f8ec10be2228487c852b0b7a3a542aec77d02161572147c547051d167602f8ec120f24d9202fca451d8e16f483c805f1b7e14cc5388ea3099a227c44688970b3a350c355914d1d5e00f42618d030b3613d424093a29a0729147638125025a01ac70e879b80e6019a355c59d1a8629c47518433148a3b1c02f8dbf0a6641e42de84cd11422194015867d1d9a13243558125213d1aae2ce8d4314e23a8c5228ec70b7a41e426688a10866017c6df853310ca19f476684c90056227c44b859b09ea13e4a828eae8b3b29c47518433148a3b1c02f8dbf0a6641e42de84cd1142219433d889f112e3f5c09a922b2522167475782770d561e6c76684c10d7529c6538800100be36fc5228ec7159e416c70e802d1a8647cc23f4a71948a3b1c02f8dbf0b7a41e46818d43026a29c402d4d039a0638745228ec70b7a41e48f98eaf247754ec26651f3948a3b1c2de9079099a22848e99215240a3a12681ca451d8e017c5ed8dbe9733340c6b4405f8d8a3b3429e805f23e6291476385bd20f22e64757522b8b7a133497d9174a45301cc1499240a383175c98a91a2a2c3150c5c7512f80ce01e2894c07314a52d568e98b54a24b527489750a587ee05d244dc543087a226a767c53722492d56413888f0d9d29165228b548a9b20647eb854d2251291675c90a51d0a131436c8a451d9d44ae0a885aca243131452251138bc248aa876c90b10c543768b08350a14b1b7475c5079a0f2350c2588eb8a0f3429483c8eb9095e3b3486e8e1d21da3b040838eb90ba24c5c40f90ff26c20a4c93b50ed9d7212bc7669079087a12a402f9120a0f341e475750a5a14a3b1a86eceb9095612b42578eaf1d8e54b476650a5895a3ae283cc4ab1d71415e2e094c68bf3082c2fc8640a0a704a496e4de780a6208440f908f1ff648ec34f4d038242021c6818aa2973f0d1c38e8af38fe21d3a578c7cf29b51bde37486f695df1c1437884f286ef04045ee432b86560ddc5798aef06de2bc2579c38106ea2bca5becb7d1bce2de43e38b9e9bcf1f143ee8b8096fb1f643eb87bf16f936462df8a8b152214445424d078a6e3ee482b887286a310ec252934280db01b41f6806a82df1d6c1a84165896229cc0b2816f20c133ee016944e945f1c7c3a74a2b945e0abc5154caf838e327a5e7c3e507be1db215bc1c7001a0adc0bf8bce987b0b94171826d04992f3e36286d5187a32bc6838a5b805208b452d42b78d8a2f3c134805123a6228483081c7001a05fc65781c705c20b9c2e482b719f5339e01e84c308e5330617182e7027a043c0764ca989624832629c54305c60b9c6294c97898a44aa5d9cc6318322eca63ec2e505ce10f4a0b439982260e6262cc2e105ce0ada623c2e305ce311a51bc64f0cb628da629c14101e9311e08880ec988b095c143824c98330b94171927a982b132487644e3890a4dca1dcc307062a0b8417384e285af0c4c18882e505c6093412986870545071e36e81c707720b5c9ea8bcf82fe1b145e74c0599ce014a5fcc2e305ce55820bfc2e505c605fa5f0c311062a) (ReplayFast.packedGroup 6 0x16542c88b0095a32b4c568858f15a9089611281329a071d8c3cb4225813e067c0c38d490122026c0cd83df067e03141129091248e06dc8e88bb918e717249cc4225813e067c0c38d49067e0f7c0da80c5044a06dc8e88c731673172459c4225813e067c0c38d4903360314681806d084a089493981bf1ab2173c6b18dc5042229e4524847f03ca19ca6e2c09101362472145c03b051601a26b1c22504ae31a410682ce9ab33cac2ea8b389a07027c0cf81871a92066c1318d029a933a6485b87632691340e634820d040a340ca3b8f2a9a07172451982ad14a931a6048809b013e059448e89192866143c48d4c438aa628342a88a088aa7284c5438553152531065878eed0d8a3b92587c6dd0d8e3d8257bc017042203bc24c85430d72489252ec03b00d122c604d8091248e143437e84d5202a4d222cdc3df06760b8439d9225036e06e49c891a8891b4b1498641a5867e0b8419182050402059604d848c81d708146ac406584060194681406d826622c4640806d1c46297476981a51db248846e2853322be12940b284ad1e8616f42668ed520f6227c9118fd7112e2eec6a484c3007a42449a3812503ce166c30880eb09ea40c423a41a5916232042da806d1c46059409984ad1e86133476a88a123a64d8c6e28af7026622c464084ad0b6a133445091d326c63714043804f01ee227c7eb907b1e863b542a4806d1c460594016939900b6031409281a503461794208909e94bb22c46408a5d1db24e3c0994af7a78e352252ed19b026622c46408433005a29746e292350d22450252ec8eb1cf23c3476a806d1c46310c620813e916304cc4588ed300da388c0b28f0d1daa4efc6a484b11e0a05940368e2311623b4c7868ed5277e35242589465188631042ef811d100245044418257088a136c0f38e3924aa06d463448b1826601b47118165116212c471b93bf1a9122c60368e2328ca371476792771db101b64588ed90266175c0368c8114ba3b5425584cd1142227c8e98fd715ee35249d793a51b892bde4588ed920a63c6496e4a5d826629749ea8d4894bb01b464081330bae0594848812502a23714064885080db04cc4588ed902ca162ca2d889f1fae2f6ca428d4900da3712458ca5d026504ee09d88b094bb29746a491091dba29746a48b0f1daa11dc9f28af689c7174408384e28a8f51bc347948082cb01fc09981651db2151c769916324924d940808885095a37144518d628a8f04cc0b28ed90b9201e42a3804f23a6377c4508ed5099a00f42578edf10fe3b722a3c13302ca3b64013843b00f201fc6218c41020249746e284f109d2497ca3280870a8e32043838f431daa00f48a8525d804e310c62080f70202371492f80872472124c95c80ad019e4c3422c51c58a5e4714a4c521d8b961dcca4c51bb82a2482276ec6d51db905960b2912f1da505960b28132a337019c6a4515d80ce01ea0b2cacf00fe01e47678c81095a059476a84771dba16f483d81e704ae439c3608ede82cb01fc7678f43190101b664085bd095a3d0c2668ed51142130c01e909123a650ac036804f1c4603dc0b28ed314332864953510980ce3b4a84fc43d188631040f381b52706009417a92af004536ce0978db2a09f3f649564f13a3764ab20b2c1331a8e3b640338d4902ca04940948f129e6f12dc850907709ea12847dc4f19824a3c4e74c8dc49e1b04cca7f8f0d101e474c441932300a13c3609984ab099a00cc02385170a3a3cdc9b34f05a6ca3b6277dc035096e413a777d317020e4572744c4b1110222147eb888d11464b748508591099939c671d8f249c670a248cd4dd583b62d1a6acc20100451c3638686550e61138e26f84e326c931b610182a28d1300a40da920104da554c24a868914eb48dc53a87070e5a07ca635c495264931a679384950d124a6a633c34703d90f9e3b583e68c1318243018f66968310f421d847c965f2da41b68b7a965b12cc92e48ff8ca22cba468c8d10e6123be32d864f0caa2cb2469c665209911b635188d281833d04011846d0182142a469c79f0dc2234c47f46af838a017a0d8c1b10d5e3c320d8cf0511de3bbc6358c6700ce23ac6ac8e890962450436a81b104ae09ac44181bf02423eea46ec4bf28211abe4778eef0d5e013c46e8f13020e38cc08094651ba923be5a08c691e1a3bec78288ef161e38ca477c4ab11dd2d066368477168235649f2909f1e312d066368c691e1a3c142588b410b9239c47448feb84d241ea738c477004e185c7388456968331b4782805708ee31a47868e3300f617445a04f179fd6437a738c8dd1e2651946ea852f0202136c2e4855b1162442c9b14c6d9ce23c12634c8dd1e263c143628f1916bb1a1c1a848dd9e0a3c5c78688dd1667474ca9b48dd98d22ccc7198f171e1a23740808dd5010e31b45ae8efb021606fc6498cad267e3a2246ec8dd22112cce78b8f0d16663c128c4c0fd22d9442678b8f0d0be23c12825d189103d3c5e5ae8efb243a3c5c9118eef1e0a019c6ac904b2211487636a8f04a21316f4980504b824a04d4825490181f2240286bc3092211427e3628f0492032e5c480504b9d32375279bd0d708892d767a18f04969f049479b4b498f2a2a4a5a0c5ed14f12ce6019909e966b151c2a291e091df4dec450889f23a62234a308f1328ca4d8c6ea438d8032218486d438b8716))) (q (ReplayFast.packedGroup 6 0x150c2a2839311963efc105803b091a11d48ad847a808711ac31f80fb008623fc206819b013602445a081a5190a03fc5f741a5867e06dc0d28ff1059d1bce08280ff1b490dde379837718fd1bce08580ff17d511ae23580fb067e1d24395930d0cd2185c37d831b0de61cec15e8a5d0f2e1fcc9d0800d18e2042c6534a5d867e11ac3a4872b0df60af437980f7013e160c3c88a37884a034248dc491093a160237dc46b067e1d2498681d90c2e246c109863f0df5246e31f80fb059e0f84550847888d703dc109809f067e0b841168b4705fa075c374858308d63ef23a4c63f05c24b643a48673287a461493981b320191d2631f87b91f960b3a31fc0f701f6027c19f82c3254a067c20692d70c7e160c8af848128924b6423c91e3036d18fe9528213058e10340c3863f04ae03143a4810b02022f740db828b103634423a4d2a504260b1c20681870c7e095c19f80c50e9203fc5f581b705162b523a4d1d10516206c6b0463f81ee4d3a12fc497093a50cc1f2891a83df292c1bd8a6681f7027c19f81ef0e4e026407d81d70b0503ee0f7872b04be026404887210086084c31f819b05920b1c160867900be1d2407d80f3094209423a4cadb15f6070c572463f83de1cac04f809b08ae026439086e90086084c06282e1254a10340c38425036e4d3c14586bd0c7e281a35ecfbd0cf118fe35e863f0e923eb46c685d527311d263a48103174e35923a4cc731a3518fe0998f93020637f215ec19f2549097e17d81ef867e0bf4952819b084a49cc51b82130132061c9a7840d0122026c02187490f2a297415c82bd03de06dc67b8bef0202097a0f7c1b3041a07bcab3863f2589297619f82fd0426282a3a4c33f05fa4a941098099033e027c3a44a37845a19e433b81e50f720b3a2cbca951516165c5104a0b84da44723a4cc6b0e91246e2d885ea91ff23fc6ee81051b5923fe07f80f91c7923be6f580ff1e4503f63ba91cc81f703ec71e8ddd01fa3cf207dc0fb1b5a040c73346fb8582447235ecdeb1ece040c79140fb821203ec70240438c8e0d04021463f8876186a1becafd15ea0df45724043842618fc02182c1058e4472321c3e30c85136626c876d0e0d074e39d83e5036d010e37d863f0d7a0b3c0e981e5227e010a37dc0430d7a1ee451b40438d7a010c3dc86fb0c951ee61f0873d041e06da37dc0430d7a191c19f82e10df628e43288a9a8df71cf414690048c8703b40ab446b87c610349a78daa8087084c31f80432239075e0cf80d080871af40e9863f0c8e0cfc17081d703ca275c58e864b0e7a082c0b2846b0c82190c021868309922eda35ed2a50c7e078416481d3067e0b842068fd1152d074e31f82130d7a0af416181d3049908962fe865504491af631f802520be18fe19f82fd0dd21af431f81b68ddb1ee40df463f867e191c11c83e5067e0bf4376943d261a191c32586410c7e13041fa46bd867e024404d943d261a084c35e80eb0416192a076d05d01d9082e1058a0a8d7b008424f86bd057a095235ec64b041e127c23ec02104a908964b6865713ad084e19f83df044a4c3417e943d0136026437486eb036e4d240dc8aa114ba191c23e828311de125c00d8491093a127c80a824f0d7a061c16382c31236084c0af8c970df523be0dc80910136059407582110c9723bc59888ff174111f6323833f05fa1ba45508099287a4c3404f8427030e405411b849d092605948ad821108fa192a52ec3df044a0cfc17e86e9036e1bac0dc9349013229742138187202a12742508165041a09d41274aa1867e0b8421e92af02c929761ef833f044a0bf437486eb269250f4986809f036e06e414180990122026c06292a50336061c80a8a5d093a124c250816501d6456c127821104ae19cc40d80951ae5282e1088164923706e401d94ca9163155c2aa8a8490571b147d5459b8e721cfc505425f99ee246c64242258132403c2cd833f07be089421381b504da0a0caa9825f2691166e19f83df044a109c9d081b5018a06dc817934901323a6480a826d0136127425085431562059414382bd005647ec2fe83930b3616cc3f788b1154230444158bc295432a84415891b18012a865dc891b84d61df457448b18726320467a876b84d61df46f3459b8e761ce437487970fe50e4e1c98c7f020a30421c9c1070216300212fc31f05f60b8480a849d0ed615142cd81650e0e07941088f4a844b027c0cf81871a92024404d8193033606d4062822504be0e4c923891b1162042c07f8e03202a12742cd8ad302c9246ea32891b0e8e4d2248dd465283522c6112834f07e60ba4886809f033e066c0c381931a92089412f8393036a095c2cd90152692554c106890502c9166e24e84a102ca0834558439387be06dc39f87392a7233d40858a0a84bf089404f819f030e352417d819303360f7c0da80c50b1622c42cd8ad1021603fc1c981b717d6405424c825f16120904037881b1785097e39c810b04be315c2128d9087272b4407f810b05f6024404d80c5248e246c6818ad316120e4c5498a250b2a2a82569c2fb05c20794569491b82ca127480a8df309f2246a569c257063e00ec1088ad30ed6405456ac81b1a312b4e9a490151e96498a2cdc3df05c21cec8e487690b3606dc8918241048a2bdc0b248b18326061c1ef873f116206da568cad115a62bfc2cb8b0295a7) (q (ReplayFast.packedGroup 6 0x1b5465d4465862a00f426190bd08c913e661c84f90daa336227cc7030c8e0c4c22d86410de20c1c3a884f908fe2e1c3278b888aa70a1c61e42d78daa507c33080b2857b154c3508c4b05ae095c17282e300a2436c5d9881904ee00b415e455398961b14631454196fe2e8c5c142d798961b1416b8c6289b31b640d8448d831e01aa205c26918550f5e26385df029243ba1bfc07306fb03a46044377862a00f426193bf08c90d4e1968b0a85af306416b42bd9fae47d2151c2e305ce14a429793b717c9084e43f800f08ee264424a868508a6115426991e084230f6c058880a841b173c2e98e4484131db48914201892a114a0e6c3e1058210ba0dbc1cd1ca504361f287b2813710ec220862081230f943f3842e8087027c02183af073a0cfc08687390e421d3c205809b036e0244105410d821a08447e5820100860ebc1068208821b084c10882a3021a0804021833f01a20bdc20c82691d010a8e100820d833e17b2086cfcb00860ec41d9810c8417082c0dc820d0499084e7e58043075e084c0cf82630411084e1088fcb0402010c1d782630bda0822108c043067e1074068420b8372501412942099492292c28d8a46840b19e47e8867084030af402183b10766027c2c141d7a06e075c0838dac83af040481b41b3863e37620d2cadd1c8d04362a08c428087010c19f81a5062e109c0cf819b021a08041028c68821b0cfc02181a5062e109c0c981870336067c2148213013e0b840eb810d0e4e512c3f181b3013602449a7820900da082c1518377042250cc0208022854703fc6e7420b80da192c61d841101fe0a8a104c317084e061c0c981b308521fb43f1819b033e0c7c104820b00464abc10883530b56192c2848c3b0dfa1e5a1a9d34f0c7e31ac12a42118b1644ec1bb420b921e0ab44844209862e0c7c106891d0412246428d8922821b075c19f8043034a0c5c2138193030e066c0cf8213013e160c086943d20e64d3c105821106fa15041a9437d83660c7c10684d886a70d4c1bf8ddb01ae286c1568a1686a728b41568a5084230cfc02181a5062e109c0d98193033e027c2c1819b063e084c036837f09b2123410886b70a8229ac52886a71e15082e19f8043034a0c5c2138213030e064c0cf809f0b06075c0cd8a690416154c1a9420b867e010c0d28317084e0434a1e81b30336082c51d43538546035c512420b8122026c19f8043034a0c5c213819b063e249401182ad091a295a086c20b021a0cfc02181a5062e109c0cd821314ce0cfc02181a5062e109c0cd819f0426146c532410d84160cfc02181a5062e109c0cf81d708521edc0c3819b06fa155c389837f06a623d441a8163021a035c2cb8a2086fb0cfc02181a5062e109c0cd819f1526082c021833f034a0c5c213819b0df50a8e9a78dcc84170cfc02181a5062e109c0cd809f150e0cfc02181a5062e109c0c9819f013e160c0cd8a8503ae0cfc02181a5062e109c0c981870426027c2aa820b16262dcc06b837f269e376a105c1d70aaa0cfc02181a5062e10a43db8427030e084c04f870b05460df4329820b06fe0884036420b813e265c1058b7086fb066c3db85550e16515447188a914c60d4e1bf877e85472c1458b83d701ae0dfc3ac83530efd075e0eb8043034a0cfc18b84270336064c0cf809f054628320ebc33f0086069418b8429084e064c0cd831f0426027ca1e90730fda06cc1a0864309b212341be81d714261a5c507437d8cea4b5c1be464383660c7c10884d886fb2b6c1be8aed15ca0a9c036459b929a008a1eec94100450e4e35383dc85470a8c50441d78cd20d020d2c1a50086027c0eb842d033e066c0c98a0924e64e52151c51b1421075e17082a30636429c95241a5867e075c0d241d3891e4f5a0d2c0f705460f8c0d28213013e0cfc0e9934f1b56160c63583928b2b16f485144d985f6024404d82e102ca559c24e849f286613622a0c0f71162154a208c10b00d9074e10981d3034a0a8c1f1819b0822166c93980f7269e027c2ca85ab2866192c2a086430dda1d2443e86fd0ebe12fc2844749950e1bee28d8a9c8ddb1bb41bf8a630a36299a376c555037e376c3e680d714cd15062d5927314ca2a4454a86fb0b5a150443e8a9306fe1bb237dc33f093612fc9cf86ef216a0bf2325c48f092616b22cac0f7269e165464087950b7e29941bf8a928b2b0ddc7df86ef0dfa1e4c2ca8a65150a288454980d70aae0dfc6ed45958c86165454f851b1511190e50e85978a36288a1bbc59706ee289c2c78a1e8c7f380c640459b81ee027c635833f0b060e4e85a944a86ef16442ca8a8c854706940218213013e0cfc21381b7033e066c0c381930dd20bf49a781b504aa166c6358376834b010c109809f067e0f84213819f0336061c0c981a500320f840db86e9269e0bf439c87b90b360ddc2c18c6b23ce3c9c96b81db0ce62fb4325915f11de019c15141a5867e010c1f08427036e1ba4109818703264d3c17e819f013e069448d8377072512361f0820d036d11ae04a8f7481f702546bb40438086026423592730c7e123407d463f9f960264021809f1411123628d82bd008602647e58a0c88d70cfc51b4393928a50cc4a385110a1e2544579894a834b06d40b240fba54a066c5084043808611ac07b80fb0426027c19f82e101224d3c55180f3030e190c24c849d0926) (ReplayFast.packedGroup 6 0x1e420c0c3e30302109a386c3330e1a410c5344a9d83be016401b8c0295370f841608a9783364452546caad0a3a14845a24a8b9c5617247144a658a86131c895480b81620f4c40542eb8e2a0704175932b14c92a2608e8efc950f216c177437d8fa60ad41fe40e781ce0fa41be4a85877a3752535c3430586109a534c3d107f9299e19d83af084d20f61a29115085e0dac41e4a65854e5142531d2bb00e1297600f80150149296e19d83af0851295e066804294a34194a534a3b8d6a083c35d4a3784ca0142516d1e522f917e62fc86410882008a513c3a904a9289630b94be94470a7460a46098c123a7a300c60125a5287e14490e091e71a1c86d90e1239223ca50ed15f2032460c8df4a1ba2be1dfc91b4a178a761d7c2c34a1188324faa507c149034d28262f19442800b3f5c33e8863000a3fb2503c27121c9280627289fba27a52b2237c73f0e7a11ba4f6d2151fb23fb2228c4a50a7214ec8f0845109d627b24f8c25b252127b624c84a1227a18c42fd801908e526b6a00805a932f38ec6da498b8c7253d24a6d13d09ca45249a9491da076029a48dc027094a13b45cc474984d2014440e906b0c06087c3a4491987be0f8486d490f87c2095247dcd2b0dba23ec6914909874a094a47dc43b012a349a47ac72509e523be3e589aa9163086c38148a995620afca64474583f20ab48ed46ad83fe1ab43a2488780e6232409e801700d121f629b9446907b1edc81f4835822e14f474c926d02bd201688081be8f9b084c8614355804e0d542498b3508a91ef63f387b08f73046498947938d160d7c751477f8112009409082f709ce02b23b3c52f0eb3172c8744751805a51ea3a6c805245d1d2697288428c77010431d84728acf13242b347138efa492426f88868e0700b494c46438c86368436e8da88acf15bc2b3857b22b1190e38186428e0b4cfc8bd47038daa36a237dd2531e711bb6a2f933e8ac713ac2b146e3805a3fda329c03328e60122321cda90ca6368c6d6826b0c86014234ad0db21c24722329cdad0a96367c99f86438d8a36bc9e68ddf1b4d18fe29781010b9210d426688a123a643e443280530d2a52622e7c4df00ce2e9c9b582631a4516ae3be90e88b2f34cc8808d2e8aaf559c383455589d2029a224c9fb056a281216cc2d907a63f8422443a387be1fbc1d1842a8a331f7c9a244f9868e1d32232c3470fe228ba226c3e50ecd112638a838505d50c0e18083030e2a0e143de88fb1721102e38f8c8c86ff0ec4947437d875a4b8a173c0a701560bdc09142b7891616d49b441df806e016464f81df056e31bc0ee82e6856f0af402c8037193e077c15b8073023a0e645ef826b01fe28044fe8a07057255e20efc2bd06fe016401b8c9f194a172417182e119822f7c297810121d21dbc3be837d18de10940ef437f806e016464f82b705790df602c8037193e0b9e36c8cb485cb109488942198cfa2cb20efc11b078d071e2b784f282ff15b4279415b8cfa12f444e40f58e2a27b202cc095057900de15e805905ca0b8c62282bd00b200dc0e3807305ca0b8c2aa80f500a220640bf828704aa481499a867b02b64b1c3628d0082b71b1466240f586260c44183831502fe1b145f9403785ca0b8c0bf8287049a33a412b805106fa0dfc40c803717ca0b941718287240a095499a8cbb0cf64b1c66c4059857a056c02c81df056e2ef46708a5b18a6336425d82e305ce102c02888191fae483467d812504ee03d4250821885a314ac2db90e885473f6467d41df857a056c15b8059177a2f9462c8cd126c6206437f86f103be1e5c151842519de1b0c27c42a382661df4080852f05c205fc67484bd0cfa487c431898b06da26b20efd363103e3fec080852f05c60b841738419004e046c1e380ad0ede443a02cc1c700ee30245de8ce10546296c61581df17ca0164168837790324cfa168cfd720a6488c65d40599812071c5f2812901ee00b466893170a5e4aac40c881f19763f5c5cb8ffb00b243f466c8277097a11246748b8519dd077e0e38bbd005a3024188831505a204940af86e319a24c5c40c8fd700b24b7402d8277197612f423b8ce9132218cc5fe415b857a056c0ef42d1805a0b8c1738bf901ea33442a19317209e3362151c1c7177a3024188831517c22f940ab80f9025227e20efc17f056e1b04674415b8c8e0af438186ff06260c44183846505461324149815b00e64a249789347001e190435c86b7092a1ecc212922905a208e40ef91dc82b70a4c0e3815b197611349a3415b89920a4c38186470626116c3208315060e034438285090de21d44226806f02b611fc28c415b824a1ae4250867b0d6e0c4418a82e305ce16cca3685a30fd2056c16980f3042a03dc41e8c0f165a304a151c2bd0546071c1be8ce885470af4323807306ee119436a82a28aab01cc01bc13d24a20b8c1738036854733442aa82a30a5633622aaccbb096a33a2232c465057913e60bf8ce888cb191c1898307062a119422684f918fa4efc01481c71812034411c8c2b0192087c4f444f98c8e0c1c38283150a1211fc84c8c0901a227c2226c6f1060e191c3a8870306260c5403981c718120344064844d18fa190423f8abf0c9e2af2226c64706260c1c01482391856087c5538aab089a1954554446588ca01cc0e38c0919b21dc465d802718f91196323846509f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12740c780ef030e030c8e4849f00420ae412940c3841a064c0cc8491034212340cf818f030e01ec24e843b087e006c00f843d06761e542ef8c670a0a030c12f807b093e125c5f686bb14e2249c152841f03be40aa19dc20d0326066400f8015033e061c03d843b067603f44f287bf014e11944f0433b833212440d0849d0b0e119407d41938676064c1a2818700f610ec3ca80fd13a21f144f2433b841a047419d4193841a0cec0ca8193030e01ec57d87950af60ebc4e789330a3e27121d7c7d712450d161068187153e0d1c248833b032a01ec24e843b145e15fc07e89248677061c106807b0876005400f825f10be0d1419d8a57250638ec214434580f610ec12f820d030e005400f80a5015a0b0c1a287250f221d740c3885f0852125c1fa4187841a0ebc24f80211a860edc1068409083201ec24e80150036125c00f843d014a02b4161819b033e061c2058f4700d616a49a28926876f127c010839c875f0ebc1da83b7058701ec00a801f014a02b40cf840b15f50836201807b093e10ec010825f10be08341a382c2841b01ec21d825f093e100c0108a1f00f610ec12f885f092e127c5f68caf041a100c440843d08560c3442582b90d761d743c8872308f21af21d9c3b31ffd0b0e50f842a841b0834939820d0676100c24f80210586189a106c07b041a100c581884a90bf127c24b83e1175d212e03d843b04be100c388c021105d0b0e1638b82841b08341a38015003e3a5212fc6d90d863d82106c40b068e0b0c24e8491041a15fc090842b287e097a106c2c3068e2dcc10643cb8d2e25e2106c07b087610ac1f2820d0bda27443dd89d285870b0c52e849d003e403c07742c394ba100c440864700f6110421d8015087e007c056840b115a13bc16187cb0f76278c1f2902927420f2c13986210d2e275a161c07b088210ec21f898d13c20cb43df871113ca0f9481493a107960dac16182b904e60bb44b7897f0c42217c4ec884b038a1d12456c40300f6297400a801f015a102c57e8aa715f5100e00a801f085a100ca1483af073e243c456842e921f127c010890e8807127c0108403085e0f841274403885a0cec1a2849f0042005400f840304a5220603d843b0da61b647af4225844a22025c1c1cd049d2dce24f80211b7d2dc619d80a4891b006c24b81a109190e761ce8252969f10ec21e8478968f23bc03d497181ae375a0e0c9710382070c4c44b45933e19a44774b318cd226fa596c015003e02aa58bc34b1fc905fe392817e924f01e449187bf124d0d261a480aa9617167c28249d593ba19544ea4b098e761d7489149818042005481a8bcd03d525fe4bf87cb13012c164de865b12c92c0e16380fa960301448e980b2841b08347ad85db1c8d2bfe24f849d068e2f3c2154afb95f6273c3e589d095fb254c3e5895095f71f443eb89e095eb26dc3e889be95e7261c3e4898e921b077c65748ef91f623bc4d748fb8fb21f4c4f048a98fb2273a313c07b01f7248c3e5892480f7243404a807b01f62bcc4bb40fb887623ec07d8f75121a01ec24f8441004210f41358269037e3a9c4198a1f115241343134af3887603ec21e847a81f7243447d80fb08762bcc7278af515ef46d40284af584d609a40df854b1d4d2bce04a890c95db04bc94e4547820e151a486c1b104c601ec07d890c91f72bb40d8843d11f52bb613180fb054a01ec486c07f121923ee21d88fa95ab26f428a89b4923b24b429089bc80f7095c56a8051103a221499e825700a220748358aed002a007c03d891d018a4ec2576c43d199a332c12b8ad500f612742488441087e4dac26d8aed1f0e1e149ff4aed95aa095c63a4ad580f62b5421d8aed15ee35da576c07b15aa10ec07d8e4f1ec62bd45764ad5887632dc07d8e4f196a124408380f915e63dac6f7912315aa13bc6b44af7887a10ec7ac8035096e03ec727807b093a007c955929d169e37ba579c43b01f6393c24f8491092e03dc07c91311bdd189e21d862695d33f5c44686ce92db193c328896c95bf49f486c4645840e191247dc0951eb101ee56f8ae904ae23ec03d81b1037e10ec04a8d77020a301247dc0fb087610f472c8e4f283e23ea574cadf04ae2ba40288819111a2bb407d843d1cb2127c24b8a531cee2bcc6f04ae995be03ec0df810515d22bd612b80531032223424f843b092e10f404a8f59072a37847bb8af38c4a4662574c1b1085a0fdc03f891295bf10ec7b180fb1cc62ba456f807b837e03ec15283f7085a01ec4894ae988763d8c033843b012a3d8a4b4c3ad04a522064b4865b13ad03ee07d809515d11e6e222936b11020aa485f40fb81f6015c03c892081f72ba449080fb0f36362a07dc92108762bb403980fa95db1b740d84ae995d206c421d86dd1ec52ba621e843b1eb23d8c490849f092e01cc6bb8ae91d4e1b1413480511eee4a0440c4ae988763d8c71d86c51eed2b7e04a81b0924310ec21e8479122d189e7bb862712412b764db850f0a3a2b6e4da943312592b56220843b087e32d465b878495a7131c8994ad1898a462a55fcadf21922b8a55ec537087613ac2728a2c95631bbc8a748f3851223ca050c57f01421612556c42500ed2aae26286b4955302ac48e943c954f17b420d8daa910f0a1c44340d9a8c2036444a429b85361a1c12a824f06ae09d2550c47713212a7e3ae871b0fbe) (ReplayFast.packedGroup 6 0x10244e9899d12be16b4390850d131e272c1bc91f283d707ac0c983470852127c01081f304a60e8424f8021073a0b0a0f9c1eb03260d1c21483b514b60b0a0f5c07b031e070c2068193068e07ac9ad87bc83d7127c38882b908fa01ec0c781c3032610ec24b843d07d6400c57a866308f5070e3e889d28327064c3e5807a832701ec0c489ab03862bea0c7c07b031e064a0e1c1a11245070624f849d06360f7c10441938f7e1eec4f0418f80f6063c0c98187038649cc0f5898d0e32402c5cf81c1137d07ae3dd807a83832c9c33181c083871eec4e341c180f61eec4ec898d12de277c19481c50d46193454388c483271eec3e289d0831f062403d87bb135d06261f9807b11de0bbc0c489bf0cd22d020c4c2ef00f627644df8b41164e191c331896f24e6277c19782b503f626340e28223083e211a0c3c015003e102c5179075087610fc2b7840281fb20dc42940f387e251aa061c0f3018603f407b8015003e02b420580a481e749cc061c0c300f623bc0c3834d03e603f4061807b01e6063c3ca40f385c21c9c584801f01ee1274079849f004200540e089b113261f044d2856d014e064c4d2843b03121bcc0cec19d1225062621d8dd701ae03e44ac81891c69070617087271612007c07b849d01e610ec00a87c3038626742b68371014e063c6eb81eb0382257a1a6c0fd01ee030c03d8015003e10f405680a51e8e0d342b687d9134614544d2434d81fa03dc00a801f015a07b6392843b087e13ca0f5c37112e1061e07e80f7018601ec00a801f135607ac0c3856d015a01ec07e80c3135607ac2b681f301ee005400f81ed014d07ce3938763074e1e420f6c1eb01ee127421d801f01e6266c1b8818f1bae035c4ae81c1831203e471a418f893e00840c94187887610fc47a879501fa127c01081870ec6063c0c9c3bd04a5063e07b8015003e02b20c3c0fd01ee005400f878f0e4e02b207ec18f00f61f640c9818f01fa061c03d81c10aea07ae3ee89ce838307ac0c9c1c1031e03f40c3807b032615d454f87dd0f8e274a0c9c193031e07b403d41c1831e01ec0e0819303db1f4c1d7419381fa061c0c981ed024250f20f6c193031e03f40c3807b03da07ac2ba87272082070a0f6c49f00421af20f5c3b700f5064e061807b032623bc0c9818f01fa061c03d85750fba22a20e1c1c313a61f0c4e741c38fb61f244f141938386064c0c380fd0aea063c03d8b170fba259a0e0c73901fa110421f8785060e3f920c9c1c30e36061c07e8575032617f40c7807b087607ac37f8c210f220f040e041eb8e361ce4220843b087e1e148918a9f0ec62bcc0e28e8b06da26643e4899c8387064c0e1898d137e07ac593896e83d7063c193807b038a07ac02f866313be0ad4361902683d71b4c03d41c385de063a0c9c18f01fa061c03d8193088210ec2ba81c308be27343ed89d6838708343ee89cc8327063c03d81930fa627620c9c07b031e083447d418f818601ec220843b0326063c31084310e462d120c7c0c3135203f40c380c300f6063c34b89ae831f127c2208021087e15d44d287c50fae26c44d5871b153e40a40c74193830e008400a8193038607ac1df83c103e5070e0e181eb8186064c03d88ef03d649cc24641eb8042005481a9006838703f40c380c300f615d44d287c50fae26c454f89aa832703f40c380c300f6064c0e185750e461e444d2875d0f8a26c20e1c0c300f6110421d88ef0e3a2d1430d4193830e064c1e08273018601ec21d8b451d09064e0c380c3093e064c0e183a51d45070e03d8021002a07ac5e688ee8327127c1d68ea281fb061c0c9849f018603f40f689ae81fb030c03d843b0c4e03f421889a90ee6182207ec43b00f6189c1a680fd0186119410689a90cde258c0e281c3077519be337899e877725d41dd89828c4f01ec3b780c311de01ec21d80fd0ede127c01086270d7b0eec4844627818610ec0108015091a3a14139898103e5123603d8021002a2d144cf866f03e1064e177819288cb01ec3b783b7818623ba1a6c7731d3d0cee21f843d16150bbe3e9807a8327127c0c9818703db1e541e0802112d1064e0c988fb00f5064e0c3819303da0ebc17783bb28790bbe1d7898d064e0cec4c6820d13b21c5c03d896f038a0edc1a68753137e0bbc331885913be107e46186c30c990ede21d843f076e100e38f84f2876f005400f8aa8841b110421d820c875f110421d83af0e3a2cc430d43af8042005493981f106772c9c4df41ed832625ec0f6833b068b1a644ec433b804200545e6927303d507b6220843b03da083638e862083db064c4ec869912f5064e0c3849f00421e5438d878f0ec6063e1e08252830f030c03d893f030e063c4a881930faa1f244a989570e361d743c74193832624ec0c7927312a1064e4a58015003e0ba4052818f12a2030c49f807b1c821f4c4a9418f830e030c49f807b0f9e1f6c3e189531296255c9a68725128a147c49485ed129606744824187818624fc03d81870fb225420c3c0c3127e01ec0c387dd1295061e061893f030e3904494856d128a1274248843f087a07b418685090a26251a0c3c07b093a124400a801f12a6161c3e7895108163872061c187041a064c0cc801f01860f9400a819f031e2dc4214418f841a064c0cc801f093a063c07781870186472424f802104aa08340c98199003e)) (q (ReplayFast.packedGroup 6 0x26d20b7c9bd13821efc03d83af124205bc4cf82c903421fbc1a189bf0e161cc447088f7211225f41f084270d3625dc533839f076105be4de89c10f7e01ec1d78921093e0fcc3fa817f11c223a4461886b101205bc1b583a3132a0b8c3b18205130a0cf4a2581e1057e4802102c3a3132a1d8c1b589c1093e008400a801b092e007c1c1838107ba25dc2ba824121e61aec4be89b907961ab44dd41e1937a0ebc220843f0e4e0cf4542944b0e0e25dc0f0832106360acc1028c5e87470db41b78985150a25da0b7c3d50f7e0ff415782b312fa25dc120816f13290df60e682ed137a0ebc1be87b70fc21fa44df899f0e160ccc39888e910120e8c49082a5058a0afc4bb897d071229a21d7c441087a191c327904d13750e8e0e682ed137a0df43f4899f093e110424b843d07460ebc82690111376080c32786b912fa0abc3528f14875f073417689bd06fa1f844df87e9133e1c2c19987b70c8e1cc4471885b07321a6c4bb809b163626121d1c2ed137a07341be87e1137e0e8c4d983af07320bb44de81cd06fa1f844df870b0fd2267c19987b70c8e1cc44748809088210fc3949029132a0dfc159897701360ec21d7c9bf088210ec34b901313710e8e496851f13790df6490807b0fb2267c16481a1068640e2176c1cd06960bb44df87eb1fc90bb60e68223876e0e620e6c5b3087a259417689bd039a26fc04887b70fe21f944cf89c1065e0ad43ab83d506fa13e420f89bb0d4619440fd846d17223e347da88fd114221244418ff904450df617689bd039a26fc04887f1133e1f944e083d50eae259419787b707460df443a88f70f3e1a8c1ce89ba874725940e689bf05da26f404887f1133e1f944e083d5074626141b58389287a25dc0f2839887470cbc38a838510ee0df20e6c2ed137a248424f80210fd601ec2b789c10f8e267c0d08347039a0e8c12a42ed92ca248401080150e82196c176867913720e644df83af00f61f643df899f138206841f283b3130a07c435743af8f6e1f8432c89c109f2238423e89ba85db0bb4490807b01221f643df89bf133e270439181a107ca2c241838059054a10ba176c96505da267c3f787e9137e270426b88e111ee42244be8921058224840d0915c85db1edc4b283370cb6110421f82b500b20bb44df87230fc227041ea817f11d220241fe84030e0e1e041b58723075e261404d8d0312ee0dbc4ca4403893e125c39e8bed171a342c35189ba875f0dac391836d1a0626520bfc7310e1e05fc4d942ed87e60cdc3a08441087e1dbc26b83bb0fea238c474885b10120ebc4ca87692052100c394898513660e1417641c7887610fc39481c688cb144428f8ada8817191c220843d0de21c8c20584648adf1c6c584830728610ef61df81ed0779143e099850f05fd14561b688cd0266143e43a86c520c505fe21d843f02fd14363928b0888cb110421f8465044a1cf427c8723205913e6220843d083e18f2246d17925823c0223ec8c30d46193223dc43b087e1cb4279409b83ca026a232c96d12d6196c4ee445f88be071434b898c88bf1a5c4b7441f893e005400d8497003e10f451d85f90d69103604887b7088210f434b89d7131240fc323840ba09a0f7a203c021002a006c00f86970b35100e220843f05c24fda1ddc7390e761fd20edc1bd068a076c34b83ba87bf2754324864f13ad0f3e0338c4081371cac04d43b78cd60eda1e5c441087a19121e0c30d063a08ea1dec3c112620ef449743c187820ef428b89c48783272428e89c2877f127421f8497087a141428480bf0b590ef6289850f12650eee4ec89a913ae2bc44c443b7888210ec38e861a868b0d141e5897a868b1a6c1a243b181221edc4de8995130a0de41a943af865e0f3c1b9837c873b19741ccc69713710dfe1e7837307f9064e18a8192869b047c50442ed8e320bb219dc65b0e890ca62ee887c85df0e2458642eb8f8e2e8a165c60f24e90b0e30b91ce80cb0afc03240418082508a15cc05912190826260863a83e70f94a9140918ede02420f5cc37080d070e25b9076838312fc875419f89822fda0cec3990f19064e18682ca831f4ee49d14189971a46820c3c5dd1a0d03a60b180e8827f0e6409f40fb8212528a079c441087a234a048c07b0f9603cc048892301f6062405ac49f004202d207dc091031203cc160892281e7024403d81930186457407d40b5858e093a048c189068e1ce40c9818f01222bfc215831107ca448c38e80f2812306241a38193031e127c01080b5168219a43a786eb01e60f940488a1f0f7903ce34b89da816b063c4e0819303120dac1a38091033a245c0c98189068e024405a8187093a124400d8497039a01dc16380710b4603cc2f486eb0b0e13e41bf864712ee25f44b2898506520baa0cec2c9122d02d603d8af50186064c0c4834700f6063c0e18091054a01641f28739093e127421f8497087a0674805939f0e9e198c375810d0f6216a435c80b5051906760c48347145e064c03d818f03860f942158015003e06740cf83b1014d067e3e88986833b0ba45964189968e06244cf8b410cd21a5c4d44199826a190a0c9c189033201ec0c987d11349064e0cc81890326061c0c789b10676268c0ce89a10a2624aa0ccc193038206640c3801f002a067c05341c18326063c24e843f092e10f40f5831906220f941f183df0382) (q (ReplayFast.packedGroup 6 0x39520cbc189032e062c70b8e530b9209a483d84ad1caa1b640e241c78cbe114a0e2d1211cb1066e0c588eb1c2d062e0c581978dba389a0c5ce3b03131b1472b417f80ee27f20b9c015010e30720b8c10f269d05be16e82df0ffd05b609a84bb02024a7207ac729232d03ce36a8f0e81af3ba40338d5281873de42da8f7a816b1b5402f40a18fbe409204dc65d206502661078404812310d429591ec80cb019407c906680cb4214321404386ba0444010d37d04a900565a78014803f041c5764015802a26cc00f801513662b7402180c3093e125c3f287eb138226fc010806513761ad4351809a80cb197427c40218086030c3f580d6803f11944de4015802a1ca438f8020802b005404c801f002a110421f80b52052265402180c3013202448918781137e1edc24e849100ca1f9c1db87e5133e259405082b501ea261205ac0b509f203cc32e806481e7005404c801e816b00544e08099093e125c4dd86b5003e1a8c02180c3002a026404891230f0226fc032809b8086248421d869b188208344bb82c704e607944cf8f25070a261204cc043093e10ec24b873d0e762fb44dd89c10d4632ca032c015012201942b6850d02fe26da032c9bd0876110480986470e52005402180c30f6e26fc032869b038e25dc4a0809b130a0e441a94091808610ec00d40658086030c24e8491088210fc4df87f3014240a41d84021802a010c21d8021016a32ac00f4021802a19c439e801f8086030c21d89b90d2e26fc39287812246006e64f8caf0dba077a00ac43b087e07b403284f315de11ec37b871f02de0d1400a801f0122006c1a1822f004102461a28317044e03cc010c0b503b626fa00dc16f12420d14162823b0ce2006c04c401f82de0d1400a81bd137e103420383911309006e1a2801b10be03ca00dc921068a05bc16280430186110400d8497087a1ff43fa81971f9201d403888cb02460dac0b689be802b2484162849f0086030c2208021002a007c21e82370ce2081c119940b06864a3404887f482df008400a81f1163a19e402f845f137105b611981bd081903ce4908195002a0b1c1da8a6b2759039e1f283470fce10aa05ac441087a0f7c826822480872d3c02140998cf20f2c33840919f92289c7e1407b855e29a2032c43b087e545202cc33d0ced010e021899f02de26dc490849f092e1f7403d80910ff227043fd83d500b20ad415782b312ca25f44bb80f3039a090454286b5132a2614032875b07460c9c4ad879f02da0ffa02cc16f136e010c4cf87dd00f602443fc87fb0e3627041ea8c370882008400a843f0036007c02c90b10e0e1d543b18781132a14544c280b50a1e0dc41ee8099077902d601080150036007c0b8817307ba02644964091816a010c0b789b7133e1f7403d80910ffa26fc220843b087e039c1db871d0c3608344b290290c8e19740de832f132a26ec1bf81fb286e21e2073c09101af0e644df40b5812202d4021816f136e267c3ee807b0ffa30dc220843f054a0ad4157896512fa0fbc0338c6d0f461c1c38f8add136502d6021816f136e267c3ee807b0ffa26fc02c82b504462592048c0b500b20a9404840b58086267c0b789b70fba01ec3ef89bd066630dc2208021002a10fc00d801f161242c43918727081626e44c288e511c623a442d88091f8225dc05a8995048225f4157870d1f9a0e0c4ad80e707b902d647288e910120db4a3a88cc812305bc4db8043133e1f7403d87df137a110421d843d05c20b8c18383130de201644c28995056a0abc1b6896512fa0ebc7e4903f037a14c411a404382de26dc4908021002a006c00f8043012206241f287e300f602d4171830700b2265421784290dbe062c0ca8c4717ca256c06b83dc83132704048804302de26dc49087c500f61fb44de81c503120c4454b85211259062602189c102de26dc3e2807b0fda26f424f84970312066c4be86bb0d4e0ab4154896512ee0ebc1e58a85137626140ff88e511c2230c47b862d0dca0e4a0cdc043012205bc4db87c500f607143f6819a838b248420e915c8313010c4e0816f136e02440c481c5039b110421e86a10d463f1c4dd41c58f8a01ec3f6849f088210fc24b819b21622fb4632419b92422a6c48e4189808627040b789b70f8a01ec3f684970e66024424f8441087e25f435d86a718ca3c0c63090b100ce355c8bc8189042a0f2c33885fd0e9906264de8921087610f44b2818903fa07e419b830b062e06f42138a970676062c49688470422256a048c091124102d63f18b0900f61c6c3eb89bc808724840218091858202d2021c1cd137e02440f0843f087a010c3d38504808726fc04881e1008625f43f389bd087a11047e489bb0c9e066c10186770919066e0338cf8808726fc04881e10fce0f940b789b71242010c54b891c808726fc04881e10fce05bc4db841d123a07344df809103c21f9c4de816f09220f944db849d087a03147a380b7033626cc2bf804312ca2c142a88985055a3bcc41e81c50066209205ac0b5124107364df809103c21f9c0b781cc83372484164819b22b907860b7849d092e0efc2d389b503c226ec4e089b70b1e248424f84970d6a1a8c7cd85170bae24b40cd8e6e83c30efc4df81cd073a13e20e6cad5136d05fe1df8ad482df073417689bd06fa05bc1998339065a267c4968985013e010c4d980b70a22) (ReplayFast.packedGroup 6 0x11c10a80c5060a0e7c19d91451ab50e7e22d9503030d0c1607b86dd092102ce019819b037a12ac21a8819103a474c7eb888d02de41ac7ed832d279e0124156865101650a9e0288033033606f42558435113e228c7eb888d02de41ac7ed92dd065a012402382a703f202c41ed917b066a0c1436592b28677014412b804f01ee447c0cd41c58956071404a86dd0336474c4418051088e09ac2fe82d7a97e01b20e2c80f111e22840e293b081e310640da82871922201c07890e10456126c90840bd833602f41de82d706761b141cf42d7876e02540cd81bd18aa314416b43b7806a1e6c1db941f1f6a0ac45e98c24877b066c255922b01ee0fec1de827309390ef605e922b1d5e116c255931b030e0ef40808dc728ca117a1fdc0bd24563abc22d84ab263611f40c340bd83360fec15282b908ba0ff46b78ca7093e128c05e8f690d96104c7b340bd81ee01cc944920b1fde431c00b80bd23fd128e65382a505724bdc7b386c524c23da224fc45d07fa35bc1fd819b14a60e7a1fec45d0956116c98d818707fa0fec915845b09564c6c0c3845d093e01cc08080f7099a17c42d984650832076c0d4813d1bd1127e1fd845b09564c6c0c380330336228c8358049042a201a22ec09507f7066c1fd833b24561b7422e80c516710fee25580670dba0fea24ed463223d125e2f1828c81ab13b406a445d8216040422e449184ae09ac0fb806c891b1b54775447d9e8a119223dc2f702364e0a159cd731eea3db41598f7281ab09cc06a446d851e490c9ed4465821604047498c8088bf3d14774445d9b8e05a40364441818a136c95e443f810e008a21ec77f27b60a3ca6840d59066048417b80d48767129401483b2887713b41548a1a885f06d43c994bf1906008a146c14b084a30dc0e6887329ba05143a5828d261618d47e9442b9c76066a214c7ad1df5109e34384c91589107e2979528882708b4403440d80224c42203d1c90b6110169788bb082733204a328d1081fb09fc07e813883371b540cd43d580e6482c9448fef218e132409e801911e5076e039930883873f5c44681db25b9066e0cd80950385066ea81819b00be070c152845b030e2a74206840707aa51dc7a281c3095609ac2099465080a4dec31f889f11462f645eb84d0880b3a443628419080a3b0a209d47704d612ac75f8c33190218fc2ff8dbc87ab51dc12b8f4504d63b3c6198c810d8a0f547644407881a070c22d81870336104c7a1947704ae09ac20f932d080d107e13584ab086a350469f8d3722fe34349b1852f270a2062209cf4328ee377c02780f704ae129422d826b082601cc20385370bbe426489a90550b01104e7678d40881b070c0cd840d08b6061c209819b038644dc20c8f451d421b142028ea48827066c6118c1f03860a94580440d88b6061c69c947704ae01cc9bb91368817049490d440794223202202c687098a41a410a8652880708bc0af43ffa80e49821fecd6f1e86377c6b8936328ca344a1f2cc27119d0f5614493f883c313b482441d1884a074425284ed023a07820e1c3e507aa1b740338d35283e1b1436c86991d0e06c4223868703863a2474143fba6ca35421f3c4df1aa10f9647583d487c30abc1cb43d58dba0f54362819b1d0d0f7e767818687bb1b1477643d58dba0f540cd8e7a87ab066c1ee8e811e860f521eec4ab0b92133445091d308b6540c7a19363030e3a0ca328db085c3006413a82e087ab1a1c1a88e828797042c76542b38f4e1a1c15943bf9222325a159c0351fae223402e82b325b90ef601a8ae1076f228445191d320d601441588048876713240f883b308fd0ed63d291e08767460c21b8617129a11621d8c06106990ebe26282270d0e06aa1d1c5d1030d0e7e71d8f68873b10c45ca4399898e4d721c9c68721950e46084940c87070c8418d815721a50dfe264822686fb132425283458a6e089a1a1c68704210b8e17181b107f201b219ec26f06ba4fba16fc687098a083c16f433b8dba3b9a19bc29303d90cb639a873708b90c4626d815285db131490990ce85c70fdc1fd42e1853a093a16fc4c517da3fcc10642dda56a16c2160c27306c90afe2e48fea8567049413b856a802b005456942a9802a285a11ac015145908ce00a89fa845f005463c40eb802a03aa0b2c01502c9030600a80c0844f00548784225802a2582111c0150ebd084600a9342841f00548f241d5802a0752106c0150945008e00a8022840b04043214203972639aa0fec5cf1c5507ee7eb924c83570f9c129410d8526132403790bd00322ae4343825500723ef41fa81ab05a61da40a8919f021907c600a9183094a132422a84530c22159c2b18a00831318948db4187830e066c0c441ed8e7a181a0f0c58118d6479c841913c83b716449b3418783c2061c71d841303b6061c82381e1830e06243628e1f0db238847a191211c35076e0c381e103b638520f2ce8f14c5078604a818683b71b1471d8e4c830f06240c3819b9bbe4cfa0c3c6dd0336062470881db1c4a129436286d50db238c471781b10c2e21ec7a181871c59076e5ff8bfb00ce1b5469180b30cc22c020e6c537263907165d293668337062425586dd0d8a38c436c81b11516133444f888d1bc21a1c31294611c5a065e3d38aaa83174bfc2f84189802a065c0c581890336390c70b933f23a6228425285651f6e)))) (q (q (ReplayFast.packedGroup 6 0x95c9fe81c48163354c0b180b31dea11dc3628f1110fe170c00786e708a6185c2528e831e0e172405841dd894a07741a6841d186e0ff22e1c4770c66130475c8aa087c300a41f0459b83ea163406b8d5327aa38b206bc0b31dea015c01e80d710fe54222c6c6dd03eb3e740fa8f5d0b1a166c2f180671b0a3bfc131912f26d6206c26d80c50a3a147c08e8cf08b373d7477f80671b0a39742c8c263111116367c88f5d1dfe0d261318c7483eb16347ce81f51dfe4b2475b95631dfe485440e859106923dea2c7c41f237a157a0facf911dfe163c0fa956287c306d406041f59dfe098c2c68f9d03ea361490a8821103220744388fd706923dec2cd8fdb190209dc3be810b21f60d3c1f0434999ba336431984c104262a8423b887f041224e435a8b11002e003c95787a30e96422c338867701ea10041a441f5a1663dec90a8819103a207c446906b1ff6166c64081f50efa042ca74855f0a52497ca43459ba0d6164475b8617006601240238215018a0bdc08d81a08b2341ac7f4458f9dfe1b1c7c88eff1cba098ca13881f21fe041c2c7940d1901163e7cd8f911dfe397413194270b1a163c6c28591144a3ada2c8c02d103a41ac10d94128b1f3e4472e8263284e207483590b323963dea2c6ceff0dae3e622c2c4c100c3018411342bb857642422bed48f199115d60598ee28adf545c151456d974e3c2a151c2a300a10f2e51b8ffd079515ae5dd88bd0f390bc654682f08acf0474862808909ce295c05645638a9a01422a8d48f2ab910f624c907887ab15f421e43af844a0eba086d40702190bbe39d82ee862748141ea40f58e7e03d20d5c4a1035506ce18981b2832712fc0c944ff8a7e4b42209c4ab0825023629f808c88a300a453a42e7804a0b9a208c4a515790b6619382d8881b523ca8643fd88ee11421c3c331101506ce18e81b2863f30f4344430f88263dec25d8d78811b023427f423b861e0c7c11d437b830e39421bac4111de506862069382832b06540d0858486e316f477442f196862aba101c20306e20dd487b8e5c83d306647628d2a83b30bc40ec81e907f9080e1018fdf1cc50dd62e385b91cb50dc62ed8b930b863992195c32b02650dbe1b78371070e0dec52f437194820dc4521436f940627f41b78a0486db0dd41b6454182163b9a298c531055e0ab456c453195ae0ad457545158a2a2e743ec8b7a8a2b1f4c3e887cb16f1143e39f948a8a1b021c17543819e1231d477543798baa17247d6437586f20dd48f5437994b20e0452f437386e62cbc5ba437386e60e141bc8b6a86e72d7c1b98b6289f33b9463a8efc8387070c32d8657153113ce985885d0b4a28ea1c7c7b502650bbe392902c85d74f44077409d89e602741778b6506ea2db2115cb7f0a820bac3e58b8083ab08ac95781d4871313e41c48b6907022dea1c4c38f07122d8a27ccb37169a0e1459f44f387e62d8404e42039f52080a275c07d0bce165453c436d947e29041b68a4289af18e435a44d58236200a153c777054d128e01e934724ca01fa24fc03d2511127640e906b245d03ee3bb80fb07f2049497083968923490c8ad447d97e23c7a12dcfa521663d9207ec59f0bd102c6258825b096200b49cc90611142227c45191d31fae41ac9b1805b00ba48bc05883db042e03f222fc5a508e9117676d9362803f00b400f418b83163fda223c4eb1299096e12d907a837f383422380ff037d111e7068b971f6510ae3b782e4882712b42588d7c819b009417b811b019a4dba1fec22f06450fee297810126fd0ae601b82b8833304bc0cc4307806a0c1a1dec10123890cee09e8170860f52ec92642d7a6c64c5c32142a78b96526211ecac70a0a135410641c3946a195451c419ba5b63c0410f8e7e817b0c1c189823b16cd02ce22d819b017a070c15380b300a209ac36293bd047a0b5c1db86d11e7d08f60cd80bd054e02cc028823d0c2e38eca5f81c4847b116c0cd80bd0dba4ef436a81c304790a9e05e819b08b64ef415380bd0336411c19d81c3076f1b54415433b88560a9e05e819b08b60a9c9de82d78dba070ca8342a7817a066c22d93bd0dba070c0cd8d51284a51da11ece3b1e11070e25582a7017a066c915810b0386185c82386dd05ae066a0e1c4ab2456042c19d845b2636061c0cd91790386451446341c386761b749159179020202f401b845b09564c6c0c3819b005209cc36a86c5047a366468581c31c150cee25582a72456042c0cd8e3b017a1b740cd806d0daa2894a628d54854f02cc153937a860b490c93842b3810e0a9401b802904e60bdc23695670c224d5a0e2c26b04c601b20e1d25f08da128430894f4817b066c22d80bd038a1b746ef8051060a09ac02b86c50db21a6c19d8e7108b602f40e286dd1bbe0144135830500ae0a9c36a84ab0db21a6c02784cd02ce061c19d85b30d8a066c20c83b7101a3f5c0e18fdb056609dc1169070876f116c05e86dd1bbe0144135830500ae0a9c25586d90d36133419d8257006601240238215059a09dc7ed882911222e2a19dc07900da06c43c5847915010c1636e81c5017a066c255843508b6013c028826b060a203c406906b111a228c9b386c5099a13d434888650b1a0cec1db81871c7635d484c8f6e876f03e471d8d75073f3c949e98dec8677352c03694c518810c16028826b009e0714019819b0092) (ReplayFast.packedGroup 6 0x14440f90ff02660fdc082911a80170ee400581c90a62531458741c991760ee2005c5e30772098c028881d20d6208442288191d3a0f8410d88bb1bca14cc298811f0f1610743fc8fe71e9e0d4c7b09225097219f41e3886305d2002c0e44531961e0a74a9388c08773098c02888191fae474c6b68079077212ec5dd85e31bca044c4004523a91e326a288c0872ace0f52201c4031d310c3e9d98819220d07a636e81e8823314f408c85231d3107a600180b10a2207a40338d2b22ba098c028881f21fe0c3c8b78d16861f14f41878e990a6234ac09991a707ee041408b8a0483d302c4001851103d114c608c8523a4da3b840b444038a7a009408b926d080507a603382630a4607a4151452384c615ba288c067007e02c42888d8b04ba3af401282630546206c0928135018a496470045118a22000c05885230a61159e25992168a63019c12e8d3d17822ef42f1912f04c601449b5881909b62234a30811d004a42dc6bc91e718d61e1c3c0813f05961b1c89e87071b12159c9388633127221740d445238162000c89784bb0bc6098c02891d3023a2002288c067000600fc2888d8b0ea23e82288c5e300ce098c028912f103a41ac442851109024dac89c8a788a2340046c344919bda107c792442f898253b21c6d2af08e50d4e343829d21850c3e12e8d3c856f3fec15b40058c0229ea001c6dd000602c4002826300a2206444694611ef1001600280b10006019c219826300a2206488583530a5651bc187889c86a71a349434005807e000c058858d1e9d000e36e803f01620e3428884910a22000c033842f0007098c7ad80051d3a48542958821103a207c422906b11323fec2da855d0266046c587821b007a130c323863308ea13d44088049018a000c0e482e906a6148c0544511833608dc21883e1225e180451a43e18dae3d7a1c6c38d007e02c41f08491892201fc03390911eb63914092826300a2041c82543e1871a00fc05883e109230014217d2151032207444292491fae360c36384bb241a3fd47ca40059eb635b490a852b097620647eb8005241a3fd47b043e1871a00fc0588067098600f47ad92150a56207c7fd85b50aba04cc01282f7023602b49d184750cce197c85543b99ada5214722438d807e1b5c7af83491f2500fe36e803e833f084c0cf42eba45a424211ec5e3023e10740e79049285a06b20e5d45f00a100fe058803f039608f436b8fa10dae485440c888d05d651847be42eba5820bac252858485d74b0426086d7242a207483588191fae339467080291f261a1c1958d87097600b4906816d19f609dc1568dfd024a1ae4022810f010e18e4062928d05d50cae260803d0b3508ce01e82e0815b3d0411980ac85c300a4217423d839600fc05886d71f421b5c960819b242a207417084a50b0a41ac11e42e18dae485440f8ffb10323f5c0cd82371f2614ac17085b50aba04cc20e811b06564b0426086d7053a128ca858530865701e46c3881314550b8636b9215103a41ac0cd823d9fce3df20fac10b115e15720e7c5e30f161fda0e5c03f0162072c03f86d72582397c90a88191fae52148e18d86839702c401f86d71cbe1dc47be40f387860caa02cd4a5004500fe05881cf007e11dc30b908d0b86136c7a6805901561b1c11e40ab88ee4e8c1f08ce680b3485440f86c71ff603ca01fc1f5039e02c4911847703961b1c013823d13221304104887f0b8618cc39f8c391e8200fc109819f218624e49c891470e960164055423da42a207c7fd88191fae3e546c4852b0b6a2eec67d855d1bfe0494a9281328397485440f8ffb1042211413184772746339c8598f410d8e3e5475d852b0b6a086c2ae80270266030408d81af039607242fe82e908ae08ce81080a483eb073c058807f03ea398c2f58ebd0b82032410d89f514664bb4a0541f5a44611dc01381f5132221fc2e186330e7e30e47a0803f0426430c9c8874b0cee2c8496f41f5a42a1b1c40f8ffb1d7639847ca80c9020e520434b89f0839f073c30b915f0162073c90a881f1ff6206430b81f51ef2030c295855d2aed07d644694610161073e0fa80b1039e16347c041cf839e1294567915f09da04742f1866d0cd218343098c6b2032479c29c823d043630ac6178232839f009c131858d1d523de406192150a56208440e881f108a41ac7fd855d0266046c0e780af09b61a5c2ac40af8436204402480c5015d073e10d81cf13e20ba40628d290152247c6f841f5816201fc2e781f50c2e4ef42f385c1151e1a5c170852b27890b863b88f7883eb02c42e7807f04c60e342dd85490bce292413a81f505c2422c0138511022a4d7c14783b90926484c59a84908a2305640f48a20871b02c42e7838d22be13b428845cf86f61636a2f92148a2317f4013807f071a2b3c33686690a2203143b889f11d5114462e091f7019227cc4f489f70436144475488b51b710e367bc91871d690b86170909d11820a741c642e18d0e151c170909c8a8f1a1c84e829d11ce006401c8c152952436a0fac2630d8e3e540fa94271cc107d640f8ffb103239847bf85471f2903ce73094891f2902c60fa80b10b1a03ca2e3c35d1a59166e87394c511820a748d8918f0f4649941b44291a292262a122c24504820a4410640d782d6364a058c58d03ea166c0d880d71aa602c477488eb1d0612c49b28f072282)) (q (ReplayFast.packedGroup 6 0x1b5472544f98526061c3198fd30be239220c5c0b30a4601cc27c90bd093e4bc4930802b1d363d4c0c58f5489f302cc0399176849713e41254547a7aa35d2125c6c5049638ec28844cb8996208a288cd751e4a042c76d804e8497144412584af2635092e2888025262e207c7fd90ff020e17440598549094e092c248cf1b10464c6a125c5d1007a092c149920703c5092e01e8f250d6212447b7843f253e092c44d45318daa3c8a288c6c5016638ec286cf57240a393227cc2b909f1140636a93d51ae513e60598e3b0a9606d4a5f94c9192214043658f55195613e2280cf57196613e670381d489d7481432144dd8daa3dca25ac7b7001512ae2a1912488db047c29b90810bbe13148678784865312941944439897e083a20ac4ab266d077605981dc881312bc6ab41cf895a073a1f8c5bd1edd0f569b6836683bb353425881dc87774e4450343b98daa35ca1b8c0b3069b1b547aa41c983923bb216acc3705a90cae3628ef885f31054204832285d712c494e423d894a269c9c942338efa10d429792f310c6223c455858e8283050408881a883d31a1c5e290fa83bb02cc9b28ef2839f12c46e141c98ada355a0e1cd4f026a372a0d1cbab00a504be23b8d548233171409740b1816603aa055c6c11e01007e21c869e8017002c05880ab095a072400181b100fe16f408c81a30386007c9a3909107da073c0908a18839f179c36a81cf08ee29e20e7d31b1e11007e00f8bdb27aa246c687401f8daa007c23b84ea803f007c78441c38b7a01fc256907b04d238440e18d230a8e53820e1c565113e3f5c67d939909ba06620d1c5bd095a068c0e193a91142073c8e98067007a523c99f8e7b17b600942888dc6839f227c7eb8bdb290a4f9c68741c39c4a133483d86611141068e2de84ad0386068c033931b1dcd068e0f4812f825e354208cc5bd016612b40c381a317b64f547798dc920f6353413480670232246c9ed8e7a803f12b436a801f1aa9070e2568e251c56070c83d41a38166061c03f84ad003e353436285471df1028e25682be8017068c05880ab095a072400182b9036208cc005806701461e2c20e85e30ff2073c824811f094a07741a6942d0a760ec42f940a38f1610742f187f906e241ec12b8a4501460cac912400b839e412438f878b083a178c3fc83bb023e01e4005823d0352140467f828f15461d2c273933123b24abc55d90288467068c05580b10392000c17581b1083a12b415c82f918ae16f42b2907b1142227c13491d31fae3a0402780f7046601e46a8939927e233ea17cc2b905f200f4a4785b7095a159483d88a104d2474c9b182e126e236c217cc0790b6e12b417c84770aca41ec48a88a10d221a4a17cc5b7095a159483d889f114609a47eb906b0daa355462e8c5b22f50bae1758ee72ae61594475825711423a04441811b1f750bae25685b703d2019c2b2907b114229148e9955126c6371a0f4c5b7095a4e3c6a5802d02da41ec9cc8dc709ba29120e1c69920f9068e05880ab0392000c0d881a303c206c420e84ad01663bcc2de937b114241ec8e9825704d24d8c73e85c71b91068e2ba80670166068c7798d4d20fa1a648a041a3a092046605984db095a13b483f8ee281d71b5477b40cf8d8a355a055c1c9000606c405880ab1c52033c3c580eb1dca129462782b922be13b448d81211b96161c0e982a90a6604b407c90c10a72286c8f0819a81d738a40338d4f005a24047898dcb04d2046473f40cf815602c400181b1039201fc7148efd0a56041c98b8819103e3f5c87f94851a9e0bac79685471e0502ae00181c9036202c40f480ab03c23bf2055c41d189e0ae429585b5023603ac0558d4f00f200b40b68dcb010e324c0e18ef108ee32b473f933f10323f5c67d8125034603bc067914709324abc31b8472838703649f890448157046c013852b189e0ae40e18ef1007a130c23b80ab2166339c2388e7f1e0618c431b80ad018209a499f84b90cfa0be417988192126218c904850d047e372c0808936838716d429584350966159ca30867b0cfa223c4498f0323a622e4a26829d00a20064a2e40eb804e313c15c8f0107720f546a78079005a05b46e5808702d24f6c2368c93228e50b430880eb03850f561dc852b189e0ae41ea82331de10f5678084b51e0653141dcce7f04d214c20f4c41d189e3b94033912f11d639fc17b81e90f16178c11e800b15460f543fc8437244907a67728efd09f214ac2da84df04ae471c3b793e08393000c0d880b1039207a41dc806d1dca07141f88e29020a01fc86c8819103e3f5c87f94851a9e1dc4175c2eb1de10fc62f181c507e23bc49118c4f05722874298cf0100a220748358e7f0336180c9338ff687e307140e543b983d20ee21f0c6d51e110ee60e2806d1dfa14ac2da81f48393000c05881c903d20ee2097c12f26010ee60338d4f1c52071409782a2839302c40f480b100ce000c6a784bb038a06c40e485e300da014418791d31b96044c8978800856f14ac2db81f4839302c400181c903d30714ab941c980ce10cc0368efd1a9e14ac3be810b038a12ec02a8819103e0adc43140038dba000a01fcde3299a3d5a005c11f0bc61e2c20e81a90a021fe41f88160800707a4001803f01623d8c1318051103e43fc0058e45039245bc6f241c9816200fc00181e91ec6002c9f38e4504c6) (q (ReplayFast.packedGroup 6 0x1b1401742e188161bd216ac0a9261a0bf48ad86eb092a46b412a42d1810e009c1b3924306c109fe18f81d589d2495206bc02708ee115c2299255076a192a05ac1b5192209bca5f82e11066005c0ea4099822252c2018d147279100be05a80d705a20e8c13f82b90132174498b8107103a207c36c906b21fe1b5416a8d091a0a03248b891a30b26028c0bb832f006200bc1e98b1e85ab09fc15c809908ee4e8c27a93170daa207c87f881d113241ac08386d92216174406491710b26028c84b852702ee0cbc1e984e1263d02662e480a31c7e1b5473980990da2387a051c26b0a1902662e480a31cde11dc9d184fd0a06339c3188637004e523c134907b090a07d436c8e3f1cee4f8c80690b10c860b5408085a10b3e4dfc90487f509b6026422b40a3807a523c29580a303ea387c1708e3e87470b4406b827f030e02cc6618cc707464c5c083881d103e474c83590ff1ff6228436c80c922e2468c2c9937b02ee00c401783d3065e208c58f42d1816a035c13f82d1052613e42e8845e89f342cc27c85010db21b548908e748a031b5473644f98b6e14ac59981f5267e0b5c71d8bf11c25132e71d805e892303240bb8839107620c4835951d01bd0b4606b827f030e4c5c14983a305a11196264829300e2006482842d1903a41ac08382d088bf041c98b834d903a41ac168c81f21fe03248d1938b02ed09fe13f82d0862701cc20c8287235d0b461a69205016601cc18980b300e612b42db852b03ea3cbc13988ed1bee04049b182d110321a6c34790ec869b481405980731d624cfc8e988a10aca0c4e9738f8884ff0ae409cc3ff0625035e05a80d702720d34241827f208e1b5422f8ae1114251948e993631c15117e0168fb10b9214ac0b6939903ea382c06281691e9109fe36a827e877f14d483d427f805a12c42e48ae120f64e64450889f1146031c06591d31fae41ac9b1920d00b601241ed827f187e45ea13fc265042e09fc42788410e5e2fd42ff8c88869b38ec059802d05721b541a6846508be44841df4465880a117e76d8050880b02cc13486d91d650d360cf858f00bd067e1a6819e877f09ac1348e8d1d5a2fc40b68db6871b0404874419f898211dc237819e8623451c188434d898a11dc550863308de140c27e82130d6a24e43d68fbd23c219d215fc277024a0efa09cc0b501ae02cc09c8d7f0b921b546cc8477057e3654256907b208e0b9215fd4651a3a14bc08081f50db2359c6ce811b251504e615c86d5027238ec05985c9069a34ec20982be869b0b9483d84ad1b262f1c36c91011b2d0b96134834c833f11dc880819e827302cc2628e3b0b9204e4297810126c61b64874910b0ede425c17284db17aa36046cd86e724aa084c31994f323c104e62e4858b0166101499f8269103e41ec7fd84850aba1b6409c838d08be519468a445f898a11dc43f846f002e44046478d1e871b519468d41f584d607d2188d243014d07de13981f6856738ec69d40d781ae12c418893d518361724570907b114209ac13491d31c7e387c15982d68623035c188835ba7aa061a188c0d709621b5471d93cd057e017a06bc0b30572035c297831117a234c46bf810126c617445ed8027103e43a46ca8ffb0ede1dcc3be84bf0f321b546ce8d6709b6366420d925508ee1b4422b845323c2124c24a87a50fea1db43a5923306b60e32188c2b901ae14bc0598311030e0e8c0808bdb21d235f43b991211b010c4615c80d70db21b541888bad0b2d0c469b186d9103a41ac5ed84652b1221fa06bc0b301ae34746988d7f0ba24c5c0838027103e3fec36a8d9908ee0c446a2826908be359c3be81531e52379a22fc269022a09bc0bf431197a20acc79883111acd035e05980d7030e345498b8107103e3fec22f84cb2635117e05984f881af117c2a480d706d63494280804e81af152406b8bf11a49035e71d851100ee1b6436a80d7177220146b240d7898215242e480d708ee11bc2488a7881af013c8e988a10aca207c87f8d2f01ae021c08a80c9247e4352288c26917e234da286c1f5090a41ea27ccbf11ab9124688085ec88cb364c8908d9a88bf4f3436a8d1a869b017c9e68d44856f151c726424ba79a0ee20c5c63308be1ada05ac6c5016a092c15b834d0a22062c286933f103e474c7fd88a126f612c42568d5b08ca132a1a6d1370add0ade05a824b05720adc1a6850d262e207c87f810709f2148c1499317103e3fec08385d101661244264931723a6228440f8ffb020e174401e92090c661adc23a931b28b616944118c808a474c5c8e988a1103e3fec08385310ba2208c9bd450d9c6a042c51b8501903e474c7fd88a109964dea1a6c0b30a46058c039850d280649841a642b781663a9474d8e8b0526127c08592091c2a44dc3be85d1056e43a4750852f02a236d205ac6c50169062e98b91d3114202cc0c594571ad5062e9e68500816b062c059824b016a3a6c2c78d6a816b062c12580b5279a35d4752858f9db64cfa05ac4dd016a4cfc40c8fd70db22fc436a8d731eea37ac8908bbb1ed915be02891d311422b8469c418b84961b1415c818b262e207c87f810709f20ae40c580b30ade1b647ac912117e23d4c5ed8de28adf0ae40c593cd262e474c45086d50db23dd4890945b1ed913e62e880b3283a3d5a0c5c18b1c2a393499f91d311421b6472784f90adb) (ReplayFast.packedGroup 6 0x67c99f91d3114206fc2b28d92837f4cfc40c881d20d6129415c819f245e1b6410a84c107ea089c2c2844d0a7a41a40df41db896232a415f9218833b067471d86d51b1a3e9402f84b106a9067671d86d51b1a017c258826920f644841bc418f894a01c629e837e80b3129446e403f805e0164038818f016600fc0ce8f5701d2061a0cec18f007e1b1472685d70dea06749ee8f6f20f62f6c135839e833b03242eb812502a221446f6403fa40a02cc9968f5300e611e42b28915113e221c01f418f9ed2063c0748e46831f02cc9028f50830b047c20c85df03b501c602c80710d8a0ada038c05900e21b1426e4071805e016403886c5090635d42588cb10c8e063c752822d030a3dbc1f883bf0ac906162ef818504d6532479241858962014436c81851eed063e258933f04d21b6483d8f770b660616212811d0309028e20c819c80e31b147b44059805e0ae40518059059e063c0c393bd01d202cc75885d701924cfc134881d103e41ec83590ff0952215c14391a3005601c4092815102ee03e46fb418f80e602cc99688570d8a3e242be85bd20f609a41358eb101e23cba02cc0a3005e01620bec31d29a901660be82b9244608ac02c822b240a1b148b9824d095a17145ed907b04d2063c9e98dc0849b1b547d8422b86ea130c29b93531dae1294a47803d050e480c37a8411041e45540aa8151074e11d42fb830b25da1b1430f81250a6e1294013915f076a070401192331e6a12140c7836905aa02042bf8051049a03dc2ee85a310320b1c7ea822b01be383a1d3c537094a16842bf8f3522bd0dd645b9183005214dc252948f098600f414386f504da104488b820f22aa282c0a88369074a0e9c05c417d8d8a05f47d380591d86460499f417d82fa3b0ca47828704fd05f676b8e690192175ca4782b9267e1b5440e881f1f5641ac87f847722e21b6467393a3042a3ebc31b8503201a0a1c37a82cd024a05441378dab02ed0166014803d050e1bd490281b500b2282a051c02f014605f416783d301660dd21e9d3d507bd05f6051802f02f90cd69ea8e6682fb05f419a8d8e876f433c208433585721b145e886d5002236620bec2b9066a0f4c7a6817d0d8a0edc12b826b094a12fc107853722aa06d40ea845107064f9c645417da30614dc25f85df219e05f21e9cecf0d8a0e8c1db826927aa387a1dbc6d502d639ca1dac4a50a6e12fc8aa84ed22be187479a86e90afe07042d9818f20f50cd619a9047076d0cd63628483005a12c4761933f10323f5c02d8ca907b609a467e906f10360cd410b80c7222105f62ef8537094a12fc208820f046a321c2bf84fd023e1e442d493b5237205f40508ac2874712fc23b846f002311dc25284bf0822083c2298b3b002213fc8f041cf8f4a1fe2051c02f0146073c16743758d8a35fa0e7c0b3039e1b147c441cf839e4ef405986c506aa3ac2177c26904d63a32167c0b30d8a3e12051c02f0145063e134826b1d2d028e15c80a3031e1b146ca418f839e1b145e885bd20f609a41358d45016a359a051c2ef01461b1436a92231f61028e0e780a30d8a1b6401688a5031e39da02ed0b911160a1402e40a3839e0b3c20c811f0b7a028a167c1cf031e0b3c9cd418f8aca16f40c7419d84de0672177c2ef039e0edc36286d11f4e3b0c1aac5bd1fd50cee134826b1d210bbe0e786c51e7e3e9c167c26b2ae1074e23b8354814741ec2668257113e228c7eb906b19523c74051418fa0f6095c451906b113e3f5c654922f04ee08541668aad059d061640e906b10323f5c01689ad241d057e96c91f90ce902e62c381d30a1e44f2051c02d135a4e6202ec0b902bd00be017805d01461b640d894b906c1028e01780a300ba02cc77c84af030a49dc6e4418581663be425780b30a924dec98d88a1030e474c19d804f06ba0dd202ec02f0146017206bc26909a101760598d4d082a02cc01685490b922b8483d88a1113e095c8e98fd7009e4d8c02e837516ee3722051c18501ae0d4c01780a309190616051818481af028c0178d4b005a12c457088a1113e474c7eb805d04ee035a0c2c02f1881035e2a4804f00a24d8c07b854104ae0ed46e340a3805e028c0c28a3d01ad061606b803d21760d82097c4c3007a4d1c9049227028606141d140d7a2f2035c23b807f06c204bc0c740d781ae45e2111c41d21620f2206bc4772746339c31b86310986523c15c83610292140c27e84d90bc2429c06b81eb24860bbc3258222825f152409743a3804e3d042aa850685d7091c0b940a3805e028a097c5d11515028e15c8079025e0bac26080a3176a1b640d886d51aaa18cc10986b50f4e002a051c0a309620f4a051c4b12636152436a8e2f08ee2a841d18e2d0a862a2c0518a7900da16845c743d3a4820b5a175c12f019e4f54a70412f80f20f4c1ea83a305d6354c36c81b10b92178436a812f14f10bae01683610daa102443f8633002e102c08082eb0db2049442a81b0881712c42e49399014641ec062806d04d211ec6d8440988ba37421eac3d3019e1b1422e8dd287a751941b043c39fae225c02e859904ee1afa1dad3f300d90e8e2c583618db2002a197c4b108110c4636a84ca822341441378e33003a004c0dc81bb06be0d5c08d83108133044420c826f06ba02641e18727065d0bf62ff82fd26bd0cbe3c7868b07a90bf624c846e805f))))) (q (q (q (ReplayFast.packedGroup 6 0x292428e881a80cb00bc0758067065e03dc82c804f103a474c83588a1099a019c89c80ce80c31edc075800b005e03ac897806700820ae403284db00da073429b85e3098a433c439814b028215dc030414189a623643d384c522261fcc211871f229213ca036c44500ce416407b818b019d01960758041005e44bc15c806d00c9046626284fd0c6622fa036c873028a178c17687a70296131461d811d092a28ec8a3953e80cb00bc07580411c7244bc0df87810f0e412403685370bc60ae461d811d28ca123c24a90d1237246b48bc806524aa0b2c383406584ea079c1b78a47149227f43f6851b03dd0106075804100ca00bc0a08e2b1e0e019c08c406581d6010403f802f088605040328067094e3544112817a80cb3c2c2578e2b27aa47049c48d51005622845ab91d300ca013a0a0c4e303f9010607584d901d600bc03384b503ba00bc075912f00ce17840e4841d028208ac08d81a9008206b2115cd511a1e0f9c0809058839300bc075822b00ce110c25381b50d8a12fc22181c90f4e1a1c1d782570daa42b41c0422b897e00bc075912f00ce08ac3d38687215a0016221843109020012115c4430d8a07220d2c07326690676383914909ad062e25888851106228c84d880081d70254017405989920a4c01e818b2411010609280c5274d00fe8c184c1094a1a1c0da82270a7614e489e9237247900be02c803f005e3b9c2ba819d0082352c36a83531dd501069ea8e25034a39ec1b086d9036223646e3848d0bbe14dc7dc84fd0f4e0ae421b8041104e474c857846d01d6013a0d2c1a506c106de3c994bf0efe52ba0cec03f07ba016601f8361036e01641be819c83b7129421d41b7807e06dc0dfc0b3065506de01f819d036e3d348bc41b7833a016401f80b306560d8415c83a3007a130c29b935325d6167423a84ed22be3b3c2fa807f074e42420cec059007e00bc0598ef3033a42cc1f040eb81fe01b202cc03f036e06fc059805903b64b2407541db816639f499f91d311422d742b28ef480b301641b041d7894a21fc5508477001e1cfc22990dd0b8506fe0df803f06c106fe01f81bf036d074608f8c86837f45e4059832b05720e8a0dbc03f00f200bc6a8819d06c206fc1f08e8101663bcc62b82b9036d06fe258933f23a622849c481a51c5506de350864708ee2a8431982c30c2e10dc27e8a7d14f617bc31588c5114e182c38487070f5a42ba0d2d33f0db220640d88fd703b5067601f802f2a0d05ee6e680651c5604a453940f180e603c48a240d784ee049425f831f141613f4203403f82f6035c059803f005e06747a881a51ea612b42de907b04d238ec74d41a5852602cc9788187037e03e49d78de2833b00bc01f80d702f6067424f81b7279a15b42eb93cd093e15b40d28481274607441499209017e141c269849f022e2b240098c1683a341ec25686d51ed9069614981d1095a17140d241d19bd203e40df41b7807e035c0bd849f052648240a884c9007a062c2b681bf01f21b546f541a5899a41ec450826923a6013c07c8996833b0a4c24f8e47037e0694082847c82f700fc06b802f057204e40ce82930166075c0bd81b7095a063c7c141b7831e16540e8907a82f7061c05981b70bae05ec24284ad1bea03e4248804f024a20740f1906b2b1105ee0c385d701664e24450907b23a609a402780f902f5075e0c381d702a2150c0f18017005603bc8d180f72595075e1be81b7830e02cc0db81bf8bae0d34027419d807e035c1499209024a42cc15c802f027206fc0ce81d7090a12b436a8e6d0bae063c70480f90921075e85986d509964cfc13491d320f622842de93891cd9067636a819c83a338ec5f8833a833b42cc2ca803d04b612b40ce907b04d2009c21f81b500bd06fe1be82932412054409290b3037e121436a8e6703ae38142eb8490837f1b540cece6703ae15a206bc19d0166035c0df835b1ad506fe06b802f007e06740df93cd04560ee206bc02f007e06740df80b3057207446b58371096202cc64c8c950c8e08b47a985650b7a227c45180d720f508b62ef828d0db23d620e8c03f033a092c017803f033a06fc9e6822d03a209a418841d1896255c40e8422d9c764484258822d04d21b64753422d8daa41ec2ea846a83a312c402888191fae486409291d311421b64266881b1ee216cc06284252329010621b86330a6e177c26090cf0296064c2588ca9243209dc09290c30082440c34284fd0c2906fe0598f51279a1b547b3419d816600fc017819d037e061c0e884a527aa08b413482b2845b175c83d84a9068a104a0e8c0b327aa35ea0dfc02f007e06740df9095005e00fc0ce81bf01660ae40e8822d1142474c99f82b2845b02cc36c85651b02125c6be41d1807e00bc0ce81bf057212940e88e3b01660bbc1d8840483a312c4059805120f61b6440c85b30b7a3f5c654827703da3b3c0e88f8a837f02cc6bd81bf04d238ec75541bf816612c4028907b0db220642de8f871fae076c7c1419d8572067c0ce81bf045a067c25286d50d4234bc1268bc905c9093606485d700a241ec40e881f095a226487f8d930db2366c43981cd024a149407b8176845b0ae40cf819d037e0ae40cf822b8daa132c258933f04d220640b5907b1fae1b642de92191cea4c1473641bf8daa0cd46c6419d8572067c0ce80590daa0ae40cf84cb0572) (ReplayFast.packedGroup 6 0x9bc2ff831d0a5e040449b815a82df10d425e852f02024d8c78b88191fae218c354920c816712f4099810b04ca2cf44108819103a207c84788711fae41ac7fd80b308da120c016920d253a19f43be86c30562510434f939d063a4074a328137058502ce0998b3d103200d421a816f103e3fec40e906b111a3f5c132810b097a483479d93cf0092539c023827b04fa0cb427b84fb0a2e18a410e937f0ac220fc29680b284a30d84a3282ec83a707bc0fd81d3001a0ee20e9c497054a2a7425e81d30d820fa499f802d10323f5c2ff826f241a0cbc13b924d07c2149c15984770872075424a828304a2113c1af850083a704cc0168497054a2a7425e933f0d8220641f48fd7111a1b0c02d83e7024a1b3c159853107c20c3c0e9832e8a6307542f084390c961e948f08500887311dc013845308aa10e493d45258d820fa2141c26f004e046c2298457092a47841af825104a60a0c142801d2a61140623b80271796490c22b41ef83f607bc363822c83df083c28081330236106401681ef03ba12f433e800d049617fc13783450a5e04040b69363048a206440f8fd7243e3cb47fd920d069e0afc90e827704a20f240ea822b0f12454a280c2a5097a042c02788191fae483413e827b103e3fec40e906b104221c4016929d024a1df413582b10d821b0ca2083450ec2043ca77934e899745fc18842b18efa0ef402341fb83f60ac428881c2856314040fd84cb056211ae458845d91d6104a158c647045a1174235854d0e060ac402844cb83f60254125811d097a09a499f881b103203147eb9219024a3a641aa84cb288a109436183ae8a0307ec24085250a0208941728605074514960cd926e83f707ec9118525044a0dec293cb55267d149625284ed187648841a0933f10322ba47eb82c317760c721a0c245068a0c1c15f41fb89fe12942768c3b24420d0401686c1267e0bb41b081fb10310d0691084ed094a30ec08e8027048a0d1409a8fcf018a029c0548f4106822b0c2d985e30ad608aa291c2691035144604a83a28a1b474c99f45018d8213e227fc6c105c913e600683a689e709ac02a44e98d423102271c6c705dd060e13b818289bb1b1c20541c38d8e0d8a002c005038503ce00280f2871f00141c7419b800a066a26cc005290d030e00280c289af001454444d1800a2342266c005293d132e00292ce896300145f344af800a2f8a256c0051f3d12a60028ce0893f00146714499800a2fa224bc00519a904ce00281328923001466d448f800a335a246c00519a512160028cce8907001465e447d800a32ea23dc0051cc111d60028cee88e700146744471800a2efa236c005197111ae0028c2888bf0014603445d800a30b2228c005181511360028cf2888b0014675443f800a337221dc005181910be0028bc0882b00143704413800a3b92208c0051e05102e0028efc881300146264407800a3122202c005189d0fc60028cd087d300147c943e7800a3e5a1f0c0051f210f7e0028f9c87bb001472e43d5800a32721e9c00519410efe0028f4e877300147ad43b5800a3d721d7c0051ec50e9e0028f5e87470014722439f800a35b21c0c00519450de60028f6086eb00147cd4371800a3e521b7c0051f450da60028efe86c700147144361800a37f21adc0051cc50d5e0028e5a86ab00146f24353800a345a1a6c0051bfd0d160028db8867700145f24335800a37ea197c0051bf10cae0028e00863b00146f84311800a372a177c0051e010bb60028f9885cb001472f42dd800a3e8216ac00519bd0b3e0028ce4859700147bf42c3800a3dea15fc0051d510ade0028f7c856700147bc428d800a3bc212dc005197d09360028f808497001474e4245800a3ada116c0051cfd08ae0028ebc844b001470c420f800a3ad20fec0051d7507be0028c2a83bb001461741db800a36220ecc0051a5507360028d84839300146c341bf800a34f20cec0051b05062e0028bbc830f00146bc4181800a362a071c0051a9d02ae00280aa8047094c0718022824f12fc239812708e105ee09081da82d713240a882dd25f1059e094957c82bb1064a7e414584de0d5c719414182aa0a649044119841e1c1a075cc7d0469033e5508c3903ad02ce3bd88b2816318cc109819700150236261824480db46cc2178480800b1b740024065827a05c492f810f06c612643554061957223ca020d27f220d00be08e90b718d6416a002c0eb09b203ac3db800b01d600bc033806100fa1edc0208443057214dc2ee80650d42131443981cd0f4e433c05f806d09b602cc0588481011a0824541936b000a0dac3c5825707b22a04530869d07d229ec191815703b24ba2059c1cd10e602fc29b84c50f4e41548578226811b07149b5406d8082019443985370bba131486787a7039a03ac017806700c202cc03680b109fa4e3415c808d0f0e1e040ce408d8b061fcc3fc8347030101b60e68873017e1e9c2ee806d29561e2c0ab83e30ff101b629b85dd098a433c3d381cd10e60ae40368787023235340c381c502d501b62c187f30ff21d2c0c0406580c203ac0178067065e019426d844520b2221445184cd019e059ca704065808214dc2ee802f01d606fc25f90cf00ce018403e808d00ca0ae463585830f161e1c3c080cf0e0e45e4165806c811b12fc29b84fd278602349da815d0b5101b613a81e7148e)) (q (ReplayFast.packedGroup 6 0x3b401a8005016a38ec7668310815703b401a8095019202ac40d40ed806a110c04a845d045902d604a841081132fc4099403f81da04ca01ac2b9000a022401a8411080a104c95b840b007e4ef201ac00501de001401a93bd256e38ec1b840358192001471d8445016a00d2077ce3b06f1022604480ef0252092a077c0c901de1a1c95b816706a24a8c6d9880f0a1a09120b3c20f07d204c699f91d50dc503be002852303f9022615c8005011210442028413045a03248c3933f051a206440f81d70c66084c7eb90ff081652142e6810703060da40b38177032e0c44092916105c50226002808906f2092c8c393cd077d022600280ef22be1294911860d0c2604c4044881505be461c1224131857e04a6064852281df001495b8371041e4f348c382b28113461c0fe405b9862179a017c027285e09c4a6494bf0f2602f41e0823b0c2248dc2d7924301120b9a002c02d000a00bc02d89ed06c5016e02d8005097a0324583886704f204940948e990621016e002802f097a03bc02d836281df001425e80c9256e2c1c13c840a800b001406484bd01de219c094809504f60d52077c13101de0a9401b821d04da0014064802f097a094c9518b071b66219c406827702522234a0c827b09320cd413f831c84f7001406484bd1d8204c2129c1b5037a12f416a82cf093e2c1c433854d04ee049402795531d32286c47f4131800a12f409884bd000a094c2a180c9160e219c40d8277024a09ac19e813284a7032495b8db307c108760778095208e00b400284bd043a4aa41aa421d84a6015c0779047000a00bc25e821c830703242e68eee81df060c0778095000a12f406483550252219a077c0ef04a7001406484bd1d8103b6137835d26be04542508be104a6004c076421d80ee032401680950772173498b8eef103220741f98fd720d6483487a804480bb01747c740ed84de021c9af8571051e04541ae84a10a8a0a14076934f04a60c84690413181924adc098886683070014064802f097a015c03b821d01de2b3c8af866d1036060c58340ef800a032425e827b04ee03bc01a427ba41a29bc413826923a64c5c10740ef84de00bc02b80770cfa001420785710bda0944524826901dd09462ec85cd07cd087600280c9097a087440d8867035609a40948344843b12f400280c9160e09dc10e8571006b00d4099421d8cfa1b041b08f2107d107ee082903d09e504c6094832e81df083c7908344800b00140178510800b015c0029047005e13fa055d42f0389000e36d8002805f1b1c0b18057000a06f401780ef086602541b48407081219f40169235062250bc05586c10a9900be36380ef005e137c04a916326d6040426581c4805f058c02b80ef03be00140de802f0262191c04a84dd080a101c204854d015606de0db860f297d03be0b18057005e03bc209816300ae00bc002854b0c8e0f541e981bd026609ac2b141f189760f0a0f7c4350acd0196660806483cb0e2c55f41d383da1f32078c55301e1000e15280028387128421e410d983204320d9c1b9252506ae9108c7a83270c2c0d9416f8632064a07dc10901f5056e26381e4826f00a40f8413181de12f404a840b05de01e42ef84d71002220c80040ef8d820e9a06bc67d10c502ae0e28050812314dc1db402f800a00bc25e809100b6102420386170c8e06f4a5f81c50ac5024625e80ab00b709e41318a6e806b09ac40d402f800a411c01a82a5153a001401782a5153a016c06b80910265035e36082ed016714ac2da81f480b70a9454e946500b6024636082cf016a0ada02dc02d036a09b42a484bd02660e3c0d5826b0d824a7453782cf01ae0ada017c05b0a4a460c25284ed24424ef401780b5297a10fc24c80c5026a3f3a017c11d04da4ccc01785870bc64b3482d405b897a3b3c24b82b303aa02d418f813304ee09ac5374035800a411c01a845b097a11fc360867d159e0fa40b7809104a1001600281c3000a07ec1128357097a19f403b933f10323f5c361920d06b609dc02d92ef0265016e99f882110e2423c134810b0efa510434f9285273900160fd81ef01661b04235813109c604dc458802d097a2a74202933f01de20640998fd702361b0c02d81b1024a14c41b48589000904de4588527051904c6458840a816707bc0e980b3097a00b404a83d507a60e0409b8269267e04cc40c910b0832046c2ff8fd706aa1b0c906813100b504de33e83d307aa00b425e810b04ca2cf44108819103a207c84788711fae41ac7fd920d253a1df436182b128821a7c1aa939d203a519409b83b48167074c0f780b30d8209ec10e41318a5e0404098815b126e240c49e82c5203a24d213dc27b0bfe0bf423b82ce84f709bc016811b08320a9454e84bd04d24cfc40c881d22163f5c83586c3241a016c13b827b024a0a0c0ad852f093209f2141c36b054a24dc4b9810105fe12bc258832b10ea0d941c3927884fb14bc26c83610a620caa10ec2a5153a04cc077c10b097a00b494e8125167a20647eb920d22161a8410e810f010e5194077934f0a524894085815b0d4e255210ec02d167a207c7fd881d20d608741588498843b042c25e802d253a049459e88191fae483440f8ffb103a41ac4108871211e099433e82db0efa1b0c15894410d3e0cac1b084b1273a14c480e8137066902ce059811b0a4e096c134933f2216) (q (ReplayFast.packedGroup 6 0x52c01a8021092e059c61a816103e31bbc67641c381ca066408a81c303af0fa416e836103a704043b98766838700b407281150332070c099838f04d613cc087881b1042207440f877d211e41ac7fd801f077a122c19585cb0ab9070e01680210092010c0728115026206640a581c3006b4d8c080881d103e51048358ffb042a011c90e80c5006a08aa0e1c021092e059c0ea8160833f51940104199a242010a0b0c029054a077c20c8273186a046c17b8d2d0ec61e3c91b84f129d5045601094650085043e36983e681cb01245ae804381ca058402182c306d2030e25b8263242a29bc40e906b055a3f9a021c04901ca058408a810f242a20647eb8cfb024a2234a308bbb0976098c537827700420c7434380430266488406182b30a5607d2087c64709760a342038409021d058607280490982045423b8aa108de30e40b083690db602c41ef41618b862a8461c84c108ee11bc1098f3110fe00ac27a8633019e12ec0b0826314de09dc0e94161881608b429585b5267e07c440c411581ca002c08a80e500e9045636982ee81cb039401082a503be01240028115033e0584248848f03320b0c02884b7103229bc40d8fd7111a032c063921921be0f6c0ff911082c3008415281df033e14ac2da802d02da07d409986d117e20c743768344822b0584176813102290666134811482c3039429585b5005a05b40fa813317e2052e1b08131027f38ec1a240e580420a940ef804901ca123424283e1097604fc323819f021e0aca09fce3b02cd039601082a503be012425280e503ae2b3c8af84ed004e047491092c90bfa19a432f82db068209a499f881b1042031446a908f218a178c0e185870ede1a7c2438a6f04ee07b48f886b6821f5184447889523a6205c416810e81cb008415281df0092052c09f80e5087e0bb4567811d026211fc0cc824481cb052c0b080e52129058625d80570e7e0c8418d873909320b3c226816109da04d43a18b13162a144c43340e580420a940ef80e506c22eec08e88270332474c99f805e81cb130425d84a5004204c471d8289044e0d142948027026a2eec4338827018a20c407284ed2a5d0666276915f094a460c308913d0b0e09e455892d4827f04fc024408984d602220a5c021054a077c21285e3186e04fc0a5819905da287409882448333129418783b10265052e0108361026228741a2413fa442008208ace3b0489043e3828050819b2cf47fe855c80db0094066810e809300b408a806d0826485440e906b009221b4125404980da0454209805700f20122087c1b504e250541dd40498d0e485440f8ffb103a41ac131802d0042206c02480c5042a0094a648133027e0ee4085877d05620d54087808724720d9c80f8a12827f485440c888d23a6008408e813f077e12dc8ba88010bbe0ed209fc0ed074e0e04319813f06aa0c3c1da819702331b6c1d7406d822a015c03c802111d601b41168263242a4dac40d8c751032136c28f851d018a0aac7eb811d0152046413a943d1495046601093e720920d149398bbb1522177c122406d822a00b4010806d04ae071408d94c91f7608548fe406d804a045402b8079005a0084028936b10364a1c63a8819103a136c28980c50bfa3f5c446906b29ae48e485094bf009208549c382fb05ea01b424b84a708160a0c19782b3086e2eec26083e124aa0462036c0252472535c08e80a700da11e405d8a7680db021400b84c10a1e01b49c88f41231a38e40a592e2822b008404a86871c76092c098933f09f220649e6888d077e45d494084c5076900d608d81f68043001401a802108f503b690a82210939036644692812142128407640758db6002a010c03500ea0d5c06c802d022a00841b19215103a41ac0cc886d0449066601a8363242a20844388263004e01d41ab802f0c2e04cc085877d288208548ab82e9056a0e6a010c115006a0084262807506ae0364604819f06f61a1c71d928106ee089208ac035005a0b9408a8363242a0884836401f8efa007a08ac021006a0b9489086d306b5008601a807506ae0f742da84bb0a5600b40fa816d0266190c08a8bf106c6098c90a8a6f103209dc7eb868706ba33ec092802081b30e8c26f809526d6098c1b14075806a001423d8075094a0d0c03a80351812066401a82e507ba075c1bd80d9060e0314321802709da47da0ccc25d0c860f7418784bb033204cc359886709da087c06294bd044909760d58075806a015c15184c50a6e09741c1831f00ea0c2c1d18363242a098c40d8819103a4dac446906b0a3a144c91790a1042a0dec319816f04fe1b6c1ad425d806a0c7c1d1836304c609749b5881b0882089218fc0350a210a8e01a805707460f7404a88eb06c6089413182a3036a100c0cc430b806a0e8c172947f012a0d8a182c88f23a60bfe99f82fd9c760892106c53d04190b9e1ec8a0285c714f408b808724da27f488a8a67270609d216fc42d14a221ca16dc50522764312017ca25005d016e083811500fa016c50642ab8772097410742858db60f9a141c3b928fe0fa201ac591006909fe2ee88731466055c1f683e314aa0aac53640458436011213ec5c10b9a0f8213dc5d90a2909e63bf878484a7125434286832486116210ecb4d058e2dea094c685085103be71d824a81db1a0c8a484f5060902ae81e8052806f00dc0cf40358156) (ReplayFast.packedGroup 6 0x41c36381fd0192461c02284c3059501162e69317103a207c83590ff239605dc092909100d60afc0158044818302b403f80c0814b0d8c08385cd00fe032498b881d103e41ac87f91cb014903062e681071a8e032498b881d103e41ac87f91cb02ee02f6aa083be816b04cc2668067026602d420883630826071401385cd00a61dac40c881d103e1b042fe888d20d63fec177815309b6115c23b94e7051902d6131813300a6207c87f8391015b1b1c23d40a5851a55040bb401d821e036c08d83cf003a0bdc0138793297e532413886170c32184405e823b0e0e490c9fa401d879e007420881fd242a086c40e906b1fce0b2c05280b506990296208821b242a20748358fe70596207c7fd8473088a48741b78003029214c4960401d879e1b1c11682690d82014436182ef103206c400e93710621007620282bd0a5e3cb41468477003a030c072402390ae035a00ed3a3004e31f4a47803d023614bc08093631032207c7ea8ffb015a4bac0a08503052a0c8c8a382f905e60294079801d0492008a056d3a319ce009c63e948f0986046c09580ad018204bc7a086370c620bcc1238299212647a48a3934b014e088c26d85bf261d03969d18ce7004e030411f812e81b7039406d810f88161b1c1b840db80ce04cc06d841106f2485440f8ffb0efa11cc222810b021e0d3492f8529221e4ae2087d215103e3fec40e906b0efa11cc222841f054e0ef415885b506de475c0198375095a030c16540db8266042c03386c7057a101420981c500aa1b0406d88188207185c8ab40ed806608ca072c0670266079c62080e5088a11cc20881fd242a086c40e906b0dae3f9c25682cb00061b6c0a4853106dd03960338c4109ba042c02a88190d8e0af420286c101b71b0c17781b100160524a3283110a5e3cb4298828c8187052429840b5898600f409e84a305d605c2057c2f3078901b61378e3280af04148434049820e0812016c0750519008655c822f02ad007e1fb877d072d0016024801f0042001401680570822098c90a80ed1042207440f84ad108a41ac7fd80af026601b41b882b1069a5194001406d8042047403640af800a007c2089215103a41ac07684ad0042046c016801f000a49a4917920f03fa085406282f70c2e0682036c02109da06ac7679223259202bc1a04057800a007c01680490042015c1b8806d0266042c279881d103e41ac7fd82b1069a5194059837480db001400f8473088a008420c811b00da02d41ba9465069a04049b18819103a207c446906b1ff648741b785e1018607f409884ad01aa036416584b726ce2be428b920e81b3009c0ea84bf23c2115422b849309e2490c8dc815f0c6205bc7de40d58f06073a061d363103e3fec40e906b004230d43b780c280db008408d8419000a007c05a837528ca0d3408093632882207440f821520d63fec907921d018a0dbc0fb85e103fa069c0988269024a12b40d1806c816b001400f802d088a00840b685ff069901b623b82ca80af001400f802103563b3c1a68375026a12ec5dd830f0d66209c099821523a6035499f81fc8093007c002804900ae01b405a8eed242a207c7fd8263005a3da43b7802124d2206c75280c5077a00946f6923902d22c8a05ac005003e012402b806d1ed21dbc00f8021000a02d47b794651bda4d8c40e881f20d63fec061c3bd241d02d600f8005005a008465985b50a5605b40fa8ded0bfe3c92036c01f000a0dc41a480b480af007c0108005088a11cc1bc800d082244bc13188eb26d623c440d81fd09b6147425680c5036e00948fb811d02660d3418780ff06ea177c50640498092007c010800506f20034208826326d631d426d90b706e101260028021003e01241bc800d00ea1042024c5e106f20dbc00686db0821010e297810326e900de3ba877d07cd00d630083a70c06092a00fc0430092008402b801f006a01e45ae802d006e067c06180d9242a207440f906b1ff6036c0b0921d0562113423a813300da21b411540dba42a207c7fd881d20d62064446802d0042039418e8101056204cc20e811b01b61122072c0210bc23cda06cc021098a077c2028311051a4d8c40c812901b1030e20580c3056500de0248043003e00d40108b5d005a131423b887f0c663f74104846f28ca0394087814b242a207440f906b1ff6058490e82b108ea00dc09941618db60caa0a5c31103a606c208ac1010ee61d62087c285081500de036829b006d03963438196806f003c00b84d5255d00d600f8043009200d40cf810f02962064087802d054a00dc01081df098a045409480e501b214bc24c414ba67e013c9b1838f0da20d1208ac31d26c6207440f906b1ff6011c90e83bd08560932087c035054a00dc01081df098a125c159812901b2206499f9047041d036601380d92502184c12940e5896e10d4431867b250100d67678020803f010c02b801f00f2039401a810f05de1b6c16e410f81da1b4c0d84035805a00842f088d9006a0bbc1f48361242a040440c881d103e3f5c8358ffb056204cc20e811b035a06a450280c5024a503a01ac02d004203b4205831126c6207440f906b1ff6011c15880c527da04ca00fc0e5033204540eb8049008600b407281c3022a06642628131006a04cc1c7826b09e6043c4108819103a207c847906b1ff6007c158867b25020c7201ac02d0042)))) (q (q (ReplayFast.packedGroup 6 0x112c14883b281df523c12d4061812a007a029c4c9050e064c9018fe3021a01bc00c8060803f052c009c013049604ac71d829d0182014a009c3a3037a004c0a2814b17e203bc00f8354829704ac0a2814b07450516620841302560a7436d8053875e2b4425a401f825603e4029881f21fe20748358821108a03248e5916d077e0ed40a5812b00b20512009c153003e004a0a9c12b003e104c099806907460e0400d8265020a436440e881f20d643fc27384ef23960efc37a9153050e0494854916b075e0ed464b814b81d20de200fc13304b201a426d83a30256041402a8821103e21c47fd814b0772357c1da815306aa4a7c1a7801e82a70e8c1dc825900d2136c2e683fa829704cc12c810500aa207c87f83f7037a139c277814b06aa415c1da8153223214dc09584c7054a0e0400d85b30bb216b41d791c90f4a1c1c8a981bb16dd054e0999057076a14dc09584c7020a0fdc1528381003604948a181750a4208d413a8579219a2b8c57383471d1d052e0958e99275e049459283b48287105c8c94069817a0de403484e8817b02f41da812b028652e41d7414380d2030636d8412817b162c0348075082501a609580c100d203a41d140098012122406f406982860d54060812b00e619f405e813304d603fc883881902963f5409587af258e002448583bf00d24afa05ec0c1025601cc0a183550d42054c1da80bd0772412412f83ae817b14cc25c867d025604049b188191e5a02f490d4153830a001a0a1c0c1025603a40a183a282974b9c1da4143870204ac039806481830de40778051103a41ac41088450256006c71d81390746050c0a293cd0181051e3438694828b092c1d38035043e452a0a1c14306f1004e09580130771050e095801b027203241d140ef84d203ba060d1cb077d001600280c0828300148044135800a11c2098c005085d04be0028280825700141cf4129800a0d4a087c00503b5040e00281d881db00140e640e5800a0722071c005037d036e002818a81b300140c340d7800a060206ac00501c503163d384b4815f1b4c36d82ee80b700140ec819d0b9a016c002819d03b2038c1319427103e3fec87f882110e2041c09993e9003e107c03a8125069e12ac1a940a9822e0b8c502406d800a2fc4036912106a613641a79467039901261a68a53063900be98b881f21fe00ba009c3810746104c1438049094e03a498b8379103e0dfc7fd8529053e0ebc89080130769012608580af0091001e0028006810b0f74074837480271ac40098133024a1192009c6871ff643fc15282b90b761ac46af81770266136c062826f21c201b40a281b3002647bc1d280848063431c26381490bc23fbc0184023800a008a053c0050339021605380a9010a0632040c029020500fe33f8681265d001e00e80230182001c01f801d033a0304040802703b609ac0ec81070b9a1daca1385fd0d82207440f81c920d63fec8e5815301ae061a003c01d0182020401181db06a6067429781d9020e173403b80c9262e060c874881d103e0fcc3b7906b21fe3fec8e5918902ee1e640c381cd024a136c06c8773030203540ea84bf004e062c21786d1000e11dc0df845308ae09a4249849523c21e943b687f50b620ea480b89ea81b306740568132818300740609465039a067429585b5004610bc0fa85ff02650306040801d004603040ed40d58d820722060c19d06a604042978027031610bc06081330832046c36081c90da2001c0df84db04d20fec02a85b30b6a172c40c81cd03023cb40c380d508ee0362003c027018204cc33e81010a5e1b440df826900aa208440c908f108a3f54796818708ee115c2fe869f000e1dbc882834f04de0f22060c67d020214bc360877d04d613cc0e488211032207c8478f2d1ff61a7c0c380c10abd035e23b87a0810300741cf80950047007407186c703b5007600e8023092e0dc404082b314a644a4032832f0566294c33e80c3265a0f82061c53303dd02061b8920501d20d5a011c01d004602040529317103a41ac8e580b581d20b2a040c01d21c6008c23d8081016a133405740b58f560f742da852b0b5602be5d48132810302541d180270092190c29782d71042206440f908f1ff648741ad80b5018604cc37a81d51faa14bc013948f054a0ae40928155248a037c1a7808108360a1c137912d0416056c85880ae818719f43be826b0d82157c34f82e50183136c2fe8468816b0b5c40c8643009219f41ee84b905c102b62798ffd083d029623d8a5306f501a609282ba808b0f741ba8395058500be2e69168804701cc15282b9005e1064011923b027a51940b8835905164a54222843f0432096a011c02f050e06949028023088a0d341ba82cb01e20404a3081fd111e09a49184023850e0694902802302020112011c287034a13649028023008b0c7410c8334804701cc20c86f9042a0a1c0d2826f240a046c022812500d210d40198023103220344558055009603141de8ed10ede16cc61a904504d20912034c143028e481415282b904b603c47de82bf08fe09a4572402f80e6496c1c7932d09b204cc8a29205005e0dd40fe85b5019900be42b8069066a00bc161406989b216d410c80cd057d011603780690936006412a824f069e095c02a88191faa008c0049104805f19f4076401d821e0074052801d018202d4056802f00fe) (q (ReplayFast.packedGroup 6 0x28fc297910501c2290c526830301060b62036c09100c6035c0ad807d02061a1c071806d032e18cc8c380d880db018c06b815b00b601f40818107262e20647ea806d00f20352048c06301ae056c02d807d0206041c98b88191faa01b403a408780fa040c98b88191faa041c02d806301ae056c131806d01a9020603e8103262e20647ea810700ee016c1b5806301ae056c350817f00da12d40628ad1142a0904173407d80fa016c0ad80db02620254088812a80fb005403a405b82b604cc02d809700fa03dc3be806301ae021c040810280b7018c06b84b5002a01f42a4805b024501f60998091020601f40a9812a80fb04cc04881030212056c3be806301ae01f404b808182c24484076407d82660244081810902b6035403e826107ee27f45028275036a246436b8a6714d602040724091810e04ca03ac07501a9021e00a80b301d901e636b80e480c701e409480910206005407685b900c501e60488103002a1edc2a485e5010e03b42dc852b0ee607d4099828f19261ecc04c80d500f2098c5248a93152a059c9ec854e81330244081801501da14ac2dc81f502661edc2a48098812302442e9815b0ee6041c36d90e901aa14bc5f88128812f099c049ce3b01c5024609981090ba61dcc98b90e904d602b4410881f0a5204a443890ff010e03ea047c10f0d82023c0ad80a7002a040c07280950256488c96480d9230e038a047c10f00d31b1c06a404d820e00ba021c6830c8100c6a3e9316802b0054021807900620054a3281290a5e15240039121022a035a021c01500621524003804301aa448406b85cb009a5194094404d8a92001c026815d026501362978549000e38ec06680e2808700c400a80430b66178406b877328ca01340944043802a00c42a4804301ae1dcc2e58069025245fc5a4406983a6035a031c773009b14bc1c64043854a00c400a8549000e036c09887b711b21e9c094804d02661df4021812b242a207440f906b1ff60ac41de803323ae036405880e4809b1edc2a48007083a0dac350811b035248540808125103228547ea83d9248900c60188069002a018c06a403180d200c400a8263009a412419484db26d604aa026c015242a20748358263054a01e403480310bc204cca328ecf023a04a409580ff141a27f413a81b5004a4dac28e804d008e3ccc4f38215005617f40b2915680d3005405340678d86035a018c015014e00c400a8063801a3b3c0954031802a035c00dc6db01a90056018801b002a131c03380630a6e177c84c9353094a1d943d883191f8a00f428490550afe074455840678036019c76b80c080cf005403480070062426404780670825023e00d8015098e01cc89a874702a901a6152801b00ce0462018c01507ae001a00dc01b002a058c54e86c708e5006e0a485e12a72005426380bd000e14dc8dc8093003600c408e8a0e806302dc19f91e88037024c00d84c702920054003932d0062079c13a8067026614dc8dc85e121de54e404891c91192044c00b808f03ca55243c38249046a4d4c2bb80688123001c048836c8127131c0a48015000e4cb40338537237217848779539084607cc8f49135032a1294620409181e602740c880a10af60bc2018c149002a001c05e811f0f1610748249445013e3d1c1e683c704824822011c02316f20ce455b402386620ccc565401b82c602440118a9d028a006a011c031017a008c7a3809109ea05242f09539002a131c9e48073225e0de420983bf16a24852011c0250bc2052426380bd002a3b5c01190ef0f4a14dc8dc8503012200c4269953918fa024c38380f50e5a019c1bc84130d9a54841d3409398fa131c05e80151dae008c29b91b90292140c01e80310bc254e4ab380970126511421191e8812302f401881490bc254e4263802900c643bc8c187a5017631f404840bb89a602ec82a83150072155a018c0bd0292178400a803102d103ae8c884ac806300a4a9c84c7000e14dc8c184a5006213f4075416982921784a9c806901e2019a05ec5e102924ca4031c015000d00c69839378802b42ec01c803b0032003c00b92f10292131c00a8493233a30648d58031053609d426a91e8806342ec00c91ab053a519497884c704e207a200ac4c7044e128400a80bd217600ec01e8019001e4bc401881df080a018ca349033053a492a031c53f094205a2018c16d0a7e128400a80bd217600f400c800f00c600c424b83f1056646440b483e880c714fc250946506760c7424c919102d20d82018d0bb00564d8c40e906b27824d8c40f8ffb0a7e128400a80bd21760064007814902de00c4031817102d2487423a4171a43a11320b4d1e108b2115492181690bf5018e2f092fc806302f485d803b007a12a4a3482cf20661b6c92582dd00c600c20b7d0bb007200f428440bd82da42ec01c803b007a4bc40b785290a86019c1aa841300360e041df83b9242a464408080bd103e0e9c26d8ffb0ab6157c2d9876f0ee60ebc85381ea82df236c97880c180ce03041d7416da17600e401e92f12132019c0b6905500d105b684c85df0a6e42ec01c803d0292129428490550dde074447c857e82d318e4317847e82cf1c6c3c7415f93de0fac53241558f6205540af4161a84e3ff4a40415f87de01ba0adc549000d054e08485cd0e25052e09d9488828b0a940334137826e13248c184e5088e) (ReplayFast.packedGroup 6 0xb1c7194043821a002201fc00900d20292011c0090076080c2f48647054a0ae400386a109920a4c0f68063004649cc02e803f26b2010a01fc0090076001c149802300ba17a410182a5057207b4264806324e600fc35080c9018e117c228835706b61dcc5ad8b7b028207e40ff8b2b0cca2e6a021cab3156e2ad40218acc80bb002426481670eba01f2021c3d1070a1f4c03b403f864a032c0688ab7064e2ad2011c009054a0ae4003829303da1324031803b040617a43238043007e0c940688022808714545be81f1268a1d7428383090f1e1c94561403f8012001c14986a10076080c2f482a507ce0d6c1ef84150a560324467884d007e13443bc84e10276156201fc2a515962de45ac85af07a221a4594403b80120a9415c87b7001e019c03680070bce1a84264829303da018c0378075010600fc323803b201a449c3d48fbd00ba0c943a5807b0ffa142c80f8797158e1c242688b7916b20f440fc83e5082900ee004822900760a5a01fc00900da001c1498083010201d4099800f00ce01bc15282b903da132403185e7007e16bc80d8043058a0b2404382072005021e031805d08020d2c1c4901f0f2e1bbc53f40438012019c03680070102003c021403f801201b4003808100ea019c15282b9052607b42648063001e01bc04586872006095c04380830bce022401f8ac11b7644b409288cb201a01343fe8f35203e2c74240846711aa2b1c10f82d1044a03dc055408b80120a4c0f682a505720b3480681b9105d021e004806d000e0a4c03a806701160b3407380868117002403a8081287a019c03680070266003c03784c90bce0fd43d480e70a320dcc044c00900ea01b41218257007e00f40468173094d00fe040806d000e019c007803e810f002446080068107002426488de810301b471d800680fb1a1435d407b8012132446f86330e9619cc87987fc80ef105446788d7109a2024097830100f501d60368bf1000d010ea0190c7008501361f4804d05c901be13e83570b6a0f72036c06703560182034c0b50011019e0048073027a1094905801d0226178c0d4405b80b60022031c009061a0c640a68a6280b703a425640438012010c14984c900b60a9415c805d0842019c12b803f80121a8403180511032207c4468ffb007e091410782bf28de00cc25984610cf6062201fc88d043e085c17283e905aa127c17682b7020e052ca40946f006612cc23093670ef2133c01f406780120a4c166821500c70224028881d20d63f9c15b9339057d017600488cb14c5010e004831711ce010c958405b801203bc5298337088900ae0778a53088900860a8806f0526057a00dc10904d62b7c32b876a802f0024007801502a2288a007c0090a860544263801500b6008400b800f005600f401c92a101ee0074149816b00de13d4284905500ba11fc00d80670b3e1e9c0f88b5320060b1c312866300c5019e35d86b7092a197c22c405d8012016c0108039007a00542a1801d02d614242638151052601bc82a84f5002e4a8407b803b00560064007805d08a6115c24a86bb236e325c07e8625013607c412782c700c7013c40c881d111a41ac031846306f5018e13d91cb04990176004805b003a150c253837e80b74ebc004404182a2131c927402180120e6414980068037002401e8478801301040958009002a040c02d80a7012a035490a881f21fe0084094801b01f2177476380d68043008461880088037006c004808f098a016c05385370b5a169c05f8021024201040958015012a035403b81030252055c07c83ed07c627fc1578a048043002404780410256025406a8263002a01dc00d810300b6029c29b84c5026604141fb80a905be281452182270ae609d42d68025036a008200dc009011e1e9c06b80410256025400d40418012023c02d8b5d014d002602080090256003403a400980c6043c0348063021e0174099806d00ce016c05384a50082178c993812900c6043c07f84f310323f5407684b90cfa2d2c0048125258e036421280db026204742f184a50b02160c4a18949034e0ff43c3851b0c46253a036c05b09da029a02ec05b014e01040f0805b014e010409880a300c6043c076867d0252030c06c80d700b6029c91186c901c9010602d80a700da0354020813300fa0174094407d808204cc069807c8083018c0878077020603b425c808102520564299812d120e19f4020408180b6029c081810500ee20d408b808b0192279a03ec077020603b402d80a70252056409680f9024227e2036c0630d8e043a031c06301ae006c049806d0e92039203cc269252e4cfa036c26901da016c05380950256033c0e580d880c7016c05380db0262018c07280790bc601f406a9215103a2214800812b094a01b450e80e280fb38ec02d80a700c6039404a812b094a01e4071806d84d2016c05386fb00d901e603180e500b6029c03c80d5012a04ac252807d01c609a437d821f0c06036442184c1035e1a1c14483f5041a051a03ece3b01a901e6081806301ca51f490a406d8b0a0362031c4b501da016c05380630206003409580cf01b201b437680e280db016c05380630206003409585e301b604c450e4063a79a1dc406c405b810e020403e8103262e20647ea810700ee016c03180d702b61a8409a868701221e9c03681bd072609c475182f70252293c1a783a1075a))) (q (ReplayFast.packedGroup 6 0x2002c017008a116c002801d0092006c00f915f25920194819805c803b005c00e8005259200cc01f86c1005500ce36380ea800b001c00b8001000a2bda00bc015006600ec0038005002e072c1f04017802a016c099810b00aa20644468003002d00ee019845b277a005400d80410b1a0ed2019c0150066004c2c6824480674cfc40c881d111a41ac7f48017802a518401e4001807600cc00092690449000600d801f00760004964919105c9000601980450076098c00d801f004e10ec604835700a2495c40c881d103e0b94446906b1ff6185c003825328c2011c1ee8017009e190c90e83bd05620d6c3b781330002325c0a1939080d3041c159400981de0022000c001018900b6000802c80cf470c0044065831e0022005c0010015018e00080ae80c300040cd405d884e002202dd4c500110166859800880af31f400440538012000460a404fa26a0022026d09d0011012e84880088093431c0044045800201fa01cc0390011010e264800880830004209403f8002104201ec00106d100ee0008362806f0a84004402b80020bba014c00104e9008e000828c8043000411b4013800208b2008c06b0011003e2618008801b00f40044005a84a0022000c009002200340008015001e0dd4003843f000a0cd403982a505720a1c90280f105860914019801304de04cc8b3881d20d61b0c1ef84250bc600841694013801200340008015050e003c1ba80730d86408c1ef4011801a000400a800f06ea1b04176400f801200ac000c009004600041bd8095003e003c859803a801f00240008095003e008c1bd800d07ba03bc15282b9000e004400084ff08f50006004802301de003401b800f010a00fc04a801f050e0024003803d019203e4027881f21fe03a415282b9241204940bb85d906de00040fe874900b611dc0934001801203e4027881d20d620647ea91a3000206d413680dc801f002404a8013006e008c00680290586003c1be82b2801f002400682c3052603e4027881f1ff603bc15282b923be1734126930f004e003c64b84db08fe0802014c009019202540098293006e03e4027881f21fe42cc9048125005e05dc0ba85b307e600a413e8251009a020c3d3874926a2449c160820e8053002401b80f9009e207c87f80c90526482409281770bb216cc04a801321662084847802301de0a9415c8029008201140138042808b003417687490489010e25285370422437433d823c808300341348245224208aa014c009094a03e4027881f21fe03240ba83f302ee16cc149881d20d620647ea8821211e0a9415c8029026e460c43d91a322e218440008215227a037c245823d04ae0b3201bc00901d2008c0068005066a0d3418e805906c21d2409f402380120a9415c800508b6025400f80370932190c01193cb230e0cbc1d98344806f002422d8041014a010417f8009012a007c020800d07ba44841ad881f1ff648741be8356801f0024013829301063f4c64b862f092a094c92181c6801b002401b8033001a010c0078bdb229a0c140524037801a010c0078bdb06f500360048043008a00dc16580ef001a001c15282b9159e457c23f860d0c2644f480c85e30d86093201bc009008a003c01980c3229a19f4447844523a603c40fe9167006e04ca006c009001a010c00782a505720efc061867d02720de2021c009240a010c0078bdb08f6025400f80070d82488c17240438012025400990b3001e2f6c01dc2e50e920bf2007c0090b16001404a835500760c7401e80430c8603a42e080c9069a0a4c85981e306c204940be800f21ae07ec0998e3b04de0d1411c8269043e2a92021c009000a00ec902831c8077002401d8005054a0ae40f787710cfa190c09c834c8077001404a83550b1614a401d8043063a1dc43218045069a40642f186c306550116004802b80e600aa021c009000a02541aa803b094a14a41bf8009000a0d3407484ea808303e463b4021801201cc010403b89b20f84299832e806f0c4c004402b800a014a011c009000a0122010c215046208a4025909322c9003e18692c2800b0024002800f027a0182007c0051d32003c00ec01f00374694004400f801200ac099803b002a01cc032844d11da008a002c009001e04f490588bb0009003e0d5803b0036003c101401b801200ac099801d0076010c074802107ce0b741b781f500360a4c295824d23760f7a010c03b005600843ca802b026600ec00e804307f200dc266826b09e6208440f887121fe015c0bc834f024a12ac2f4821c80430104004803b0b66080c26380208083002401d8045008217a2022c03b005604cc01b8b4880870d6c36982e480572fc400493d3000d008e24b843f0796077200ec009054a0ae400e83ff000e0024443801d8012008c00e80a5001e01143b8803e803b002400e93a308ee018200ec009050e00240078f410986008c015801d054a0ae403192090a0e47640a78fbd00ba18dc2a880670dfa1bbc01d879100864eea02ec009004600ac15282b90986018c904814f1f7a1c04377801d19ce11dc02e840d0c41019e01d800f0bd655d202ec6ef003a00ec00785eb0ce61d3c1a382cd2aea010e37e86ef0f220eac3dc40238012003c14984c9003a00ec01184950d7621845514023801201c400ec00f0012008c00e402b80560022011c0090046230401d88610086) (q (ReplayFast.packedGroup 4 0x1440882be800b000c0008005000e4b2400b4007804a000c000800b06f60114011847d000a002400382b300d2010c0c19163005e0fdc00f81250266185c029801105ee00dc00c80392a95002e0018001002a00b2001c0030016004a001c01b0016007c00a80028017001402c9223000d001600580050002003415b8023056600c41bd400d801600140068045009a001a002c005001e004e00d8040801f0004002802322be17f4004800f00260112007c005001e00aa009c01d00c201e4009400f8002008c3608067007d001600290950002005c002c00f000a502490a400f800a058c022804b024a003c000800904424b6c254801b003e48540d5817b103e23fc09990ff01924292002c021000a0004004801b004e0184110801d074d009e010800504420b92010c00108fe2b3c00bc01b077d0016131800480170054031800a800b00040048005002e1b5c172805f003b003c27684a5023a0aa4013805722be00348c1817b143a18442f1886f0171005e36b801b074d00160de8021000a009c2408a31008a047400b926b074d005e01381bd073900160de80050bfa457c01a4005837a008402b8005090210c458c4005804200145148063008a005400540058002002401481c1000500060029471002e472c0004005800a004c99f8017236a) (ReplayFast.packedGroup 0 0xb00060004011837b0192)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37662 : (runProg 6 (evenMask 217) (s37662,get4 s37662 0) p37662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 49] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 49] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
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
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [24, 58] 1 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5951 := (m.poolC false [63] [24, 58] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6287 := (m.poolC false [12, 54] [58] 0 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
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
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h4 h6 h8 h36 h38 h44 h54 h56 h68 h74 h85 h104 h108 h118
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u6 (R u4 (R u1 Z36 1) 4) 6)
  have u70 := (R u6 Z247 6)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s37662 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3319,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z964 91),(R Z4755 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1630,Z6308,Z1630,Z1630⟩,⟨(R u54 Z2553 54),(R Z7376 u104 104),(R u54 Z2553 54),(R u54 Z2553 54)⟩⟩,⟨⟨Z406,Z3632,Z406,Z406⟩,⟨Z1173,(R (R Z4866 u8 8) u36 36),Z1173,Z1173⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),Z6514,(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨(R u54 (R u37 Z2708 37) 54),Z7506,(R u54 (R u37 Z2708 37) 54),(R u54 (R u37 Z2708 37) 54)⟩⟩,⟨⟨(R u6 Z680 6),Z3886,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u27 Z1364 27),Z5171,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2211,Z6682,Z2211,Z2211⟩,⟨(R u121 Z2942 121),(R Z7663 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z806,Z4416,Z806,Z806⟩,⟨Z1511,Z5751,Z1511,Z1511⟩,⟨Z2377,Z7144,Z2377,Z2377⟩,⟨Z3187,(R Z7775 u104 104),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3378,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z1008 4),(R Z4777 u8 8),(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨Z1650,Z6362,Z1650,Z1650⟩,⟨(R Z2592 u118 118),Z7410,(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨(R u74 Z504 74),Z3690,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1194,(R Z4903 u8 8),Z1194,Z1194⟩,⟨(R u101 Z1901 101),(R Z6539 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2806,Z7526,Z2806,Z2806⟩⟩,⟨⟨(R u74 Z716 74),(R Z4032 u8 8),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u91 Z1392 91),Z5383,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2242 44),Z7068,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2976 121),Z7692,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z823,Z4520,Z823,Z823⟩,⟨Z1529,Z5854,Z1529,Z1529⟩,⟨Z2415,Z7295,Z2415,Z2415⟩,⟨Z3236,(R Z7814 u104 104),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3483,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1070 85),(R Z4801 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6450,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2644,Z7443,Z2644,Z2644⟩⟩,⟨⟨(R u91 Z558 91),Z3776,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1235,Z5021,Z1235,Z1235⟩,⟨(R u101 Z1996 101),Z6582,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u56 (R u54 Z2860 54) 56),Z7553,(R u56 (R u54 Z2860 54) 56),(R u56 (R u54 Z2860 54) 56)⟩⟩,⟨⟨Z754,(R Z4152 u36 36),Z754,Z754⟩,⟨(R u91 Z1424 91),Z5462,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2316 101),Z7090,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3052,Z7722,Z3052,Z3052⟩⟩,⟨⟨Z894,(R Z4588 u36 36),Z894,Z894⟩,⟨Z1546,(R Z6140 u104 104),Z1546,Z1546⟩,⟨(R u44 Z2442 44),Z7318,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3270⟩⟩,⟨⟨⟨Z331,Z3572,Z331,Z331⟩,⟨(R u54 Z1110 54),(R (R Z4839 u8 8) u36 36),(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R Z1788 u36 36),Z6485,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2677,(R Z7466 u104 104),Z2677,Z2677⟩⟩,⟨⟨(R Z642 u5 5),Z3858,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5090,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2129 44),(R Z6614 u104 104),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u56 Z2884 56),Z7642,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z776,Z4271,Z776,Z776⟩,⟨Z1483,Z5596,Z1483,Z1483⟩,⟨(R Z2355 u38 38),Z7122,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3137 121),(R Z7746 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z924,Z4724,Z924,Z924⟩,⟨(R u91 Z1584 91),Z6258,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2471,Z7352,Z2471,Z2471⟩,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3339,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z973 91),(R Z4759 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1635,(R Z6318 u104 104),Z1635,Z1635⟩,⟨(R u54 Z2560 54),Z7388,(R u54 Z2560 54),(R u54 Z2560 54)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3639,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u85 Z1178 85),(R Z4875 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1882 37),Z6527,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7511,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z687,(R Z3988 u8 8),Z687,Z687⟩,⟨(R u91 Z1379 91),Z5214,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2220 u108 108),Z6695,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2946,Z7674,Z2946,Z2946⟩⟩,⟨⟨Z810,Z4448,Z810,Z810⟩,⟨Z1515,(R Z5765 u36 36),Z1515,Z1515⟩,⟨Z2381,(R Z7150 u104 104),Z2381,Z2381⟩,⟨Z3197,Z7789,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3385,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1022,(R Z4784 u8 8),Z1022,Z1022⟩,⟨Z1654,(R Z6369 u104 104),Z1654,Z1654⟩,⟨Z2606,(R Z7426 u104 104),Z2606,Z2606⟩⟩,⟨⟨(R u74 Z508 74),Z3729,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u56 Z1205 56),Z4946,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1958,Z6550,Z1958,Z1958⟩,⟨Z2819,(R Z7531 u104 104),Z2819,Z2819⟩⟩,⟨⟨Z726,Z4052,Z726,Z726⟩,⟨(R u27 Z1396 27),Z5400,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2276,Z7073,Z2276,Z2276⟩,⟨(R u121 Z2980 121),(R Z7697 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z827,Z4532,Z827,Z827⟩,⟨Z1534,Z5951,Z1534,Z1534⟩,⟨Z2430,(R Z7299 u104 104),Z2430,Z2430⟩,⟨Z3246,Z7836,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R (R (R u4 (R Z164 u2 2) 4) u8 8) u36 36),Z3510,(R (R (R u4 (R Z164 u2 2) 4) u8 8) u36 36),(R (R (R u4 (R Z164 u2 2) 4) u8 8) u36 36)⟩,⟨(R u85 Z1083 85),(R Z4806 u8 8),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R (R Z1737 u2 2) u38 38),(R Z6461 u104 104),(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨(R u56 Z2648 56),Z7448,(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R u44 (R u4 Z583 4) 44),Z3816,(R u44 (R u4 Z583 4) 44),(R u44 (R u4 Z583 4) 44)⟩,⟨Z1244,Z5033,Z1244,Z1244⟩,⟨(R u101 Z2000 101),Z6596,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u56 Z2864 56),Z7559,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z759,Z4163,Z759,Z759⟩,⟨(R u91 Z1428 91),Z5487,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2329,Z7107,Z2329,Z2329⟩,⟨Z3093,Z7728,Z3093,Z3093⟩⟩,⟨⟨(R Z904 u2 2),Z4624,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨Z1550,Z6154,Z1550,Z1550⟩,⟨(R u44 Z2446 44),Z7334,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3274⟩⟩,⟨⟨⟨(R Z347 u69 69),Z3579,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u54 (R u6 Z1114 6) 54),(R Z4847 u8 8),(R u54 (R u6 Z1114 6) 54),(R u54 (R u6 Z1114 6) 54)⟩,⟨Z1800,Z6490,Z1800,Z1800⟩,⟨Z2687,Z7477,Z2687,Z2687⟩⟩,⟨⟨Z656,Z3864,Z656,Z656⟩,⟨Z1307,Z5100,Z1307,Z1307⟩,⟨(R u74 Z2152 74),(R Z6622 u104 104),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2930 121),Z7647,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z783,Z4292,Z783,Z783⟩,⟨Z1496,Z5636,Z1496,Z1496⟩,⟨Z2365,Z7127,Z2365,Z2365⟩,⟨(R u121 Z3144 121),Z7757,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z929,(R Z4735 u8 8),Z929,Z929⟩,⟨(R u91 Z1591 91),(R Z6264 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2485 u104 104),Z7357,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z982 91),(R Z4765 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1642,Z6328,Z1642,Z1642⟩,⟨Z2577,Z7399,Z2577,Z2577⟩⟩,⟨⟨(R u74 Z488 74),Z3645,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1183,(R Z4886 u8 8),Z1183,Z1183⟩,⟨(R u101 Z1890 101),Z6531,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 (R u54 Z2757 54) 56),Z7516,(R u56 (R u54 Z2757 54) 56),(R u56 (R u54 Z2757 54) 56)⟩⟩,⟨⟨Z700,(R Z4007 u8 8),Z700,Z700⟩,⟨(R u91 Z1383 91),(R Z5270 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2226 44),Z7057,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2950 57),Z7680,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z814,Z4471,Z814,Z814⟩,⟨Z1519,(R Z5780 u36 36),Z1519,Z1519⟩,⟨Z2389,Z7162,Z2389,Z2389⟩,⟨(R Z3206 u118 118),(R Z7803 u104 104),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3443,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1033,(R (R Z4789 u8 8) u36 36),Z1033,Z1033⟩,⟨Z1658,Z6382,Z1658,Z1658⟩,⟨Z2623,Z7432,Z2623,Z2623⟩⟩,⟨⟨(R u27 Z518 27),Z3749,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u56 Z1214 56),Z4963,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u37 Z1962 37),Z6563,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2847,Z7537,Z2847,Z2847⟩⟩,⟨⟨Z735,Z4092,Z735,Z735⟩,⟨(R u27 Z1400 27),Z5409,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2290 37),Z7080,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7704,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z852 u21 21),Z4552,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1538,Z6116,Z1538,Z1538⟩,⟨Z2434,Z7308,Z2434,Z2434⟩,⟨Z3259,Z7844,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),Z3540,(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4814 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1759,Z6469,Z1759,Z1759⟩,⟨(R u56 Z2654 56),(R Z7453 u104 104),(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3828,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R Z1251 u120 120),Z5065,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u57 Z2070 57),(R Z6606 u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u56 Z2869 56),Z7566,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z765,Z4180,Z765,Z765⟩,⟨(R Z1469 u21 21),(R Z5543 u36 36),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2341,Z7112,Z2341,Z2341⟩,⟨(R Z3102 u108 108),Z7735,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z910,Z4668,Z910,Z910⟩,⟨(R u27 Z1558 27),Z6164,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2450,Z7339,Z2450,Z2450⟩,(R u56 Z3278 56)⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3603,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1126 85),(R Z4857 u8 8),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1813,Z6496,Z1813,Z1813⟩,⟨(R Z2694 u120 120),Z7482,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R Z668 u69 69),Z3874,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1344,Z5116,Z1344,Z1344⟩,⟨(R u74 Z2163 74),(R Z6627 u104 104),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2934 121),(R Z7652 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z793,Z4320,Z793,Z793⟩,⟨Z1503,Z5675,Z1503,Z1503⟩,⟨Z2369,Z7132,Z2369,Z2369⟩,⟨(R u54 Z3166 54),Z7762,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z933,(R (R Z4741 u8 8) u36 36),Z933,Z933⟩,⟨(R u91 Z1598 91),Z6285,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 Z2506 57),(R Z7362 u104 104),(R u57 Z2506 57),(R u57 Z2506 57)⟩,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3372,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z995 4),(R Z4769 u8 8),(R u4 Z995 4),(R u4 Z995 4)⟩,⟨Z1646,Z6342,Z1646,Z1646⟩,⟨Z2587,(R Z7403 u104 104),Z2587,Z2587⟩⟩,⟨⟨(R u74 Z497 74),Z3663,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u85 Z1188 85),(R Z4891 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1895 101),Z6535,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 (R u54 Z2766 54) 56),Z7521,(R u56 (R u54 Z2766 54) 56),(R u56 (R u54 Z2766 54) 56)⟩⟩,⟨⟨Z707,(R Z4016 u8 8),Z707,Z707⟩,⟨(R u91 Z1388 91),(R Z5376 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2233 44),Z7062,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2956 57),Z7687,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z819,Z4488,Z819,Z819⟩,⟨Z1525,Z5820,Z1525,Z1525⟩,⟨Z2403,Z7168,Z2403,Z2403⟩,⟨(R Z3210 u118 118),(R Z7808 u104 104),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3470,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1039 u68 68),(R Z4796 u8 8),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6388,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2632,(R Z7436 u104 104),Z2632,Z2632⟩⟩,⟨⟨(R u91 Z550 91),Z3754,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1229,(R Z5013 u36 36),Z1229,Z1229⟩,⟨(R u37 Z1972 37),(R Z6569 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2855 u120 120),(R Z7542 u104 104),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z747,Z4139,Z747,Z747⟩,⟨(R u27 Z1404 27),Z5441,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2307 101),Z7085,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7710 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4568 u36 36),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1542,Z6128,Z1542,Z1542⟩,⟨Z2438,(R Z7312 u104 104),Z2438,Z2438⟩,Z3265⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z3563,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1106,(R Z4826 u8 8),Z1106,Z1106⟩,⟨Z1763,Z6474,Z1763,Z1763⟩,⟨Z2662,Z7460,Z2662,Z2662⟩⟩,⟨⟨Z622,Z3835,Z622,Z622⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5077,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2112,(R Z6610 u104 104),Z2112,Z2112⟩,⟨(R u56 (R u54 Z2873 54) 56),Z7637,(R u56 (R u54 Z2873 54) 56),(R u56 (R u54 Z2873 54) 56)⟩⟩,⟨⟨Z772,Z4212,Z772,Z772⟩,⟨Z1476,Z5569,Z1476,Z1476⟩,⟨(R Z2350 u38 38),Z7117,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3112 57),Z7740,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z918,Z4688,Z918,Z918⟩,⟨(R u27 Z1566 27),Z6239,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u44 Z2454 44),(R Z7345 u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩,(R u56 Z3282 56)⟩⟩,⟨⟨⟨(R (R (R Z402 u68 68) u70 70) u104 104),Z3616,(R (R (R Z402 u68 68) u70 70) u104 104),(R (R (R Z402 u68 68) u70 70) u104 104)⟩,⟨Z1158,(R (R Z4861 u8 8) u36 36),Z1158,Z1158⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R Z6503 u104 104),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨(R Z2699 u120 120),Z7501,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u6 Z673 6),Z3881,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R u74 Z1352 74),(R Z5150 u36 36),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u44 Z2175 44),Z6665,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2938 121),Z7658,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4348,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1507,Z5735,Z1507,Z1507⟩,⟨Z2373,(R Z7137 u104 104),Z2373,Z2373⟩,⟨(R u54 Z3175 54),(R Z7770 u104 104),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨(R u27 Z941 27),(R Z4751 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1622,Z6294,Z1622,Z1622⟩,⟨(R u121 Z2529 121),(R Z7371 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3321,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z967 91),(R Z4756 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1631,Z6310,Z1631,Z1631⟩,⟨(R u54 Z2554 54),Z7383,(R u54 Z2554 54),(R u54 Z2554 54)⟩⟩,⟨⟨(R u1 Z417 1),Z3633,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1175 85),(R (R Z4867 u8 8) u36 36),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1878 37),Z6516,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u101 Z2738 101),Z7507,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z681,(R Z3979 u8 8),Z681,Z681⟩,⟨(R u27 Z1371 27),Z5177,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2214,Z6686,Z2214,Z2214⟩,⟨(R u121 Z2943 121),(R Z7665 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z807,Z4428,Z807,Z807⟩,⟨Z1512,Z5752,Z1512,Z1512⟩,⟨Z2378,(R Z7146 u104 104),Z2378,Z2378⟩,⟨Z3188,Z7782,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3380,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1011,(R Z4781 u8 8),Z1011,Z1011⟩,⟨Z1651,Z6363,Z1651,Z1651⟩,⟨(R Z2593 u118 118),Z7423,(R Z2593 u118 118),(R Z2593 u118 118)⟩⟩,⟨⟨(R u74 Z505 74),Z3691,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1199,(R Z4911 u36 36),Z1199,Z1199⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6540 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u56 Z2811 56),Z7527,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R Z721 u70 70),(R Z4040 u8 8),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u91 Z1393 91),Z5387,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z7070,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2977 121),Z7693,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z824,Z4524,Z824,Z824⟩,⟨Z1530,Z5872,Z1530,Z1530⟩,⟨Z2418,Z7296,Z2418,Z2418⟩,⟨Z3239,(R Z7817 u104 104),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3491,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u85 Z1073 85),(R Z4802 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1712,Z6452,Z1712,Z1712⟩,⟨Z2645,Z7444,Z2645,Z2645⟩⟩,⟨⟨Z560,Z3784,Z560,Z560⟩,⟨Z1238,Z5022,Z1238,Z1238⟩,⟨(R u101 Z1997 101),Z6593,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u56 (R u54 Z2861 54) 56),Z7555,(R u56 (R u54 Z2861 54) 56),(R u56 (R u54 Z2861 54) 56)⟩⟩,⟨⟨Z755,Z4155,Z755,Z755⟩,⟨(R u91 Z1425 91),Z5474,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2317 101),Z7091,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u44 Z3069 44),Z7723,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z896,Z4592,Z896,Z896⟩,⟨Z1547,Z6148,Z1547,Z1547⟩,⟨Z2443,Z7319,Z2443,Z2443⟩,Z3271⟩⟩,⟨⟨⟨Z332,Z3574,Z332,Z332⟩,⟨(R u54 (R u6 Z1111 6) 54),(R Z4840 u8 8),(R u54 (R u6 Z1111 6) 54),(R u54 (R u6 Z1111 6) 54)⟩,⟨(R Z1789 u36 36),Z6486,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2681,(R Z7467 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R Z643 u5 5),Z3859,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5091,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2131 44),(R Z6615 u104 104),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u57 Z2915 57),Z7643,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z777,Z4272,Z777,Z777⟩,⟨(R u85 Z1487 85),Z5601,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2356,Z7123,Z2356,Z2356⟩,⟨(R u121 Z3138 121),(R Z7747 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z925,Z4728,Z925,Z925⟩,⟨(R u91 Z1585 91),(R Z6261 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2477,Z7353,Z2477,Z2477⟩,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3341,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z977 91),(R Z4760 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1636,(R Z6319 u104 104),Z1636,Z1636⟩,⟨Z2565,Z7393,Z2565,Z2565⟩⟩,⟨⟨(R u65 Z443 65),Z3641,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1180,(R Z4876 u8 8),Z1180,Z1180⟩,⟨(R u37 Z1885 37),Z6528,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7512,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u6 Z691 6),(R Z3991 u8 8),(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R u91 Z1380 91),Z5215,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2221 u108 108),Z6696,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2947 57),Z7676,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z811,Z4463,Z811,Z811⟩,⟨Z1516,(R Z5771 u36 36),Z1516,Z1516⟩,⟨Z2382,(R Z7151 u104 104),Z2382,Z2382⟩,⟨Z3200,Z7790,Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z88,Z3386,Z88,Z88⟩,⟨Z1026,(R Z4785 u8 8),Z1026,Z1026⟩,⟨Z1655,(R Z6370 u104 104),Z1655,Z1655⟩,⟨Z2615,Z7428,Z2615,Z2615⟩⟩,⟨⟨(R u74 Z509 74),Z3742,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1206,Z4949,Z1206,Z1206⟩,⟨(R u37 Z1959 37),Z6556,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2821,Z7533,Z2821,Z2821⟩⟩,⟨⟨Z727,Z4080,Z727,Z727⟩,⟨(R u27 Z1397 27),Z5401,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2278 37),(R Z7074 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2981 121),Z7699,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z828,Z4544,Z828,Z828⟩,⟨Z1535,Z6110,Z1535,Z1535⟩,⟨Z2431,Z7301,Z2431,Z2431⟩,⟨Z3247,Z7838,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u2 2) 4) u36 36),Z3512,(R (R u4 (R Z165 u2 2) 4) u36 36),(R (R u4 (R Z165 u2 2) 4) u36 36)⟩,⟨(R u85 Z1086 85),(R Z4810 u8 8),(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨Z1752,(R Z6462 u104 104),Z1752,Z1752⟩,⟨Z2649,Z7449,Z2649,Z2649⟩⟩,⟨⟨(R u44 (R u4 Z585 4) 44),Z3817,(R u44 (R u4 Z585 4) 44),(R u44 (R u4 Z585 4) 44)⟩,⟨Z1248,Z5039,Z1248,Z1248⟩,⟨(R u56 Z2019 56),Z6598,(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u56 Z2865 56),Z7560,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z760,Z4164,Z760,Z760⟩,⟨(R u91 Z1429 91),Z5491,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2330,Z7108,Z2330,Z2330⟩,⟨Z3096,Z7729,Z3096,Z3096⟩⟩,⟨⟨(R Z906 u2 2),Z4648,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨Z1551,Z6156,Z1551,Z1551⟩,⟨(R u44 Z2447 44),(R Z7335 u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,(R u56 Z3275 56)⟩⟩,⟨⟨⟨(R Z348 u69 69),Z3589,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u54 (R u6 Z1115 6) 54),(R Z4848 u8 8),(R u54 (R u6 Z1115 6) 54),(R u54 (R u6 Z1115 6) 54)⟩,⟨Z1801,Z6491,Z1801,Z1801⟩,⟨Z2688,Z7478,Z2688,Z2688⟩⟩,⟨⟨Z660,Z3866,Z660,Z660⟩,⟨Z1329,Z5104,Z1329,Z1329⟩,⟨Z2160,(R Z6624 u104 104),Z2160,Z2160⟩,⟨(R u121 Z2931 121),Z7648,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z784,Z4296,Z784,Z784⟩,⟨Z1500,Z5656,Z1500,Z1500⟩,⟨Z2366,Z7128,Z2366,Z2366⟩,⟨(R u121 Z3150 121),Z7758,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z930,(R Z4736 u8 8),Z930,Z930⟩,⟨(R u91 Z1592 91),Z6272,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7358,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3355,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z985,(R Z4766 u8 8),Z985,Z985⟩,⟨Z1643,Z6330,Z1643,Z1643⟩,⟨Z2581,Z7400,Z2581,Z2581⟩⟩,⟨⟨(R u74 Z489 74),Z3647,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1184,(R Z4887 u8 8),Z1184,Z1184⟩,⟨(R u101 Z1891 101),Z6532,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u54 Z2760 54),Z7517,(R u54 Z2760 54),(R u54 Z2760 54)⟩⟩,⟨⟨Z701,(R Z4008 u8 8),Z701,Z701⟩,⟨(R u91 Z1384 91),Z5282,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2227 44),Z7058,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2952 57),Z7681,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z815,Z4472,Z815,Z815⟩,⟨Z1520,Z5789,Z1520,Z1520⟩,⟨Z2391,Z7163,Z2391,Z2391⟩,⟨Z3207,(R Z7804 u104 104),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3446,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1036 u68 68),(R Z4792 u8 8),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6384,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2626,Z7433,Z2626,Z2626⟩⟩,⟨⟨(R u27 Z522 27),Z3750,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u56 Z1216 56),Z4972,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u37 Z1969 37),Z6564,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2850,Z7538,Z2850,Z2850⟩⟩,⟨⟨Z738,Z4096,Z738,Z738⟩,⟨(R u27 Z1401 27),Z5431,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2291 37),Z7081,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7706 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4556 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1539,Z6122,Z1539,Z1539⟩,⟨Z2435,Z7309,Z2435,Z2435⟩,⟨Z3260,Z7845,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z3542,(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z4816 u8 8) u36 36),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1760,Z6470,Z1760,Z1760⟩,⟨Z2656,Z7455,Z2656,Z2656⟩⟩,⟨⟨Z618,Z3829,Z618,Z618⟩,⟨(R Z1252 u120 120),Z5066,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u121 Z2093 121),(R Z6607 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 (R u54 Z2870 54) 56),Z7633,(R u56 (R u54 Z2870 54) 56),(R u56 (R u54 Z2870 54) 56)⟩⟩,⟨⟨Z768,Z4184,Z768,Z768⟩,⟨Z1470,(R Z5545 u36 36),Z1470,Z1470⟩,⟨Z2342,Z7113,Z2342,Z2342⟩,⟨(R Z3103 u108 108),Z7736,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z911,Z4672,Z911,Z911⟩,⟨(R u27 Z1559 27),Z6166,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2451,Z7341,Z2451,Z2451⟩,(R u56 Z3279 56)⟩⟩,⟨⟨⟨Z387,Z3613,Z387,Z387⟩,⟨Z1132,(R Z4858 u8 8),Z1132,Z1132⟩,⟨Z1814,Z6500,Z1814,Z1814⟩,⟨(R Z2695 u120 120),Z7484,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R Z669 u69 69),Z3875,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u74 Z1345 74),Z5127,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R Z2164 u108 108),(R Z6628 u104 104),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2935 121),Z7654,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z796,Z4327,Z796,Z796⟩,⟨Z1504,Z5677,Z1504,Z1504⟩,⟨Z2370,Z7133,Z2370,Z2370⟩,⟨(R u54 Z3172 54),Z7764,(R u54 Z3172 54),(R u54 Z3172 54)⟩⟩,⟨⟨Z934,(R Z4742 u8 8),Z934,Z934⟩,⟨Z1606,Z6286,Z1606,Z1606⟩,⟨(R u121 Z2516 121),Z7364,(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3373,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z1001 4),(R Z4770 u8 8),(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1647,Z6344,Z1647,Z1647⟩,⟨(R Z2588 u118 118),Z7406,(R Z2588 u118 118),(R Z2588 u118 118)⟩⟩,⟨⟨(R u74 Z499 74),Z3665,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u85 Z1189 85),(R Z4895 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1896 101),Z6536,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 (R u54 Z2768 54) 56),Z7522,(R u56 (R u54 Z2768 54) 56),(R u56 (R u54 Z2768 54) 56)⟩⟩,⟨⟨(R u74 Z709 74),(R Z4020 u8 8),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1389 91),(R Z5377 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2235 44),Z7064,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2973 121),Z7688,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z820,Z4504,Z820,Z820⟩,⟨Z1526,Z5845,Z1526,Z1526⟩,⟨Z2404,Z7169,Z2404,Z2404⟩,⟨Z3211,(R Z7810 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3471,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1040 u68 68),(R Z4797 u8 8),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6393,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2639,Z7438,Z2639,Z2639⟩⟩,⟨⟨(R u91 Z554 91),Z3756,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1230,(R Z5014 u36 36),Z1230,Z1230⟩,⟨(R u37 Z1973 37),(R Z6570 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2856 u120 120),(R Z7544 u104 104),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z751,Z4140,Z751,Z751⟩,⟨(R u91 Z1421 91),Z5443,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2310 101),Z7086,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7711 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4572 u36 36),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1543,Z6130,Z1543,Z1543⟩,⟨Z2439,Z7314,Z2439,Z2439⟩,(R u56 Z3266 56)⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z3564,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u6 Z1107 6),(R Z4827 u8 8),(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨Z1765,Z6477,Z1765,Z1765⟩,⟨(R u56 Z2665 56),(R Z7462 u104 104),(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨Z625,Z3839,Z625,Z625⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5078 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2117,(R Z6611 u104 104),Z2117,Z2117⟩,⟨(R u56 (R u54 Z2874 54) 56),Z7638,(R u56 (R u54 Z2874 54) 56),(R u56 (R u54 Z2874 54) 56)⟩⟩,⟨⟨Z773,(R Z4216 u36 36),Z773,Z773⟩,⟨Z1477,Z5570,Z1477,Z1477⟩,⟨(R Z2351 u38 38),Z7118,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z3118 57),(R Z7742 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z920,Z4692,Z920,Z920⟩,⟨(R u27 Z1570 27),Z6246,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2455,Z7347,Z2455,Z2455⟩,Z3283⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u104 104),Z3617,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨Z1167,(R (R Z4862 u8 8) u36 36),Z1167,Z1167⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z6504 u104 104),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2700,Z7502,Z2700,Z2700⟩⟩,⟨⟨Z674,Z3882,Z674,Z674⟩,⟨(R u74 Z1353 74),(R Z5151 u36 36),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u44 Z2179 44),Z6666,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2939 121),Z7659,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4364,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1508,Z5736,Z1508,Z1508⟩,⟨Z2374,Z7139,Z2374,Z2374⟩,⟨Z3177,(R Z7771 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u27 Z945 27),(R Z4752 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1626,Z6301,Z1626,Z1626⟩,⟨Z2537,(R Z7372 u104 104),Z2537,Z2537⟩,(R Z3315 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3322,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z970 91),(R Z4757 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1632,Z6314,Z1632,Z1632⟩,⟨Z2557,Z7384,Z2557,Z2557⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3635,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u85 Z1176 85),(R Z4869 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1879 37),Z6520,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2740 101),Z7508,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u6 Z685 6),(R Z3980 u8 8),(R u6 Z685 6),(R u6 Z685 6)⟩,⟨(R u27 Z1377 27),Z5199,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2217 u108 108),Z6693,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2944 121),(R Z7666 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z808,(R Z4432 u36 36),Z808,Z808⟩,⟨Z1513,(R Z5761 u36 36),Z1513,Z1513⟩,⟨Z2379,(R Z7147 u104 104),Z2379,Z2379⟩,⟨Z3194,Z7785,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3382,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1016,(R Z4782 u8 8),Z1016,Z1016⟩,⟨Z1652,Z6366,Z1652,Z1652⟩,⟨Z2594,Z7424,Z2594,Z2594⟩⟩,⟨⟨(R u74 Z506 74),Z3696,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1201,Z4937,Z1201,Z1201⟩,⟨(R u101 Z1936 101),Z6546,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u56 Z2813 56),Z7529,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z724,(R Z4044 u8 8),Z724,Z724⟩,⟨Z1394,Z5390,Z1394,Z1394⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7071,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2978 121),Z7695,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z825,Z4528,Z825,Z825⟩,⟨Z1532,Z5895,Z1532,Z1532⟩,⟨Z2427,Z7297,Z2427,Z2427⟩,⟨Z3240,Z7833,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u2 2) 4) u8 8),Z3495,(R (R u4 (R Z162 u2 2) 4) u8 8),(R (R u4 (R Z162 u2 2) 4) u8 8)⟩,⟨(R u85 Z1077 85),(R (R Z4803 u8 8) u36 36),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z6454,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨Z2646,(R Z7445 u104 104),Z2646,Z2646⟩⟩,⟨⟨Z565,Z3786,Z565,Z565⟩,⟨Z1239,Z5026,Z1239,Z1239⟩,⟨(R u101 Z1998 101),Z6594,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 (R u54 Z2862 54) 56),Z7556,(R u56 (R u54 Z2862 54) 56),(R u56 (R u54 Z2862 54) 56)⟩⟩,⟨⟨Z757,Z4156,Z757,Z757⟩,⟨(R u91 Z1426 91),Z5478,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2320 101),Z7093,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3074,Z7725,Z3074,Z3074⟩⟩,⟨⟨Z898,Z4596,Z898,Z898⟩,⟨Z1548,Z6150,Z1548,Z1548⟩,⟨Z2444,Z7332,Z2444,Z2444⟩,(R u56 Z3272 56)⟩⟩,⟨⟨⟨Z334,Z3575,Z334,Z334⟩,⟨(R u6 Z1112 6),(R Z4842 u8 8),(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨Z1791,Z6488,Z1791,Z1791⟩,⟨Z2682,Z7474,Z2682,Z2682⟩⟩,⟨⟨(R Z644 u5 5),Z3860,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5092 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2148,(R Z6616 u104 104),Z2148,Z2148⟩,⟨(R u57 Z2923 57),(R Z7644 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z778,(R Z4276 u36 36),Z778,Z778⟩,⟨(R u85 Z1488 85),Z5606,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2361,Z7124,Z2361,Z2361⟩,⟨(R u121 Z3142 121),Z7754,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z927,Z4732,Z927,Z927⟩,⟨(R u91 Z1586 91),(R Z6262 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7354 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3296⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3351,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u91 Z979 91),(R Z4761 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1640,(R Z6320 u104 104),Z1640,Z1640⟩,⟨Z2570,Z7394,Z2570,Z2570⟩⟩,⟨⟨(R u65 Z447 65),Z3642,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1181,(R Z4882 u8 8),Z1181,Z1181⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6529,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u56 (R u54 Z2754 54) 56),Z7513,(R u56 (R u54 Z2754 54) 56),(R u56 (R u54 Z2754 54) 56)⟩⟩,⟨⟨(R Z694 u10 10),(R Z3992 u8 8),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u91 Z1381 91),Z5221,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2222,Z7054,Z2222,Z2222⟩,⟨(R u57 Z2948 57),Z7677,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z812,Z4464,Z812,Z812⟩,⟨Z1517,(R Z5774 u36 36),Z1517,Z1517⟩,⟨Z2383,Z7159,Z2383,Z2383⟩,⟨Z3203,Z7792,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3390,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1028,(R Z4787 u8 8),Z1028,Z1028⟩,⟨Z1656,(R Z6371 u104 104),Z1656,Z1656⟩,⟨Z2616,Z7429,Z2616,Z2616⟩⟩,⟨⟨(R u74 Z510 74),Z3743,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u56 Z1208 56),Z4957,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u37 Z1960 37),Z6561,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2824,Z7534,Z2824,Z2824⟩⟩,⟨⟨Z728,(R Z4084 u36 36),Z728,Z728⟩,⟨(R u27 Z1398 27),Z5403,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2284 37),Z7076,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2982 121),Z7700,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z829,Z4547,Z829,Z829⟩,⟨Z1536,Z6112,Z1536,Z1536⟩,⟨Z2432,Z7303,Z2432,Z2432⟩,⟨Z3251,Z7839,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R (R (R u4 (R Z167 u2 2) 4) u8 8) u36 36),Z3536,(R (R (R u4 (R Z167 u2 2) 4) u8 8) u36 36),(R (R (R u4 (R Z167 u2 2) 4) u8 8) u36 36)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4811 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1754,(R Z6463 u104 104),Z1754,Z1754⟩,⟨Z2651,Z7451,Z2651,Z2651⟩⟩,⟨⟨(R u74 Z592 74),Z3823,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R Z1249 u120 120),Z5040,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6600,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u56 Z2866 56),Z7562,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z761,Z4168,Z761,Z761⟩,⟨(R u91 Z1430 91),Z5492,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2335,Z7109,Z2335,Z2335⟩,⟨Z3100,Z7732,Z3100,Z3100⟩⟩,⟨⟨(R Z908 u2 2),Z4652,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨Z1552,Z6161,Z1552,Z1552⟩,⟨(R u44 Z2448 44),Z7337,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3276⟩⟩,⟨⟨⟨(R Z349 u69 69),Z3596,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1122 85),(R Z4852 u8 8),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1811,Z6492,Z1811,Z1811⟩,⟨Z2689,Z7479,Z2689,Z2689⟩⟩,⟨⟨(R Z665 u69 69),Z3868,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1330 u10 10),(R Z5105 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u74 Z2161 74),(R Z6625 u104 104),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2932 121),Z7650,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z787,Z4304,Z787,Z787⟩,⟨Z1501,Z5661,Z1501,Z1501⟩,⟨Z2367,(R Z7129 u104 104),Z2367,Z2367⟩,⟨Z3155,Z7759,Z3155,Z3155⟩⟩,⟨⟨Z931,(R Z4738 u8 8),Z931,Z931⟩,⟨(R u91 Z1596 91),Z6274,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7360,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3357,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,(R Z4767 u8 8),Z989,Z989⟩,⟨Z1644,Z6334,Z1644,Z1644⟩,⟨Z2582,Z7401,Z2582,Z2582⟩⟩,⟨⟨(R u74 Z491 74),Z3651,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u85 Z1186 85),(R Z4888 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1892 101),Z6533,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u54 Z2762 54),Z7518,(R u54 Z2762 54),(R u54 Z2762 54)⟩⟩,⟨⟨(R u74 Z703 74),(R (R Z4011 u8 8) u36 36),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1385 91),Z5289,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2229 44),Z7059,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2953 57),Z7683,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z817,(R Z4476 u36 36),Z817,Z817⟩,⟨Z1521,Z5793,Z1521,Z1521⟩,⟨Z2392,Z7165,Z2392,Z2392⟩,⟨(R Z3208 u118 118),(R Z7806 u104 104),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3458,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1037,(R Z4793 u8 8),Z1037,Z1037⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6385,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2627,Z7434,Z2627,Z2627⟩⟩,⟨⟨(R u91 Z544 91),Z3752,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u56 Z1219 56),Z4984,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u37 Z1970 37),Z6566,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2853 u120 120),(R Z7540 u104 104),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z739,Z4127,Z739,Z739⟩,⟨(R u27 Z1402 27),Z5432,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2296 37),Z7083,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7707 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4560 u36 36),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1540,Z6124,Z1540,Z1540⟩,⟨(R u44 Z2436 44),Z7310,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3263,Z7851,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38),Z3543,(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38),(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4819 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1761,Z6471,Z1761,Z1761⟩,⟨(R u56 Z2658 56),Z7456,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨Z619,Z3830,Z619,Z619⟩,⟨(R Z1253 u120 120),Z5072,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u121 Z2102 121),(R Z6608 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 (R u54 Z2871 54) 56),Z7634,(R u56 (R u54 Z2871 54) 56),(R u56 (R u54 Z2871 54) 56)⟩⟩,⟨⟨Z770,Z4187,Z770,Z770⟩,⟨(R Z1472 u21 21),(R Z5546 u36 36),(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2345,Z7114,Z2345,Z2345⟩,⟨Z3105,Z7737,Z3105,Z3105⟩⟩,⟨⟨Z913,Z4676,Z913,Z913⟩,⟨(R u27 Z1560 27),Z6168,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u44 Z2452 44),Z7342,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3280⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u70 70),Z3614,(R (R Z400 u68 68) u70 70),(R (R Z400 u68 68) u70 70)⟩,⟨(R (R Z1147 u70 70) u118 118),(R (R Z4859 u8 8) u36 36),(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨Z1817,(R Z6501 u104 104),Z1817,Z1817⟩,⟨(R Z2696 u120 120),Z7485,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R Z670 u69 69),Z3879,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u74 Z1347 74),(R Z5128 u36 36),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2170,Z6656,Z2170,Z2170⟩,⟨(R u121 Z2936 121),Z7655,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4328,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1505,Z5691,Z1505,Z1505⟩,⟨Z2371,Z7135,Z2371,Z2371⟩,⟨(R u54 Z3173 54),Z7765,(R u54 Z3173 54),(R u54 Z3173 54)⟩⟩,⟨⟨Z935,(R Z4744 u8 8),Z935,Z935⟩,⟨Z1609,Z6287,Z1609,Z1609⟩,⟨(R u121 Z2519 121),Z7365,(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3375,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z1003 4),(R Z4775 u8 8),(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨Z1648,Z6354,Z1648,Z1648⟩,⟨(R Z2589 u118 118),Z7407,(R Z2589 u118 118),(R Z2589 u118 118)⟩⟩,⟨⟨(R u74 Z500 74),Z3670,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u85 Z1190 85),(R Z4901 u8 8),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1898 101),(R Z6537 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u54 Z2771 54),(R Z7523 u104 104),(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨(R u74 Z710 74),(R Z4024 u8 8),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u91 Z1390 91),(R Z5379 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2236 44),Z7066,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2974 121),(R Z7689 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z821,Z4512,Z821,Z821⟩,⟨Z1527,Z5850,Z1527,Z1527⟩,⟨Z2406,Z7172,Z2406,Z2406⟩,⟨Z3219,(R Z7811 u104 104),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3472,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1041 u68 68),(R Z4799 u8 8),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6394,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2641,Z7440,Z2641,Z2641⟩⟩,⟨⟨(R u91 Z555 91),Z3757,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1232,(R Z5016 u36 36),Z1232,Z1232⟩,⟨(R u37 Z1974 37),(R Z6571 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2857 u120 120),(R Z7545 u104 104),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z752,Z4147,Z752,Z752⟩,⟨(R u91 Z1422 91),Z5452,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2311 101),(R Z7087 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7719,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z883,(R Z4580 u36 36),Z883,Z883⟩,⟨Z1544,(R Z6138 u104 104),Z1544,Z1544⟩,⟨(R u44 Z2440 44),Z7315,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3268⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z3566,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u54 Z1108 54),(R Z4831 u8 8),(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R Z1786 u36 36),Z6479,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2675,(R Z7463 u104 104),Z2675,Z2675⟩⟩,⟨⟨(R Z639 u5 5),Z3841,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5088,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2119 44),(R Z6612 u104 104),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u56 (R u54 Z2875 54) 56),Z7639,(R u56 (R u54 Z2875 54) 56),(R u56 (R u54 Z2875 54) 56)⟩⟩,⟨⟨Z774,Z4244,Z774,Z774⟩,⟨(R u85 Z1481 85),Z5587,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2353 u38 38),Z7119,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3132 121),(R Z7743 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z921,Z4700,Z921,Z921⟩,⟨(R u27 Z1571 27),Z6252,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2464,Z7349,Z2464,Z2464⟩,(R u56 Z3284 56)⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u104 104),Z3619,(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,⟨Z1168,(R (R Z4863 u8 8) u36 36),Z1168,Z1168⟩,⟨(R (R Z1868 u68 68) u108 108),Z6510,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u54 (R u37 Z2703 37) 54),Z7503,(R u54 (R u37 Z2703 37) 54),(R u54 (R u37 Z2703 37) 54)⟩⟩,⟨⟨Z675,Z3883,Z675,Z675⟩,⟨Z1355,(R Z5155 u36 36),Z1355,Z1355⟩,⟨Z2207,Z6667,Z2207,Z2207⟩,⟨(R u121 Z2940 121),(R Z7661 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z804,(R Z4384 u36 36),Z804,Z804⟩,⟨Z1509,Z5737,Z1509,Z1509⟩,⟨Z2375,Z7140,Z2375,Z2375⟩,⟨(R u54 Z3178 54),(R Z7772 u104 104),(R u54 Z3178 54),(R u54 Z3178 54)⟩⟩,⟨⟨(R u27 Z947 27),(R Z4753 u8 8),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1628,Z6302,Z1628,Z1628⟩,⟨Z2541,(R Z7373 u104 104),Z2541,Z2541⟩,(R Z3316 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3327,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z971 91),(R (R Z4758 u8 8) u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1634,(R Z6317 u104 104),Z1634,Z1634⟩,⟨(R u54 Z2558 54),Z7386,(R u54 Z2558 54),(R u54 Z2558 54)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3637,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u85 Z1177 85),(R Z4874 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1880 37),Z6525,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7510,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u6 Z686 6),(R Z3983 u8 8),(R u6 Z686 6),(R u6 Z686 6)⟩,⟨(R u91 Z1378 91),Z5202,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2219 u108 108),Z6694,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2945 121),Z7673,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z809,Z4444,Z809,Z809⟩,⟨Z1514,(R Z5763 u36 36),Z1514,Z1514⟩,⟨Z2380,(R Z7148 u104 104),Z2380,Z2380⟩,⟨Z3196,Z7786,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3384,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1019,(R Z4783 u8 8),Z1019,Z1019⟩,⟨Z1653,Z6368,Z1653,Z1653⟩,⟨Z2600,Z7425,Z2600,Z2600⟩⟩,⟨⟨(R u74 Z507 74),Z3727,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1202,(R Z4942 u36 36),Z1202,Z1202⟩,⟨(R (R (R Z1957 u70 70) u104 104) u118 118),Z6548,(R (R (R Z1957 u70 70) u104 104) u118 118),(R (R (R Z1957 u70 70) u104 104) u118 118)⟩,⟨(R u56 Z2815 56),Z7530,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z725,(R Z4048 u8 8),Z725,Z725⟩,⟨(R u27 Z1395 27),Z5394,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z7072,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2979 121),Z7696,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z826,Z4531,Z826,Z826⟩,⟨Z1533,Z5946,Z1533,Z1533⟩,⟨Z2429,Z7298,Z2429,Z2429⟩,⟨Z3245,Z7835,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R (R (R u4 (R Z163 u2 2) 4) u8 8) u36 36),Z3508,(R (R (R u4 (R Z163 u2 2) 4) u8 8) u36 36),(R (R (R u4 (R Z163 u2 2) 4) u8 8) u36 36)⟩,⟨(R u85 Z1079 85),(R Z4804 u8 8),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),Z6458,(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨Z2647,Z7447,Z2647,Z2647⟩⟩,⟨⟨(R u44 (R u4 Z574 4) 44),Z3813,(R u44 (R u4 Z574 4) 44),(R u44 (R u4 Z574 4) 44)⟩,⟨Z1241,Z5029,Z1241,Z1241⟩,⟨(R u101 Z1999 101),Z6595,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u56 (R u54 Z2863 54) 56),Z7557,(R u56 (R u54 Z2863 54) 56),(R u56 (R u54 Z2863 54) 56)⟩⟩,⟨⟨Z758,Z4160,Z758,Z758⟩,⟨(R u91 Z1427 91),Z5481,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2322 101),Z7094,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3089,Z7726,Z3089,Z3089⟩⟩,⟨⟨Z901,Z4616,Z901,Z901⟩,⟨Z1549,Z6152,Z1549,Z1549⟩,⟨Z2445,Z7333,Z2445,Z2445⟩,(R u56 Z3273 56)⟩⟩,⟨⟨⟨Z343,Z3577,Z343,Z343⟩,⟨(R u54 Z1113 54),(R Z4846 u8 8),(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1799,Z6489,Z1799,Z1799⟩,⟨Z2683,Z7475,Z2683,Z2683⟩⟩,⟨⟨Z647,Z3861,Z647,Z647⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5099,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u74 Z2150 74),(R Z6621 u104 104),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2929 57),Z7646,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z781,Z4288,Z781,Z781⟩,⟨(R u85 Z1493 85),(R Z5611 u36 36),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2362,Z7126,Z2362,Z2362⟩,⟨(R u121 Z3143 121),Z7755,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z928,(R Z4733 u8 8),Z928,Z928⟩,⟨(R u91 Z1590 91),(R Z6263 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2483 u104 104) u108 108),Z7356,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z980 91),(R Z4762 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1641,Z6326,Z1641,Z1641⟩,⟨Z2571,Z7397,Z2571,Z2571⟩⟩,⟨⟨(R u65 Z450 65),Z3644,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1182,(R Z4883 u8 8),Z1182,Z1182⟩,⟨(R u101 Z1889 101),Z6530,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u56 (R u54 Z2755 54) 56),(R Z7514 u104 104),(R u56 (R u54 Z2755 54) 56),(R u56 (R u54 Z2755 54) 56)⟩⟩,⟨⟨(R u74 Z698 74),(R Z3996 u8 8),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1382 91),(R Z5225 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2224 44),Z7056,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2949 57),Z7678,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z813,Z4468,Z813,Z813⟩,⟨Z1518,(R Z5776 u36 36),Z1518,Z1518⟩,⟨Z2388,Z7161,Z2388,Z2388⟩,⟨(R Z3205 u118 118),Z7796,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3441,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1030,(R Z4788 u8 8),Z1030,Z1030⟩,⟨Z1657,(R Z6372 u104 104),Z1657,Z1657⟩,⟨Z2621,Z7430,Z2621,Z2621⟩⟩,⟨⟨(R u74 Z511 74),Z3746,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u56 Z1210 56),Z4959,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u37 Z1961 37),Z6562,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2845,Z7535,Z2845,Z2845⟩⟩,⟨⟨Z733,Z4088,Z733,Z733⟩,⟨(R u27 Z1399 27),Z5405,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2285 37),Z7078,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2999,Z7703,Z2999,Z2999⟩⟩,⟨⟨Z830,Z4548,Z830,Z830⟩,⟨Z1537,Z6114,Z1537,Z1537⟩,⟨Z2433,Z7305,Z2433,Z2433⟩,⟨Z3257,Z7842,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),Z3539,(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4812 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1755,(R Z6464 u104 104),Z1755,Z1755⟩,⟨(R u56 Z2652 56),Z7452,(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R u74 Z603 74),Z3826,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R Z1250 u120 120),Z5058,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u57 Z2067 57),(R Z6605 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 Z2867 56),Z7563,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z764,Z4179,Z764,Z764⟩,⟨Z1447,Z5493,Z1447,Z1447⟩,⟨Z2339,(R Z7110 u104 104),Z2339,Z2339⟩,⟨(R Z3101 u108 108),(R Z7733 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z909 u2 2),Z4664,(R Z909 u2 2),(R Z909 u2 2)⟩,⟨(R u27 Z1554 27),Z6162,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2449,Z7338,Z2449,Z2449⟩,Z3277⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3602,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1123 85),(R Z4856 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1812,Z6494,Z1812,Z1812⟩,⟨Z2693,Z7481,Z2693,Z2693⟩⟩,⟨⟨(R Z666 u69 69),Z3873,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1331 u10 10),Z5115,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u74 Z2162 74),(R Z6626 u104 104),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2933 121),Z7651,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z790,Z4308,Z790,Z790⟩,⟨Z1502,(R Z5665 u36 36),Z1502,Z1502⟩,⟨Z2368,Z7131,Z2368,Z2368⟩,⟨Z3158,Z7761,Z3158,Z3158⟩⟩,⟨⟨Z932,(R Z4740 u8 8),Z932,Z932⟩,⟨(R u91 Z1597 91),Z6280,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2490 57),Z7361,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z992 4),(R Z4768 u8 8),(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1645,Z6341,Z1645,Z1645⟩,⟨Z2583,Z7402,Z2583,Z2583⟩⟩,⟨⟨(R u74 Z492 74),Z3661,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u85 Z1187 85),(R Z4889 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1894 101),Z6534,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 (R u54 Z2764 54) 56),Z7520,(R u56 (R u54 Z2764 54) 56),(R u56 (R u54 Z2764 54) 56)⟩⟩,⟨⟨(R u74 Z704 74),(R (R Z4012 u8 8) u36 36),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1387 91),Z5354,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2230 44),(R Z7060 u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2955 57),Z7684,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z818,Z4480,Z818,Z818⟩,⟨Z1524,Z5799,Z1524,Z1524⟩,⟨Z2401,Z7166,Z2401,Z2401⟩,⟨(R Z3209 u118 118),(R Z7807 u104 104),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3465,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1038 u68 68),(R Z4794 u8 8),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6387,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2630,Z7435,Z2630,Z2630⟩⟩,⟨⟨(R u91 Z548 91),Z3753,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1222 u8 8),Z5005,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1971 37),Z6568,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2854 u120 120),(R Z7541 u104 104),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z742,Z4131,Z742,Z742⟩,⟨(R u27 Z1403 27),Z5436,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2304 101),Z7084,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7708 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4564 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1541,Z6126,Z1541,Z1541⟩,⟨Z2437,Z7311,Z2437,Z2437⟩,Z3264⟩⟩,⟨⟨⟨Z300,Z3550,Z300,Z300⟩,⟨Z1095,(R Z4824 u8 8),Z1095,Z1095⟩,⟨Z1762,Z6472,Z1762,Z1762⟩,⟨(R u56 Z2660 56),Z7459,(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨Z621,Z3832,Z621,Z621⟩,⟨Z1254,Z5074,Z1254,Z1254⟩,⟨(R u121 Z2106 121),(R Z6609 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 (R u54 Z2872 54) 56),(R Z7635 u104 104),(R u56 (R u54 Z2872 54) 56),(R u56 (R u54 Z2872 54) 56)⟩⟩,⟨⟨Z771,Z4188,Z771,Z771⟩,⟨(R u85 Z1475 85),(R Z5550 u36 36),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2348,Z7116,Z2348,Z2348⟩,⟨(R u57 Z3106 57),Z7739,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z914,Z4684,Z914,Z914⟩,⟨(R u27 Z1565 27),Z6237,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u44 Z2453 44),Z7343,(R u44 Z2453 44),(R u44 Z2453 44)⟩,(R u56 Z3281 56)⟩⟩,⟨⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),Z3615,(R (R (R Z401 u68 68) u70 70) u104 104),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨Z1148,(R (R Z4860 u8 8) u36 36),Z1148,Z1148⟩,⟨Z1847,(R Z6502 u104 104),Z1847,Z1847⟩,⟨(R Z2698 u120 120),Z7488,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z671,Z3880,Z671,Z671⟩,⟨(R u74 Z1350 74),(R Z5149 u36 36),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u44 Z2172 44),Z6660,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2937 121),Z7656,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z799 u8 8),(R Z4332 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1506,(R Z5711 u36 36),Z1506,Z1506⟩,⟨Z2372,Z7136,Z2372,Z2372⟩,⟨Z3174,Z7768,Z3174,Z3174⟩⟩,⟨⟨(R u27 Z938 27),(R Z4748 u8 8),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1620,Z6288,Z1620,Z1620⟩,⟨(R u121 Z2525 121),Z7368,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3376,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z1005 4),(R Z4776 u8 8),(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1649,Z6361,Z1649,Z1649⟩,⟨(R Z2590 u118 118),Z7409,(R Z2590 u118 118),(R Z2590 u118 118)⟩⟩,⟨⟨(R u74 Z501 74),Z3689,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1193,(R Z4902 u8 8),Z1193,Z1193⟩,⟨(R u101 Z1899 101),(R Z6538 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u54 (R Z2778 u38 38) 54),Z7525,(R u54 (R Z2778 u38 38) 54),(R u54 (R Z2778 u38 38) 54)⟩⟩,⟨⟨Z713,(R Z4027 u8 8),Z713,Z713⟩,⟨(R u91 Z1391 91),Z5382,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2239 44),Z7067,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2975 121),Z7691,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z822,(R Z4516 u36 36),Z822,Z822⟩,⟨Z1528,Z5851,Z1528,Z1528⟩,⟨Z2414,Z7293,Z2414,Z2414⟩,⟨Z3233,(R Z7813 u104 104),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3479,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1069 85),(R Z4800 u8 8),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6395,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2642,Z7442,Z2642,Z2642⟩⟩,⟨⟨(R u91 Z557 91),Z3763,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1233,(R Z5018 u36 36),Z1233,Z1233⟩,⟨(R u101 Z1995 101),(R Z6572 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2858,Z7552,Z2858,Z2858⟩⟩,⟨⟨Z753,Z4148,Z753,Z753⟩,⟨(R u91 Z1423 91),Z5457,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2313 101),Z7089,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7721,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z884,(R Z4584 u36 36),Z884,Z884⟩,⟨Z1545,(R Z6139 u104 104),Z1545,Z1545⟩,⟨(R u44 Z2441 44),Z7316,(R u44 Z2441 44),(R u44 Z2441 44)⟩,(R u56 Z3269 56)⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z3568,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u6 Z1109 6),(R Z4838 u8 8),(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R Z1787 u36 36),Z6480,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2676,(R Z7464 u104 104),Z2676,Z2676⟩⟩,⟨⟨(R Z640 u5 5),Z3854,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5089,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2128 44),(R Z6613 u104 104),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u56 Z2879 56),Z7641,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z775,Z4252,Z775,Z775⟩,⟨(R u85 Z1482 85),Z5591,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R Z2354 u38 38),(R Z7120 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3136 121),(R Z7744 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z922,Z4704,Z922,Z922⟩,⟨(R u91 Z1580 91),Z6254,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2465,Z7351,Z2465,Z2465⟩,Z3291⟩⟩,⟨⟨⟨(R (R (R Z405 u68 68) u70 70) u104 104),Z3620,(R (R (R Z405 u68 68) u70 70) u104 104),(R (R (R Z405 u68 68) u70 70) u104 104)⟩,⟨(R Z1170 u21 21),(R (R Z4865 u8 8) u36 36),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z6512,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨(R u54 (R u37 Z2706 37) 54),(R Z7504 u104 104),(R u54 (R u37 Z2706 37) 54),(R u54 (R u37 Z2706 37) 54)⟩⟩,⟨⟨(R u6 Z679 6),Z3884,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u27 Z1363 27),Z5165,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2209,Z6681,Z2209,Z2209⟩,⟨(R u121 Z2941 121),(R Z7662 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z805,Z4412,Z805,Z805⟩,⟨Z1510,Z5750,Z1510,Z1510⟩,⟨Z2376,Z7143,Z2376,Z2376⟩,⟨Z3181,(R Z7774 u104 104),Z3181,Z3181⟩⟩,⟨⟨(R u27 Z954 27),(R Z4754 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1629,Z6303,Z1629,Z1629⟩,⟨(R u54 Z2547 54),(R Z7375 u104 104),(R u54 Z2547 54),(R u54 Z2547 54)⟩,Z3317⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37662 ok37662)
