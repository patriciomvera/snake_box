import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s34723 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 57349) (lf 57349)) (node (lf 15503581351) (lf 1144016569262653498) (lf 15503581351) (lf 15503581351)) (node (lf 1459221259480481796) (lf 9150593961442522431532) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 131407277777095) (lf 122058407919676) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 92919001325701) (lf 3162443) (lf 92919001325701) (lf 92919001325701)) (node (lf 1433647) (lf 900805697581842456) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 8190993954647226564616) (lf 14966989007) (lf 14966989007)) (node (lf 138554371768492) (lf 114361021104176) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 14295670937) (lf 878297595049787416) (lf 14295670937) (lf 14295670937)) (node (lf 1515577) (lf 6862999529118679597084) (lf 1515577) (lf 1515577)) (node (lf 16846135515) (lf 114358605185036) (lf 16846135515) (lf 16846135515)) (node (lf 7852564533) (lf 9445777908613570691140) (lf 7852564533) (lf 7852564533))) (node (node (lf 52228882882575) (lf 109962437615656) (lf 52228882882575) (lf 52228882882575)) (node (lf 139101174472885) (lf 900822191330246696) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510338129) (lf 127552879132686) (lf 6510338129) (lf 6510338129)) (lf 139104664527037))) (node (node (node (lf 1335435) (lf 3211535) (lf 1335435) (lf 1335435)) (node (lf 97318121824421) (lf 117661167542358) (lf 97318121824421) (lf 97318121824421)) (node (lf 127007486189767) (lf 9298023806540972556346) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274537) (lf 129755660517446) (lf 7047274537) (lf 7047274537))) (node (node (lf 1206988891270258698) (lf 3162463) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 8781505959783715618958) (lf 9150539907251877609496) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698586323) (lf 129751499767816) (lf 14698586323) (lf 14698586323)) (node (lf 1144045712696983726) (lf 122058944790596) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10671546515) (lf 878294296783290396) (lf 10671546515) (lf 10671546515)) (node (lf 12953526425) (lf 1026930676673052700) (lf 12953526425) (lf 12953526425)) (node (lf 12839366271999406669852) (lf 120955675049996) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141303956283625) (lf 8707863116264642429008) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8191210140077751713934) (lf 878304193461829676) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 9298113868637915480104) (lf 4362592287) (lf 4362592287)) (node (lf 1859683) (lf 1261594) (lf 1859683) (lf 1859683)) (lf 141304358985951))) (node (node (node (lf 13221568645) (lf 3309873) (lf 13221568645) (lf 13221568645)) (node (lf 8560118009301034123428) (lf 1135023663659057236) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912455598217) (lf 1144037464077221984) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835670185) (lf 129757942218856) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14026924173) (lf 3441009) (lf 14026924173) (lf 14026924173)) (node (lf 11879702697) (lf 7084306414808068325404) (lf 11879702697) (lf 11879702697)) (node (lf 14832804037) (lf 8191147077034557440008) (lf 14832804037) (lf 14832804037)) (node (lf 7315726385) (lf 129757136912476) (lf 7315726385) (lf 7315726385))) (node (node (lf 85232590957989897477251082) (lf 1008913529384468508) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 137451571470490) (lf 9298185919634883772444) (lf 137451571470490) (lf 137451571470490)) (node (lf 1135030266232520860) (lf 8117459182130410602508) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17114816747)) (node (node (lf 95119098552483) (lf 878300895061114926) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114325167) (lf 9150368781461153497132) (lf 17114325167) (lf 17114325167)) (node (lf 64328745918501) (lf 96768029491236) (lf 64328745918501) (lf 64328745918501)) (lf 70927023841345))) (node (node (node (lf 10134610055) (lf 3375425) (lf 10134610055) (lf 10134610055)) (node (lf 103915728511141) (lf 1144037463741677664) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925315) (lf 9298276029010826690656) (lf 1925315) (lf 1925315)) (node (lf 1941613) (lf 7231916400593078714404) (lf 1941613) (lf 1941613))) (node (node (lf 1237139) (lf 3375485) (lf 1237139) (lf 1237139)) (node (lf 12685058213) (lf 8412490002516081475612) (lf 12685058213) (lf 12685058213)) (node (lf 8120885333) (lf 5682236762817187397644) (lf 8120885333) (lf 8120885333)) (node (lf 2056437) (lf 8191345257408394657840) (lf 2056437) (lf 2056437))) (node (node (lf 51131384569869) (lf 109964250300446) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221912093) (lf 1144024267119116318) (lf 35738221912093) (lf 35738221912093)) (node (lf 123710025162911) (lf 114358739402766) (lf 123710025162911) (lf 123710025162911)) (lf 114852675792889672121417788)) (node (node (lf 8412526040113757855906) (lf 1035935128759353396) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 869299194305118384) (lf 9298023798844391161900) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 128108474179749) (lf 1818718) (lf 128108474179749) (lf 128108474179749)) (lf 141304359002361)))) (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 22542605918217) (lf 963877535526600768) (lf 22542605918217) (lf 22542605918217)) (node (lf 125907571875973) (lf 9150620983040286703660) (lf 125907571875973) (lf 125907571875973)) (node (lf 127008828350631) (lf 108864805060676) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 13490266249) (lf 3178833) (lf 13490266249) (lf 13490266249)) (node (lf 91277957943850287122137102) (lf 6862945483724127797272) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040714439) (lf 7231817306008113594376) (lf 16040714439) (lf 16040714439)) (node (lf 7449927727) (lf 129754184122416) (lf 7449927727) (lf 7449927727))) (node (node (lf 954848893111255172) (lf 109964250251288) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 8120639541) (lf 900822190524940316) (lf 8120639541) (lf 8120639541)) (node (lf 14967070875) (lf 129751768203276) (lf 14967070875) (lf 14967070875)) (node (lf 16712114389) (lf 8707800060372300988486) (lf 16712114389) (lf 16712114389))) (node (node (lf 87421577519247) (lf 1008913530189774888) (lf 87421577519247) (lf 87421577519247)) (node (lf 103915996946589) (lf 9298023796645367906344) (lf 103915996946589) (lf 103915996946589)) (node (lf 8657838173) (lf 8117450176030667472910) (lf 8657838173) (lf 8657838173)) (lf 9445872513900345131196))) (node (node (node (lf 1597603) (lf 3391763) (lf 1597603) (lf 1597603)) (node (lf 128104984289447) (lf 126457260564582) (lf 128104984289447) (lf 128104984289447)) (node (lf 8486466157489772093634) (lf 9150593972437638709312) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66527500738601) (lf 127557308317776) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 774704907278172292) (lf 3342687) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416622125) (lf 8486529178191163850776) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569875) (lf 6936714436824497684488) (lf 14698569875) (lf 14698569875)) (node (lf 7449976937) (lf 120959567364166) (lf 7449976937) (lf 7449976937))) (node (node (lf 14429642887) (lf 878300893853155356) (lf 14429642887) (lf 14429642887)) (node (lf 16711622809) (lf 8265096193911231774748) (lf 16711622809) (lf 16711622809)) (node (lf 123709890978005) (lf 130851279847436) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153058410180968632) (lf 8781695128555888640080) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 15235080355) (lf 954857688331354156) (lf 15235080355) (lf 15235080355)) (node (lf 8523341883) (lf 9150548923247225389096) (lf 8523341883) (lf 8523341883)) (node (lf 15504023779) (lf 120956614574106) (lf 15504023779) (lf 15504023779)) (lf 140204578824415))) (node (node (node (lf 1351813) (lf 3473717) (lf 1351813) (lf 1351813)) (node (lf 1417261) (lf 1026938372113596502) (lf 1417261) (lf 1417261)) (node (lf 936859236700815496) (lf 1117019164847833190) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1117020816129196200) (lf 140753327095916) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 11879424137) (lf 3391859) (lf 11879424137) (lf 11879424137)) (node (lf 12953460909) (lf 8412471988117571960860) (lf 12953460909) (lf 12953460909)) (node (lf 1761367) (lf 8117450172732132589576) (lf 1761367) (lf 1761367)) (node (lf 8657903697) (lf 129757942218856) (lf 8657903697) (lf 8657903697))) (node (node (lf 120409073885339) (lf 1116978477548142603) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738222026797) (lf 9372062967922403770396) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332690034719) (lf 8560289126291302236172) (lf 53332690034719) (lf 53332690034719)) (lf 16846119099)) (node (node (lf 125905692565667) (lf 1026916381881040942) (lf 125905692565667) (lf 125905692565667)) (node (lf 96718788228421268288241712) (lf 8264952087519248678956) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 107598678076773038304034852) (lf 120957285662756) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 8658083937))) (node (node (node (lf 13356032135) (lf 3547567) (lf 13356032135) (lf 13356032135)) (node (lf 130304812916909) (lf 1117018065000661092) (lf 130304812916909) (lf 130304812916909)) (node (lf 1053962173398139018) (lf 9372081032898448162936) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 7315693613) (lf 8191147092427720228900) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161240211) (lf 3539325) (lf 14161240211) (lf 14161240211)) (node (lf 1098981675520925860) (lf 9371720694350722990108) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8120885273) (lf 7231763265011608305676) (lf 8120885273) (lf 8120885273)) (node (lf 2056403) (lf 8707863098672456384560) (lf 2056403) (lf 2056403))) (node (node (lf 103914386186381) (lf 1026927928028200990) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570810925) (lf 900814494748737576) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699612319) (lf 129751902421006) (lf 140202699612319) (lf 140202699612319)) (lf 141304224768221)) (node (node (lf 8412526040113757855876) (lf 878307492936286266) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1153027620096901296) (lf 1135017068803883052) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 134705543946405) (lf 2097280) (lf 134705543946405) (lf 134705543946405)) (lf 141304358969537)))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 1204357) (lf 1204357)) (node (lf 31338833158153) (lf 1026927930309902400) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670170696942895236) (lf 900825490267832366) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1044962122311188646) (lf 127556503011396) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 122891) (lf 3342673) (lf 122891) (lf 122891)) (node (lf 131404458762415) (lf 8486258962213521129496) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040714383) (lf 1114120) (lf 16040714383) (lf 16040714383)) (node (lf 69826438324271) (lf 122058407919676) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 954862087519273092) (lf 1008913529116033048) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 3825541145) (lf 9150422815860589019164) (lf 3825541145) (lf 3825541145)) (node (lf 1810525) (lf 6493992581253686394892) (lf 1810525) (lf 1810525)) (node (lf 16980549813) (lf 8707863110767084290118) (lf 16980549813) (lf 16980549813))) (node (node (lf 122608365592731) (lf 1116999921246863400) (lf 122608365592731) (lf 122608365592731)) (node (lf 7084401006900703232156) (lf 1026930677478359080) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 141302345490653) (lf 8560226076996030562318) (lf 141302345490653) (lf 141302345490653)) (lf 9445872510601273245884))) (node (node (node (lf 2483101701) (lf 3309861) (lf 2483101701) (lf 2483101701)) (node (lf 101716168319113) (lf 139651400097918) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486466157489704943750) (lf 9372062987713613070400) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608659657) (lf 127558113624156) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 9961593105864873598986) (lf 3408231) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4362477615) (lf 7895918118056491204636) (lf 4362477615) (lf 4362477615)) (node (lf 51132995625029) (lf 107761266884616) (lf 51132995625029) (lf 51132995625029)) (node (lf 8657952873) (lf 140750776959046) (lf 8657952873) (lf 8657952873))) (node (node (lf 3825410057) (lf 878307490923020316) (lf 3825410057) (lf 3825410057)) (node (lf 11585104751533025091610) (lf 9371900838335818137628) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 121510733455517) (lf 8560081960708442816524) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056315) (lf 9445777921807710224476) (lf 2056315) (lf 2056315))) (node (node (lf 29140078370853) (lf 1026915282369413164) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575611) (lf 9298167911833444024360) (lf 12953575611) (lf 12953575611)) (node (lf 15504007331) (lf 8117306067439661121562) (lf 15504007331) (lf 15504007331)) (lf 1153061709118554302))) (node (node (node (lf 1006706695) (lf 3424567) (lf 1006706695) (lf 1006706695)) (node (lf 33538393350157) (lf 1135024766928781398) (lf 33538393350157) (lf 33538393350157)) (node (lf 1044949476249731208) (lf 1144052857240010876) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315742819) (lf 107763145932836) (lf 7315742819) (lf 7315742819))) (node (node (lf 96766553849992) (lf 3375481) (lf 96766553849992) (lf 96766553849992)) (node (lf 11363716799950966136868) (lf 9371702679952213475356) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 118211661586583) (lf 8707754990291166740488) (lf 118211661586583) (lf 118211661586583)) (node (lf 13577380159482921549904) (lf 140753461313646) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 8043492070650799079562) (lf 1134992877333479452) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 33539064504349) (lf 7822194193255813709854) (lf 33539064504349) (lf 33539064504349)) (node (lf 52232909938719) (lf 8781713105571002810380) (lf 52232909938719) (lf 52232909938719)) (lf 70926889492573)) (node (node (lf 125905692598437) (lf 1135014320159031342) (lf 125905692598437) (lf 125905692598437)) (node (lf 11806492703664571351088) (lf 7822257251347178405932) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 130307497681093) (lf 130852890460196) (lf 130307497681093) (lf 130307497681093)) (lf 70926889590881))) (node (node (node (lf 1188963496369373188) (lf 3260741) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130303739076749) (lf 1144039662764933220) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465167) (lf 6493884492663606050824) (lf 5436465167) (lf 5436465167)) (node (lf 139104127639781) (lf 8707800041680603316260) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 12147990675) (lf 3441023) (lf 12147990675) (lf 12147990675)) (node (lf 1396149973103722518) (lf 7822203199355556839452) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 8120967193) (lf 84671790792716) (lf 8120967193) (lf 8120967193)) (node (lf 8389599349) (lf 8560172059089269456956) (lf 8389599349) (lf 8389599349))) (node (node (lf 14832345229) (lf 1144021518340046878) (lf 14832345229) (lf 14832345229)) (node (lf 106115557187757) (lf 8412490009113151242280) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371954918371161194654) (lf 7231862345302922264590) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 139105067049149)) (node (node (lf 6912598055) (lf 963877535123947578) (lf 6912598055) (lf 6912598055)) (node (lf 811075) (lf 9150539918246993887276) (lf 811075) (lf 811075)) (node (lf 9003056068993060733092) (lf 120958090969136) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 141304224555201)))) (node (node (node (node (lf 1204359) (lf 3260685) (lf 1204359) (lf 1204359)) (node (lf 89464347790445215167578120) (lf 1135012668542779456) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 12027664488512300269574) (lf 9297996781644673400884) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274597) (lf 114362497499206) (lf 7047274597) (lf 7047274597))) (node (node (lf 1269899) (lf 3195229) (lf 1269899) (lf 1269899)) (node (lf 855780697969049742) (lf 9150359763266782461976) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 15101206729) (lf 108860778528776) (lf 15101206729) (lf 15101206729)) (node (lf 140203773452495) (lf 140750105870396) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10268893331) (lf 1116999920173121560) (lf 10268893331) (lf 10268893331)) (node (lf 12416622761) (lf 8265006121918684200988) (lf 12416622761) (lf 12416622761)) (node (lf 53332555767837) (lf 96766418878476) (lf 53332555767837) (lf 53332555767837)) (node (lf 9298276040562678857908) (lf 8191345275000580702288) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 999886538786652302) (lf 878297596391964716) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9298023808193998979228) (lf 1144024267790204968) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140752589668572) (lf 8560289127390813863950) (lf 140752589668572) (lf 140752589668572)) (lf 14093889002893577404478))) (node (node (node (lf 4630814725) (lf 3457321) (lf 4630814725) (lf 4630814725)) (node (lf 128105521225897) (lf 1026937272601968724) (lf 128105521225897) (lf 128105521225897)) (node (lf 128107132035271) (lf 1144030867007455316) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608430249) (lf 127558247841886) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13892837519) (lf 3309933) (lf 13892837519) (lf 13892837519)) (node (lf 4362477609) (lf 9371657643955939688476) (lf 4362477609) (lf 4362477609)) (node (lf 121510330785989) (lf 122054918258696) (lf 121510330785989) (lf 121510330785989)) (node (lf 8657952817) (lf 129756331606096) (lf 8657952817) (lf 8657952817))) (node (node (lf 1269787) (lf 954870333855924252) (lf 1269787) (lf 1269787)) (node (lf 138001394393243) (lf 9150593952646429409308) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218653) (lf 8781496932788888633356) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114833147) (lf 8781713156148537688168) (lf 17114833147) (lf 17114833147))) (node (node (lf 55528894341157) (lf 1135001673426501676) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325103) (lf 9150620980841263448104) (lf 12819325103) (lf 12819325103)) (node (lf 59930430971973) (lf 8781442897289941483546) (lf 59930430971973) (lf 59930430971973)) (lf 2105473))) (node (node (node (lf 9597689991) (lf 3440955) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 1117015862219309152) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794255) (lf 9150593983432754987092) (lf 1794255) (lf 1794255)) (node (lf 16846266603) (lf 127554355527716) (lf 16846266603) (lf 16846266603))) (node (node (lf 114361021612168) (lf 3473785) (lf 114361021612168) (lf 114361021612168)) (node (lf 103916265447589) (lf 7084324429206577840156) (lf 103916265447589) (lf 103916265447589)) (node (lf 118211594469526) (lf 8560280116893024223240) (lf 118211594469526) (lf 118211594469526)) (node (lf 1007733) (lf 8117459201921619902512) (lf 1007733) (lf 1007733))) (node (node (lf 1286173) (lf 878294296917508126) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 9371720695450234617886) (lf 68723570860061) (lf 68723570860061)) (node (lf 105785658228184424664121374) (lf 96766553096206) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 68726792364093)) (node (node (lf 99517413499013) (lf 963877534721294388) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115557171377) (lf 9297996777246626889772) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307766132933) (lf 1605700) (lf 130307766132933) (lf 130307766132933)) (lf 70926889394241))) (node (node (node (lf 10268778631) (lf 3211591) (lf 10268778631) (lf 10268778631)) (node (lf 1062946280693858444) (lf 1135043454868357240) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449862223) (lf 6493893499862860808200) (lf 7449862223) (lf 7449862223)) (node (lf 138554371817700) (lf 9445795905419894161444) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 12147990681) (lf 878287699444989976) (lf 12147990681) (lf 12147990681)) (node (lf 1564839) (lf 8486285986010308657180) (lf 1564839) (lf 1564839)) (node (lf 6241869851) (lf 96766418878476) (lf 6241869851) (lf 6241869851)) (node (lf 8389566565) (lf 8560280149878373056580) (lf 8389566565) (lf 8389566565))) (node (node (lf 1302559) (lf 878300894658461736) (lf 1302559) (lf 1302559)) (node (lf 139100906021045) (lf 900815594260381736) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843297) (lf 103363622961166) (lf 1843297) (lf 1843297)) (lf 141304224653533)) (node (node (lf 15503532199) (lf 1116994971498381370) (lf 15503532199) (lf 15503532199)) (node (lf 1859779) (lf 8412679162496524402732) (lf 1859779) (lf 1859779)) (node (lf 61029942616135) (lf 130853695766576) (lf 61029942616135) (lf 61029942616135)) (lf 1157564759124213952))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (node (lf 15503515783) (lf 1144021520219095098) (lf 15503515783) (lf 15503515783)) (node (lf 11953940565910645915652) (lf 9371954890327439704108) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407277777063) (lf 127555966140476) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 110511187370117) (lf 3195211) (lf 110511187370117) (lf 110511187370117)) (node (lf 61026184060943) (lf 6346436649659320827928) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040730831) (lf 84671522357256) (lf 16040730831) (lf 16040730831)) (node (lf 1957999) (lf 120958090969136) (lf 1957999) (lf 1957999))) (node (node (lf 12147990661) (lf 878300893584719896) (lf 12147990661) (lf 12147990661)) (node (lf 4362543157) (lf 7084360458003596869660) (lf 4362543157) (lf 4362543157)) (node (lf 14832853147) (lf 120955675049996) (lf 14832853147) (lf 14832853147)) (node (lf 7852433461) (lf 9445795923012080205892) (lf 7852433461) (lf 7852433461))) (node (node (lf 52231030431759) (lf 109964250382376) (lf 52231030431759) (lf 52231030431759)) (node (lf 106115557073053) (lf 900825489865179176) (lf 106115557073053) (lf 106115557073053)) (node (lf 8657838175) (lf 8117360104038119899150) (lf 8657838175) (lf 8657838175)) (lf 139104664395965))) (node (node (node (lf 1597579) (lf 3244303) (lf 1597579) (lf 1597579)) (node (lf 92919941079177) (lf 123158725681248) (lf 92919941079177) (lf 92919941079177)) (node (lf 127008023060679) (lf 1144024268998164538) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500754985) (lf 130855172161606) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9887652997285959254020) (lf 3211615) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176664227982) (lf 8265105198911463276568) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916691) (lf 130851011411976) (lf 14295916691) (lf 14295916691)) (node (lf 1076488969238724782) (lf 127556503011396) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14429642899) (lf 774704907143184412) (lf 14429642899) (lf 14429642899)) (node (lf 16711688377) (lf 1117002669220626460) (lf 16711688377) (lf 16711688377)) (node (lf 12839492374438441861148) (lf 122055186694156) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 136905641238713) (lf 8781650092559614853200) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6644080675) (lf 878307491996762156) (lf 6644080675) (lf 6644080675)) (node (lf 8523358271) (lf 8265105207707556298792) (lf 8523358271) (lf 8523358271)) (node (lf 6913040483) (lf 103364428267546) (lf 6913040483) (lf 6913040483)) (lf 141304358887647))) (node (node (node (lf 1155205) (lf 3375413) (lf 1155205) (lf 1155205)) (node (lf 8560081976655523119240) (lf 1135023667417153620) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595131529) (lf 1035953272043389028) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117020816129425608) (lf 130857453863016) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11879440521) (lf 3457393) (lf 11879440521) (lf 11879440521)) (node (lf 12953460911) (lf 900812294920142876) (lf 12953460911) (lf 12953460911)) (node (lf 16443482325) (lf 8560081958509419560968) (lf 16443482325) (lf 16443482325)) (node (lf 8657936465) (lf 130856648556636) (lf 8657936465) (lf 8657936465))) (node (node (lf 85232590957988797898440714) (lf 1026906486276390940) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 137451705688218) (lf 9371972895929856196636) (lf 137451705688218) (lf 137451705688218)) (node (lf 1135028616763703452) (lf 8707754992490189996044) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 17114816731)) (node (node (lf 99517145063587) (lf 109962840858670) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325151) (lf 6862999537914772619308) (lf 17114325151) (lf 17114325151)) (node (lf 59930162274341) (lf 103365099356196) (lf 59930162274341) (lf 59930162274341)) (lf 8658083961))) (node (node (node (lf 11208351879) (lf 3408193) (lf 11208351879) (lf 11208351879)) (node (lf 97318390243469) (lf 1035953267949748324) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925339) (lf 9372063005305799114848) (lf 1925339) (lf 1925339)) (node (lf 7315742821) (lf 7305703376888051138596) (lf 7315742821) (lf 7315742821))) (node (node (lf 1269907) (lf 3391869) (lf 1269907) (lf 1269907)) (node (lf 134702859460773) (lf 8486276978811053899804) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839167513) (lf 78074720927756) (lf 5839167513) (lf 5839167513)) (node (lf 2007267) (lf 8560280138883256778800) (lf 2007267) (lf 2007267))) (node (node (lf 10537361549) (lf 963877533244899358) (lf 10537361549) (lf 10537361549)) (node (lf 68723839311917) (lf 9298194927933650157598) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202833862863) (lf 120955809267726) (lf 140202833862863) (lf 140202833862863)) (lf 114852565098911132447113276)) (node (node (lf 8412490009117514285188) (lf 1116999922052169780) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620231151800) (lf 9371810775139363586092) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 134706081079493) (lf 1900648) (lf 134706081079493) (lf 134706081079493)) (lf 141304359002337)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 1008911878976176192) (lf 26940786663433) (lf 26940786663433)) (node (lf 1026937276696404162) (lf 9298276000423524368428) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 131407143297191) (lf 114362363281476) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 110512261243017) (lf 3211601) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318524477583) (lf 7084306412609045069848) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893165199) (lf 8117261021547782684680) (lf 13893165199) (lf 13893165199)) (node (lf 8523735087) (lf 140749300564016) (lf 8523735087) (lf 8523735087))) (node (node (lf 954862087519273106) (lf 954870333587488792) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 4362543145) (lf 7822257242551085383708) (lf 4362543145) (lf 4362543145)) (node (lf 14698569883) (lf 130851279847436) (lf 14698569883) (lf 14698569883)) (node (lf 16712114357) (lf 8781587036667273412678) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606218076311) (lf 1026913083346157608) (lf 122606218076311) (lf 122606218076311)) (node (lf 139100905971885) (lf 9371810772940340330536) (lf 139100905971885) (lf 139100905971885)) (node (lf 70925010313297) (lf 8191237152325639897102) (lf 70925010313297) (lf 70925010313297)) (lf 9445872513900345000124))) (node (node (node (lf 7158066364012550996100) (lf 3162395) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716705222821) (lf 136352864755832) (lf 101716705222821) (lf 101716705222821)) (node (lf 7896134315035445444742) (lf 9298167925027583557696) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121032745) (lf 129756331606096) (lf 8121032745) (lf 8121032745))) (node (node (lf 1171471) (lf 3391845) (lf 1171471) (lf 1171471)) (node (lf 3288719405) (lf 6420178592157042720796) (lf 3288719405) (lf 3288719405)) (node (lf 8043744303020015894674) (lf 8117306057544056471560) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8657952877) (lf 122059079008326) (lf 8657952877) (lf 8657952877))) (node (node (lf 7895918115861830975622) (lf 837755301926486044) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9150449853405299277976) (lf 8412670146501176623132) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218715) (lf 140746884644876) (lf 139103322218715) (lf 139103322218715)) (node (lf 140754200461496) (lf 8560289170271767347292) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 124255955353763) (lf 954870334929666092) (lf 124255955353763) (lf 124255955353763)) (node (lf 4228243487) (lf 8412724196293774934056) (lf 4228243487) (lf 4228243487)) (node (lf 15772459235) (lf 127553684439066) (lf 15772459235) (lf 15772459235)) (lf 140204578824383))) (node (node (node (lf 1613957) (lf 3522869) (lf 1613957) (lf 1613957)) (node (lf 33538393350181) (lf 1026938375871692886) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560226109437932765320) (lf 1144040762612105318) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117020815994978472) (lf 140753461313646) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 14026907785) (lf 3424627) (lf 14026907785) (lf 14026907785)) (node (lf 12953460905) (lf 8486258964412544385052) (lf 12953460905) (lf 12953460905)) (node (lf 6376054855) (lf 8191237149027105013768) (lf 6376054855) (lf 6376054855)) (node (lf 8657903665) (lf 140753058660456) (lf 8657903665) (lf 8657903665))) (node (node (lf 102815008776339) (lf 1116978478823964700) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738222026781) (lf 9372080982320913285148) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825498701911) (lf 8707863078881247084556) (lf 69825498701911) (lf 69825498701911)) (lf 9372081034554964132026)) (node (node (lf 125906229436579) (lf 1026927929101942830) (lf 125906229436579) (lf 125906229436579)) (node (lf 11806492703664705601592) (lf 9297969755648862617644) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 130307766132963) (lf 122056797306916) (lf 130307766132963) (lf 130307766132963)) (lf 8658083905))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304007577741) (lf 1135032459752079460) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 76974940848136) (lf 5436465223) (lf 5436465223)) (node (lf 8389500973) (lf 8707655926492527198244) (lf 8389500973) (lf 8389500973))) (node (node (lf 10537345171) (lf 3359103) (lf 10537345171) (lf 10537345171)) (node (lf 516153) (lf 6862972507520915324956) (lf 516153) (lf 516153)) (node (lf 8120967253) (lf 8117206980551277395980) (lf 8120967253) (lf 8120967253)) (node (lf 1859795) (lf 8707908134668730171440) (lf 1859795) (lf 1859795))) (node (node (lf 121506572230797) (lf 1116999920575774750) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570810909) (lf 7822194198753371848744) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202699579551) (lf 130851414065166) (lf 140202699579551) (lf 140202699579551)) (lf 141304224768189)) (node (node (lf 1368103) (lf 109964250529850) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 1144024268058640428) (lf 565315) (lf 565315)) (node (lf 9003074085041039229124) (lf 107763951239216) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 141304358772929)))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 1335429) (lf 1335429)) (node (lf 57727112224777) (lf 1035935129564659776) (lf 57727112224777) (lf 57727112224777)) (node (lf 1026937276495052932) (lf 8265006131814288850990) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1071984270166769830) (lf 129755526299716) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 221195) (lf 3424597) (lf 221195) (lf 221195)) (node (lf 131403519221903) (lf 7084324427007554584600) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712209) (lf 96766150443016) (lf 1712209) (lf 1712209)) (node (lf 69826438291503) (lf 127555966140476) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2080579607) (lf 1026904287253135384) (lf 2080579607) (lf 2080579607)) (node (lf 8120639529) (lf 9297996768450533867548) (lf 8120639529) (lf 8120639529)) (node (lf 53332555817045) (lf 6936714439023520940044) (lf 53332555817045) (lf 53332555817045)) (node (lf 16443547861) (lf 8781650087062056714310) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606218043535) (lf 1135014319756378152) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808194401697964) (lf 1035937876733116456) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 141302345490641) (lf 8707800029585975410702) (lf 141302345490641) (lf 141302345490641)) (lf 2089087))) (node (node (node (lf 4630585349) (lf 3375401) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160357) (lf 963886881576763476) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455614661) (lf 9372081002112122585152) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608659625) (lf 129757136912476) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10671480967) (lf 3424615) (lf 10671480967) (lf 10671480967)) (node (lf 35737416605737) (lf 8264852999531353325596) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241820741) (lf 108860778528776) (lf 6241820741) (lf 6241820741)) (node (lf 7449944145) (lf 120960238452816) (lf 7449944145) (lf 7449944145))) (node (node (lf 10268893321) (lf 109961632899100) (lf 10268893321) (lf 10268893321)) (node (lf 1414197357364863002) (lf 8265105201110486532124) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 139103053766813) (lf 8707655913298387664908) (lf 139103053766813) (lf 139103053766813)) (node (lf 8523849851) (lf 8781695136252470034526) (lf 8523849851) (lf 8523849851))) (node (node (lf 24741763391493) (lf 1026927928967725100) (lf 24741763391493) (lf 24741763391493)) (node (lf 12953575599) (lf 9371954888128416448552) (lf 12953575599) (lf 12953575599)) (node (lf 15772442787) (lf 103364428267546) (lf 15772442787) (lf 15772442787)) (lf 1153061709118423230))) (node (node (node (lf 2617319431) (lf 3522871) (lf 2617319431) (lf 2617319431)) (node (lf 59927477755949) (lf 1144031966183538774) (lf 59927477755949) (lf 59927477755949)) (node (lf 745551) (lf 8265105231896812109908) (lf 745551) (lf 745551)) (node (lf 8255283307) (lf 108862657576996) (lf 8255283307) (lf 8255283307))) (node (node (lf 114358739894408) (lf 3408249) (lf 114358739894408) (lf 114358739894408)) (node (lf 1387172460931514421) (lf 6420241642551826022428) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 122609976533143) (lf 8117504215927661133832) (lf 122609976533143) (lf 122609976533143)) (node (lf 13577380159482921549872) (lf 8707709976285125509168) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 8043618172539944263818) (lf 1135014318951071772) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570860085) (lf 7895981169550786134046) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364418591) (lf 6051225688587089690638) (lf 69825364418591) (lf 69825364418591)) (lf 70926889492541)) (node (node (lf 99517145063557) (lf 878304193998700596) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115691421873) (lf 7896044227642150830124) (lf 106115691421873) (lf 106115691421873)) (node (lf 130307497681061) (lf 140748495257636) (lf 130307497681061) (lf 130307497681061)) (lf 70926889590849))) (node (node (node (lf 1188972292462395396) (lf 3293509) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130304812884109) (lf 1117019164512288870) (lf 130304812884109) (lf 130304812884109)) (node (lf 6375989319) (lf 8559919828922833928200) (lf 6375989319) (lf 6375989319)) (node (lf 130307900350637) (lf 8191345250811324891172) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 14295474323) (lf 3473791) (lf 14295474323) (lf 14295474323)) (node (lf 1564857) (lf 7895990175650529263644) (lf 1564857) (lf 1564857)) (node (lf 1549304248956272724) (lf 8559982881516640485388) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8121131109) (lf 9445615774628938547260) (lf 8121131109) (lf 8121131109))) (node (node (lf 14832607389) (lf 774711504212951080) (lf 14832607389) (lf 14832607389)) (node (lf 106115557187741) (lf 9150359772062875484200) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371954918371161129118) (lf 8117306060842591354894) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304224719085)) (node (node (lf 11342766243) (lf 1026922978950807610) (lf 11342766243) (lf 11342766243)) (node (lf 1614019) (lf 9298113870836938735660) (lf 1614019) (lf 1614019)) (node (lf 9003074083391570215076) (lf 122057602613296) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 141303956119745)))) (node (node (node (node (lf 1335431) (lf 3293453) (lf 1335431) (lf 1335431)) (node (lf 89464347826474012186542088) (lf 1135014321366990912) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 12027736546106338197510) (lf 8265006135112823734324) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500755045) (lf 120959567364166) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155085) (lf 3244381) (lf 1155085) (lf 1155085)) (node (lf 1071961176731410598) (lf 1144024266716463128) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 123159329751240) (lf 120955406614536) (lf 123159329751240) (lf 123159329751240)) (node (lf 140203773452463) (lf 108864805060676) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671562903) (lf 1135014318682636312) (lf 10671562903) (lf 10671562903)) (node (lf 12416622745) (lf 954873082634993692) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057693) (lf 103363488743436) (lf 68725987057693) (lf 68725987057693)) (node (lf 2039929) (lf 8707854109065387671632) (lf 2039929) (lf 2039929))) (node (node (lf 999903581552459926) (lf 810742500255236140) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564735) (lf 7896161319033439420456) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 8707863079980758712334) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 14093889002893577273406))) (node (node (node (lf 9463472261) (lf 3457325) (lf 9463472261) (lf 9463472261)) (node (lf 128104984289417) (lf 1026937276360065108) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455614601) (lf 1035945575461994582) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835899593) (lf 129757271130206) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7600842271574514024582) (lf 3285391) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11215908654132681343016) (lf 6346436651858344083484) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832804051) (lf 127552476479496) (lf 14832804051) (lf 14832804051)) (node (lf 7449747505) (lf 140751448047696) (lf 7449747505) (lf 7449747505))) (node (node (lf 32437673631771) (lf 963856091493089308) (lf 32437673631771) (lf 32437673631771)) (node (lf 104466222637210) (lf 9298167905236374257692) (lf 104466222637210) (lf 104466222637210)) (node (lf 139103053717661) (lf 8191237151226128269324) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980599019) (lf 9445804952201567518828) (lf 16980599019) (lf 16980599019))) (node (node (lf 88253503491431971867082756) (lf 1135014320024813612) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325087) (lf 9372080988917983051816) (lf 12819325087) (lf 12819325087)) (node (lf 59930430971941) (lf 8560181047596826542106) (lf 59930430971941) (lf 59930430971941)) (lf 70927023841401))) (node (node (node (lf 10134560903) (lf 3473723) (lf 10134560903) (lf 10134560903)) (node (lf 59927477723149) (lf 1117015865977405536) (lf 59927477723149) (lf 59927477723149)) (node (lf 1925327) (lf 9298185950421209350228) (lf 1925327) (lf 1925327)) (node (lf 16040943843) (lf 129753378816036) (lf 16040943843) (lf 16040943843))) (node (node (lf 114361021595784) (lf 3539321) (lf 114361021595784) (lf 114361021595784)) (node (lf 12685090997) (lf 900814493943431196) (lf 12685090997) (lf 12685090997)) (node (lf 122060220711062) (lf 8560289124092278980616) (lf 122060220711062) (lf 122060220711062)) (node (lf 958563) (lf 8707755012281399296048) (lf 958563) (lf 958563))) (node (node (lf 33537051025421) (lf 878300893987373086) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738221977645) (lf 900815593589293086) (lf 35738221977645) (lf 35738221977645)) (node (lf 123710025195735) (lf 103363622961166) (lf 123710025195735) (lf 123710025195735)) (lf 114852675792889672658419804)) (node (node (lf 125906229502117) (lf 1008913530995081268) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197728441) (lf 9371783753541599313964) (lf 141300197728441) (lf 141300197728441)) (node (lf 130307766132901) (lf 1622086) (lf 130307766132901) (lf 130307766132901)) (lf 8658034785))) (node (node (node (lf 92919001325703) (lf 3227975) (lf 92919001325703) (lf 92919001325703)) (node (lf 1062952877965025420) (lf 1135043458626453624) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6375989263) (lf 6936615357632695353352) (lf 6375989263) (lf 6375989263)) (node (lf 130307833233580) (lf 103365904662576) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 14295474329) (lf 878288798956634136) (lf 14295474329) (lf 14295474329)) (node (lf 1564823) (lf 9150368772665060474908) (lf 1564823) (lf 1564823)) (node (lf 6376087579) (lf 103363488743436) (lf 6376087579) (lf 6376087579)) (node (lf 8389566549) (lf 8707854102468317904964) (lf 8389566549) (lf 8389566549))) (node (node (lf 52228882915351) (lf 878304193193394216) (lf 52228882915351) (lf 52228882915351)) (node (lf 139100906021037) (lf 8264925063722461151272) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510338141) (lf 107761669537806) (lf 6510338141) (lf 6510338141)) (lf 141304224653501)) (node (node (lf 11745419427) (lf 1116999922454822970) (lf 11745419427) (lf 11745419427)) (node (lf 1613893) (lf 9150548925446248644652) (lf 1613893) (lf 1613893)) (node (lf 13208364209916567371814) (lf 107764756545596) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 1157564758855778496))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (node (lf 8486285992611741450374) (lf 109964250579008) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125908377215173) (lf 9150611975841031946284) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608413863) (lf 129754989428796) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11342651529) (lf 3244363) (lf 11342651529) (lf 11342651529)) (node (lf 61026049777679) (lf 6420223625954293252120) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448463) (lf 84671522357256) (lf 14027448463) (lf 14027448463)) (node (lf 7449960495) (lf 122057602613296) (lf 7449960495) (lf 7449960495))) (node (node (lf 14295670941) (lf 878304192119652376) (lf 14295670941) (lf 14295670941)) (node (lf 3825639465) (lf 9297969746852769595420) (lf 3825639465) (lf 3825639465)) (node (lf 14967070931) (lf 122055186694156) (lf 14967070931) (lf 14967070931)) (node (lf 16980582645) (lf 8117504250012521594950) (lf 16980582645) (lf 16980582645))) (node (node (lf 10551960982613777399830) (lf 954870334661230632) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139101174472877) (lf 8265006128515753967656) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010329681) (lf 8560081961807954444302) (lf 70925010329681) (lf 70925010329681)) (lf 139104127525053))) (node (node (node (lf 1335443) (lf 3260687) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 125357748478052) (lf 128104447402149) (lf 128104447402149)) (node (lf 127007083520135) (lf 9298185936127558189114) (lf 127007083520135) (lf 127007083520135)) (node (lf 8121032805) (lf 140750776959046) (lf 8121032805) (lf 8121032805))) (node (node (lf 11610988677) (lf 3277151) (lf 11610988677) (lf 11610988677)) (node (lf 1450033) (lf 9150548914451132366872) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 140746616209416) (lf 14698602707) (lf 14698602707)) (node (lf 1144045712696787118) (lf 140750642741316) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10671546503) (lf 878296495806578716) (lf 10671546503) (lf 10671546503)) (node (lf 12416524441) (lf 1135017067730141212) (lf 12416524441) (lf 12416524441)) (node (lf 12839492372788973043740) (lf 127552744914956) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141303956185273) (lf 9445732879214366670928) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11208532131) (lf 109962706640940) (lf 11208532131) (lf 11208532131)) (node (lf 4228341807) (lf 8412679160297501147176) (lf 4228341807) (lf 4228341807)) (node (lf 7181492323) (lf 107762474844186) (lf 7181492323) (lf 7181492323)) (lf 141304358887615))) (node (node (node (lf 11074117765) (lf 3391797) (lf 11074117765) (lf 11074117765)) (node (lf 8560118009301034123400) (lf 1144030866671910996) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035209) (lf 1117018065336205412) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020816129425576) (lf 140753058660456) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 14026924169) (lf 3482023) (lf 14026924169) (lf 14026924169)) (node (lf 106114751766697) (lf 7822176177757792567324) (lf 106114751766697) (lf 106114751766697)) (node (lf 16443416773) (lf 8560136001704948105224) (lf 16443416773) (lf 16443416773)) (node (lf 8657936433) (lf 127558247841886) (lf 8657936433) (lf 8657936433))) (node (node (lf 102815008792731) (lf 1026927927893983260) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548349) (lf 9150620974244193681436) (lf 1548349) (lf 1548349)) (node (lf 1135030266232471708) (lf 8117504218126684389388) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 17114816699)) (node (node (lf 125905424130211) (lf 109964250431534) (lf 125905424130211) (lf 125905424130211)) (node (lf 1581121) (lf 7084360466799689891884) (lf 1581121) (lf 1581121)) (node (lf 107598678076773038304280612) (lf 107763145932836) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 70927023808609))) (node (node (node (lf 13355835527) (lf 3440961) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577765) (lf 1035953271707844708) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794187) (lf 9372081019704308629600) (lf 1794187) (lf 1794187)) (node (lf 59930565189677) (lf 7674638258362913259556) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 1728659) (lf 3416479) (lf 1728659) (lf 1728659)) (node (lf 16443220149) (lf 9150359765465805717532) (lf 16443220149) (lf 16443220149)) (node (lf 8120967255) (lf 78074720927756) (lf 8120967255) (lf 8120967255)) (node (lf 2007251) (lf 8781641067768174051376) (lf 2007251) (lf 2007251))) (node (node (lf 12684861595) (lf 1008913529518686238) (lf 12684861595) (lf 12684861595)) (node (lf 68723839311901) (lf 9372080983420424912926) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202833862815) (lf 122055320911886) (lf 140202833862815) (lf 140202833862815)) (lf 114852675792886373586534460)) (node (node (lf 8412526037914533249156) (lf 1135014320561684532) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1153027620231151792) (lf 1008916279237279788) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 134706081079461) (lf 1933420) (lf 134706081079461) (lf 134706081079461)) (lf 141304359002305)))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 1106053) (lf 1106053)) (node (lf 26940786647049) (lf 1008913531800387648) (lf 26940786647049) (lf 26940786647049)) (node (lf 954873085387358340) (lf 9372062976718496792620) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1071984270166999238) (lf 120959433146436) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 7379454317793297612932) (lf 3244369) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131403519221927) (lf 7895963151853741735960) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040845519) (lf 8559982879317617229832) (lf 16040845519) (lf 16040845519)) (node (lf 7449731119) (lf 107764756545596) (lf 7449731119) (lf 7449731119))) (node (node (lf 954862087250788484) (lf 963877532842246168) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 4362543129) (lf 8264979100320919928860) (lf 4362543129) (lf 4362543129)) (node (lf 16846119067) (lf 140746884644876) (lf 16846119067) (lf 16846119067)) (node (lf 16980549861) (lf 8707854103567829532742) (lf 16980549861) (lf 16980549861))) (node (node (lf 105014032031887) (lf 1026927928699289640) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100905971869) (lf 954873083440300072) (lf 139100905971869) (lf 139100905971869)) (node (lf 8657838161) (lf 8560181040999756775438) (lf 8657838161) (lf 8657838161)) (lf 9445872513899808129212))) (node (node (node (lf 1089541) (lf 3440927) (lf 1089541) (lf 1089541)) (node (lf 97318121808009) (lf 136352865214584) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486430125394151096454) (lf 9371954901322555981888) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757368004648) (lf 140751448047696) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9961593097067773902854) (lf 3457381) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 35737416622121) (lf 900806797361922076) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 96766150443016) (lf 1744981) (lf 1744981)) (node (lf 7449976913) (lf 127556637229126) (lf 7449976913) (lf 7449976913))) (node (node (lf 1253401) (lf 878304192388087836) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 9150539909450900865052) (lf 1531963) (lf 1531963)) (node (lf 123709890977949) (lf 6936768482219049484300) (lf 123709890977949) (lf 123709890977949)) (node (lf 136905574121656) (lf 8707863122861712195676) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1351717) (lf 1008900883859898412) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 8486511172588747358248) (lf 8523341871) (lf 8523341871)) (node (lf 15369789603) (lf 129752707727386) (lf 15369789603) (lf 15369789603)) (lf 140203773386943))) (node (node (node (lf 13221798021) (lf 3359031) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 1035945575126450262) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044945627757707400) (lf 1135043458961997944) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1925227) (lf 96768029491236) (lf 1925227) (lf 1925227))) (node (node (lf 14027202701) (lf 3539315) (lf 14027202701) (lf 14027202701)) (node (lf 864788446912544936) (lf 9150341751067296202780) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 5839052823) (lf 8560172030501967134728) (lf 5839052823) (lf 5839052823)) (node (lf 7047094321) (lf 130857722298476) (lf 7047094321) (lf 7047094321))) (node (node (lf 120409073901723) (lf 1116978477548462108) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723839311931) (lf 6346436652957855711262) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690001951) (lf 8707908114877520871436) (lf 53332690001951) (lf 53332690001951)) (lf 2072701)) (node (node (lf 99517413531813) (lf 1116988374428614702) (lf 99517413531813) (lf 99517413531813)) (node (lf 11806492703664705601584) (lf 7084387488397454164012) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 128108474425541) (lf 127554355527716) (lf 128108474425541) (lf 128108474425541)) (lf 70927023611969))) (node (node (node (lf 1122313) (lf 3195205) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 1135032463510175844) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376005711) (lf 6051162634893771505672) (lf 6376005711) (lf 6376005711)) (node (lf 68726792429613) (lf 8707709969688055742500) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 12147957907) (lf 3383707) (lf 12147957907) (lf 12147957907)) (node (lf 466983) (lf 7084333436405832597532) (lf 466983) (lf 466983)) (node (lf 6510256153) (lf 8559928838321111941132) (lf 6510256153) (lf 6510256153)) (node (lf 137455329886418) (lf 8781695110963702595632) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 121508719730843) (lf 1135014319085289502) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570745373) (lf 7895981175048344272936) (lf 68723570745373) (lf 68723570745373)) (node (lf 9371954918371161194702) (lf 140747018862606) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 139105067180253)) (node (node (lf 3154452519) (lf 954865384912748602) (lf 3154452519) (lf 3154452519)) (node (lf 581699) (lf 8265096202707324796972) (lf 581699) (lf 581699)) (node (lf 9003074085041039229092) (lf 108863462883376) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 141304224751841)))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 1597573) (lf 1597573)) (node (lf 57727649128457) (lf 1116998270033264704) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630279) (lf 1144024268192858158) (lf 1630279) (lf 1630279)) (node (lf 1071983720075411622) (lf 130855037943876) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1155211) (lf 3227993) (lf 1155211) (lf 1155211)) (node (lf 131403384938639) (lf 7822194189957278826520) (lf 131403384938639) (lf 131403384938639)) (node (lf 184724396580942) (lf 103363220307976) (lf 184724396580942) (lf 184724396580942)) (node (lf 131407411994799) (lf 129754989428796) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5838675991) (lf 1026927927625547800) (lf 5838675991) (lf 5838675991)) (node (lf 8120639513) (lf 9371783744745506291740) (lf 8120639513) (lf 8120639513)) (node (lf 68725718605909) (lf 8560027917512914272268) (lf 68725718605909) (lf 68725718605909)) (node (lf 16443547829) (lf 8781695123058330501190) (lf 16443547829) (lf 16443547829))) (node (node (lf 122608365592719) (lf 1144021519011135528) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808194401697948) (lf 1117002670025932840) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 141302345474257) (lf 8560280120191559106574) (lf 141302345474257) (lf 141302345474257)) (lf 70927023726687))) (node (node (node (lf 2483134469) (lf 3408169) (lf 2483134469) (lf 2483134469)) (node (lf 128104447385737) (lf 1008922874092453972) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147973) (lf 1008922878186094676) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915977) (lf 130856648556636) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11745222791) (lf 3539303) (lf 11745222791) (lf 11745222791)) (node (lf 3288703017) (lf 8412426952121298173980) (lf 3288703017) (lf 3288703017)) (node (lf 7852433477) (lf 114358336749576) (lf 7852433477) (lf 7852433477)) (node (lf 7449944113) (lf 122059750096976) (lf 7449944113) (lf 7449944113))) (node (node (lf 12416393353) (lf 109964250284060) (lf 12416393353) (lf 12416393353)) (node (lf 105016045559963) (lf 9371909845535072895004) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103322218709) (lf 7305757406889440149516) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389615675) (lf 9445777922907221852254) (lf 8389615675) (lf 8389615675))) (node (node (lf 55528357437477) (lf 1116987274916986924) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575583) (lf 8486529186987256873000) (lf 12953575583) (lf 12953575583)) (node (lf 8634112179769926238370) (lf 114359544709146) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 1153061708313116862))) (node (node (node (lf 4764803079) (lf 3359035) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416781) (lf 1026943869671735392) (lf 59926672416781) (lf 59926672416781)) (node (lf 12175328519692063621130) (lf 9150548947436481200212) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16040960235) (lf 114360215797796) (lf 16040960235) (lf 16040960235))) (node (node (lf 936845489046913160) (lf 3424633) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1387172460663054372) (lf 6641602571436743295004) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 122060220809414) (lf 8707800026287440527368) (lf 122060220809414) (lf 122060220809414)) (node (lf 13577380159482652917808) (lf 8191237171017337569328) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 8043618171440365453450) (lf 1144000076588236828) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064438813) (lf 8264916051025648255006) (lf 33539064438813) (lf 33539064438813)) (node (lf 105785658228184424664186958) (lf 90169483231246) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926889361469)) (node (node (lf 125906229469349) (lf 878307492533633076) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197744829) (lf 8264979109117012951084) (lf 141300197744829) (lf 141300197744829)) (node (lf 125909316706469) (lf 1441840) (lf 125909316706469) (lf 125909316706469)) (lf 8658067553))) (node (node (node (lf 1188972293469052934) (lf 3342661) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 846773498580074636) (lf 1135033563021803622) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449731143) (lf 5682236760618164142088) (lf 7449731143) (lf 7449731143)) (node (lf 139104127639725) (lf 8781650068370359042084) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14295670931) (lf 3539327) (lf 14295670931) (lf 14295670931)) (node (lf 1515687) (lf 8264925057125391384604) (lf 1515687) (lf 1515687)) (node (lf 1794139) (lf 90169349013516) (lf 1794139) (lf 1794139)) (node (lf 8121131093) (lf 8781641074365243818044) (lf 8121131093) (lf 8121131093))) (node (node (lf 121508719730829) (lf 878296496611885096) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472891) (lf 9297933724652820332584) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918370892693662) (lf 8191093037137563779086) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304224719069)) (node (node (lf 11745435815) (lf 1026927929907249210) (lf 11745435815) (lf 11745435815)) (node (lf 1630403) (lf 9371900847131911159852) (lf 1630403) (lf 1630403)) (node (lf 9003074085041038983332) (lf 127555160834096) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 1157564759124410592)))) (node (node (node (node (lf 1597575) (lf 3326221) (lf 1597575) (lf 1597575)) (node (lf 89464347826477860678582280) (lf 1144021520621748288) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12027736550504384708614) (lf 9298023803242437673012) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 57731273498665) (lf 122059079008326) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1206980094170578948) (lf 3277149) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1071953480082833550) (lf 7896161310237346398232) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5839167571) (lf 122054918258696) (lf 5839167571) (lf 5839167571)) (node (lf 140203773255855) (lf 114362363281476) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10268893319) (lf 1144021517937393688) (lf 10268893319) (lf 10268893319)) (node (lf 16711622837) (lf 963880281889751068) (lf 16711622837) (lf 16711622837)) (node (lf 68725718556701) (lf 108861046964236) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034793) (lf 9445723872015111913552) (lf 8658034793) (lf 8658034793))) (node (node (lf 999903581552459918) (lf 878300894926897196) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592315) (lf 8265096200508301541416) (lf 4362592315) (lf 4362592315)) (node (lf 140752589668560) (lf 8781713106670514438158) (lf 140752589668560) (lf 140752589668560)) (lf 14093889002892771967038))) (node (node (node (lf 1122437) (lf 3457327) (lf 1122437) (lf 1122437)) (node (lf 128105521160329) (lf 1035944475614822484) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147913) (lf 1144031966519083094) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899561) (lf 130856782774366) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9597722761) (lf 3375473) (lf 9597722761) (lf 9597722761)) (node (lf 11879702701) (lf 6420223628153316507676) (lf 11879702701) (lf 11879702701)) (node (lf 14295916741) (lf 7231916385199915925512) (lf 14295916741) (lf 14295916741)) (node (lf 8657936489) (lf 122060555403356) (lf 8657936489) (lf 8657936489))) (node (node (lf 50029859659795) (lf 963877533110681628) (lf 50029859659795) (lf 50029859659795)) (node (lf 137451705696443) (lf 9371954881531346681884) (lf 137451705696443) (lf 137451705696443)) (node (lf 1135030266232520916) (lf 8560172032700990390284) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 16980599003)) (node (node (lf 88255274378863047984037892) (lf 1144008872681259052) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325179) (lf 900815594528817196) (lf 17114325179) (lf 17114325179)) (node (lf 57731139018789) (lf 8707854079378573721626) (lf 57731139018789) (lf 57731139018789)) (lf 8658083965))) (node (node (node (lf 11208302727) (lf 3522875) (lf 11208302727) (lf 11208302727)) (node (lf 11068532865974057410596) (lf 1135030260728823904) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1695883) (lf 9150593984532266614870) (lf 1695883) (lf 1695883)) (node (lf 16846282987) (lf 140748495257636) (lf 16846282987) (lf 16846282987))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 12416622757) (lf 7822194192156302082076) (lf 12416622757) (lf 12416622757)) (node (lf 999917328870719638) (lf 9445732839631948070920) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1007715) (lf 8560226095687728234544) (lf 1007715) (lf 1007715))) (node (node (lf 51129237069837) (lf 837756401438113822) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221977629) (lf 9297942726354516951070) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202833862875) (lf 107761669537806) (lf 140202833862875) (lf 140202833862875)) (lf 114852675792889672658419772)) (node (node (lf 125906229436549) (lf 1026919680415924276) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197728433) (lf 900825490133614636) (lf 141300197728433) (lf 141300197728433)) (node (lf 134705812644037) (lf 1704016) (lf 134705812644037) (lf 134705812644037)) (lf 8658034753))) (node (node (node (lf 110511187370119) (lf 3260743) (lf 110511187370119) (lf 110511187370119)) (node (lf 1062952877763625100) (lf 1144050657881211000) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449731087) (lf 7231763262812585050120) (lf 7449731087) (lf 7449731087)) (node (lf 138554371817644) (lf 107763951239216) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 12147957893) (lf 878294296514854936) (lf 12147957893) (lf 12147957893)) (node (lf 1368215) (lf 9297942725255005323292) (lf 1368215) (lf 1368215)) (node (lf 14967087323) (lf 107761535320076) (lf 14967087323) (lf 14967087323)) (node (lf 8389566517) (lf 9445723865418042146884) (lf 8389566517) (lf 8389566517))) (node (node (lf 52228882915343) (lf 878307491728326696) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557138605) (lf 8412499016312405999656) (lf 106115557138605) (lf 106115557138605)) (node (lf 53332690051153) (lf 114358739402766) (lf 53332690051153) (lf 53332690051153)) (lf 141304224522429)) (node (node (lf 15503515811) (lf 1135009370007896122) (lf 15503515811) (lf 15503515811)) (node (lf 1459221260487139394) (lf 9298122878036193493036) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 131407277777123) (lf 108864268189756) (lf 131407277777123) (lf 131407277777123)) (lf 1157563659344150720))))) (node (node (node (node (node (lf 286727) (lf 3547567) (lf 286727) (lf 286727)) (node (lf 1384489) (lf 954870336271843392) (lf 1384489) (lf 1384489)) (node (lf 117111478853765) (lf 9298185928430976794668) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143526599) (lf 130854501072956) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 13490135177) (lf 3342667) (lf 13490135177) (lf 13490135177)) (node (lf 11142328850567662002214) (lf 6641584554839210524696) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14966972615) (lf 6493947543058389352456) (lf 14966972615) (lf 14966972615)) (node (lf 8523735143) (lf 127555160834096) (lf 8523735143) (lf 8523735143))) (node (node (lf 810733705035399300) (lf 878307490654584856) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 3825639449) (lf 7084387479601361141788) (lf 3825639449) (lf 3825639449)) (node (lf 16846151899) (lf 127552744914956) (lf 16846151899) (lf 16846151899)) (node (lf 16712114405) (lf 8191291226307494019142) (lf 16712114405) (lf 16712114405))) (node (node (lf 10551960982613777367054) (lf 963877533915988008) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 139101174472861) (lf 8412580081105698816040) (lf 139101174472861) (lf 139101174472861)) (node (lf 6510321745) (lf 8117414147233648443406) (lf 6510321745) (lf 6510321745)) (lf 9445872513900345131228))) (node (node (node (lf 1597587) (lf 3326223) (lf 1597587) (lf 1597587)) (node (lf 97318121824393) (lf 125357748936804) (lf 97318121824393) (lf 97318121824393)) (node (lf 127008023044231) (lf 1144024269400817728) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047258153) (lf 120960238452816) (lf 7047258153) (lf 7047258153))) (node (node (lf 11611119757) (lf 3318163) (lf 11611119757) (lf 11611119757)) (node (lf 26941189365801) (lf 9150593950447406153752) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134419) (lf 90169080578056) (lf 14430134419) (lf 14430134419)) (node (lf 1144045712428351662) (lf 114362497499206) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14429708439) (lf 878297595318222876) (lf 14429708439) (lf 14429708439)) (node (lf 16711622825) (lf 1144024266984898588) (lf 16711622825) (lf 16711622825)) (node (lf 12839492374438441811996) (lf 129751768203276) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 140754200461544) (lf 8707908152260916215888) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 15235063971) (lf 109964250415148) (lf 15235063971) (lf 15235063971)) (node (lf 4228341791) (lf 8486466136592473571368) (lf 4228341791) (lf 4228341791)) (node (lf 6913024035) (lf 114359544709146) (lf 6913024035) (lf 6913024035)) (lf 141304358756543))) (node (node (node (lf 13221601413) (lf 3424565) (lf 13221601413) (lf 13221601413)) (node (lf 8560118009301034107016) (lf 1008923977362178134) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1044949476249747652) (lf 1144039663100477540) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1049465172316979368) (lf 130857722298476) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14027202703) (lf 3539313) (lf 14027202703) (lf 14027202703)) (node (lf 11879686313) (lf 8264898035527627112476) (lf 11879686313) (lf 11879686313)) (node (lf 1098999269653364932) (lf 7674728314962298044424) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7315529777) (lf 140752387571806) (lf 7315529777) (lf 7315529777))) (node (node (lf 120407194837147) (lf 1035935127148740636) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738222026805) (lf 9298275991627431346204) (lf 35738222026805) (lf 35738222026805)) (node (lf 1826911) (lf 8707800028486463782924) (lf 1826911) (lf 1826911)) (lf 16846250171)) (node (node (lf 99517413499043) (lf 963877534318641198) (lf 99517413499043) (lf 99517413499043)) (node (lf 70922862567473) (lf 900818893063749676) (lf 70922862567473) (lf 70922862567473)) (node (lf 107598382910851810972958756) (lf 108862657576996) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 70927023808577))) (node (node (node (lf 13355901063) (lf 3522881) (lf 13355901063) (lf 13355901063)) (node (lf 103915728511117) (lf 1117018061242564708) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925259) (lf 9150621013826612281444) (lf 1925259) (lf 1925259)) (node (lf 8389501029) (lf 8117360116132747804708) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161207443) (lf 3441021) (lf 14161207443) (lf 14161207443)) (node (lf 16443154597) (lf 9297933718055750565916) (lf 16443154597) (lf 16443154597)) (node (lf 6510272537) (lf 6936615359831718608908) (lf 6510272537) (lf 6510272537)) (node (lf 2056419) (lf 8560289146082511536176) (lf 2056419) (lf 2056419))) (node (node (lf 14832345243) (lf 1026907585788018718) (lf 14832345243) (lf 14832345243)) (node (lf 33538661785629) (lf 6862963506918730334248) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202699612375) (lf 127552879132686) (lf 140202699612375) (lf 140202699612375)) (lf 141304224768237)) (node (node (lf 8412526040113556504708) (lf 1144021519816441908) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231119024) (lf 1026930677746794540) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 130307497435301) (lf 1949806) (lf 130307497435301) (lf 130307497435301)) (lf 141304358969569)))) (node (node (node (node (lf 1138821) (lf 3227913) (lf 1138821) (lf 1138821)) (node (lf 57727649128485) (lf 1026926277485690944) (lf 57727649128485) (lf 57727649128485)) (node (lf 1026930679425286276) (lf 9372080991117006307372) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1071984270166999206) (lf 122058944790596) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 106507) (lf 3260753) (lf 106507) (lf 106507)) (node (lf 105015240155279) (lf 8412471985918548705304) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966972559) (lf 90169080578056) (lf 14966972559) (lf 14966972559)) (node (lf 61030076833839) (lf 114361826410556) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 954862087519223940) (lf 1008889888743620632) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 8120705081) (lf 8412553052910864777244) (lf 8120705081) (lf 8120705081)) (node (lf 9224371956933029675162) (lf 90169349013516) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549845) (lf 9445723866517553774662) (lf 16980549845) (lf 16980549845))) (node (node (lf 122606218076303) (lf 1035935127954047016) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100905906333) (lf 1008916278968844328) (lf 139100905906333) (lf 139100905906333)) (node (lf 123710025212113) (lf 8707754993589701623822) (lf 123710025212113) (lf 123710025212113)) (lf 9335178535360133824700))) (node (node (node (lf 872488965) (lf 3227941) (lf 872488965) (lf 872488965)) (node (lf 128104984289445) (lf 138551888470140) (lf 128104984289445) (lf 128104984289445)) (node (lf 8486466154191170060422) (lf 9298276011418640646208) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835916005) (lf 122060555403356) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 9961593105863866925062) (lf 3359079) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 3288719401) (lf 7822131141761518780444) (lf 3288719401) (lf 3288719401)) (node (lf 5704933445) (lf 103363220307976) (lf 5704933445) (lf 5704933445)) (node (lf 7449976881) (lf 129755660517446) (lf 7449976881) (lf 7449976881))) (node (node (lf 1677910025) (lf 864776899690758172) (lf 1677910025) (lf 1677910025)) (node (lf 1414197357364871227) (lf 9298113862040845713436) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 139103053766869) (lf 8191147079233580695564) (lf 139103053766869) (lf 139103053766869)) (node (lf 140754200363192) (lf 9445732885811436437596) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 55528088969251) (lf 1008913530458210348) (lf 55528088969251) (lf 55528088969251)) (node (lf 8523341855) (lf 9150593959243499175976) (lf 8523341855) (lf 8523341855)) (node (lf 15772475619) (lf 7231862351899992031258) (lf 15772475619) (lf 15772475619)) (lf 1153061709118554334))) (node (node (node (lf 1105927) (lf 3408183) (lf 1105927) (lf 1105927)) (node (lf 59926672416805) (lf 1117010368419266646) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044949476249747592) (lf 1144050658216755320) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449976939) (lf 103365099356196) (lf 7449976939) (lf 7449976939))) (node (node (lf 14027202697) (lf 3252619) (lf 14027202697) (lf 14027202697)) (node (lf 1482805) (lf 9297915703657241051164) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 9445615746041636225032) (lf 122609976631495) (lf 122609976631495)) (node (lf 8657707057) (lf 140753327095916) (lf 8657707057) (lf 8657707057))) (node (node (lf 6862900449933387776138) (lf 1116999920441557020) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33539064504365) (lf 900814494077648926) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701855) (lf 9445777877827245113356) (lf 69825498701855) (lf 69825498701855)) (lf 68727732019293)) (node (node (lf 95119098552453) (lf 1116999921649516590) (lf 95119098552453) (lf 95119098552453)) (node (lf 11806492703664705568816) (lf 900822191598682156) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 128108474425509) (lf 129753378816036) (lf 128108474425509) (lf 128108474425509)) (lf 8658067577))) (node (node (node (lf 9740061028098481635332) (lf 3227973) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304812884133) (lf 1144039659006836836) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449747535) (lf 76974940848136) (lf 7449747535) (lf 7449747535)) (node (lf 13429788191944845590572) (lf 8191237164420267802660) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14295441555) (lf 3408255) (lf 14295441555) (lf 14295441555)) (node (lf 516135) (lf 900815593455075356) (lf 516135) (lf 516135)) (node (lf 8120868889) (lf 8781289767206029213708) (lf 8120868889) (lf 8120868889)) (node (lf 2007157) (lf 8117450201319434911804) (lf 2007157) (lf 2007157))) (node (node (lf 12684861581) (lf 1144001176099864606) (lf 12684861581) (lf 12684861581)) (node (lf 106115557187765) (lf 8264916056523206393896) (lf 106115557187765) (lf 106115557187765)) (node (lf 8265145767599913156766) (lf 6936714440123032567822) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 139105067180221)) (node (node (lf 6912548903) (lf 954870335869190202) (lf 6912548903) (lf 6912548903)) (node (lf 680003) (lf 8412670155297269645356) (lf 680003) (lf 680003)) (node (lf 8707908163813707907236) (lf 114361021104176) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 141304224751809)))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 1138823) (lf 1138823)) (node (lf 89464347826477860678582308) (lf 1116999922857476160) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12027736550504854511682) (lf 7084387492795500675124) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1908841) (lf 140750642741316) (lf 1908841) (lf 1908841))) (node (node (lf 1171595) (lf 3178845) (lf 1171595) (lf 1171595)) (node (lf 131404458745999) (lf 8264916047727113371672) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448521) (lf 107761266884616) (lf 14027448521) (lf 14027448521)) (node (lf 140203773485231) (lf 130854501072956) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5838725143) (lf 1035935126880305176) (lf 5838725143) (lf 5838725143)) (node (lf 12953526453) (lf 900825489059872796) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057749) (lf 8707601870102859120652) (lf 68725987057749) (lf 68725987057749)) (node (lf 16443416757) (lf 8781713137456840015942) (lf 16443416757) (lf 16443416757))) (node (node (lf 855771350710796430) (lf 783720902490964012) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9298010295745849426076) (lf 1135017068535447592) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 123709958095056) (lf 8707854072781503954958) (lf 123709958095056) (lf 123709958095056)) (lf 14093889002893577404510))) (node (node (node (lf 4630618117) (lf 3424553) (lf 4630618117) (lf 4630618117)) (node (lf 101716705222793) (lf 1008922877850550356) (lf 101716705222793) (lf 101716705222793)) (node (lf 110514274869385) (lf 1135023667752697940) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915945) (lf 140752253354076) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11745353871) (lf 3309929) (lf 11745353871) (lf 11745353871)) (node (lf 4362477613) (lf 9150296715071022415900) (lf 4362477613) (lf 4362477613)) (node (lf 12544308438262509879364) (lf 120955406614536) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8657952849) (lf 127557308317776) (lf 8657952849) (lf 8657952849))) (node (node (lf 101165338640520) (lf 954848892238331932) (lf 101165338640520) (lf 101165338640520)) (node (lf 138001528627387) (lf 8412724189696705167388) (lf 138001528627387) (lf 138001528627387)) (node (lf 123709890928797) (lf 8707709956493916209164) (lf 123709890928797) (lf 123709890928797)) (node (lf 8523833403) (lf 8781713150650979549278) (lf 8523833403) (lf 8523833403))) (node (node (lf 55528894308389) (lf 1116999921515298860) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114341567) (lf 9150611973642008690728) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 140747824168986) (lf 1876069) (lf 1876069)) (lf 1148555359906676926))) (node (node (node (lf 4764852231) (lf 3391803) (lf 4764852231) (lf 4764852231)) (node (lf 33538124849165) (lf 1026943873429831776) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695939) (lf 8412724220483030745172) (lf 1695939) (lf 1695939)) (node (lf 15906726115) (lf 120957285662756) (lf 15906726115) (lf 15906726115))) (node (node (lf 114361021612172) (lf 3449251) (lf 114361021612172) (lf 114361021612172)) (node (lf 1387172460931489828) (lf 6862963500321660567580) (lf 1387172460931489828) (lf 1387172460931489828)) (node (lf 122060220809366) (lf 8191345235418162102280) (lf 122060220809366) (lf 122060220809366)) (node (lf 13577380158383141290032) (lf 8560172052492199690288) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 8043618172539877081226) (lf 1144021518205829148) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570860077) (lf 9150359766565317345310) (lf 68723570860077) (lf 68723570860077)) (node (lf 105784551419033653416149022) (lf 1163278) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 68727329366109)) (node (node (lf 125905424130181) (lf 109964250480692) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197744817) (lf 9150422824656682041388) (lf 141300197744817) (lf 141300197744817)) (node (lf 134706081112293) (lf 1540156) (lf 134706081112293) (lf 134706081112293)) (lf 8658067521))) (node (node (node (lf 1188972293469052932) (lf 3162439) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1062952877965025444) (lf 1144040762276560998) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5302181903) (lf 78074452492296) (lf 5302181903) (lf 5302181903)) (node (lf 139104127590573) (lf 9445732855025110859812) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10537345157) (lf 702645114081869848) (lf 10537345157) (lf 10537345157)) (node (lf 1515671) (lf 8412499009715336232988) (lf 1515671) (lf 1515671)) (node (lf 6376104027) (lf 1146892) (lf 6376104027) (lf 6376104027)) (node (lf 8121131061) (lf 8191345268403510935620) (lf 8121131061) (lf 8121131061))) (node (node (lf 990895282651873420) (lf 783718703467708456) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 103916399665325) (lf 9371720700947792756776) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371950412022486253726) (lf 9445471634152094990350) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304224719037)) (node (node (lf 11342766215) (lf 1035935129162006586) (lf 11342766215) (lf 11342766215)) (node (lf 1728707) (lf 8265105209906579554348) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 129754184122416) (lf 1892455) (lf 1892455)) (lf 1157564759124410560)))) (node (node (node (node (lf 1204363) (lf 3162383) (lf 1204363) (lf 1204363)) (node (lf 89464347826477860678565896) (lf 116561655914580) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 98531217821735768159698950) (lf 1144024268595511348) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032807) (lf 127556637229126) (lf 8121032807) (lf 8121032807))) (node (node (lf 1206988890263601156) (lf 3342685) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1071961176731410574) (lf 8265096191712208519192) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14430150867) (lf 127552476479496) (lf 14430150867) (lf 14430150867)) (node (lf 1144045712696983758) (lf 120959433146436) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14429659287) (lf 756690508633669660) (lf 14429659287) (lf 14429659287)) (node (lf 12953526441) (lf 1008916278163537948) (lf 12953526441) (lf 12953526441)) (node (lf 12839492374438441861204) (lf 114358605185036) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 13872528070710125199416) (lf 8560289163674697580624) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 999903581552427150) (lf 837764098019508268) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362592303) (lf 9150539916047970631720) (lf 4362592303) (lf 4362592303)) (node (lf 140752589652176) (lf 90170288537626) (lf 140752589652176) (lf 140752589652176)) (lf 141304358985967))) (node (node (node (lf 11074084997) (lf 3522863) (lf 11074084997) (lf 11074084997)) (node (lf 6789194545579406164104) (lf 1117009268907638868) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035269) (lf 1135030264822464608) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474212521) (lf 140752387571806) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11879440525) (lf 3408241) (lf 11879440525) (lf 11879440525)) (node (lf 106114751783081) (lf 6862945485923151052828) (lf 106114751783081) (lf 106114751783081)) (node (lf 134705007206597) (lf 8117360100739585015816) (lf 134705007206597) (lf 134705007206597)) (node (lf 7315726417) (lf 127558113624156) (lf 7315726417) (lf 7315726417))) (node (node (lf 85232590831888008332066826) (lf 1008892087766876188) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1126004373065261210) (lf 9150611967044938924060) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1008927827197329564) (lf 9445615748240659480588) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 16980598971)) (node (node (lf 88255274414894044026257412) (lf 1144021519279570988) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819226783) (lf 8264925065921484406828) (lf 12819226783) (lf 12819226783)) (node (lf 64328745918533) (lf 1343524) (lf 64328745918533) (lf 64328745918533)) (lf 70927023841377))) (node (node (node (lf 13355786375) (lf 3350935) (lf 13355786375) (lf 13355786375)) (node (lf 11068532865974057410572) (lf 1135030264486920288) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1794243) (lf 9298185957018279116896) (lf 1794243) (lf 1794243)) (node (lf 1126030764565946594) (lf 6936768495413189017636) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1234031379621265427) (lf 3219847) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 16443187381) (lf 8264916049926136627228) (lf 16443187381) (lf 16443187381)) (node (lf 6510272597) (lf 9445777875628221857800) (lf 6510272597) (lf 6510272597)) (node (lf 1666398940121808978) (lf 8707800048277673082928) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 51131384569883) (lf 109961767116830) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311925) (lf 1117002669354844190) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202833862871) (lf 108861181181966) (lf 140202833862871) (lf 140202833862871)) (lf 114852675792889672658288700)) (node (node (lf 6641602578041397330052) (lf 1026927929504596020) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197695665) (lf 8265006130714777223212) (lf 141300197695665) (lf 141300197695665)) (node (lf 134705812644005) (lf 1802332) (lf 134705812644005) (lf 134705812644005)) (lf 8657838145))) (node (node (node (lf 10268778629) (lf 3342663) (lf 10268778629) (lf 10268778629)) (node (lf 8707709976289488437388) (lf 1144052856904466556) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448519) (lf 8117206978352254140424) (lf 14027448519) (lf 14027448519)) (node (lf 1135037413930598572) (lf 108863462883376) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14295441541) (lf 878296495538143256) (lf 14295441541) (lf 14295441541)) (node (lf 104465954029718) (lf 9371729701549977747484) (lf 104465954029718) (lf 104465954029718)) (node (lf 14832853203) (lf 108861046964236) (lf 14832853203) (lf 14832853203)) (node (lf 7852564565) (lf 8560289157077627813956) (lf 7852564565) (lf 7852564565))) (node (node (lf 52231030431771) (lf 109962438205480) (lf 52231030431771) (lf 52231030431771)) (node (lf 106115557138589) (lf 9297969753449839362088) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010329693) (lf 120955809267726) (lf 70925010329693) (lf 70925010329693)) (lf 139104664527069)) (node (node (lf 11745419399) (lf 1135014320964337722) (lf 11745419399) (lf 11745419399)) (node (lf 1459212463387459588) (lf 9371909854331165917228) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 128108608643271) (lf 120958896275516) (lf 128108608643271) (lf 128108608643271)) (lf 3162371))))))
set_option maxRecDepth 524288 in
private def p34723 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x197432d86eca11b013c0384f0b83ca0b7417f4f079e263c2c23c8f069e2711bc2368f129fcf13f48378fe70ae5422e04c8468a1131e8c35250878e0a1e3a842c73f0679420e1fc86eca1030c841f0507f8982042283ec13505fd41ee1f9844120b1207642f881ca0f31e7c352489991be226283bc49320eb0a9406d507380b2036a837c4fd0f4641ba838c4fd20df16442b9506d87e6011c2f0840ea0d702640718790a0d3038c2848150a0cf00bc04f482b813a204c40a88dd11be20ac406813f000a01ca832c7230dd93c3e2c68f0ea0c700bc03947778b0e38323b5c76b0eee1bb2830c05f086e10b282fc5871c5d417630084350859229e2c68efc9083229c4204f1d9122227c24a84530a413c6678c8f1d1e4b16042c38f2e9e3b3c6478e857b1e493c662c1858d0b123c6282dc01f002202a211ec23d026a023282cc04b0982103282bc1ef1e7922e645388b8a0ab01342084575864a04da2b8c57508b215c2829c45b08c615ba828c12309ad21361de884ca09f0ddc174833b0092071c071802a94f31ccc3de868b0f31286604c9034942b286450a87d714f14136038881f903e2374405504b99f205746f850498132025c0cc504780a2411604f881511be20340384887910e1152821c3eb006e12541ff904190da222a81fc037207b027c81dc4952073207442f8890a06f0c74083503587760cea15fc097057d40ce40b903180e6203e467880e933f267c49583571245267e1ac836d133d40be14c82010d3d3fc6232845d0ae6409c2b648eb9fe223aa816cdb305a540a604b902901ad40ae1948f62a053117424d8095012e021c06850278132025c1da8127032d2a860118021001e005c22e811f1541409609d8330a02f0bdc179819692df026404b901692bb0e741d1895d109625ba811c86111db23b44755021812a407e04b80d6a03b13ec0be813ea0370bec1f35019904221b646f886ca02f0ed41f382f7032d40567aa8812a0170fac01b900b0139404e3208f9aa023049c807c49f09b140361f5809f20170ffc804c81d10be21d2803c87b119e208a802c8a111ba2222433c86710d223a2423c8d7108d21564768854a00707d414c82f30481400604c8097012a3414678817d19c53ffe04c83791f793ff60fc8610857f0ecc15f4ffb8b961bb27fcc19d05a50afe0fa82bf05313fde0fa82989fdb0f043514fcf9f9e1f743ed8a0a9ebb085c1788f5d10653e761788f9d1059212e1de8fec900f201c4254ff58e721eba7f9c099012a007c0078109021a0e340bb4ff191da234250cc7cf0fba286241cc8c510713fbe04c80970aca06627f6c0990e8a0d0a7f5c86511ab235c46a4fe98e1a1e2a7ecc0991fb13f9e39c87889fcb20e446288d8833b2114469419983320bec0ce41a1878606827f1c7110f153f8638887390f153f7e40388669fbb0edc1f34fdb8b5217aa7ecc3b10675068604c8097024e06827ebc7071fa60bd43944fd58e160c743944fd38b5218426d9c863108b2394422484d8e8a1eca404c809109a0bc2500c865106f235c41b48af91da22ba4dec7050e51230e46288c292ab02644aa896f137a280409d83551b653f4639c86ec9f9f28543ef8a58834315ac0d04fcd8e8a1bb24cdc99b036a06c44ee499b936206dc4cd4fcb812a008400781e503c60e2c13d4fc9812a3f1e7268e8904b234627e2c25b1cf53f0e1d28fc18e6a0cba54cc8af11da20ca14fc7390f610a7614e82f9053d2a5654c84eb15293efe0d282048f23140c0a8478d8f221b843c64fbd8e7e0d027ddc11f1f73127c26b4fb78e0e2a927dac6e70bd93ece387878e9f630f3c2fac2f11eba21822f7c1fd0b62183a1f4c5ef0dc617d21f2c3e905e60f927d7c7790ffa14f47d6c3271f571c243964fa98e2617aa7d3c7eb1f4b0edc3d94fa3864a091245bc3df07ae0bfa402c805116d21be467886e9f430c8c3974f9f808e103a7cec8d710a110b61fa842c9f370c9c3974f998dc21ba42634289875a1e741448f9791e620f6462883c9753047c09b4aa78f46164c35284630ad9091e0fc86128487090c17a8246954b0c9c3964aa1823604642b7846500552a7e54f8aa1154a137c5534b9f86521cba5cdc3290e592a8e5518ba9175e137c5cf4aa395462e8c2708b9c954713942758b9a953f2a7455184e1153d2a7627284eb15393e561008f938b52183a7c8c7070e4d3e3e093856b07863e3626b86e90f653e2e1f585b900661002401c09f102e200c43784009f130c5c1f14f8790323e1645d889c9f070fac2e184009f030fac2e1803908013dfe33c87430e1e12843764f7d8062084c0394f7b805200842418f798caa11a27bbc03907d610040df8f7590e620c645388309ee714143764f718caa19ea7b7c0571edb0a0c7b04f6b8a1211a27a9c0351ea6027e047809e9ed300e47b3c20d1ecb01540394f638e0a1caa7b0c091015d3d7e19083e690ef237443b4f5d91da21327adc057015d3d664098f5791ba207a7aac8dd10553d4e0de8817105f233c4174f518a2e1bec3af40f7873a0d2419740eb81d603dc0154f4f891a1a9a7a6c1f905fd3d2e24880ba83af07140eb802a9e930c8409b4f478d363d161008614977318643138bb89e8707e43074f418c32168c2e24239823e135a114c23904520bfa79fc303068e0f2279ec5a30bf5073e0e081cf0055) (ReplayFast.packedGroup 6 0x124432a85db232546a62db8400a34f0fcc23451a58dd6135a8a7c475229d468e025840ea3431954855517188f645c28cfc31d0e55467607284aaa33700940f151998bce42d28cbc24d041a46568b990ee8377106c8038f5a822300bc126820d20ce206c40b8831101e21bc831807507fe001c09684ad03760b3c085c1110022042a8c9d05d22f94646126820d231f419c8689062a31b001c7a9518b805e084c8a9910920c546263b686eca30f17442f1840521ca150c8c2c67108d1460e28586eca303434404f517f916222142e2517d8cf243363bf876d21ca4334376517b84ca08bc02481e3004a04228bcc3b9210945de8b98ef2a2eb1954132867aa2e74344833517182fa02b28b7c5e7222545b63b986eca2d71de433c5169886e179c88651679026028a8b2c04d0bce104a7fdc5d71ff5458e3f0878aa2c3116c33d515f80c20bfa895c47d2255050e27c8142a2bb134c095513589ee44d28adc81d01394566409809ca2af10648aad15507fd453e2de914ea2ab21dc43551538b7a10028a8c1b50801453e20085f910d621dc20d514d8bb619ea8a5c557114a21f28a4c70f0f15451e43b880aa28b176433d5143806621bc89151418f4615b219fc749067d44fe0908125005544f67ab80aca27713d429f84ad07fd44e63a6866ea26f180421451358af614827b5c48d1ed544ce38985eca2634424200512f82121c540ed831b05d144b643583fea25701447b6512988c61a7a82ec1a720b9449e45088b0a24b189c039512389660ffa890c1a50055447e25e86eca23b17542f486eca23717e420d511980a201c288bc0e302a14456017809ca227012c2608412a22300dc1ff510f89963c1a863c43520b142ae24486010d45429602880aca0f30954833506f891210aa82ec5cf0bfa16d280ec0511ec1402e245806501753f9e07181089ebb1d141de833c9e7f0a0c7ad409382fa024c00280ac9e271804216423780ca224a113c227046e0bfa783c05708312a9e02888131eae3d8254ec02f1eb923962468fe691c7023c85248df87d642aa46ec08f2015235e2468aa690070fac40148cf8922431a466c65d20f108f601e823c91971234844409381264072464c4f115390ffe1f583fe88070fac20143fd87d60ff2200c3eb0801107e1f6841e8287024c0a141418126050220bc3ed082d10761f6841c88370fb420d413f812604fa058c091016102b604880ac88330fb420c48c5873a3cfa04ec08f0139028604780a08147023c05148ad9e0e11ac789489389124172434c48d20dd2176434885c907f21a441f485191ae2142178c8d705e1217e46b8892904f217c413484f91be213a005c8df001522ae46288ac9077231441d48a191ca232206fc8e501bd225647288e2910b2394455485791ca215a441c8cf112921ee467887a9053237441447ff91ba1ffa440c8dd11411b7e46686de90a3232c36f4455910a1152427c88308a920a6440845485e321441784801909e0bc206fc82901bd002e400800a8fff1ffc0054f5b88ee02447ad510d8082103a53cc3ad14f141462539050a0ab0fcc82a4fd78c5e3f5a3c8c0990f21054e04c8152829f02640a74155813205520abc09902ad10c61fa843088530fd42144f4b812e3d2a05dc0970175054604c815089570fdc25540a9812a02a2217c3f5085d10ae1fa842a8b6b0fe42da440b87e6102a209c3f3082510461f98410881f0fcc207510787e6441a4aec3a112b93ede31e8fb69f3f0fcc7cf48bb895a14fa452c8bb1149442e3058204a21321b44065107809a12fc2f48412a20b122423450e58a024392881c4590a7d44061458fbea1ff17342ee86eca1fb0fcc227840ea1f701240f140af80ae02441f6880d104221e40388073015a02bc20c8115075607b47ae4803806e09642e18802a1ef016c87b50f98bee191a87bc05d05fd3d76831807106223d7254cca99042d43d62718070a0b30fcc82c481190be2042879c70d0f1143c63ac8522a1df015483141e984660bfa0f0c1e900260782876c70d0f1d43ae18b8321020d43a6250850ea1cf062417f50e589fe1bb2791c03710053c1e783847308ea3c8a6d3cd0102b6369a429c2f110d2214a843c7f9210e1fea871ce2702be369a870c0250219437e18f83e0a1bb2b7438284eb15c9436e32586490b52185286cc7210ff9435e2248646881b0fcc2064cfb99f6368e6ff815d1b45435612a8d1aa1a7085403a50d1901a205646f8814a19f074412150cd87ee11a285ac3f3009a103a779c02f21693bbe77787511de541a604c9068913b227445d8870a19713f429f50c98e861eca415c02f1055431e3d282970d4943061da90c1033d0cfe1dd833e9b5336a40b0815f19e136a6681815b1b5143164ba89a3055a2662861c4d90ae1430617b83e0a17f130c376908f07f211a285ec2f5053522ce46b88b2a1770b740ef50b9893e1bb285bc6030e4a0bfa85ac2151ec9232646486dea167010c0b180e3021d42c62fb8644a15f006c0f150ad87e6110c82c50ab806e16e440150a98a4201de44c888a80eb01dc0008074a14f10fc24d50a58966402a851c2fb07c142661f990990a79428625f84b9211d426e1f9909aa13f130429e509d82363d2284dc04b0825426625f84b92125425e3fc87f506460f8284ac56d024e1362849d08f08d1424619d874aa11f)) (q (ReplayFast.packedGroup 6 0x12525e1cad717860d745e650d984a23f147444d37a1b24c5469b50d9a1b23f1468c50d99cd634ca5f0c77521b12f2e98f8be117960d1c5ec531fa63e2f341a98bc4a63f0d341af8bc29b7700cc898931c9b1b36340be8dba823b084c5514119823a0464015531d806601c298dc037013d4c662388f60a09b11c4028904d1ec14c5e3be8544a62b095473540939eaa3d5c23d8092a62716e420053118b96439280cd0191f15477601b91dca61f048c015530d8bfa1a8a736c6070861397e12d82591cbd39ae7368ed304ae39aa736c251049a39b269bd3091a6e092c68b4d159a2a170c6a6530b8e664afc3af889511dd0ab61cf82ad03da1cf2984c255049e094c689530788c619e2922c6f724894c1642a88e0a60718ac3108c48a01b00dc806530180a201ca97fc15b01413176033842c98b301240834c558c6a1cb254fca9f1192314e62984e709c63162629cc5509da3172464c4ef119213a462952fd8c623f4a92ec04924ba04225c8cb910c4e18ac6224b91972a18945c852fb9026027a97cc48309354bde0bc856ea5eb057427c813ea5e73e1c29052f191164ba2977c4f708da213a976c817102a21bc44583ff092a12b42bc8544a5d7015c20d52e98b0e1252973c7950ab14b9644e8524a5c70ffc44e852085b704d416d8106a5c30de408552df80aa106296ec5870966125482083fea5b700dc04e473d86161cf23dac7b50f5e0bcc96cc6e10e554b5e3208aa4a5ab080430752d38e72157c7d352d183ea18f412041538a12054a967c55f1f4e1ba411c4a01805607ec17f473d843a0f3e50083ce8e771cec39e8468a59b0ca409b52cb875a1e62964c00d0036079a963c43d00be3c4a791c3eb1e454b1639c87e30f0d4b0e39b8330a5831bec28e875ea57f1ccc3cc52bd8df60c3495dc35f05a54ae63e083a30795188e1d083ca8c37188c5ca8b930c362e42311d2b90c52188c62152b99892187462252b7a00a155295ac6550cf93e0e39c87b29533205c40a886f1f062a6420052b389fa12342345275809a49d2958c03504b2027a957c4910d454ab64488f5a9e9f1e8c7a752ab84c602a2893d1270bf54aa6326874d0cf94a9e25591baa54b116c829856d07861ec254cc055101a21e4038807308360c4454c52a38caa19e2950c839109148fe91f9116a537085c94d85c4a53f118c33d529d8ef21ff294dc88510694a66231853e9fd71c7c7f583c8a52f16448a05295808605c40545293898a447a944c04704d61764944529182c6445a947c0470bc208bc209826303c20414054528d82f20cf40ab527f805e49fa945c0df09294a2605484130a761a02943c50302a945062469140a27b44f4405528582ba13e4290517b8bb645ea8dcc6810cf61cec8dc528384b23a52940c5d91ee149fe04f927b902a49ec4458494a4fb196432b84bf09721bb293dc0551026205c43b880f00e2139c20c480188e2200424a4891904e224293cc1790ae520064448f572149037e40888908017002c06f8800a4d349a420d526f88d649ba93bc7790a79480e2f39202a4eb179c87e526da10a055a8dec46b005e46f4936527390f62232936c055101a21e49365271891e15ba937c055013a204c40b8877101e49b620d862121dd49ae8ce908ea4d318747b2526787ea16b42d4802b085e10b42439050a4930fd492452658a12067a891c0332245498e32a86a4a4c34064200525f831e41a2897c047225d492e38a924aa4bb038417f4873880221cc43a8831102206f492dc00700e5496619e874708d1495e26585569eeb3dd40de5255902201ca929c5a90dd9494628385052471100e01c85c30805493e02b84770159493643d8454a25f038c859912f0151492e0ed82e8a37f110c8df52498912424a923c15523d205427b6c47d1ed94916184871ea4870bf414d52418a8214fc387873b0dd90ef63a283bd0f6148fe1dd8154a47b22543ae523b8a1a142c91cc5d10bc61bb291bc4df083148d60fe85b1035548ce21b9058a46316dc7a9522f82f2445a916c12709b548ae38685eca45313ec913c479105148968e080a2a4470ee419e5221852a0a5c17f521f897646ea90ec193032a0bfa90dc4a709b148661568b6ea42f059c90ac0e302a9484e23481550e8e0cf2908c4fd0a79483e406881522294836072920b899e12aa904c1cb0055481e179819aa40b018403182fea23711d488d50e7831a439a901c26503c148068dd8468953307bc54c9056a3ff3d742bb51fd803607928fdd08f1ed547561fa91d49fcf059c7f351f9807e023411680d6a3ef04cc17f51f580d20bfa8f9c3bb067947c60568f59013947be3bf84c30a8547b632a8f6b81323daa8f5c54302aa47a61dd9084a3cf179c8ba51e584263d928f1c43700961304084810f0236478618d8136a3bf00dc2dc91dda3820272789c4891e25476e02180a8a3b3180432351d784e2011405451d58caa44128e9c24d013d47463bc8f62a33f1c2c8cf51bf8bb2443261dd1bf1eb517e626585f91875473e23d817d0161473604c80e3020e472e0e1802aa393041c38b8108a38f00dc12691c58b7a470e04f91c1a01210028dfc821237b205404f51bb8cb246e632b86eca36f041c084871705d146d63bc867ca367106c14085f70d4546c63a6851ea35f21ec44d51ad899610628d5d0e50dda19642345193812e) (q (ReplayFast.packedGroup 6 0x412480a8a6e9fef4b0ca1183309fe3025404b8ff114aa289424c808901a53f2e7e0800f0042078c9fa8fcb13620d241ce87b9056e0f24430885511da3fdc9f982c113924fec07b942394de1cd43f18a6aa7eb022451253f3812a025c0684ff794aa3fc651293f327ea19045334fcb812a025c187830d14ce244c3858085173608bc0684fc19c023fc47fb8fcb10c221541ce8865108e235441b94231f8229aaa13d41f13b95096378862b0e3d508e3dc80950fc2299c18794190716277437b924505a218ac0d6898b058e09e2a0cc09504fa09ec0d682a5058e0af44c589c90c564d7e0f682169fef0d341a3834b14d627744a187e30fc203e452a941914cd3f2e1ce832d0f720254010800f012e507413d82791f964d7c1c489dd03ca231415889c907823fda7e5c0950f7250747e58278a84306b4535935f0712277418186fd05a14d7e1e28dd5072a0ae40e6898a9f97025404b80d101ae11747e587e30112126a7f8c39d078a38043dc809508ba025c537941b11de23d442288571fbe3fc44a1834b2586507409d80d701a209e44b390490b261fe424d80891f953fc61ce8e010f7202549af8a551fe229ac1a6941d04f60e244ee8303283f1bf4169541d854a0b1c1e4830b13153fc61c785391fe14d7e1e28e01012a15e43fc838f04fa3fc49af853b01f228e42768912a8371cdc1ce809727f61e644e48683057a0a72700c09908ce19e43bd8fbd13e61de47008a0f1fe3026404a817712860d2c67d4e018132119c33c877b0ef202543f887e514aa29bc0bb8ff1204e250c4b38da90a9e3802a0cc4f11225505e433875ca82b026419d834105e61b8439654138dee0b42a08c317281f1c44174540d8fde0c8c7b1540b922613bc51c54098a72167aa03c35f13e64fb453554058042003c0f38dbea507277404a8021001e26c40f3834f1a37393c9418d1aa80729ac33583571d295006a0082591bc9500604a8cf6a7ff1c1439353fd8e221e229fdc68b0f961cdc96553c781324f1a9fcc7330f354fde1dc8342a7eb4fcc533870b15494fce27584f1147204044894fc9812a3f2413c89b09b670b446d983caa7e30ee435253ef8042003c8cf8f9b03c94d7e04a8021001e079c9af81e4a7db02641bd8fbca7d723b43cc53e9a046188a80ac54727cd04fe44a88d2814313e409f90150141409e04c80970332119422e90270fe21f942b6507f801e007c83f53e78e6e1e6a9f2c099012a0e3429c8176a41f00bc028920f00e54f8e1be827aa7c316dc8ee53df8e6e153c3cd53dd88723c4a9edc70b27b50f3e18583cf042d4f6e18e872ca7b30c7438582e8a36711dc8d953d78716150a9eac46727a7099433e53d18f661a7a9e7c467012a0c640e6827d05d21c54388867894bb0dbc7ec4a419482297428e8a34a79b1dec33e53cb906e085a9e4c8ed106501be407806ea78f0ee419d53c584d219f29e1c7850cf929069e185190a3629029e1c9370a2e25429e0c3f507ee4d029dfc70917354ef6803911aa7770bec26b48a9904e22a29dcc38307c9495e27b9256a76f00fc16c823103bd4ed60ba93a882d705ac05451d3806a474a9d9c7830dd94ebe27e8481275d20ae047882aa763150429f84690f061dc425d9082a75f163c2b9532f88f64cba9d4c04527514eb6376908f07f24aca9d5c18d01c6484a9d4c26d01514e9e192823ea74b1da437653a3835600aa9d0c057223501de03b8522a73f1184015513da27a01c29ced1c9098e0422857c00d215d4e6e00d85ef0859479601891e4a73311fc21d939780be10b29cac5a90c193d9602a8f65228e446a9c9c2e103bd4e460328f12a71f059492f538d844606940ef538b81c204cc086413f82ba04fa9c4cf8701414e1e2f285d30dd94e16228847f08994e0e24880650c0e10b2934c03311162224446886d10ee203c93484009e0f11dc78353818caa4acc8648468a6ff176c9bec2711ee146ce02b8f5710ee46cc7b042e383c607840d382e30dd94dee01983fea5ef163424a440b8866102a783c8771eae015c78380ad09924bda8c5c05123154de602a841aa6ef0834039537584aa027a45dc159117522761ff889d0a3d4dce2ed8680a6e310cc206515b8a46227e8ad889ea6df164c24d52f3a5e6028a9b6c86f07f94dae3bd8680a4ef13f42c89276a6d34bcc05047978e661e5a8fac06723e94d9e0498812a6cb0324224536382b6024a9b0c04708254d7e163827aa6bb11d420c535b804a004c08650e1809243840f34bed980213bc5f65359814e09ea9abc087026d4d562c18e3aa6a70ed49a15351876e4d0a9a7c217269b4a8416a534b867a05529a4c88f092944161fa9104a68f014423890a5103e4c729a2c065091610aa89bc489226d4d0e19083e2a683047c26c533f85f60bcc09b533d8c962e44720528b80a211c49458070a3fb00348fe504580a200bc822533b85920f9299cc049021a4cde01281e4a66b0104209533388ee3c1a998c47109294cbe0be90a4a65b095c051532b82e6042a994c535264f1c3c3c340ff82ea02a2077c0ff01de00aa992c4d7153d4c0e0d2845f08ca00fc02e802a978b44745e1c04d08250d861b0836706aa305a5cacbc306a22b541a38ad886a32f0c1a5835117892e4e9818b950c3e2e4a991c26525694c86028913d00e54c7e764825b1d254c562368bcd8b02) (ReplayFast.packedGroup 6 0x1ca0a6c14d067d29ae7ba840094cf038c0ab4a6388f602b252ed25510e9295621f90589493127c26a4a3989ee489a512c43f234528662db91128d4f0dec8bc46a18d4e116c350419da82606749224a0f81c6053a4f9c3f500d244824eec47323591a7634b869d08d127263999417257126c639a875e93371be439a86670eb9262e38082d292df026404a89679b5233ea4aec1f10d123cf24a1c3630cda1d72379c6f30c520f2e189871e87230da40dc82d0857f0ea49ef41a188ce117404b902f053903de1c88a67057e0f2c4c582cb141e1f7423381a10cf626c407b80950042003c6958ecf04b6096474c8e5d11eb0b840f343cb834226c407b8467012a0f2c47a867b1a56096476748f5879606840078021040e078c07b8e5c87970684233867b0722299c07b87dd0f9e1f6c3e18a0f14d6295453792d30e72292499484e114710e460d080f708ce0084007919f03ce19ec1e58a6b281a1c147b18a0f064e262c4cd8e5d0f961f7c5378a5510961ce496287890a720e421e5c467034219ec15f89b101ee117433583cb11ea262c16582c10c6e283c4e48a630d461f5c3448f3a91eb0f2c30b81a1136219ac07b919f13ba1bf41b484670cf6008400781e7057e0a94182899b05a239e442487d71072283c10b82c303da27221e5c1a1136219ac233867b0042003c07b919f03ce3e6c7d0898b141e266c3eb8e78857f0684233867b0796283c0d082bf13610f2e0d089b101ee008400783cb14ce467c0f382b71f910f2e3ee81a1136203dc15b8e8a8343068450c8943141e259c533830f11ea29ac3e9896f12ba27cc1ce8a2510ca0f2a512c1a11432250c507896714ce23d453587d3012a25bc13d827912ba211ca10496f91ea119c33c48f59286283c4b38a67061e068407b8095012e4fb44f988f512de09d41c589dd0fba1bdc74582b1139207d480182990c2e0f0438f8a6f11a223b4a0d496f9432259c5338943141e0c3c0d680f7034223d40e689dd2826211443193ed13e60e743ee83ca92cf068407b800f003e467c4b3896f20560e3c083496f81ee06848cf8467012a008400780970cf209e40f293ef046a03424b3d19f08ce0254010800f04f609d40f283271ec619e24a1c1a101ee119c04a8a251286299ca0683230e561c244b3867904f5259e007801f0706043a4a1c1a101ee026452e838506e20e0c53589f3128625bc4b3813b0f9e36da52ec0f72675289607b837d2675286607b834514324cec5074a19868a068407b8a1913ba467c9e78a6711eb23d44c54a19868e501a47ac2b90fba3a2a0d0c0f70592283c0d08a6b27da27cc47a8347069627744a1919f01f20414a058a6691eb0b2450780f7143223d453387dd1d3123d650c81a114d60b2450782bd01ee3a643e588f514dd28660d08a6b0592283c15e89c9073e0b1c4c582a501ee003c00f838b071e277450c8a672056041a50cc30b0c561bdc3ee8fea91eb03dc233845d0e0a3d8c39382f3053e1a8c31a8a2483430b2450782bd13920e7c163898b06160a9407b87d703420f24432884711aa5094533919f284d0686233874d0cf20b2450782c713160c2c15e89c901ee0d141a6835f13e62774425919f14de299c53c93c9283103de04a87b91c0203dc4f9884b14de06849f68a6b12ba0a9416382c9057a262c50789c90fee0c2c0f683a314f223c447a88371fbe50741a2827d282a06b430b821692bb212c53793ed14d6025413d8279068a0dc41bb81ad141e27741d183030dfa36ca0d0c0f713e6380404c8095136206847ec8fbd278e283c53589c906c60aa44ae8d2d1f8a3b4a4aec0f713e606847ec8a0f13624f1c4e482a901323ef45358363143225744258a6f0f7229744ee8303079221844768a7894bb03dc4f9809903420d04370833b05e626c4010800f1542078c17441a1936203dc4f9884b14de38043dc8097068a068415283dd141e0e8c52e8fff14d62a844c5830b0792218447692bf0d0634dc1dc82a30d0e08045314d3794ba03dc4f98e0103420f744d88aa1059933c62888596954303dc4f98fff14d6212c5378e0108ce117416086a5139219ac3458ecc94bb03dc4f9884b14de38040d083dd141e0e8c15283450f72277418183c910ca218442388ed14ba0b044e4868b25961b641694a5d854a283c4258a6f07461ee44ee83030792219442380991316266c16886fd14d61cfc1a183b9059906864d881a1012e29745078dd505660aa44c589c903ea0ee414c40f79c0203dc5078aa119e226c469b83dd057f0afc6ea4d379c0203dc5078aa119e226c4010800f1a6e0b2c0f19411280534de70080f7141e2a8467889b1012a00840078d3703c64fd49f94cf1812a0b249f14aa181ee283c70080950042003c00f809715420b2413d8279070607940688085020d2a8607b8a0f1c02008400789b103ce4a0c1ee8fc9057f0afc15589c8857f0afc15a898a92271c2496b40f781ee3f0470081a193625004a0240f79f8226c41a4839d1c021ee404c80971f963fc44c5830b05660f24430886310aa23b444a80f714aa33c44b390490a8e4f9c53781a1078629240cb84e71542244a678c349013202546eb8f51128604ec6788dad04b2367a7a8ca5506921ee41c68a6b0e6a3d4480a40f786920e743dc8ff71fde259c09d894327ca29ac39a80f6a02b041451c4fef9fde)))) (q (q (ReplayFast.packedGroup 6 0x140c0b68540a8d70b84a3551eb80aa47aaa83c595093551be0b3946ea423163c90854e1a9c2135a87ad44500aa43d2a82c4630956423aa2ec50928b94dd62368581207d4c4e6f2803726ea205c43793131bc5540e0ad8e04a62f05cc98b55018d9a3902a7fc46b207d52c607094b086eb0ec41ba9084a9fb08547b254fba1ce402a794c6af0d823ca2a7cc3f9034e00aaa7bc2010c2553d64758798953311ac54c54f3862e0bfaa78c2591c9953be2368f36a9db16dc79154eb849a396aa74c5f7082d539e25992e52245539607284c6a9c71a6c32254e1893e0422a6fc2dd0215537693989dca9b7222c87e54d98eb2057c29154d783ea0902a6ad4c31bb9534e43b8db69473193c51c4e2d878e38b2a68c49f0472041aa67c713098d53363188430a997009462c54c98c9e11d4414525b8c9e11d44274a6b80663e042e1824f041a21d4535881124b5531e0388073298b04b41039338a98752d46ea54c185021a829d6c7690eea4eb2a5fc747068152f621584310c021142a5dc60b086152e68918ddea96f4b746ef54b58d8e3792a59c88b10da4dec446880f111221dc23592df09c64c72a58c0e3033552be4369122a95b00cca55c46b25b952a60b8853e97534144087810906362ea2a53c277252952960d385b4a94715f464e54a1816e1a82a4fc6010861527682e86eca9371ea43a5549982e2150aa4bc10f004a079a90ac163242945fe2d1917f0bf5228645088b10c395256436937aa90704d4a41524385f6490aa49c3b507060f826e6c5c30b723732a48c7a30b221feaa47c35f033952367f2871ea91700e496e5489807a04cc0708108a90f4104a0a423185f2066a111c23104460bfa5bdc16502a90aa615982a916f5521608d82fea9070b7462c548182660384095547f82e614faa3ec0bd19ed51ee35f86ad1dd951e635d86cd1e7151de2598dde87730ee414d50bb807e08c485d547585c24caaa39c19527af0a5c8055003a0a200aa1cbd0b302c6140c94a93d7200509b613682e102de0e5aa38c2e1072507a611281e8a8df140c2a14fbf8c063efaa36c0e302c60422a35c0e302ca3162533c50914cd51a69208468a8cf0ed41f054658f064392957c655255d4eae28193aaa42f140c90b546380b20194226520983ba48228cdc01123355186115922985ba07826d4cde11bce48a46d040e982aa03a48dd4da3813636a46d14e2782c2389aa2fca6702ed51760c78f4b28b700640ab545988c619f2a2bce0702c238d2a2ac49f098d514e051900907fd5146134944f8f0a1a02a26cca50b16326aa25cca30d6e3292a1cc7852872512613493c2a88f19e4231853ca88b11d496f526980aa49a2844c48f05261954844511b80aa446a7f8cff10a45510e090811b18b15106259900ca87f123c0c782bd017548be0b2922ea87b038c0b2804905c2043aa1dc50d230550e62318540a86f063c835543588da4b72a19c4630cfd4eae04b906b02ce4eaaa18c4b30a4d50be228842ca85b005401481dea857123c05d54298e2a0ba2a13c6e10dce17c2a12c88d21f9508e09382fe87330e4c0a28398a8431dec7c1541d87020782957c601255d506e82090fca3c71d343404fed82463fb2535c03914d527263e089c8a39b01248e64943a3c641621b0c6f9128502860ae80a086a30d841a8526f805e49ba897d12f26c1453e01c914ea7e709949f9419d861206721c8c6f9072129060ac8a40a8331f3ca12510f88ee443a97fc25b25fd43661a290d89cbf095472f4fc584aa3f12464c12d11910b6e01e82daa5a30c9c96852af85264abaa0ac03922a54f9e0189152a2bb019c8ae514d84ca45324aec61912b94e2e01e938aa71b00fc9c652eb88ee4baa9b7c3a927cd4b36240936e9cdb12247364c558e123152961c11f2599415e1d492c28c3b187482b541187025042a09c7ed2055502e023840ca80f047c807505d8cb64172a02c45b0cf9500e17081e0a8030fd423453fb8a0644129f9c23b007e176c0f0917503c606940d386810ef24fec00d93f2a7f710f430a919f0c894fce9f9808ca7eb046c0cf53f3a056192a11ac03f046a176c24d808d0c96163c2ca823906521b9439553ef8f0a4d222abc4f70aad40168028558a73b1a147b04fed823e13449ce4f439fda1a7a319c5a90c663d0a9f6c03727cb11c496e539380924e4a82ac5e120a922ee88888bb25b54f8e02380a8a0d7059c83553df886e44329e7c44122194f262809238a63b015498e53bd88d64de29a4c50302da150a7b7c05708ee4ef47b753298dc61c1c978c6150c8d4b4e194872aa58b015c91b52b988e24ba2941c5b71ee149fe3318828a4ab11fc2155227890e11a28f5d0f5083146b62599134a2f303b401551438a5611a2890d143102d43f6236857d0929424e256900ca107467c325504984aa237a817c469202b0fdc8414a5d842a29747c5500382e2038c28191eb25213ffe01992dc9fef09c433f4ff188a612527f7c16324bd3fae38487269f9746cc4054fc987e612e429490929f8310fc7a84f7588d649fa7a8c5e121693cee0178ef321a24dd2769c3ed09ee11cc4144e79809643f272ec80f111a4ba2700c7930d3d36de02a89dc9b6710fc2ec840e9b3f14842368d379f0a4d2267dc15d222a20549784aa182ba4da2537c041086e103219fc86b10ea3d5c4088f61055e) (ReplayFast.packedGroup 6 0x419c4098817201a203c43784011b520a14833881710de52e26d4c4ad1b5221dc01b8f7b1bb536a62db9439006e4c04103812d08fe10e48ec849b0c96163c8bd85390cf219341f5808f1b513dee23b91ea8b1b16341428f7b2a3240327bdc58d1aae0a147bd803725cd16366ab9533050a00dc8e18ddd08e240fc8068579095a511c3bc8471207e3dec2c68ca4aa2f09a434087812371531e0b08d5aa873485c83583bb2871062e0c582fea873514419e90850cb219e293dc46b24f545ee8bd810b27b2467c9b5c26926d5498633c923788c6150a87cc5b721f1410601b92369ef7403401b904708e254c2142cde32a66410414280cf27c24fcc6ab803728723772142d5330492410412b82a51aae531c024822f0bb64dcc8b0929f03c65184a8b81a5034e54bc7bd80371bce3244142816124c2377aa63d04127c3095c6df52618ef2531c7b184390c2a1912898c15927c1432e2c790caa083375c82080cf1bc6355ca99913102b24982898d5331aae44c4930d55d045e4982aaed1e324c3477412482a50b6e3dc493081b5241e3242930c037191e0a146e85131aa6655746ab80372ac6081c11795611b7e324493093010b6e44c2ab1d5332aba355c01b91e32ac236fc648805124c216dc2e585d7080221ac7ab943b0132445c0bc80ad249e11f46ed91d51bcd498602882491ee24a7c6f3911708fa05e499080ad036a4982ab0cddf2abf05746d0555d8492513c3c294490b96175ca2c940508ce556e2308543097646aaaacce3302ba36b2aabc0e3080216dc94f92470d0155361bc810eaa8310f421550419aae375c6ee8249006e54cc82091dd013a16dc40a944f0d02222c3bd93311bbe162c6f45041849254cc01b8159208250e69f28ddea083513ca1c85b70af210048209330aa670b6c6f251e38bb6546a7f8d1e31fe153063b386eca85b1e1433f52e7a7ca32da6bad0fd1ae94b1644492f6a3bf11f427d817d25cd0b6e8ef80cf05b5144e7ab955685b70b6c289954085b70b6c12d8e8f0a260b6c33086bf263d49fe2fb94c09e0b12cc7824549876e1a92289d1df0a26033c6ee4513a3be030c8ef9537258e50b411d8037013e3c8c40985b710ee144c32385f72a99144e8ef9537285a3c8c01b809f102a222c4098877201a4b1c1f58d570d8611c4998927f0af2144c27a92c51c3638942a493750502387443487a322821a8409386350c0622dca4854bd89be4ccaa16c25b05b6375a146c28d28590b6ea9991df045a0b6ca5e5557a0d655560bc924e85b7477c06782daa85b0a4417f42dba3be553c11682492726008400d802505c250b401f8ddd2aaa1b0c0ac86ad1bd2041c16d8de72a6a04cc1488a00aaab19a48ee55539eb61a249755551a01a12cc65b54c7aa0e1cac32551df9922064e0c994c7018e477aaa7c2591b7d477e46f825b2a66355c6eb8f8b10ea20440289063040e237c12491df02b2185c33083fb2a7d552e7b1872b0e12150a785c049003601847854e3f899638faaa3c15924bd47a6835921723d251baa63cde30326031caa39533032608bc79185b72a96191c32585f7006e027c4098877201a12b479185b70966531caa6cd5725d6376aa63c09f102e203c23f86012a9a0144a63919f2a0e377aaa6cd631ad6541c3558d6caa9700dc04f900d0872204c43b8d57208e138c9998ddaaa8f551c0c9554990224462aa3c0c71bc654cc12d822f049200dc6ab8dd72a360b849c985b7004a10048ee887502b2204462c812d2231064e0c98ddcaa8b4dd471c510180ca08843059100aa8727cc873554191be378a0c9c1932a7954fe02482e12a364e4c01281a71f52043aa9ec6bf1bc554e63598de6a9db21dc409479182da1e420c9c1931bb952f6a76951a8327064c64850b784c207841668fbf87ba467a54cc7252439064ea5e80372a7a027c15286170d5a2a64401952f1b8e08bc0c9441d80c63efa0c9c0370d5a388c04f881710de203c40988771e4616dc806880307f64dd489186c30892107470e8e1b0c8e192c4348195032642daa5ed52f2a7a1ab4a9c900b00ca122c1fd8de70c0252f435093750ad63782a9ed52f2a6608bc12d82492a72375c16683dd0d8637a2a9dc7ed233d54e614995378d5a379aa9ac3dd059954ce4018dbea35321b48d4553189da40faa97c09b01a554b643b92deaa57143c23454d3a9a6448a7c6c601226e317434f8f431f1954a623d8828aa4f0984166442f80be10ba142c285013954968fa84d3086144f6028913caa4713dc28f54cb85c2532aa90c0250026043a8ecc43923b1532ea659392aa3f13f47835237813e11c402b8813207e403443b9236aa3b21e46db51c38b6e470aa8dc26128050a1623e80511026205c7ab880f015a3d841428070aa2b1224300951518ba544c1144eaba876055a331c82310f6443a2a4c037011e0fac238809f207e3c8c40986631eae20a40588f5b02f215244348eaaa8a700dc259816128a549fe047847124fd54662598eb2aa2f177c38881e0aa2b12243008f130c923174034872505fe544e14887a50d412a7632586490b5217ca142c11307560a1454e4a99806e2a62a69d4d310d5544640a886d117542c62ef85cf0dd9107625680371ba6389402a90ef00e2081c27194c7083a467c858550f8b2a4be2a86c0650855542e01b853d0a8212b40ac9452aa13)) (q (ReplayFast.packedGroup 6 0x1f7463455d58f861f2c3de8c2eaba70efc1504c698fae31a23e2c7bb0f8a30aa68acd150b7216f468b439789820e5aae8c50302ce14fa34ac6950402558a5bdc50d16f5573e9ef843700be499cadd54dda9ba1252aa6d54d269157362c0849524e6443aae5d36127c619dc2a151b1a6c219e425691b0a21b0104886840d0e2616ac2f64153a8be054a913c50901320fd491355c984e603fa8edc27323b540be04a929502e240baae3c2f52ac551fe2c7947eab8b208443c9552ab8700340348f93081d57060c78572a4a714142838463091a1e8c95a867b0d3e1dcc92950a1a142568aadfc77b256956f62c992f8ab774f7c8998a6eab7305cc2a055b78ad21a92adac8e90eb940be8178540ab6700bc05155b182d24ea2a15c059285556be0fe85b10c2155360b980e32a9a485aad6c0c301d5452e23d84cb22964cca041c11f084604dc90d861100fa020c0fe802aab530c8c38387f30e55523e3e9948ea6970b44950821a9143168c4504b95a80a1a92583c0e3290602647cc803f21ee2c1c080813305fe088c0d281e500561c4c80a4b0781c63e648e4946b098e12849a54b038bce4f3a1a8cb9506a22c1c580834916052c1e1ad834f160d569ead395a918521f2c63155ab84ae39eaad4c7c90fbe30c2ad3c7dd0fb61f0c61648f5809223d2ad2c6570b69404627e9141202221a2ad1c3f32565568639b832e8ac70acc1e4455d8ac61574234559f8ef24ad2acec15d01394aae02292aa94c70144531559b8e121caaaccc3b707621d2aacbc065091610b2acac4712039564e132822f0bb60782ac8c6552565563e06194d4aafb55f47b052f7917a4bdc369558d8bb210d4207558b8ef609d2ac4c04d03c941ce8398f4aa5db00dc8ee809f02b24bb2ac3c5d90cf1561624980daab07114c971558182e61e1427e8542aaff05bc9f1557d9eae55ee44492e8aaf300cc9f2557789ce1252abac04b005555ce14984910caa1a8aab8c303068e40b4462556f826e041aab6c079026d54368dc877f0d014e8e032848b07ea025ca86842d20a218149d1556b8bae46aa801c06509160fd404b950d2736400aab4c239086144e62db91390a79559e260911302e613f490691a70a8616ac3b84b7b81c60ce45bd47a78ffa1fe439287a705fd55967dc8542aac716bc3074f758e2a1bb20c9c0bf018632440c984751bb9064e0c98cf71bba3dd43568249009637942ec8413298f12f426291b8832737740c984758d66378a0c9cddd032633dc6ec802f08ea52da58bd2dd1c65064e0c98097162e531c6f24b178326377406184150d06559467b8b172ac63792ab2cf7519ed064e0618cf703263762988c5d72621558e024822f04ca453486bc5db0cae078c0d2861521ad558612393952abb17bc0f1555b81c605daaabc4bd2a2d55461f981730f0a41642609113230e54c622c8542a3c708bc8f1552f831e02ea938c509031e49c2a8fc779288d54662db9446a79313fc9e45509a4f6027aa81c7790d01516ea2d80ba90fb21f44528554a98f1e140b98269289e5124a2c94050b96175caad54b98a12063c0a84a67831e299aa28c03128a1525e0718b7aa8a3084c7b2543987da13dc9268db6a8030c4c10b53f382b64cb601a932ca34b17bc0d591a50861197e2d5865f0dc217b28dac45b23694f864ce81b713654ece3748788a70b047c26d536b86e20552973ce8d04ae3942932c57d1a0940be3b6877f0cea40ba5e7cbcf1cb1105e2658416969f00dc4368b4f0801495627e859124a949863c29508a4ab1de4a8551d98ac2135a3b8c771276547460b08ddea2f7531c6b15131897603940844cb985c232e2823c821104621b44079125080132e60248cb89ef71c4c26386eb0be13c3ea818dac9e0b49940aa4e2780ae453a45dcc830b1e204c43588ba9c0b1b2474c42218456088417f4da99c0a05847194cb988020ffc2db84ad292d149627c8524979f095c7494bc780be10ec92a4b4f8b6e1a0258bd3e11bad20fe5b481b7178d1a3e23584948b1b32bc12b8ca68aa31a04a2c91310a810a160ae809281d703ac6f1423da70a500422640eb8aa2033c2a895331aae0a1401b80eb238600dc11e858d0d1e3a3c71380a3102e21bca8c83fe8d1f00dc82093e51c35163611e823b04d24dac3408037013e40344098f5710ee16347828f5b25d60a042fb82cd281a19122c6c037013e2054445904126624f94787423d847600f401b83f5087a017c323864b011a17fc302809f201a205c437823d0b1a1a3ca8c458d81321632347c037013e2054445933100da026c6d1817715862b6c16482bd162e2bbc3ef82ac8b1b08ec01e80e3005606ac13281e101f2555a11ec26926d640ac34040eb850a00dc8e182852a6615440758d571bb641046ee40eba7e608ec01e83f5087a017c323864b011a08f42ff8605201a06ac25691d1288e19e45e7846701d515461428da92aa20a1401b91c3050a54cc6ab858d1b520a945a7803707d6023c04f8813102e3d5c43b886f080232cc23b92eb2666493c7ad81f10756320c2a888290d1e3cf445a883f050d15462a88c9c990712042c7951e969f50e4a28803708fe10e424d858f013e40340cc8813095a2d3c163864b19722f3c0ac809319092f3e8bd941324c12d3e3408b4f0a723ef456d8bcf0276320a6d4d5330b1a355c1428037208e) (q (ReplayFast.packedGroup 6 0x1134513861914512ed62308679059202a455c862513ea26cc53683571a352ae64c8862714d1052e18d83b10296574c17449c7976a2ee45db8c66829b080c0fb414b87620c6c07c8ab9029643dc84e414bacca3f6418d83b1067a0bfc1f080f915720cec0a580fd13e608843a386e71eba42140a691af020207dc10284570a861a94774831b07c2115c110934302021a943069669059243ec31889c7033e030c84e49c78fea151c2b089392cc63bd437889c709c2287a77aca3f14fa26dc4e7851d0d160db477a49c794a6271c4c3966b86261e72b34c3e1044218bcb33c2c921f5599618d83b105860f82b31ca4314a2138453d4b358cd63a5249cc93d127213844a74b3384b61d645734ab987622ae488b833a9573116422f962c95670ec419e4ab195622acc599855316792ace2a7854d16692ac65598ab10a962ae2ae9c6e106793ba630b860c9a5f108c26c425384a6094412d8ee884a734bc1298d4aa35f069417f5179a41250a20fbc0fd22f107ce0fb81f2a35b07d405b95d293bb46b48d789dcacc305f4400565fa4e64ccaa43d48726291a5e231857720a61a5c1e085930f61597632e8468acb700d481e565980724f92853c593214d595e214842b0b52080c3768f930a1a19748825655898a2f12b29d2392225594624384fd07e602540b891130982572c29f94990b221cec879560382fa580ab27c477266658442648463228152a626094a8917713f445d564d9e863e0a8e0c0332382419a0ddc05708ee06eab25c7271f221c1433c564988e221ac4378f5710ee223492793330a9a1252b23c46b2c223812475c1cd0ec107ce0f9802a8f3b1a2c3e183ad0e3e23ac3ce56258e821ebaac1c4b32b064b72a60c4fd0ef249dc2a084ad2c493de604b84911ef1048642683c30332067c864812102a938fe71f8e24a47b0c8caa54e67a47a234a662ccc523761dcc2eb8680998b19ec33e85d70b965302655d6471cce33146555647ac8e3b8c1068cd8ac8f083c1098cbe8b77170c2dd8ef8ac8b36dc70d45b98b723842b21c4c526c13ed63708fb4ac8316b40d5552b8ac248b2a1cc6eb0dce143a6e6c3fb1b9a16e47204b6588e650e25aecb5d0d162d922d9c02903561bac37385b32a5558fe37586e3098d2e1e3108619170d2ede3108bb6ac770fd4b1d4bb58c56187c3128bb48b7316e46e785bd1c2558f630c86d4ac7711fc23445b98b7216ec6e256398c6e3ff236ac6870da958de828802b084e04a426d56358d161b563cc86d52c67230c479563180da04dab17c1b71cb1476e0b791daac5b0cec19e80e30a1a484aad8c2f905e608fa948d37f1ba529760198a5ca4030fcc9289200a4b314249489215032256c492c562b84e2531e2f394c722c958a6928929eac4f237440a8bff2c4d224692788910d1d589e445868eac4b056446e56238caa12348d356218d4a1a7c1008610ac3f13f488984c107e61204a3f9211234e1c3439d86710f11536e40a94daac2b48fc909560d9e864e02b01c5811001461e22c9186ab4709cc05393d90215520642a9480a91f423cad14ff99e0e3ec623191b29833163c60bc48109352ffeb0a881297ef0a5c7a54b59a602203443693e690cf1f5c1a683c910ce266a3b2c629036e523a3b0c319281d1b663b086d90ec92c1618581ef1f610f4618c82fe879b18c47c942eb87a20bac1e64b018f9631921b3cb01069e0da41b38b1296032c14580836d18312c161ab835516092d561b48357182d265e242849a92ef1bdc7fc924492e725cc15a82ab12ed25ce4b982af132d2d4e5a98bf716aa154c6014b5397fe2d4c2a58b5897ff15342a78bfea6130d241b1835b1831397e17a82fd026d34b674a93091cbe34b2ae7c0412b9d3d9e0188f66ab57010421b805f011932a665490d9841a331610a8e58995333141078ca89de33bc42e18e588f8f4364b0647c58f8e1f12a78c30d0c45107612695aa844b089420e4f298d8e3ca2a3dc25529e151e63639478a7f71b1ca3d4c5381324fea464c8c918a544be0b1912eabfb174cb0155a1818257f291fc0e3247d52061d495a0a41b1414906405b80b65202aeec26526e550661899418a437049caee41238246486a057c477015d4ec60b993b0846b111411a52138132484a8c3c3f3230d49062319240ac3b1d04234561b904220548e9406f841a00bc8e98f53102e001c0374b0781c648fc5835619897a43fa131c2632529585e3cf869e979b22245e6561590ee52f2b09c1792521584602b87a3091a06ee352869f050217dc0dd560f8f4645042469128ab9b11c4ae6552d8a9a54b2a6ec47300aa1604a6e54c987da5322b06cfc51d2934de69b8520ac170924976506d888641b2b04d59f1d314dde01893769cf3179c9bf8e78ac0f09c494a556b8b9655aab02c0472b19580e0d396018c0e5692affc6b7050d57f605f94d4abf710d4a8a55f985b653528a8c033101e21bc8a893009ed33da4406880b101e21b443b888d07fe4b7c26f8494abef224c006958cabeb1bac2f655f384e219eaaf8cf43053157be34f8f43219157b60238db2a95f44aca578820abd7012cac655e99f223fac84d55e7887e4be2af2c4c12bc7012c9b855e188724be2aefc4291f7331747dc55dd8ac23ee2a75c25529d5576e0b0932cabb3401c99955d78f261552735c3c10f61397e72f8e6a98d3) (ReplayFast.packedGroup 6 0xc6ca07804511d602a213bc23b07ca2f9c59a83b501f2478413b832f810e2ab213bd5d317ce2cd407c91e11272052c11d839b1b5a032c04a808700f209dc0fb81ab038e0cba42bc7f30c950cbe3dc8b270e6e30fc9b788ef10ae59b41974c3f8a8e153c58fc597163d09de07e8095020200a474b8277015124e608091d727b201e461f93c1127136b60438b089a2b03e40a58b3518930ed45074be7966a0ed40a58159141e2f9a621cc4918852f9e0ac8dad012a38a42308be70152003400981f697cf040468a823b07ca1fc40ac8e29246e118418d8dad012a2cd49258f0303560f943f9966500f256c45f34e29863608ec68a83e50fe236b43f98b351c523bc49258679267e3114042933c9c5336b47148ef182b23bc2714c23b2ba627e468a83e50fe21fcc59a8e291e023c0e18d924b0202052c11d95d31a2a0f943f88dad012a1fcc0e381cd17ce599474b4f018cc209da714c31b249604040ac85952a624cfc3528087010a192c5c88e430d5a38a268ac159166a0ed40a58a0f1a2a36b66eb8c5f9b42056c67b4c5b9c663a540af8dac987f02548eb81aa986f160482f4c35986a146428e8c3e986b30d428d8c3698af315c28c851b18b5315e62b851d18bd3bc607e80a89ddf069c3764e9785ce03b407e81f729f2117c23093c12cc5345674b8d152ba608ec0ac83e529aa475c9ec87f49d2f0c6c06581369a2b02540ac81010636503c68a929508ba071c0fb80791e9134560ac831b281e03f468a81cd015134560ac80fd1a2a02a268dce8d1d3e057c6d24d1584760f943f7831b02962cd41da8159141e492c6228be79722192cb394b9d973a14745d84b35863608ec1f049f984760c6c1d983e083570c6c17481f70dc606aa4f6c3b5033527361d981ff29e524de49b894a92df01a424494ba92ab0534ae9495196162c442758b0c926f24dc275893e923f056c6d2445d88be14fa1aacf0f1a1108ee622891f0296040418d823b012e007c22e8017012a0264232846701f20b2c16482c3137225444b78bb50a8614fc388940f28261fc459993430f120be41db86e90d4a255486d842b0472151c4e683550dea270cb35897e86ab27b44d487c306aa3a624e6c9f9139a26d434583551d2d254611d80f912651d4e4918467133e19f459a895086db064c64c423b923e052c18d87530e161c5477780f906da485c5f3823b05920b2c3258f011cb108ee5da864b047604da5f3c2c925290db63a9871502023bbc07e841101f203b43858711123e052c16582c90c961a0472c8f012ce6283c4dc80bf06da2f9c98f8da917d23bc43ac85ba97cf345469e436d97ce0db468d4f0195862c840da8ada9dfb08a43254ef5964e1eec5914eef85ce1d4a59dc0eb1d451d4e18d8137123e0c6c0a5875301f20ba4064810101da030c4dc8eef20b22cec751442f885e10ac24485ee9ddf0c6c762822d01da192c2e790e500f2033c9048457202a4f0429f85430fe21ce42bb859c9d8b1cac633d40d0fe615125dacd071b56056c7014b3bab5a34923a9c31b01da03f407c82e9123e052c0808bb526a64d0c1db8c6723c203248cf8ef51dde1d4c1328079019e167c599893522f21a0494f91610f1615cc374823915623b12599c5db0c951d4e0a580f926860c6c17480c91dea467c63383b701fa247c0808b3b0ea62cca777c3f3082201e49044b3396663c040ed864a8ea71e3477e840d0ea52cee3c6814b01f24d0c18d82e901923bd48cf8c67076e247c7778b3b1df7033c2cf4eef8f1a467c0648e992cda09240ed864b1e62514c6a74b338f1a2ccc77e87538ea63bbc74a47538eaa1d4c77d4efd968e1f0c5a54b338f1a3a6477e8f03166634fa59dcb3b0faa1ef459e4b3b968e1f6c59d5505aa0a1a92b3acb1b164a145c58f56739c0636ac0af8e3098cf0c6c63382e8ace3030c09b4bb5976a0c6c17488b7034a03e48f08079126a07da5dac31b07ae03b407c814b026e030c0648bb4923f185c9ed891eacdf25bc499566d964a2c241ab8ada976b2ee44b3491f85962ed448f82e7168b2d1407e861702022e445c985a9081a17aa5a2c31b26ad247e165831b123e4d5c5c9491f976a0b2c16480fd123e59b42e980f905ce03b41618617020243942a1877926860be45a292a70c1d59b630b89c703c63dc42f7491f85960c6c07c93571722247cb368b92923f25bc48f566d976a174c07e82e701da0b0c30b8101168a59a6953930393e6183a48fc94b0c56247a953c60b0caa1224ae986a4968b174c16182c92ac23f4c32a82f92686232c7a49385260612ac37687670f3e2e52565cb450c56187c5654b45959a18845a249fd8cfa516495349b9876a3c124cfc99f137227f41aa8950accb01f409b566389561d2c37655d3876e53ca8d7c0ed29f207dc1fa86109fb30ecc10094f29e0b2ee40cb4ef5876a283c4b34ee98b5205342128610989318643128c4898cf08b48f04c45810e3d2255cc5b70c4a2ae25dac101063650a49ec941101f22ed423280f70a860b2c4b78c25929618a448f4bb586360ba437193d92852185c5da82cb1849310e622861f188530964e3861107ea2e44212923503ed2ed618d80f901da03f4a0893d92852052c5da81f3029a271a1b6c36d06aa30925dccf05029d2ede5a08b0f06ae2b820a6c1fd02992ed617c8bb51e9a089c1f983f50c2e))))) (q (q (q (ReplayFast.packedGroup 6 0xf9c1d9807e81ff0c6c040838106fe040422e807b27820b8407e82e327b60df48f080ff266a0f4c06194f3029a271c155407b81020ccc03d83b723c20c6c3f583e70186467c113837d01fe040499a808717220aae59d8d2480f70204172807a81ff00ec07f407f80fe03fc155407b81020e041bf810108ba478499a923705120df41b7831b08420fe403d80fd252a3b1417186e307a601e43e34925a9d63f1a3e3c3f9005616c44e38d251c223964720947b0b862fbc60284e117f11b8e1fc94f321ee06a401542e383e653cc1e9824080f71b9c1fc86eb007e0b8c03d845d88ca150a210d0e52cc50e6ead883e6866702041bf83810202151203dc03f00f6472a197c03b01510aae06b8079017509de6d582771c610a26040837d07021a0213bc15d1a0d094e8ed80da847731c469882131a2107765a08b2b0a2e2cda040c23b0636020417c83e0839b0e9c812408386b226c2040c1cd0c2e4f6c0e680f901da2f9c11d80830c2e0c6c1208fa3010201ec04581c3029506ae4a280f70055052e49989350055020e12981cd0c2e03e45f3814b02020c6c56580830e2a50a40e5924b03ba16a47c98753256a46bc2f596650819020e5f380f9039a2b2c30b831b172209dc04182e90dc6599430883f50355020e5f380f9039a09dc5c88acb04a6073430b80ed13f2574c0a58101063659940414277984a03da041c2e701fa0c6c74b94f9005256bc2f7808308425412129c10104762f9c07c81cd0636503c15589f90e22094c13b80fd0c2e070c7d1807b0116310c49b91ae84ef04044fc8be701f20734388831b281e08ec1558253188a2e42129c0fd0c2e072c0ea8acb1fa616a430792a71fb60fd449b91af1dd210320e6c31b039a1c4412987ef0e55094e11d81cd055603f418d940f0e2209dc07c80ed17ce2cd41da839b13f2574c0a5810105120cbc3dc82530a8e2ac409b808700f2021449b833304724f04a7c900b0dd207dc8bc80d70c9611fc9cc96692736543c3c742538636503c09b80fd02020c6c0438079010a24dc22e87c7081a305c74889390c962ccc925920904a6249249ccd491dfe13ac46e47c781ae50ac839900b0176436c881905f1e3d1eee34592ca88bb2c3422e8b3c865f08ec1f242ab8fe20f92144cbe701f208ec59c82890f720f92144cbe7166a0ed413b80f9156e574c5a4854f02962c4439b89f915f60c6c0e6940f035a0e6c11d82ab2c6a124c49c820705110aae5888afb065e0aac572432f956e2d242a787370636503c0d688eb0511073619795d3039a08ec3fa83e48667151c9c28ab0865f073418d832f04ee574c11d814b02024f640e3813700f240a474b41cd86360cbc925827701f22f9c59a83b5073627e4ae9823b029604041f287b90fe61eec0e68af115562bfc57d8af70dfe2ab455e83cb11a223b49fc92bf0a8e154c341868715e62be411c93850dd6108c325860e839b0c6c080839b24961eec3e38b0f156a2d0c5958b3f057e0ccc56481cd2b62022c59043338e6a07b418983cb11a22154476880927f205ec19947c7863604041cd924b0f762aec58a87330f8d2aee37c831b0e6a1f1c5a48aad15a207b418983cb055e236441c963104392ab60e680852b611f1e33386f90d1629e447788f3112a230c3ad86d109261f1a49ccacd010a036a3e3c511026e165ca1580d68f772c4c5a58afd165e2d045a387370dfe1a2c3cc88f111aa0f2c567813701162c92197c27701f22f9c4fc95d30476052c49c85b70f760cbc55683e50d021ee43e38ae70cd23a223e3cabb0cda1f1c6994abb95d21a2c53c8aaf8cce58cc3694aad829627e45f3827701f208ecae989390f760cbc155893902962f9c13b80f90476574c4fc87bb065e0c6c1578abb133f021409b47bb8b6e267c5568ae715d22b5c57287bb290223844cd4aad8d0239ec86a8e94933f39ec2db899f21aa1a0474a499fa7b206b418d810112462b9c56e8ae9124a2b4c37d82af1576070c0fb807b048a18dc571868703e2199c8bf493984ee03e45f389f92ba608ec0a589391cf6267c9ec8aaf03aa2ab456982af1575267e73d81010636267c557caf705562b824cfd42903aa267c556d0d51d2a176c749499f95ce2b745748ad715ca2aec37d87bb290223441e5493981f22f9c0a58bb7063650a40e5893892a318ec9ed49398202052c5f380f9133e574c18d81371d2e01f4b36432f95d62bf41ab8ad2857f1bd437d8b4684ef03e413b823b02020f94633831b04ee27e45f38d1504760f943dc929524960afc0808095166a0ed41cd95d3029624e42c887f1026e311491b95310a86021403c8b910c961a9427f80bd08be07dc71c823927360cbc6c684cb163924e62a28b0d167a23ac22ec73716510afe13b809502020c6c2bc854508ba4a54a0781c72ada07da13bcbe7166a0ed41cd89f92ba6052c080831b04ee1c4407c940f035a475c3c6878f0f721fc43f7873112722ca44a88aad155e2bc45988b2d158a0afc0f68313055e18ac9e588f096532cf457a8b2916722b1c37a868b29ea2d1631583ca955b09dc38880f90636503c8eb878f0e621ba43c687ef0fe22cd43dc81ad17ce0ed41cd89f92ba608ec0a5810112a224e45a28aad09d60a2655b8b4915f62b3415f868b03da0abc4789635051220dc24980ab043201b406c4aad8a8e08e4558493981f2) (ReplayFast.packedGroup 6 0x103433e83328243020418d806f01da0e041be8715010a040407e808b010e0f4c38a94f300ba04fc2dc85a90b5a0812045c3e707660b8c03c82f908065904015407d8636267c0a6810100de1c54040837d06fe0e0418d82e1011604dc03e81210366167c2ce92372a62117427e91a70be60fe42d681f68367111422083e88243516433e85430b3e111422085ab0be1022e04082e101fa04040378715011616a4090840d0be50486037831b029a02041c0837d0e2a0404170812107ce0ecc04585a9076e0be407680fd044e590433e89fd0c2a109c07f412181020dfc18d814d07020df403787150822040417083d51df604da045c08105c2022c090810108220df41bf836f0702097c0d943d5a46e41649e18333953a0fa215fc3f30cfa17ca12fc09b0c922e4c72c825f04b23b220d9c41100de02041be837f0c922e4c17081b31a49097ea2c949704ee097691b93c283674f8c8ed83e881170c6c0a6813f01020dfc0458c4515dd022e090814d02021044040837d06fe0dbc1c0831b188a022c1f383b703660a9c56141b39d163bd4592408b988a0d1415283d3164a19ac0458b2d129a25245888acd057e1cd41d28fc303da216c42e883d107623a4143825d04be1d8c346868503661454414915881171f3c0458abf1f864c14371408ba8321bc446888d911a6215446188951f861f3c315866b01161d7436987310d061ec2090c08106fa0dfc0908c4515b504fe1d982c307cd04860a68101082202041be837f06de0d1418d85bb02420ccc5b58bf117a2506437887cf027e020a199c31b01020d141b7837f06fa1044080814d0b76048437d8333259e0f5425b87cf0b4250644698895010613845e945a196ce26c45a644b78df61044037808106fa0dbc1a28bd717f61cd424e8b57039a216442e885f10a223a42d087630cc21c5417084b707f617ca1eac3b70aca1ecc5bd89ec86671bec208808106fa0dbc1a2833317ae30343de83a926161a2c343893886671f3c19988e711c2235442a88ed28322ddc5b3873307aa07345a645bb82021044040837d06de0e045ba8c0b17e62f64189862b0dea215c60787c30b76234438f485781020e04080837d17e6104460592cf09c22ff2090c5110a3a2dac5f88bd128321f3c39a88d110aa23b40e68b51076a0f9c1ea8bf50aca166c06381208f8f057467c91db1bed16ee42a88ed0b751b8e39a866b0eba0afc3788b2c81172b5c5898b1516162c443358733057e1d7447388d528322afc0458b088b7702041c0834507521cdc0e6905726de1e6409c854713da2d747ec868716c5022e045813687ab415c9b781390a8e27b2199c6fb0b75053604082e101da03f43f583d507ba0404208806f0e2a0df418d8137010e021403c8333029a192437185b9881a17c2201d3c10805104620887f3233d104604082e101da040407e806f12a21c541be837f07020c6c2a28f49233e3edc1ee83d50fd20ccc37185b903ba1d442088b69055e37c2208c9a708222ef23a8cd211d06093472b45b9a3b64f8c2f9441187662734500440387e60fe44fe85f2851302a4068424f876e1fa41f342278caa2e52037c10101020df41bf80fd015201ba0eecc352ce901ee6e685b880df1f1c622808105c203b4037807b05120df41bf836f07020c6c4cf841103ba089c8cf8857049e2e446a6424f933e093c1e98b910806353c13b87511681093e5c88d4f1a6239643a8824f180d089e0ee83dd07aa1fcc5c882271a62353472c824f17d22fbc28e8ae088230a24037808105c2311407e841112e5215e42b908292e7342467e85c319e91f1e037807b1a42020407e837d06fe02a230dcfc7049e343a2ddc08325821ccc5ed406f955625cc622807b051202041be837f06de0c6c07e80ed05c2267c037864b15b655645079497137202cc03f92350c363902037cc45010203b45558973013601ec1be837f06de0c6c03783d3044e2e44201827715b5100eb388bb880df311407e841101020b84555897300f60a241be837f06de0e0418d8adb08062ab4325808105ca0b8407680fd01360dfc1b7831b025a396477182770b7601bc04c8a0f0f8e33641da86e2955b0c6c040838106de0dfc1be8289188a25cc55582e101fa104456d840300f6237c7064403972205745568037013e205c437864b1cb23734201851d180d2ad606d958f01ad2ab67088da51892089a555c28901020b844fcd54f1bc926c639a81cd260a020a4b9cf4912e63efc04049738e163114040831b27b61cac1ea87e9010a01e40a6864692732f047ec8c0883bb315c0ee44219272108428d8517158924e65d08bb10a322b3a3e3d49716f6460a210cb9d158d0cce6ea81a112e5053604082e501da03f41be836f07023f64a7981fd00fe03fc3a59015029a0b8e4b98dd481ff119c9cf407f88ca117c015407b81020dfc1b7838106360ccc080923723c2117403d807f08be13fc28084fd04723e9c07e80ed05ca3b1407f83d5044e022cb328645005616c421042278c963d3432140ff86360ccc08091e101020dfc1728ec500fe13f403d80850b3a1114325407f81020e04080837f0a8501ee076833301020dfc1c0807b00fe163c11c84a52ac901fe18d808107020dfc199810108ba01ec9e080fd06de485c1be91e12a6203fc11389ed270a167402f83d5140201fa113c5910ac2)) (q (ReplayFast.packedGroup 6 0x311c0a286670db105163dc8707188e1c2461c870518a21b8428e8b271336308c1dd814506852a6e3858c1f0e1230e43828c510dca2a6c61987b9187a30d46134c3d98662a6c3848c390fe6312261ac35f257a211443184e329e230f461f8b60986730cc6138a9b18ae30d45b04c578e1230e437284e3187a30fe61f8c4989da310261fc12723b130d63858c1f0e1230e43828c51257a2114431835f0fae53c2619c70b183e2a6c384870518a20c8c7d08c33060e212440388ab11d2171c085876387064cea2e3c6170e0e311c3858c1f0e1230e43828c510dde2fac33681b90b8a171c36e84b30ec530ce1a2835318460ec41f1499f864a267a5fcc67721d923ae29d8fb290bb0e2c475484786460f841d982af18290e461ee87b9068a1fcc3f78c4118a21bf45fc8beb0cd621746198c15164e0dcc61187350eba239c423839105a2311c0d681b125a22e625fcc6fd068a0e0c1b88b271846146c5fc808290bb1bf41a2866b18662c9c1b98c231f861cd442e95b498671bf428d86d911ce211c1c882d1188e06c47db8b98984b0e7c1e44c17862e0df41f04b11864242041f38345162120260f581ed101230524cfc11b133d303e0f7821c98170a9c9af4c0989fa1502603d1f50861301690280ba860f0c1ca0f48fb92c625ac27488fa97fb04ec6d04bfb924224a40db894497f3239c423941e8403080417f4bf5a02e519a5f9c69f04021a925f7c5e70cf52f9e01a8257013d2f6ead7861107f200aa492c6550d3d172625d90be8b8f171c36d85c88c37186c4928d2695ab0d4c56a461b924a186a5ecc04108192bee2be84f708da0a4c2488afb0ab205e405d804f083649cc87e4afb914a2bea5ebd01521ca3de25e9cb491ef12e7622f8b9c84bb1e1412e4ad195a248da5e8cf13226e00345d44bc1a2262b8c88e48f58a021cec2a1425da7862b4412e47818ede1e048b285e7097a3bbc47a4bb7898a1e1a232ca6f097212fc9ef805f086e0104232850124ce1bb25d0c09f102a222c98a4b9d969219e25cac4b916ef4394a344b67a79250ca5b1c47f0872126a5aec88b04922d3a3e9cc6318ca1f4c6164b598c0e52925abd0e50972423c8d34b5185ee0bcc0cf4b4b80961304aa64b4989fe119422c956a968f4944b114b43862e0c7c0f24b4188c209cc59ecb330cf92ce615c845f004e029c49083650696264c4bd92471f7923d613788f4966f05bc9d445df88c20fe41fb84570bbe18c4b0b86ec966b1d9c3b9901496671dbc3c0901490e700cc4394b31841a00c455b4b2f8086058c596cb1301b105a60b4826727c52cae17c82f304892ca601b8785278619e412491c2964b07b415794008d2707c43498f3c96430d0c1ca4b1d8caa592a58ac899109e4aa42914b1384d602a2588c7b903392c3e2848150961700cc584c05500e618849de4aff8afa13dc6cf4afd9f0a2bee44790fc95d312344358fb115d12be636680c91cf52bde93e916a95e711449c1433f80a211c4019833e95e312942b3850e8ac70c2c2b14aef8fd21ec2575c9f919ed2ba6435886f1e0e22342bc868e82db05b49434ad384aa2b4c6f24ae381ca2b8a572c4cf08612b8e024817305c212ec0874ae1890214142344add8126225a569cad3049a36fc56e85db1bc61ad46f34add95a616dc1268dbf0bb6378c2f38dd90d9a37742f282511bae092432a8483278619f46ef876f270e40548ee804905c203940ac815d021e3684250908a95a709441248dd70d021dec6f48f710d72379a568c46323de487a567c59129812b2e028915110464c6255fc037157d2b1e0288a5c80d301a4305842c943328640de4531892214c2562c6bb22fe4ef255fd1b325f52aee2db916a956f0144980881f1ed92ab60258db295571804aef4aa78b0e40f2520c4431ea1283e80892988a6314dc298853b213128061098b5893fb09ac94a49dd8caa51224e6c035230247924d8c25920cd26a625f8fc892ef4f3c2d495ba92e701547e5807292ab10fc207495192a212cc888886f111a43f46f049518b0e12cc4a680370136124c06b95832a8e36824a6c03702ba13e497149498096104c906807c9273084c6e7493788a24d12470c6550b2e232c2cf4887812254a242fc3c10e723e0c14f878b2b221e2242bc7e11f051ca6191872890770c8c3f9959a90130efca4246e3a1f64f62346c70925a504a6094930e8d0b22ac42445bb8e0206dc9a6821a8b5b042408682e102ed16ae23f843b09351686238846f19dd145602b89dc896f14dc263445d8a6a131a20cc64f08fa221a208c22f03c1100e30b80ea87ab3d6453143339eae222487e432fabaa31a461942e380ca122ca17425f954e419a113c02f29f906ce1848976829b10cc7cf412185024c62076c893001a10d489b865d081a103c24f90fe81170eac089880881030144238880d10f2222c88c9577083101f62f1920080f3162c705406f9e92020417081210102022c1ee807d082201bc38a837d06fe0e040809317029a06cc03c80ec836724dc5208751135226b427589b4829b0fe423082be81db01bc18d80ed01fa00ac2d6810101161c544cf80870b7201f4208808107021fd44aa8648824302041be837f065d022e04082e1011503fe3a5901481170c6c03780ed01fa040404284110e2a02041be838101160f4c09080870c9253cc87b81fd01fe) (q (ReplayFast.packedGroup 6 0x78c4d989a72a66260c33381b51a2d26ce4e5898d1366277c18282d086ff37a477788b1064637a41c88ec9049e0edc230845f07ee115c1fa837f1f424d0439586350dc23e943d8856f0d46046c146437f91620c8cacd8de907223b241db83e3002a009c4ea89db06fe04224edc7d513b527561678fb0916320cc6f4908b116220cc87b89d50dfa37a450290ed202618ec30b863512fa28445098305036e07bc33385a325361ae48bf513782fa368287bd19f1161422e3ea8a0c9d931f5453048b19d9237a21c8cde9072222c281bc4ef123503fe230845f076203fa458c7c30f7a29ea1c8cde9206e422c34688b1233e43dc4f287031f4256a41c88a2ea1ef1ef46f44391a02618d41c848b18f7a290a1c8cde90f7a29b44f2899314ea0c140db86870c3a0e44458508b8f7a1f2452f5037906637a43de8a1a90670f146f488331d9140967e689fe906743dc6f48833211628bc31d90ec906743dc6f48a6d21161a3452186ff145e43b480986170c6a264c8cf8a7506160ae40f789e50b4606dc10b929b204a20ca346c015004e1a34acd901d206d3f5e7eb86a2a1ef1f5c6f4501d87e60fdc29b901ca1db0fcc1fa90d58932111a85fd0730f92287284cc02702b2117c0aa89ff17fa25b2845c7d70fbe297a55cc45f004e055455c8150a1071c3c1f983f7098d0de6388873f06f21e22839c7df0f962982762c7df1d89415e27789069e7b0fdc1fa8f3ca0530fe41f981b1036a279453685f38e2a17ca812c8af0d56187280ec709098d406e1fc83f30e0e17ca7c4c2c30d490e061c08f889fb7118422b8549876615227ecc323076e4b643d84fc98cce26ca7e3c015059202a27dfc9bb1a231f3c4db4ab98aca2132176cab91a21087e03684488433087c17682189f7b4f840d881b513bd3ede23083f907e619f433c826f1e053ec600a802702193e9e2708a4688bb1c3c22e4f6d87860a7a7accdfb078e37aa7a8c4e911f93d364c987cf13213cf62af84d49e3f29cc3128a649e271ce480a4f038e0e17c2780c9cf0f9e274277dca2d0c56260a057c02f20ce2054057407980f2383277ac46108be0c8cacc83e29de33bc452d87cf14bd3bc63ea87db14f53bbe51187d5145d3ba62bc903c9d9f3b3c3e587dd14f93b3e50e87c3142d3b267648a1b0f9e285a764c7dd0fae29ea762c7dd14b53a5e1f98dd89d1308548ca8e2984aa3b3a6d6ca2d09ca28826d5c90909e228b26d2c4fb2295250651b8499143d24d64a084991269367e7ab88772aa53636803901c9a9b187c31089909a6707e430a4d1593aa0d4c4f44d11931a18ac53449a393460d241a689ba9347268c1ab8a1a933b26744d1834f13a926761a48347133933be677899d13ca0d5c4e94cef99de26841b489fe99df0d3c1a989ba99b3285c48384e9141131c672292911c95319e8d9888898cb589c96d4ac58dfe082c43b8ac4967b11841348b3c98c70fd41f9844698af085455b4c4b943627941a389fe98933d648334c4785623a2a620ca37147e30fe1fb83f509e213944859341146530f661c8a4f09c6246261cc4e109de243261ac48f012e141cb2e41d9826645720e3c1c703b200aa619c2f72035309e02f95409847026428191d4983f1b949d94c158caa120c3524c0d8a7a04142a04c0b821653940834c038bb6349258acb151115300626b922709b115fe27b857f11392fc63648e8a97d718342418b9f97e63f4c34f4b99891a1a7a5bfc505270d2d862839386810321b40404a9b9536300c3e18c00964f3a641288e8a95371f243ed8c0c937b1f844de82f3053d2a565a3840e8f5b184430985af0f5a123435245c7871e171a07bc0f70c4a28aa4c5cdb72a9221fa3cbc435226d1b7604285748cdb168c42846298e721c143f087888b8f14ec8a442a185e60bd405b8b510542151c34187968b8b1f542e34361836a19b437c86290de6236446988ab112a171436e836090930ecc1619080908f1cfc3c74809952a13b42788bf08d0b37c42c38dee8c4742ec01294828b77523410f44558a12123cae0439ba6da115216bc31306122dfa168c6fd03620b449508c0a858b0b443428f40826f0b145cc86ef0e16307c3838c4715360ca409b8c2705ae2e7c30b81b7060a04fc60a82af03da4d3a1c8c84505a90b5e3858c1f0e0e311c1628b99036e0c1409b8c270e1230e43828c510e421fcc1c88c410cce189c28b8e5903c20b244238eeb288e3b8a162c70b183e1c146288a9b026e309c40483290e0e311c37785bb05ae06b40dc8beb058a188c042839a8c4704dc6138707188e1c2c60f870518a22a6c40486ef0b760b5c0dc8beb058a06b43908085048516ee3828c510e16307c54d8137184e20244218849100e22bc45588e90c4616ea404c34506d20d4c5f58c23058a0ec48404623826e309c3838c470e1230e43828c510f721fcc62086670b8f145c36c45bb826e309c54d83290e0e311c5cf86370b8e312c162895d07ce0ecc60a41378e0e311c3858c1f0e0a3144181835f131604dc5b0870518a21c2c60f835f0606211443187d70c4505163eb82b9079104de54d8145173e185c3858c1f06060ca43838c47023604dc03685bb133e2e622ddc8090b7505163dc870518a21c2c60f835f06061bbc169884510c605143118b60828b1bbc3828c510e16307c1af830305a6201c47487b90e0e) (ReplayFast.packedGroup 6 0x275c0f2962e86ef1ee43f186f314621834468861d14510d86513862b08c21d340d887cf2832199c33c88db1fbe1c0c3f58a050eca0d8468889d7134e27ac1bb8f5c8e0728c43068f7514521a1c79c42a193063c0438182a1140a23043f888d5283228ba780cde903621f0c5178a310e8b1c3478942a1930618ac22f83f7004e0fd43dc8703140a1fc43f58a2f14621bc4a0c873311a2234c476889514f2271416183b30e8a124c2c984d514423c044d391c312c202dc150819907c2524c9b551c3875e154c9fc4f018cd60ad436b474587660b0c51787450eba1984a6a4745945e11840148015003a009c1a2908107c2023418b80db13ae53541b5867d014e052a381c7b913060c4c31583f907ee0ae43818a2f0e1a1f8c51883a30dea236c7ef83c9166a1bb43b483450e1a1d144eb8fdb108e269c1a489ea8e8b0d14386834706b627ac4d38677108d1bd638f86f508ba287a381c3c506261c6c1fc83f70e9a50643fb88d311b621147ef8d1113d61d147e68eb90e26275c50f835f0e0512de1f983f70e2612da6a6c61707f20fd43868f011a9946be38886eca35b041408088f8a3070d6c4d0515da2ba31028b1c7390e0a458a4f0cfc3210624324e0ca0909be281a3ddc3f907ea1eec3cc89c10d061a1c7a289e0a2ff3a3c8bf82eaa3030d1c4628e8f22ff3a5443086ad27d526fe5018349137d41ce1d1839d14053b167628a0d0fb6285a59ecb3d20e628327d3c91118824f047d3515d94b6137c5274fa789d63e9a8acc70f0e0a24428a5c3f907ee1dac8a586eca2a328242a58a1c9e4f3c9c4ca50eb802a009c875514b88be009c39f876902aa259a87bc7c90f86296a876c7051e2511761f983f708b942fe3f29350a14f1c3c7894d4d87f20fdc6a682ed0c1a1c347e84f298f861f6c530460d87f20fd47ba860c9e4f429c2a789589dd73bac76e8f291e4d3baea3c93fb1dd5429e2a3854b1f7a261a4b6c5470a9e152c4b68fbd14a1187645786870c39422e1f983f70e2e131a814c667148540465348a4b1e0613840808a3a9fb7076c2f949538356254a7ecc4610cf2492c33e4fd7806e489261fcc3f132535366a6898f0c5629ca625cd1518953f2633389929eeb118400a8023003a115c01383f51e3f2fcc5ed869e9e033ff478041ab8052005400e80270cce06aa2f9c3f907e617ca75cc3f907ee3dd268aceb91a293c0e534891509d2292a780cf1f0c32187c5344b258c7a3c0251bc3f907ea34ca519c2f705fa0912488cc41122213bc2768a5a922324445928918921b28cc4868f03121528ce5198f0309ce28da519ca4709da28ca7e3cfc31e173f1c7858a4709e2293a7e3c911123213944864fc388be0fdc22b83f509aa3efe26c81270ae53ef61fb83f5024e13727d0c315061a285a7c6c06d08993d3637e86f113c53c2e27484e714b53c0e27184df122120ce41981b114350e460d8839114fd3c0623083f907e62f6438381d10cfa17aa334c6691f9226ea334c66b0cd229b277ac6891e713bc61ce886686a706c43dc8a2d13d6275c1a981b29ddf15345294ec986263b2275cc35f069a274a177c30b1d72219468882ef13f63b2610e8fe5283134461858d1085df0c2c17781ef028a0d344fb4eb991aa20dca0c821d03de29ca688c39d069a0512557c61703621ee41fc83f51e8a18bc3418a27155e1e62634c39d069a0f2261fc97906be25f25ecc3f907e63c0a1d6c3ad2c692d560d690289683118c95240ff876e03fa59ec579217d2c962758c3e83b303840ec47038e060b4a570c3f715c12bbe3158b24957309a49e6442f80be10ba4efc36316a9276e3e58c6893ab13f4a3f49b98902429a4d9c03708010d5e1ab8fc29163010ca36485b858246b2112c295044921562208bd880d3122403441b18e9a06c2421c4772c2120f62439566906b12247c646ef80c63c2a1bfc2f72a490b462c89010858b0fb492d40e988c603a2127c3f907ea58e20d8cde9049e06c477841cd810e11220d8cde90f9e22c46f48391049e0b141db837f03623c040e683e507ce0d1417a8301063e0c5c7a689e3107a20d4168806d0dde3efc139849901b520f61fc83f50c2e35343088a728ddf0dfc24c94d4839b0a946f4824f03623c041c882c506fe22c4230849905920b2c688867d132219ac37781ed068a26cc4fd83a51f86216c75c883d2bfd06c645882c311620dfc1f281b100da126406d80d9168256820d8c24f116237a41c882c5076e0f9c18b89e30dfa0fd41fc8f4714e60c7c7a681ef064224646a6830107ca0d146198027269606c47df93b906e2253c4fd8735060e210c42a81cd12d602dc4dc437f849e0dfc5164835849e22c46f48391058a0edc1f3831713c60c8448c831f1e9a0c041f28345055e07b410e8835108a0c1a4d9c3b70e8a0d0c1b98ab88ddf3d7474a835713f50dfe3e78de8858b1f3c53e424f91620c8c1c883f907ea093c77a83e305f20edc1d88fdb202a467c4f38a030c2a1bbc38383531462404c162424f86fe22c4191839108c2115c1a2824f21da404c31a863b233e1cac37786e1058a0edc577813f0d450c167de898d12f206e44ba42c5932a29dc53889e70cce0c140db82c4849f0e4451888b10646093c4d9816f1f8d26ce4588323049e0b2c59e834508c2115c1fa813f05923e8430b8fd91fae3a5c8cf80150052)))) (q (q (ReplayFast.packedGroup 6 0x93c14386a710ba1a7c4f589d710b61cdc175830312c24fa43cc414b8202288c0378a050fbe37a40a287f90ff61c1451883a308ae126c1fc8029002a0fdc00e8027166a1dac37687310e7e1da44f5918113ae45fc1a5814b01f227820a2c06f0202288c50287df1bd211841fc8029002a0fdc00e8027028a28bc3fe8273036a198433c8b250e0e260c7e686ed061627ac398834d18d2218c44a875d0b8a1b6437e8a1f0a36275c082814a836b09cc0378101144628143ef8de9028a1ff451783f907e60fdc0da8b250e0e17ac80d89831f9a185c31781ad061627ac5148c6903de4f2c43241b584e605140378101144628143ef8de90ffa28bc22b849b07f200a400a83f707ea289c33386f90542260c185862729aa06d45148f47138a0e7c43389eb1f9a1c2c390861c836b289c4c1862708c2115c2fb85a303de191c94d81b5134e0af44e286a31de90a860a28a2f0cce09cc0378101144628143ef8de90ffa115c24d824f14521864a6a82c1138a257434488af117a1b4a139c14500de04045118a050fbe37a43fe84570936118415282b913062c9433c94d4828b01bc502810114461f7c6f487e1145a115c24d83f907ee3c4c59a876b0e2235344eb82a1248a236c7ef8347118a3a543638e8e80df0404037814504e60edc3f28f5f22b23c4a143c3f907ea1a0c3438f45145109ce0378a310202288c3e48de908ae126c0a28217966a53520a2c06f0202288c15282c3059627144c181ed06ea27ac1d2814514621f24345873725963e5c14341458fca3c4c6f487050fb628b2037ca2f0362085c3f48a2d00de0b0c16582d31306216446a941880df051451781b1042e0fdc1fa806f0f461352037ca2f03620404511821708ae126c0a2806f138a09cc3f48a2d07ea0fe47a38a290c3e0edc23083f705360bf40fa84dd0c921e8477586ed0cf219f438a835284e728bc0d887e9076e42046d5406f945e06c410b87e90202288c6d58145145e06c410b87e9145a115c080849b076e288c22f83f5025a501c08f8273143e14f403789831df6145c4eb82af03da3b6458881b71d9201546dd42d3938a06c416483dd134e0d5c150cf5d13d5051651781b1042e1fa4080814484e70b2c23080852102036ca6a82730cf9085e080845f08ae3f0c2b68a21042e28a45188a230a96118422b869f0d0e38f210bca3114463f0c510854b08be115c2b68a2f08c20514306862f144e19e43338e3a828b36b45114101828a085c51682a105a60c3c18a8309140a24244eb810100de287c08f84e114410b4e5168a310f8637a41b082d3140a0b2c3f8831f145e1bc4399871f11a2234c476889514f227141d983e1068a1d7433589a7182e0d4e1b8835285a728b451887c31bd20d841fc83f7078a1fdc37a88d111a6236c45788451fbe0b4c17589eb0e7e0d6c8d789d686b70bac4f5873f068a28c42308029002a007422b802706ba0d6c0a589a70a721a9c5fc86a5138a289c51b869314510bae1a3834913ae21744d342d387461f0c1e482b7134e21744eb86f705a50a860a28217145a0d8415087b90fc61fac5178a050de20c3c38f88d311b621147ef837705d60c6419289d712120d7c1834377854a0b1c16089a7138a0d8c612436187f20fd430b861f1ffa28a2175c145042e28b415087eb140a11841fc845707ea0ddc04282eb1ffa3e8c51481f50c3e1a8c4e282b10d123bb2175c14506ee021410b8a2d05421fac502830f0fc628bc37887b907f20fdc30b871f11b63f7c1b082eb0bb6175c11f8fcd03ea27ac4e282b118d10bae0a28217145a0a843f18a2f0fd62814378830f0f72185c38f88d3108a0d8446d8fdf075a269c1b182b705d50eb67ed92bb13ad0d8651686f1061e185c38f88d911860d821bbc217145a051415087eb140a0c3c3f18a2f0de21ee41bb8a1f075a185c38f88d911861a341b0ca270cce0d82346c217145a051415087e3145e1bc43f58a05061e1ee430b871f11b63f7c469889507f20fdc3898fcd13d61cd41a68c690eba0adc33089a71fb60d4a1d6ca2f0de211841fc83f307ea3ff4514861f0e3e234446c88af11560eb451387131f5217c40e8867c875b0fd41fc8ffd1452199c4ae8f41138a06b4a6b4377921213bc516436187f20fd430b86431e8e28dc4e2868305621b4a150cde90fba2814165831f1fb9085e10b8a310fce06c48768a2e842f05141938217145e1fb47b14217828a093c51486870af21d340d887bd0e662c943f98a27140a199c37c861907464afc47788f3110a22544618f410eba1d6c368803906ca560a0a2c57907ea260c1508a2d06c228bc0d887b90fe61f9c5028a3106160ae439983a3028a18347ba8a290d0e18840f786d5257e3c5434788f111e6222c41b88c310da085c7c086d2828b0a845168361145e06c43f98a050fce28c41d1873313060ae418587b906ee051443088ed14f21e644e28687155e28a21bbc98306c228bc1508a2d03621fcc50287e714621ccc1d1837713ae1c9430b82b90f7215e42308029002a007422b802707ea0d141b1836527b23f644d3814b03b6029c51386470cce2abc35289c50d160eb46a894ff1e2d0dde18586fd06be40b40a24361854228b400a802728261fb4346953b02190a864c18029002a1c6c31582a10c96289c1b08a2f06ee37a43ee87c3140a28c41db83810c3b) (ReplayFast.packedGroup 6 0x23fa174d0371485073603783f307ea12649b28617039a56b469342a38322040403784990a2e118400a80270cf219f42eb82c901fe305c086428780de073624c851a832301bc0e685170322244210ec2f7214506460808015004e0434230845f0e1640543a5836f032107360e6810107221fd410e8fc3121908761c8846108be0fcc00a802707ea021c2268721202a1d2c1b78373021d0736080845f07221fd423083f307ee007422b83f5039a021c9a0933f10924274226856d06a6420405d86170c760b2406680eb0cfe19a46a541cd82020e443fa8191864600a400a8027021a1c2c7ec93d9054603fc1f082cb2ccd04060c8810100de12640e6870f043106e648188ff0372245210cc3f707ea3e9c620891114b6137c9a08a4e839b0644080806f093207347898356839b07340c8810100de1264230845f07e6008c3f28fc3043208f40438f0a84330644080806f093207343f28fc304323c2c07d8fa722b908660c8810100de111424c81cd0fca3f0c10c8f0b267e0d848a580cd210108667e18935129e139449e41cd8322040403784991bd20d6c78981cd0322040403784991bd23b141ad870f0f0617120e6c191020201bc24c8de906b61ce41438ec5039a0054013878d21060e1c0874101a81a1c1478981011bd206441398b3c82030d84080415585722c12080c19104321fb422b849b0f720ba40e686290e0a117c7e1856d0662421c39892d70202055473d8e91042e454415c8f26842f283415c898882ab117c013821702aa1c1422b849b25ae420c7e1849308c227845cd86170c6a1a7c10e837506ee1a1c187838906960ae44bd4389938228321bbca1d0696280a1baca13069627da187cee502be36e210ec957071224b4187894682031c140c882190fda115c24d92d7039a0a8c17482170052087408086e2843b0734014801503ca158c10e433184321da432443038c7601ba176c029002a079413d83050c1a344a174c2e91ec606440e682a50c920ba406380cd0c521c14249845f08ae1fb43b4849b054654cc3968fc30c6a15b4176815906050c3e1d486d486070fd46ab8d0519fe145468142ed8f72192439882170e0a452c4ab892d128a251c1d4963c85d30644067821908c2117c1f9802308ae1fb4392823d093508660e686291bd208641398190839b06440e68273893201ba0e6c1cd0e72192459a8de9039a11841fc802308ae3b143a290cd166609ca0e6cb35039907ae04482cb048907366f4835b043237a20c8c4e1032207340f58b3d1bd107ae03784e1032207341ab851b0c921da40f542a387f20fcc31d85ea843b18341828e4e842f1cfc32441cd839a0e1c10e821707c908760c884e1043a37a4a06835a843b01bc1f983f526ca115c270819108be0c0c1fa806f07e618743f78375039a0644037845f004e034c043821d02ae3ef4785421d870e05dc3b4877520290866a068b3c839b01bc00a8027039a145c10c8107050e1da48cf4219832201bc28b84e11f8d073603783f307ea07340c884e113c107ae04389e0832301bc00a80270a2e117408481eb0a960644053821905ba0eb210cc06f0a9654ec0c880a70a720e2c0bb815903d61fc442e845d0e2213843a6846108be115c174924b035a2cd44238ab528be0af4352859705da2ad463186450bee1ee428b857907e60fd42b0818f089203ac0368219043a35146a39011096616fc2dd421d8b42125210cc3f51116222444c88772862153a0f5c54b2a7606442708de90c3e3b3a0c8c027032201bc28b801508ba04220c8c54b00de145c08294090fe21fb434694090fda1fc43dc854b0e22041429c838d00de145c27083f307ee0fd459a88470f1e41cc39884470892165c30b806d0112563c2a38191156a07ac26c82f705f60bf41748299035a0a8c73d89bf0f3623c446a8837043226444c2830f096a1c7a0f5c5470c2e00a43dc8105071a117c00a84570aee07ac0d681e30bbe0a7410e82a3856e431210ed0731cf626fc3cd88f1106e086434941eb871a503c0b190168323151c036907308be0fd415280c9059a05dca2f8139032254ac0f588f110b21e6c50189bf066107ae46a88370d260c2c10c821d035a07ac2f982a30d060ddc37990108d27264461c89848a97152c29c806f0a2e00540139083021916ee4858a3f140e26147d082b90b751a365039057142d1a261768929129e24845fd8927248a3f9457746498e0a405230fc3852675187606184488c1b26744f4918313a5171685f89108ac70e3c9ac454f9a824bac675454b80de00540138517020d138685384e08a370fd41f984488a2f0fcc1fa81cc89c301bc1f983f5039a1ce41438fb089bb318c03743c994360ae44c943ad87f20fdc59a876b04f90e968718e8e8713248415c893086ef29f450b89b713f641cc1a487992046158a0a5c14b14f50d861fc83f70ed50d7e141835d806e30ea1add0f71e5229f21abcec50ff637a21a9c35314c23bbc4b8435386a625942a5896286a7153c2a98a46862b26440d9897886073f0c2b642eb9f922632169c96917fa27d2150c3e710650a1e1fc83f7235d09ce230933b0cf61e32127c085274d06d61f983f7299d052e33589b6828b1bc41878e670e3d04061c4935880df01bc50281011446118422b87df1bd205143fc8a310ff60e8c0a582b905620adc4c189c5134e)) (q (ReplayFast.packedGroup 6 0xa400a83f70046137411e81450932032c06793db0ff2079408a84ad0e123f3426380ff0a8205cc696900d05d9045626e814527b6008c230845f07e601bc11e80871f61020e08a8083020200744198457036a05ac0a2863b2a0d05ae1fc81150e260fdc0b58fcd07e6020c30b8101003a20cc1fa806f0a2e112431f863b0c6201b43fe8f3d02de06ac0c881a3132106ae00e8cd883230ae4177416f820208620b5c0830202007441983030fed04560418115060605120a5c2b9140d0516080801d106601bc24c87fc822b040400e883301060fe41fb806f0c7e18ec31887fd0fee0a8479e816b0e2a3ae47e687310f42052c1988145142e264448c8a4f13f629cc18581151a220e740f785f4828b3f6c3308083020201bc31f8617003a20cc3dc816f12fa25ec1a6814482df1bc47ed86610202020c30b801d10661ee41e588d3112a33c43ad414b820205ac1fc871508c20afc17083f902020074419808300de18ec3fb83f702d61c547e6816f08c219f475c87a107ea1e7c45687fd1e7a0a842bc85b71d1e3a5424a814b111621b461c83fc82df007408089a313d227fc1b189a082d7009c080806f003a20cc041863b0ffa0a8400a810c81ff00740808c4a8107040400e883307e60fd40418bd900de43543fe408380de13740418101003a20cc230845f07e60fdc01183f5093208f43fe80870e0e1cb417b84d91219020e1f983f50106111c037408387ee1c4c1f984c707f23ea42568101003a20cc230845f0046115c1fa859509364f4c33e8541181a1ff43fc8fb71f5e08f412480a70e5a3f34062900d18060bd480a8fd30f3e020c68a8c3f0c4229d2041c3f51cf6339c69a8f6f1a71007608081b70362020c03780ff0fea0edc0c884ad08be0fcc00a8457004e0fd40b5821b0dc21c4c0b78541020e43ac28b9407010e397c84e8493089a15bc0a887b7003a0924164900d21020dc40dc81ab0cce0b4a0dcc34508c219e40dc823f04da34220dcc6830c2e3d340d887b9062a1b4446088bf11aa2254a0c875d0e6a27ea00ec45f004e054423086790052005400e845703ce19a40dc824f0512538c05d41b98f720b2c161953518b61a220b7c4610202064410d87130cf2020c0b581b7036201bc07f87f5076e12b40ac88dd054619a40b782cb058654d474a8f5d19dd05be00a80290546079c15a83db02de345c30d8305136e26bc044823f09e2397c0dc42b587ea420410e900f1e150a8e164838326b1086e0808191010606dc0d880ff0fea117c1f983f707ea131c2a080fb202a1e8426a8f0a81ff06dc0d8808303220404230845f07e60fdc38487e901fe131c2a0817302ce424480a41b781060644080846108be00a400a845714be086c53d8709064601bcacd8c5512261fa4396816b14ea264c7e18a7f0ada1a7c31d89e503ca25b43438a6d036e39d210dc1010106297c1fb83f5054629449a0821a8547020c08084e514bd086e278891a83670fdc1fa856b09a905ae22f81050a82422a041c19102020fdc1fa883b00de0a840d9908b010629ec48d84e914a23cf426a85910721020e0c8883b00de06cc845851102021c5c07f83f307ea126422384490112185c1fb81b10fd6164426a808314fa2644527816b11de23c444a88b304361b6c37c8a690c6229cc34381ef0bf5086e0d887eb14fa1ccc3dc831705461d7c3ad83452496052a0b5c1b10f7200540b54083832201bc1fb83f50366422c0d8859109aa0fcc24c844901120a8404181a39ea2261a041c6f1032220ec03783f707ea06cc84581b10b2213543f587b90a221c5c167810107e61264223844900da185c15083132832234446c88d3115e23b441c8895054616dc31881a309d246b448e8917010629e48e18c0f120a240447d82a506de02dc86041a394a6293434381ef181e086c2fd82b503463dda0d9c101032220ec03783f307ea1264224808905420b5c0d88f4d0f721fac0d989e7120625e44f18733168a13a446889d911da486c3dd83af12b506ce0808191107601bc1f983f50932111c224806d01120b5c0d887eb0c2e06cc1b482d5054a0b0c1648999136e25d40f68ec8836706c43dc8f4d054206cc53e89190e660c1c40388e90eba1d7c3338511036a29a20d9c1b10f720fcc1fa8499088e185c0d942d58202064441d806f07e60fd424c84470892022416b81b10f723d3430b82a1068a0dac1b4821d201e0ba418482d485d301bc24c810108c2253c4db84b7014e19e455a42d58e3e234c42282d5061e13a447c82e911f90c3e4c3893d05d306dc25b8f0285af0fcc1fa8499088e11240448617054220ec1fb8a7b1236279416b84e90dee294479e84d909aa0e4453f82f705f6151c3dc879d13a20b0c0d9834507c105ae53c91c3139e25ac16180b70332035c60b816a854703fc18b83910f72118422f90150e621d2c3ad836f0cd20b241f0421994a229ec274891a839b199c48a4191839a0644080821905d20a8c0d84219839a01bc10c82a18932145a0e6c191020200a43f481b105420b2c16481cd132626ec5aa830f2726406c3348e5a85431fa419183b705410cc608082e985d229ea187c3b706461fa41f142a38fd624420e6c461059219f20c8c3f307ea06440378499088e064403782a309325354151819102020e443f9806f0932145c16481cd02960ba433589ab09de) (q (ReplayFast.packedGroup 6 0x4ec407f8e948003009c00a816b0202007441981450e421c6c23080830cf20fcc1fb845707ea15e43f38029095a131c2ca859100de146cac786350d3e22b4715849511162224446886d1eae220c1ff84f3000202b46c784cb1b3500a60148101003a20cc0a287e702de05ac041814b1212246c48e8915121618d439986fb095e064448b414b8202007441981450fce15e40b78027002a05ac30b8461010619e43dc845707ea0554521814b140e291439983a300de250431a851b2b1e1a7c51e86870daa36744488f1682ab138c0aa416f804e0fd44ac816f2a56261c0bd898500de0a8427188fc82f7040400e8833028a05bc3f389951326020c4c686f912fa005407d901d11fa24841868365139105be08089930106263437c802712b200744be801502d620cc0a2872108c219e43dc845f07f20fcc1fb806f0ff218d47e681b3131e25ec4c385a30e6a0d3474a899b11ce214424e89852b72131a013c01502d6040400e8833028a1c8423080830cf2117c1fc83f307ee008c22b802702de1fe47e6817f02f6264c4bd8985069a131c9d88e9482ff05fc0b78027003a281c50680fb09ce241a0bdc17f02f605bc013801502d6040400e8833028a1c8423080830cf2117c1f983f703460acc0a58217201a131c2a6854102e2352a0d1c30b02fe045c1fc8101003a20cc0b581450e420fdc0b787f91f9a01bc31a80150f72405439881a303560d340d88c690df2505a0d8c3a10106040400e88330f722c1453241ab8742040400e88330f722c1453a41a38742045c080801d10661ee458289f682ff05ac080801d106605141fb83f502f613541fc872102de1fe47e68083141229444c38a4b13e20ae41d0830b10cd05ee00e8101106605bc3fc816b028a1c843d0901482df009c0b58101003a20cc0a287210c2e1ee41f983f707ea1f9c03786350932146c036901502f61cc41d7816f09aa151c2c8879b098e23c44c2814b140e28f441b830b181d05be080801d106605143f3816b02fe01bc31a84990a3601b40bd83af0c2e1ee4504898702de29320bfc2730202007441981450fce117c22b8179099215dc2bc801502d61184041867907ea01bc28d958f0c6a01b434f817b0aa63c4479b8f211b361a2c956868e82f705ac30b8101003a20cc3dc8a1d132a29dc1d0816f857207bc39e402782de009c0aac101003a20cc0a287e70af2005423080830cf20fdc1fa84b302aa13542c9859100de146cac78f0d1e36365cb2f868e82ab12d425784b3002a05140b580830202007441987b914a2292c529873300de1d6c31a88e70cda2932013c16f095a05e400a816b0202007441981450e42118404186790f72117c1fc83f7004e0fd403787f90a7a18d47e68157096636f480a87a109aa3cb45048987149a05ec0bf815482df12cc24e84ad02f205ac080801d10660514390808302de1f9c03786350542405439884e3096a23f448b891d122a064634388a082df132400a810108c2020c33c845f08ae0fd429e856f1e1a132c796401582020074419816b028a1c940c8806f26ae064407d83f507ee4d0400a8029010628ec52584df14ad03ee0b58101003a20cc0a2872108be0fcc1fb84c701f61504014c2a100dd00562e18101003a20cc0b581450e42064408d83f70106117c1fc8029002a40a403782a10ff214f47e681a302de03e40f284b31b91068e0808667213106460d88083020219a40b5801d10660514390861708c2117c1f983f708ae0fd40c884d509b20bf409390150f421fe4838874b0b26131c037851b0c6a01b434f81a303560b6c0648d21036e12cc81441b78106040400e88330f72284415689ca8357020c080866907ee0fd40b5801d106605140c884d908c21c8480a84d50f42115c3fc859300de146c1f9812720e2131c33c8ab5014e52220d1c2bd077106460d8814502d6020c0d181b7035607bc333819114c906de041801d0cce28420d5c1a30362040400e883302d60514390808307f20fdc0d583a3073a199c5388fcd13e906c6041810105d506ae04181a3039a0ae40b58101003a20cc0a287210c2e020c3dc846107e60fdc22b83f5202a1cc40d58a4b09ce138c0378a5714760ff431a84990fce131c4378a650d3e29c42c8888d0daa22b424a41ab82d6185c080801d10661ee40d841a38106040400e883302d6051439086170f72286c4c983c914da068c0d581b18b860f3a0d5c3f907ee0e8c1ce902514fd068e0808993028a05ac0f78a75032318d403741458106040400e883300de1ff43fb82a11e7a3c0c0c8866702d6020c32285f700de040400e88330ffa1fdc79e82a10af2068c0d881ab028a1a3c445886d187a0ffa0a2c06f0202007441987fd0fee3cf4150814508c2020c33c8cd52b1e364c61e915525d506ae0b581a30362020c32285f700de040400e88330ffa1fdc79e82a10af20514230867907e600a400a83f5000200dc01c81ab089206d46a38e7101922cdc0f18edf16723a520dac46b0d1e49cc20d41b180de040400e88330ffa1fdc79e82a10af2051423080830cf20fd47848cd12b1e363c2389331111622244368f57035630f41ff90430002350c7b080c905623b6a0d1c3f500de05141f9821e8323040400e88330fee01bc3fe8f3d054208620b7c0830202254a0b5c06f08c2020c0808679003a20cc22f83f907e6) (ReplayFast.packedGroup 6 0xa1c0578ddb092657740db877905ae064c35b80eb1a190b5e2ed80af22ea379a0dbc61708d601b424981b705ae064c0758303a5ba340a0dbc0d3036e577216ac61704c60a1c0578ddb00aa33d416d80eb1b9e07346e895730bee17f49de81b503fa21e46e4881510da445428c83fe84c70bb4057826300020bb416a8095015e376c2358dcf1b8a1ab43618dd11ba602fc6aa94b32b9a12546e5857902e2283c95942ed85da3762177c46b25d10bb66ed803308d652da175c03300da124c445888910da21dc20093bd089243e2174c46b162d0b5e23592dd1c690b56057826b252a02bc1358ddb08d60fb40368493043601148eb82d5017e05642258de30d661b2416b8e0d1aba385470b80910caa210c70784f721fa15f458a42d79bb600cc16b85b7080221ac43a887710222c2a16bcddb08d649a424a857900aa00cc8238f71253e1a048b08e352ac235ac87e8c43249e38f44de927885ab0114135914d045e4dfc86b42cfa4f64ac2057cdd5015e52d2150c4fd252d02be0578dd4842f0924167420584ea4a7a057c0af1bb6465c67b8001012a085c6ed846b015e3d9c405887725be081436686bb0d9e0a8432a959105aa17646db8e3885ab45ac71f42a18512176416b9360842f02bc6ed8f67101a21b48cb8031040a085c67e8401054216dc367865522d6343210bc0af1bb6081404a8f67101621dc9de85f7101e2234406886d006211ac35d84950d9e3764000857908020ffc2db94bd095a547c7258d6d0caa1244b068924815f08146ed82171b8202bc8b78dea815f0ba467c80af237a1acc364824905a902be6e082e919f200bc2358df50bb602bc6fc86b71d16540c0cf82491dd102be6e08df50bb63dc48c98249015e3562174d6071b810b566fc82cfab3e3a2a10bcddb040a0b3c16a806d09261b3435d86cf042e179c8b29199220e12e422782d70caa41748c4867885af2bdc7254217842e1de46e942d58d9a0b541598d071c22195456991c10d9e16dc8b58e4485ab198416a828708d6176c36782190caa3dc48b582491a1a385c82091931ad9086636786bb0432342c725819f15a63ba216ac6cd00aa371467a817b15a6204c8c7900d158a4702167c20505a60b3a10bc2171cb21954ac342d3812a416426081712226461cae542cf8d9a1aec3678c710ef20b3c138959f26e60a22167c2cf1b8a39646e886550cf216dc2e5840103fa0cfc6aa42cf8066581c6e242059baa0814a5a42bf8d8e1aec7234205840a01b4ac242b38d760a22150d1970d76342a143c02f006633f210cc6bb1c2908166ed82050caa0864150828705660b3c6fa91e51016203c43b888d0d924ef487e8e8b0bee0afc6f942cf9ece1b34405880f10ee223436793bd21fa39142fb8e39057f1e8c5cc42b39bb60a846f8820504320acc143c655012a11ac24985d91bbe0a1c34292e91116222444c8877236236dc27a96231be50a8610c82051bb60a8415f86cd00da124c73c8dc0857f01b42498e791cb10a8632a809508d64dfc2ec8dc90b0e4ba44458889113221dc8d88db709ea588c6e54219840a376c10c803108d60a8415f92dd1bd50afe10c82a1050f11ac14342a1806211ac7068f691be1086610c82a1056a0afca558dea857f1b34a558e10856b37c4159c6cd1c610a86235937f1b923ffc6e242059bb60a8410242ad9c6a514471842a19bbe0a84151c6bb1ba90a862358df9050f39747b34205840a01b4249828705421acc93a8e58854349d46e842899bf21b3472142878bb24d8410b827117de09ce34086590cae1c3c88f426da82a08f688491e4843f11ac01892dc84373724a568dc4840b081410cc0331bb108166ec8ddb2956081210bcdd10d763702102ce350d7637c206fc0df21f9080e0b090f083fb000432a8491012e2f4c8be41e78dca143a0f1c06d092649d20e6c4930326376a0dcc0c306da328a0dbc4910caa564c1498265045e1a94166873923c61f947f141b383c607840d387170dd906c600080e32ae906ae7ae87fa834715e43bc85d10bc6439484f419f8ef21544124950b25da118c55d419182fa11ec0ae91f082ff195c8d3963e82f72b4c98d416f81321434924416b894a129c8ea930282ab1c4c85c414b978e4e649e788550c663eecad5412582e24a5404a85030002038c021921502a248fc0cf8b51023604948e4904f020d051655d8400822b4fbc8f4410180020ef4ac8884c81ff00040fe8203005503ee00090c92c3a1eca041d04b1b41017602e820480df11fc219842b2b8610a2014d0d91dce08541098e6880474ef4a769066803b00bc81995b2802b00bc4b940019d2e000400a808900dd0056143800102020074419806f0ffa244c32081148003020c080801d10660fe41fb83f502d60514390816f00021fe47e68023268203ec1c4830b005200545288a4b1de227c200ac02902020074419816b028a1c8400a816f000201bc0118087202a1cc41fa83f7268203ec28d838909260fe43fc8fcd0c2e1ee436b88bf118e22547ef80ff09be12cc25a875b14bd03fe5218d1113dd00a600e800107ea0fdc011934101f60e2415c816e80470074080883300021fe40b581450e420fdc1fa90150f421354011890c804f15f4448402387f2040400e883302d6051439083f700021fe47e6801508c2020c33c845f07e6008c22b84c7181a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46fc16b4027804e3752175c655108501de03b9330804f52d416781171bb6377c6ab8da1004e378432a88430d9e37a2013c17d004d0b5e3668de285ab522c6aa42cf8546379a156c587193509b63a48340845f13dc2be852283fb008c64841938966161c9714117804602f464840af89524e1a040c001220e124404b840f081a175429889a9172901ce00086551ef2124404a959103fa2d242fe867922d65934492402380e61afc6f18ddb004601cc01882cf19ee02bc04081171bb6008c039822f036e064a0f8d5cd1bc106de0db9294832711ac6ab81930d86385c0f895cd1c1d07c602a84fd10d216440f89140822f020403980231bb608bc08b423d84ce55fa08bcd570d06377c08b82ee83e305e426480ad200e4b7a08bc6bf022d0736ae68e2e83273e0457496491bc1020603980231bb6064c11786ad1ad61b0c72580812b9a38f427e8591295102066b580311c2a02047c0419380e6008c6ed82d70d5a1afc2358e3503e235aa039c023035a376c0c9823d0326008c0188ddb00e6073468440738326124c03680af00e609b40698273aae617f40fe426d83260baa039c193004606b46ed8073047b08f46848e4115d646f211ec06d0926034c11e8023015e376c02a95730bee4ef443f88111efa378a11ec0231bb6379ca288de280e7064c0118ddb00e6342401881cdaa1206b457540738c2e064c01180af1bb6015403985d905d61a0c9408655049209a4ac3823d039a09b413982ad20ce463c409820705aa46cc34c91630c890ab69328d02839b00c46ad8ce324f62f9a039c0af0c2e064c0118ddb039a1a0c32a8073049208f40f1826d04e60ab42be926501d6383a156cd0301d63832139c03108d640f499881171a0509b6235848d108646cc409888920ce1254681858b1a1908f623595730bee4ef443c887b102a223483384951a0649942c590891a1901ce01881ad00da124c069805508d60a4c248957324c617dc30193bd10f221fc43d886d102222340398071092a081c09682cd047a1a042db84010eed08f61db849105261f9439c94110f660ba41ec87392292042c0bb8f5d14cd073630b8193015e073467b821f81d637620f1cce301d635720e6c023006202bc6ed846b039a38d496e8e14836f099c94481712226416426082bd0bba173431886a103c643942a187390fc61e220c9c193036e37920f1c53f2532440c98690e4836f27f405741938326008c0578ddb08d6087c0db8e411c664794a28880b101e391c43b888d0d924ef496f849521fa39242fb84c90af2583c71d41b7812a00c4235826b017e06dc95a8f710caa08f413681e325d109b66b391e5168e203ca128d64847b19547b892b5006211ac7188d6323ca084c5a381e310164c84717952d092906de05f846b055a09cc18582ad006211ac0db8e42843f064c0118031035a376c10f8e131c82373411e8400843f064c04a8023006206b40578ddb08d609ac17692b51ee2195438685f10b5255cc186826d03c6125487e858b043e0c22136cd6704da3572186c0311c6238345008d6285db008c0188ddb08d60ab4117827305da514496e8e1085db00c47218a011c2909ce6b394511ad508be05f80ae832702bc176822f032507c69748117812200c402a846b07da222c444888d1eae21dc4078f5b249e4ef496f807303e20eac08b821105e2214c41688b50bf6169442792ef09f20612117c22f1bc9064e1768ddb015e11ac24982731c66391c0c9830b1ad109ce13585d9228a09cc9b0430b9b3e55ea184ce0f1086385a0f1c00100aa222444691b305aa203c22c848d0d3a1ce4039820703c50c1e445888910da3d5c43b84011c2a554c6ae422f84d64a020f1c2cd0fca3e920dbc1e325d1008e011953d036d078e444888d10ee203c58441b7836e36fc05781e323ce37920f1c02303c608bc182c6bf0d5a390a117ce410d66391a0f1c0231b7e078c0db421b8fca3e0a011c1b700da124c10d8dbf060a034c05791e7045e376c112829309220c1c67b86c3061217dc011824904b637a4a9a8dd6861300bc05782930bc208bc6ed8645216e375c12d9508860f17841178d09005e537493d8e3b20ce092420890af059a02ec18b921c860b086c175c06d0926034c16bc0af039a379a16ac0551eae21dc98c927f2779098eae68dca843706dc057928f1b7d06de6ec81b704c602bc10d95331a121afc683421b836e098c0578ddb0926086c16a81930d6603ac68342d584ca0a1c036849305aa0b5c8ba92b50bca174c3b68bd701a50b5e2358e431a161b249348e4b092a15e40cf42d580aa0b5416b82eb0bee55cc07586210c32418c88489b285d701549de81b510f221fc40a886d102244544d983ff224a146471842d78caa11ac6818d070d9249a4686849524ca42244218ce285ab09942358e431c6a342c93786c924d2057487e815928ae392c6d08e3d07ba1dec17080e307322c3a10dcddb04c606dc67a8e59237a1acc36482491ba2374cacf821a836f376413180af036e0b54a9986ad1a110b5613182d5036e0b5c057822f050e376c2358de505b6342c3618d0d05d612541838ce3060a11ac4348ae902f20ffc276913c860f0b6c112829309220c1c182886915325242183c3d707be301490e83058b023412174d21d18090b5e05782871bb611ac17482db060506de16a861704c6) (ReplayFast.packedGroup 6 0x479c1d14027804607f406181b9004e0ad467b81f107420e8c72c8e41006a0964ae682ad1c7107c60dc8027004607f467b82b5018619546ab82d128920bac01a81f11bae095c15642eb8caa11acae68dcb091a0bac8d992c51ba50b4601181fd018606e415a8d570caa07c41688dde87471afc6f243a19ace1afc6b442d784d21dbc95a42b5aa72378a0dcc07903fa290401181b900f207f416b802705690bbe2c0903c85a34ae42468c66856b030c8df82b5237e27e48568dbf006a4ac440a888b05a24ae4ae682ad1c5d0b462358aa71ac50ad66b48dcf2b9a00d471d8aeb055b1234235809f207a204c2bc8ff8837301e40fe95370565008e0118493004e035a016c34b0a1d008e6ea81b905ae01e4011802d055a0bbc1b7865522ca179c2978678855b00b456982ef0d9a0ad41b7865522ca13d45f784ad0b0e09bc9b481611c0500b60168491012e444c177836f0ba2178c27f8356805b2b4c23586cd056a39642c3965a8047008c03c8a41004601e422191bf00821b1c16b8ad3037201e42358dcf006a40f436785870b0239247198e3b05a21032011c2d7037201e4011802d038f1b3464f402d805a1b1c650402d8922025c1b786550bb2561c1a581c7005a00d42098c8f098a1284a4e41c78caa2b4c235903d0d9e0ab48b58ca4800300040e3439d800230d21c8c00123090e3600088f4871700045bb43898002450a1c1c001227d04a6000812886ef000442f4375800249620f9c00103e50466000811883ef00040fb4371800245e21b7c0011ef10db6000963686d70004b164369800247b21b2c0010ab90d8e000959086c30004ab5435b800248221abc00123550d4e000869c81df0004077434d80024e021a5c0010e750d0600092b2867f00049094315800247ea189c0011ed50c2e00091cc83af00040eb4309800211a20e7c001039d00ae000802a857f1ab46fc41b980f2008c0dc8c90856746fc6f241b99baa0afc8df82b2836b09bc3c0867e80f301e416b81b5037201e2183c2551ba906e633094c2836b0b6c6ec407985ae06d403c8117aa66384a03ccdd905ae01e408b87850611045e16b81b500f2045cad680c303720c4c183822d2b5a185c13484932726546cad785b70bca47740ac862306150c4e32a8269282a21ac43786c9111a1a3c1898f250ef650148d98d5686272ba46ab4307806e11ac96e8dc883730b5c0da8079022e56b40618037062a056418981b90b7a5054359830710d638d46b590fd1eae057471e924f1b4214249174313ab5a185c1348493045a00fcab086232a361794185c4470e5a2e4a0dcc6b31ba1045e01b8269004606e41858c7701d6045c632941502b232e4647430b8caa512464d80372ae60a4c24885f70d4a1e4c57d8c9d21124e3ca268da10d1e40e4ace41b59bca009c03c82d7036a1e146ec830988d60c24124900d207e4bb425685792a310c265a7888b0d1e15e42a841b5836a376210cc26f26e506d6185830880f3376403c802705ae0864a9981fd062656b413281b52b3e1b246f441b58caa56b4061833f22f6474402b8dff2c8e3a442be9649036a18644d9433f818631946ab433190da26ca189c00103fa030cad683150626056413286b30d92381c725815b0ef246d46d0945901c6585218acc650d6635aa189c6b328ad06e601184930372328c187c6b301d508666f282190616375432a8ad30d9a1b3c79190410b6e45ac6b691931c890c2e18582d4861b2544718430b95a6410418589511ac50c2e0bd881310ee2b4c806803708d640f4367849112a211ac71b8c370f46137ca74892484330c2401b8dd508d60862184c2630d760b561848df084c7254471a420584ea19ea0f1c0011ef22d2410240799bb201e416a802305ae098ca9981e32b5a505443a881d17ce4c6c3598e0704921b24b0441e3804e008c64a825708d62f9c81f900d102e15e4437819f282a512c5ff81e304e6327a131c001191e373c6e180c32b5a35543598c651ba2056c6d091ed04c50b5e0138cf680f30b54013802305ae33f464b8dc51c2637ec70680c3006a095c0b08d5d265a205444584931c1a11ac81e95c521fa01e470a8e0f05d6385a16bc2d500460b5c1858023061e0c34650430f818656b435985bd282a477443a917b28ae2074b248ae917ce3a42186c46b0046124c64a8c9b04ae058481f8c650afa513463b8c9d211206e2185cc8f1b863724061816118ca355216bc02719ea0b5c68142d5804e09d416a40b980024eac05c906a8613254467c42d788d6522a16accf71baa37646f28ad30d763c8c9418de6859f4b941fe41cd81fe184203bc7590b0e01da0dbc4b305d9051682c81b7089d009e01380c903f9045e57496491939009e6ea8027022e124c06c803b028a5724a5a4145822e124c06c8145039a41b424980d905ae0bba0e6c11709260364013814505ae529a0a2cddb004e0b3c18494b51bb21a0c0a281ad04e2567c36786cd18e105160008655012a56440e680390d9e37846f496490289073600080952b22098a013cdd5296a009c08b849301b20b3c6ed8001022e47b40e691bf03e21b346b341cd85aa376c00091ed039a1954238830b21fa417c24a430b91123d5c8d9924f08b2584a16ac1171abe358c6ae846b02c6475c16a4309822e355a177c6c72a010bb62c390a92571024e049888885af)) (q (ReplayFast.packedGroup 6 0x1d8602087648ebb008c963803b0186341c3668cf887bb1d7c708403b9bba00ec3a283dd258e03246b386cd1ab100ee3a2803b07ba02541b1875d01921d843b4d2c71bc51d863668dc1290e37ca01dc4710eba1d14963803b1cb2522c718403b8eba1d1432a83dd012a441427a80c90cc200ec6d086cd1be2370401c819302be1f1c57c403b8eba0fec3a2865507ba0254882803b0912017c2858163007a48d42188fed18011d761ee87450eba4b1c3b08e108ebb025401d87650eb91d8604a803b01921d843af8765886e2a523b0c0c90eba1d7e3668dea8ebb195404a910501924b1c02f8a6f086e128438d906e87bb1d141ee875d0ebe1d849638c23006e35546b38da122a621d440e91d327e635644ee8d5a8ec333943aec74507ba4b1c3af8cf70eba378c567876113ba1c923b0c7311b7d1d7667b875f0e8a0f7461192c71b421d8472c8e390eba27746fa8ad326e91d766d08e03176a1d723b0c65516521cc46e58dc302b64d9c96d4731806e11c42de87312b3e1de4b05475f8e8a0f749198dd88ebb4d9c9f943dd87ba355a39ac0390ed100f601e863e8e2300f43cc4649804216ca1eec4710e8a4b1c3b286490e6a1c446e48e3100721b348a98df110de1b244468e37092a0f743bd87a30af21fe239ac7111b9238c46ff87351a051c46b2c879a8c9319246ec874500be29bc9ef84370ba241bc0aa82d701ad19263a2876508e2122432a86490e2238349ef84370eba2d1c6d1875e8e231d1432484890caa1c446e18dc50eba05849ef843702ee24cc5a347118c9200d43b087111bf51d8632a8041086e489c54a8da30ec11926244865519fa4f7c21b875d0c922d1a3b2c745258e1d943c08dc91c62521c717479d90de223498a47818eca1e043cdd3ed19e91e6691a863e8f0359643b2c7650e8a3764120d2c700be29bc9ef84370ba241bc034849f02aa0b5c12047658e8a122432a87651b9233d46e58dc30afa05843c08dc529b64b6a3c0c4f714de1d742568da115ba14823bbc48900be19540208a6f27be10dc8d3906f094248ec828823909ae05dc3b5c2f7236d1d963a287651bae00e496396591c62340c8a9900917cd1da6a0d91528ecb1d1424486550eca259c3ae8e0d1bf6058467e47658e8a3764244805f008210dc830906f246a0db43b0c437091219543ae875f82ee24ca3aec60d27bd1d6e2db8ff08e97476c06b47458d321cfe0118e188e7b00e40c9473b8caa441424486930cf21d9c39bc4a90a1e12944b747358b7a095c79147318e624712399c7070e591cc612b8e048e4b1b345f847218496346238fc2750d011c6e03482419f7656ac12082f709ad1c5e34c8d1c8e23095c553470b82be024a384c3b92b3e16dc1248fd68e07222c44c84e48d171a2c63946fd8caa123492983088df705849968f8722691be6a1385a30f662e7a37bc4f902ba4bca37ac681253e49b2379c7610215144e28988128de3207c99746d180ae1b42371c5b707711b6e04d80d68db3464c01346d7919e1bba369c6d321351b5644084688da70d2c94941f1879607c2234c49102f202dc23485588da3198c8b846a7805e064234ed59d1b41105e23984168d330fe46ee4693a84e1a3a254c50f0b6612a4015468fa872143c37285f08d1b02ac068468b8b7e083c6364689a5261a163d4879f0b3119b607280e30a1d19aea1c83088cd3021c54f4667813219260bb966e8c7f0264071802a8c671f8c7c1461fabe21a8a2d0c2710b41079e33c834b03ce1e2a30ec5bd042621ca306c09924760c22301cca91cf517d67478e2d1bdd07de0d38049012e1bbca7c81e503ee03c407a84428be70124086955b088517ae56486251599177e9b086790e1e0d2c3c545c38b8632d22eec3690f6606345fb8019029d174e86c8aa28b8b1e8c2c985728b87436476e82131cc916fe86c823a8b770dbc1ce8b7e8b470be47e98f428b43179c7b84563871a2f122aed2932339098604c80e3009a0984170854129f2175496445538caa567c24895ef06dd153e3678f308a970984a9f4543a99639ea225c1a7089515065bd9293287906d68b284c5097a46ec2f381b48a630944746451ba4ee1466261921e8a2f13045a591e88a2b1304872926b234d13ce260838d178106ee3d481ba89cb15f4a9144e189f2536226fc4b922c91376008933687eb19641fa44c781fe2f6a25bc869054205e426495d9249d068e0d183b8895f092412b84ae896b16dc4d944af8caa567ca248e98894f1404184446b84ae35e2234c79324c5081632a820488c3451ca22445f80962a5222ec7730cf1115e26495d6889f1954465444b8cb616d2224c0331401024e04990fc888f13d41844443a9be497220dc04316590fe620a802287ef17dc70043cb891a0f2a1fac50706110fce247952e854f0a9c60943db85861fea1ebd38f14ce14240c791fe879f0f0c93143cb8a0e197418442738926034a0f1c6ef29f1009e32a827306de078c988802687931e8ca5088688683123427e8095068219740b885c925310ee632a916a875f124ca6a807301b10eb624980d8875302541d1c4fd091e0c221d0c67515a10bae25e8b7b21fd0b46071923f067d0ab69b09643223d07f62fe95a483e312347b98308837348d40154079916242cc18d940e8047008c6ed40278f0a19e2011c1b9004601e40138de3056a) (q (ReplayFast.packedGroup 6 0xa6090808b004e025c1b1802903da13942db91131d4107b604b836303da471c74241ed9dce09348e085b707721b3c79a408b807627741998465011607b48d095f705024b9c83388131eae56546bd41ed93ba07b410982ef00a2115c8c742ef88da00c423582ee83db11b40188bcf05dd022e01d833301160d8c00b802103fa12c42db808b06c6005c01081fd13ba07b4109845709cb46348c744e389620d8c00b801f09fa122432a92630d461ea430384af0efe178c38984510a7a157c83744b186c6008400b801f0caa19e43bf876d2c0212be27e86ed099e41bc25584b908a107f624491a10c020a44492837f08621ea4114828d099e3fec32281fd20c907b627e848906c619545e79067102620547ab888b1b0211c402893312b2a02b42bc828102f2113c351856f2c96108c51587db1d95022e23289dd054a3a445f38817101e206c41882570062022c1098f7d2602001c50c8d8a81172f9c40a888b102e203c4098f5700621984341846908e20144aca9301223202b40f6821101164bda234cd8b2bee3662232c0eb042616f443984578d9212ba199c4890caa308c04b957305264abc199836f0c0e402c93184ff06ae45f41e185e307bb066c09389368243048472b83dd02421a6472943dd87ba048410484890526402c93181790f26115c2be84f708c9115e1998dca830301448e08627231d048601d8181024232da199c48908ad060e95780ea824304840558208824304840c1846d030200d419985810ea240f2199c1830666114c0c080231afe151c2448655012e0a4c805926302f21e4c74f91a709ea30dc232c46d200a1252229c79d27cd0cce0c1818100460ccc2c084b08667060c090818100461194229833308d208dc74f446988da00d4771824d05dd0cce199845288cb008c0908181030611943a8937488cb03ac199d2af1c61060e09081810046195419980510306084c7be918f0d92202c12b8f572b2a0a04232844f1c6d11962328f2f15723a420c1c051015611a40289191030612242588ebf2bee180449287a3114d12c699888891eae565414091a11c61060e05580eb1dc64684140818288d33cacafb8ef701d6464477044658d9a3b82229cd952bee3622199c03b004604840c080db06661b2475e8d7f211238da199c4890666114cafb8d951e56115e149836f201615a493144539b124abc77c433389120fec0758293255e402c9318f2b058f15ac49b41818302082601d80d2830756545658c4883030484011803b058e06040c1820906031b34656418389ee15f4229803b006a0c042be846d0306330a0c0c2c709ee15f4011845306661b340c08dd488a711b403284890c022494218879309920e7e95b84948667008c09082c7041215f42368035207a09347434301a55e327a163c02302420b1c18083dc861b15ac2184301a55e0c042c58e3921123912180c4890526498c80583c32ae6182c9578097006a195471c82e90ad215940c78301234e09dc34e8819102a3e14445849508a6456c70882a523ba1d6c13482c91eba05dc57a8b19161a0e7c43342c78242008c01d82c701b63274149900b0912498c04b80350caa42242b4818f234e1a7440b886f282a1b2466742c78b0e0b1a165c15d09f220aa163c121004600ec06d8213012e00d424486550526498c80583c3058e469c27a856921922ae4748816104ae456c8c7874d000e48c433c42c789120a4c931900b078655cc30582130c2e00ec22888e1268a2e3c2b58f8f28460b2c16383270ffa2f943bd82571d210b5698c8f5717990486690833309ee15f423682d500460484032848921fa22244408d250c020c3449243338076008c09082d506660f7601d80da8667025c244865505264abc352900b1a9215a42b591a7126d0c3622b843085ab0484011803b035e036c04b84890caa0a4c0c0900b0d4a0b5430b8451268a15ac68242d5a34e15a4682420989ee15f42368293201611a4452888f2629048601181af04120484672803127c909060188a0119c9048632a8ce908e201441208d3b024234f485582812af904860288f7d0d92202c69f8f570242113a120c05108e2195405e8d3d21560a041998f60841306bc0118209048257dc244865519da352402892b911123d5c98c82810d461a9430387a92526483491c909a84833394109803108e23974980420989ee15f423680232bee06bc01884890caa43f4445888911323d5c440820919da0144945932f1ec233cc140860d0d4a19e43c9874d0aaa138c2724209a1fa2234407803104264c0467241af807631ba0c1c24d2079060627b857d08da0a4c05e804f21fa3d2c36a888881bf01447be400b87d600c402880910afa43f4400888b111a06040c1886d101e4dec20093010962084410481af001502f606f8f7c8077377405e82d50076090496386cd1cb10b5634c80bd1ca509060618dc0817b00ec05e875d006a008c963803b0186025c12083dd06c60b548e9881710de454c18643dd84821d7401a802307ba474c126881710de454c963954487bb090401d8023258e030c6f994871be9090601192c70076030c04b82410ec20f72120c75d004600ec3b291d3102a222c248809704824c5470742418caa469c23282408ecb1d94011803b0186025c6f88deb08ca47523b2c0230076144496380c3012e0f74120c2410eed) (ReplayFast.packedGroup 6 0x2548ea8079032650ec2d4809523aa142424486550a16187c125c2fd09ae25ba10bc02700f20b54013803b032602548ea850d0a1601e47fd8029040b2bcca1d4079804e064c01481a30caa02548ea867900f21954013867902b2025420e91d48053122432a809523aa011c30684130bbe19e438780290352058c1a641a389121954013809523aa142c28685090272064c27a803b034619eca2c85b71ff61c343a6943b0b521a8c1408af3042e08140058acb1b0e092c6c141a38caa009c04a91d50a16064c0d1845308ae181c177445da1b2084c76b400b90e6084c00544578912187c17e8c0112dd002e43990d9001632aa229c1a3004e195404a91d5032619e403cc1a900f250ea005cd8500163b9a0d4c4890c0e16d40d4861e8347009c04a91d50caa029c0d18677083b0d3403cc70f00f10e7e392854f1dc50d36244850d0f1650ec46786070b6a42143518025016e053a0d1c027012a475432a803b0cf2068c57982efa8760b5638a8713216509064398209a1b2084c6fa4193804e00ec104822f02b20254244865504d64754a2c834b0cf61c343c586fd017e058c0c98241199631f466480931911090604a91d5091219541359459069619ec386878b0dfa143c252896f094208bc0ac874d017e13d4023940b0952013c21286a30d3e0a043c98c7708e24c644108825113222941208c8b19ae30dc0be85588483528c29141938a1e12942db848909ea0fec01c868f234218041408431009e10044358f572632064c63f4209804e08bc0ac8208845f0254244865504d64754a2c834b0cf61c343c586fd017e2c4c9f1905b001a08bc287868f094a527a117c70d091250ec2d48e6d1e8642145dc8127029d08260188027012a122432a826b23aa51641a5867b0e1a1e2c37e874d017e13d410482170a1e12942508241234257dc300951505020a4449284310c7618cc02782d5045e3622120c027012a4754244865504d651641a5867b0e1a1e2c37e80bf0e9a082410b850f094a25bc250803109ea1a4c023940b0952013c21285970d461a7c140916304820b56464904c848335fc117c5870a46226c7c2880f111e3df487e8468842f1954306850b28763fec2d486a30502085c23880511ec220844118899101e3df477f822f1df1085e6c48d8b15fa08ba104c0950912195413591d528b20d2c33d870d0f161bf42db83fb04121a3c28791a10c02545425284a10522249431d84310c66013c4648dba84131954135867b0b6e00c4200886b1eae025424491d528b21c3405f84f5287616a43518281040a56546bf42058e9a0b3c256807883fb0f0c7c141afa24644249bb41a38bae172c0c1d43b23a906065d887c117650486369867881ab001c9bb408b88f64c82014c60d08ba50ea013cddd004600a468781210116009c014803b01aa57dc30b81831ca1022e014803b194e00a4090803b0116060406a8e5906de13fc28081af2472068a0d7c65508ad068e3668e60830300ec09080290116035404b83630912195459482050b6e26cc43a881d2636092433e85530c0e4332045c489007619544ee808b03020924acf92b51ee21dfc3b692e7035e174491c81fd21ca12e400f800f0b7212ac2118f4327a1060601d83331cb2419c40988151eae222c0c081af1aaa4cc436481a3262a39da0c0c08b00760ccc6118d711b5e5654997828109c639ba045c03b0666277461184890caa0fec0458249256a3dc43bf85b70be226cc8ee85a910d61a8c7ab82812b2a354c0ad8d6e811700ec19989dd1cb2308c0c08d531ade056c38486c91aed00a601d80290d32022c65941fd891219548ea917d0bc643920d7c9dd0caa0d8c27e84b109c6007c00b85e30ba24f1c10b408b805206bc01481210076022c01380d52bee185c0c18cb0811700ec04580d5011600d40908c23005200ec4ee81fd048216345d08208848319541b184fd0962138c00f8017278e32c42f185d1042f12bc3b6949a841327746408cdb19961634238903d0d92068c66e41fd93ba00d4075873122a631d463d8875103a4fca045c121005200ec1b783330a0213fc04581fd0d9a594c65e41fd999a330c91c83b90d9e337a045c12100760ccc0148c23011619540fe8cc30b7a47740ad8b291cf507f632a824d1e4616dc59482048117321c3668c8c805300a438b8029024200ec045802701aa180424489250caa3d0c0f6801708621324010879323420a0461181fd1a4611b4104805105a908262368ce109f616041cf408b841204841b7850109fe594c0148cfd011600a4090821718460904679960319d9085e014812100760ccc2df82ef0d9216f4366821710e50bbe698834d0492567c177434d90e616dc1dc82ef8d9e353a045c08b0052048401d8d2504263394238805100624c044058f571ec20a042718d22811700a4090809706c6348a014c023024200ec045802901a907b632a8309069a4c441dc40298242022c014836f004e07b417786cd08a6092420e878516ce39f2229c21309ca1b8c39242ef86de13fc28080270caa114c124824d083a0bbc76b445386de13fc28080270caa114c22bc6790f0a0812229c5b7247213941068ed683db195422981ed04924f0c20e41ed88da40fc2bc8585033e3b2a014c12106de13fc280809706c6009c045865503da00a4124824d083a3b54177d2392859)))) (q (q (ReplayFast.packedGroup 6 0x8ac16683df24c60f0c9a181892ba6063c3d991e71f3217ca005c00b0d323a9c01380950caa1224014803b0c0224947a181ec8077009c8ed800b007632d4014802705a6002c01d80270052077432a8c53012a0d8c8ea80a504da395403c85c3048611440188db5170204ec6be808b1d6901e62e1824302e201e2052c029004e05c404a91d50caa314c136800b1d1e00ec0ee85c3048601e42288489012a19549c18b81219a0d645cb407988a22b0a014c02723b6009c04a91d5005257dc27a800b007602941358f71256a01e42db874d19a6331c1178159014f12cc16740a5812a4754052841d00ca0822052c09523aa14240c040798016009c04a91d5005257dc27a826b256a1d3411781591d3a539c75940298076002c65a802723b600a4052839e805300a40528079004e011c005803b0b86090c04a91d5074a04741e582d50a0a0b7c2fa83e5014e2b0208ec02700ca02548ea84890016114c2cb8743069611a408e40798016029401d85c3048601e416a85f507ca11445c140798052009c02181e6805300a403c419380a211ec980881f1ec101e601d8b2f004d00a6013809523aa00ec052802900f104762fa83e51e322e12052c00b1caa009c8ed8031004e02fc04a848904d64ad41a58f7123aa002c32a8193014a143c34784a50942011ca058453084a165c351869f0582458c08e8eb508f644dc464913c823b04746c8400b8016009c0e3803b13fa0eba0e3c027001627f410b86cd038e1a6473f42178d323ab40e3c027012a002c1b1848923aa13fc10b81c706c20ee210bcdbf004e002c01d8217197607741804217804e002c16980270016077410b87251bc5085e013800b03ba0ee4acf85b70492085c10988730ebd085e751959f04920ee42db824103bb02548ea848906c6195413592b52b3e433430395ee8017009c8ed869900160774729420f8e920cf20eec02703ba0da40c98217041e082216fd2391ee1085e00581dd004e064c10b42d5804e02548ea85050796122432a87a305aa1a7c91c86070559085e72c86cd1c9907760ee800b0076329a0eec027012a475427a8489001607748d08601038e0a04107818104d608bc95a8cc502b21d34252850b0862013c10b8d73186e36c4b308e72842f0b7c29188971f0a3d5c44793191ae9060610781810411083e04a91d500ca0d3420e41dd8016395c107802703ba085c04a8489008e3dc40058e5923aa195403280bf0c1a114c3a1834b0b2e11a439242df8afa372a10bc00b1cb21b34013826b001639320eec00b1b920774107c0270076002c20d8b2f1aaa372c0ac80931b410776013803b012a4754021807903cd002e01391db0015071e24486550c0257ba0c9c655012a123418483cb04d61172090c70321f90296013826b0345002e0118421004e025405283cb00162d1c156809523aa019424486550241002e01d80270326002c052809523aa0da4032841d048651cc28283cb09ea195465b82e30c16181c91a86ed05aa0f942cf8451268a134c17f82ef2c96029c16f832b01de077433b8b91199a59cc39e40a58076064c01380a5041e08240058caf038e32fc6438c790e163302104c09523aa122432a82092341083e0528193004e0604014820e830302548ea850b0a1a122432a86012bde3fec0c08678841f029400581930076085c0138451196e1194367820e88cb1224034809523aa195430f860728761dcc9838f7b0e2a42ca10bc465197d083e6678cdf0e6a33720d4cf5d27e20cf20c0c773035250ea052c02700ca002c0c9809523aa122401d8217083a090c052804708a61b843a1834b0b2e30dc0c084691956180c1f28727041e1f4c3aa87c518c1083e66f820f1d1506062cb8c3708d20f940c08ca488d319544679096814b009c04a91d500ca1074244803b0d26114403493452b2e16cc252836d0a1e1b8405291b8842f009c032809523aa122401d8655069a085c03c434d812a4754285850d091219548d086011ff60a5c94f8679124a0cf405385dd012a475405386550cee1dcc1a64465997a330c39a8cc080f3058c03c445d8dfa0bba0c0c1811709115e228906e8017002c210c193073f00ec06c42098c0210740ff861e8017082401380950912002c5a3839d23aa019432a82ad0243181c73685670d3d002e013809523aa002c03282090076064c20e82430b2e0254023848923aa0194229834b0e861b84a1c841d0caa04845f9869f0cfa16cc053836d268a101422b87f507ca569c745820d08420e7a22bcb9b2b45114e24487368413009c04a91d500160194104841d8912180449284310e862bc2104c0270086002c0c9809523aa00ec32a81e7073a0b5417782490412346c30e967285df19ec7f494588413090c104824907ca0bbc2db8873014e0f9456087251eb23b2a177c6790f161c1405385eb15822b343ee8eca85ab009c04a91d5091200ec32a87a3124a181c0f887730cf21c1c3fa855b126d079e032809523aa122432a86930e76079a10bc60d1ee2029c023850b0a1a1424156866d1cda08e43b58c00840b43646fa41a38086058c054407980ca1224102850b0a1a14243368043239201fc91a95688017009c0c980290caa02548ea850b0a1a142409c803b034601e42db8ffb0486085c16a870d0e2619f4124800b08ba3a7c2288b970a3a2e3216ac217004e) (ReplayFast.packedGroup 6 0x2a8c15c807880cf002c000826f003656fc7c8808728e21224005800104de022c033874a810f002cafe85e5030604d4244805f0caa06743b79421270e2fcc35282ff09a2039c2158087038606841b7835b09424e2a043c0e700be030c0cc8087025506760ce800a826b0b6409a41c784de195408e910500424e4a0cec03f2bfa17940c182e104de077c1c9802106861d248ea4135826a0caa03ccc2918362e14315819c8037002c000826f0caa19ec03c81c700350766024821a838f002c2dd80d8823b14145b040af8faa0bba03cc01b0002002cafe84890caa479c16b9175270e179426781f1002e071a00dc00123b6036c00d800b000209bcadf84890caa0b5c7d28f888037006c1298000803700048ed800b22ea000416b938701ca002c8f381ed003601e4110801709a2115a03cc00b03da047400d406787764f5a00dc2172a4d0006000801b00160254138937d256a122402f91d5069600a49c381cb05be1294043906e808b0bcc396401b80f2000400d80d90016179c04a91d504e2122432a867d06964e1c25289368037002c03c85e500020254afe848926460d2c3768fe901ca006c16e835b03b247d200dc00b012a17942449323069657f437691d5094a179c0e38489008a09c400d806703be088416087a524c501e6000937d001500a602f803f005602bc8ea402780be00fc046906f038a04a411140018002002c03c848903b6009c0148fe9203e0d2a014c00b000200a402f8079007e072c0ed80270ece4e1c072901f0055076e0ed92b485bf017c01f85e50bce039408684a128aa0e4421580210112077a03cc00b00f200042f295fd030605da03cc0010052009c00585e7068e4e34311800b00f2195417f82df01ad0d1e244800b007e17942f381c91816021c06b9397268a025c2dd836c8257134409541838132060a197d05120dd0c065ea8bc9068e2f7a177c7db0fbe30ba16fc48904824f5a16ac2d505620abc56042d5957a0ae457642cf9eba4fc419d42c7858e31843ee8c2a858f1f5c3ea87cf185108be3de87d5185906a651a8a5909de243a0c6cb271a550546283949a81e306345fb403b81c60542000c02909121954000805f04822fdc01d40018016000432a80272bfa06a417382dd01e2041407c8679210a01240bb8ff301ae550c75541a980160124014805f000205dc04c80e3007a27cc0f382c702ee038c8b484890caa57f47cc81a9045d0b1e00081770132051c8ea422f9d561c3c33c41c397e60a6435240a58ffa1e7c8b6405d95022c8c2778b1a8003122432a800104824f5c01dc02701ad000601380d7001608bc01482dd0002009407082ff2442088c305805c8003025c005822f05ba47d402495fd005600040e1803b12ce4f6c0528de284db0684352422f84da1954244822e84db002c014916904da088c03cc05f009201e2136c04903ca00940d28107290647da117c24105e60be417d800b004e08bc02f8bf701ad09061e183bf0d4908be024824503ca0094ab741818e1e3f4203cc0e11fda04cca21812a8053036c013c00b04ca57f40f6802902ee0264071804913e6009c08280f905ce0b74a1d91f506e21a0437a81812846467437687671faa166c54f4027805201e40ac8027001616dc8f38e0b23ba340203cc00b005205dc04c804901c627cc0f6826523ce51840f080790de907b6244829103da0f3c80542178526034a0a8d43b02a100a6244821705f20bcc14881ed2016439c0144217801601240138e8f0912195413291e72bfa08bc10b824100760b746d3833b23ea0d6c9ea892b12460d2449783810fca409c02dcbf300b509060058265045e012408382410c464e348fb424180160124132822f021e085c2f291e708a251549a280d2843700840ef420986ce2b9c56a8ad683b30a4493187a51fc102962f5862b0c4e2cfa03cc079045a1142013c0a50016122401381ed067605dc4b3826523ce012410b822f04360904069805f045a188c0ec820900b60a34010910a8483002c132848903da08bc02490171e0a47d417e84d306fe046ca2180790b5a0d6c62a894b127613a447b421b8332086a117c04900320094070822103be0b7417f828d2215086e0698623041230dc2cb893e842f45d40054209809227cc02d41ed80160994045822d01a5016e17f91f51fda10ac02d8450838f114421540a586d202920c5c1c71796277c60e834f18410606071826528c2062c37a413babaa0cbc4ed87cf1861047611591f503ad0296013800b04ca57f408e85970276029401d413b8912002c132822d0116017c01e80990092038c4f9813b03cd022e148808a8277002c8f3822d2bfa09940f085e5287604ec0ac85b70301079e9ad938b20f9060661b84ad030211b457f8495111621b41fe8e0c838f0f149848bca830334148ee8e0e8277038c0248b07021d047601380d2814b002c04c804901c627cc02f82650912195416e80f9020a0d6c9ed91f9153e108c7a194230de9022e93183b7059901e6244807905220f3a03cd42323ea41ba01dc0e301320b9c16e943b247e491c8fa835b0d01009e00591e70912030c149900b24c60f0c01383dd0016122414992632016030c8f382c680530a4c805848924c6002c061809723ce0b1c02483c304ca066c1c194430396070c340821b0599009e005910109120a4c80590e704ca)) (q (ReplayFast.packedGroup 6 0x222c256881515fe445468241698bde10c424a84c91116222440a8881222a155c6a5415184e6008c35684752c0a37920a0c4bd241904e68dd860c80ef01dc6f340bd831e299c9c79223201501de6ec8077017a008c09c80bf19ed04e60178293201605e40328237027208f434e8da11026206427c815d1eaa3e1497a814101ba0cb40b481b90b0e456c290874d095a05440d88bc483731b0c14980970d7e391402581b91e9d08f60c781698d7e38e209cc02f0afa13dca6d809325621a746df812184c2375a05ec493000202fc6938293017a02fc8058493000203b4a6d81390242161c24980010a22556414980bf01da205c40788131eaa2074017900b02f2368478e92f5095a03740028071025a060a09cd00b02f208dc09c84930002368416589391c8104e68058121892600040c78e3a81db00bc28891150d3a03b41308da881db2bac83340bd89260004199407780ee3762054c0a9091a10d43cb860109a6133c076869f1e861ea411490ff0c8d02a621a95fb065d024e12d82de80ef09cc0238095092602f427c807700460f540908e4704d602a40ac82ed012612b471e9361241a0e7a090c051004613e409c80950a22124c00083d31c8208f462d809325720bb471d888d095a0f2c407920d1efa2f146e74077817a13e46ab8121047a01dc703412180460f4c2c392b91116226427086bf047a380a05ec1211b42008c24983d700a202f45978e46817b05a4249800102c644bc95584c5097a0f4c6e783151c8202f471d43d789260f5c0008d6887af2cbc6ce43d59ad200046b541219b42008c0b48dd70eb21afc0908de707a710d47cf85cd281602543cb825d07960552090ce43225e12f425684c5062a048471c407782be01da186c601061a1a821e7c74906110efe243843d272e017c38841538a12054a095c4f902550ebe4139554874b25bc82889f283d307a48e7439f890e01f21c5c3f91d510e1e5f093a487070be47c9437fa272104a1bac3f91cfd0dc667e891f1bf50d9e9b1881325fd0d6e89b80ac86b31b4439f41ab956606aa1a7c3f70aa90d362599155221d0d261fc8e9a84a70fac129912a868f01440d7426d8852317413643378ffa0edc3fa433387f23aba16bc4c105ad0cbe0768834865700640874321a1b21a2a17fc05f0946127c217802a85df4144a68810e85bf05849c4820285b31b94afa42d7a20e4d842ea90e5008e02540b88ba9233a158a167c4f70af61d6428f42cd8c8634cc32542a9a11e2d62153cf9f2816565c2d49132851b130c25d838a84db4144a70425d886a18042448fb90f2d094e413812a84671e3c7d985e9082508be13291070bce137c8dc422d8bce50a20e5c1cb160230aa10dc21b1bb904fe09f83b32179088eb1287af0e860c22110c0011a51086e35b82178002379a107c389173907c61ea906683db11f47ab939d110d07ae99781e99152477a014c8090051079e32b861483bb118c28084ff270e19e20edc20f06760264184400180021d120ecd4bf059d075622c95ee80e701cc36c40838136020a0e5c7d7045d071e12b8720838b123c1eb41c3863e07aa0d8c5052415054632e81508203212c08041ad813206c20cec0992cad060e02485ac82fb16a45f5416b82e60972099c2f90f5904ae048841881cf25dc9cc40d381320dd2052c5872b05022e22d869681133f3c758403f85520a9c5c2401f81ea137200dc4dd18b1002e16c83928003002c000801b0912180449287390caa3d0c2ed95fd003e0dfc3d181e90c8a467c38291fd15ca1bb200fc4890caa18047a189250bb64684afe8f830c66215c3f294e3014a08cc0f484d1180d006e00086550016176c33c40018002006c1b1800b007e1db43bf801f09fa57f437684bb241500fe000801b06c6025c005932301cd006e00d90210016022c244805f00021954afe90cd220a140427f9387077219fc872803f039e0224197403f8a0213fc9c3803f05ce130c38c403f8a0213fc9c3803f1faa1cbc7f581e505ea0bcc0f3401b8912022c02f800b0002308cafe865504ca030c11691752646006c16681990bca1db486686ed003e034c14681330255034e01090ba8037122432a826513ba45d42a4959f0bca0f8c115801a8117022c000800b2bfa122432a80d32042433209acda102fa3782069c00b0002022c32a80d31fee036a069c00b2bfa179487291d506de039a045c00103ba0ccc06940878a92070a00dd5fd062e43940ec91d48003000400d800b04de3dc202dc6550ede0cdc0a8402997da2a5a00dc01b0016000401481c7045a002c32a85bb023a039c8824029800200a402d83d3076a4f5c3a540679c1e44dc6ae405b80160004137801b2b7e179401487290b3645a402d8c3307ce4edc190802123aa019c9c384a509422a7a033c6e91f324c9202dc00b000209bcadf801b007e179401495fd030612248b4865501860f6416b932303323e941c3805a8053002c000826f0036019c11681d5038a021c04590210051039e04a80d681171dbc19b8392810f002c11681c509121954043876f284209b40144087801601e613792b480cf002c000826f2b7e166cafe801b007e122402f83450caa3e4478c80870116019c3b793871e8601e47e791d502d61284334842a80f34e1c7c88e8b00f2282c15b89ac80f300fcafe81ad23aa00a40b584a10396) (q (ReplayFast.packedGroup 6 0x124c10b407f80ee1aec01240779922124c03b82a529aa3244011820100ee06e40d886cf09260004768807f012e122c052830909fe0ea403b86cd0372124c00080bf22d611b41b08f32836306c40dc8493044101fe03f820180ee0a941d6407f80fe06e40d884930002476c685407f892600040dc8ec30372124c0008fff08da38f42498001006601dc83b807f1c0d06e635d80768363026c249907500ed0696281816705a105162c882a110d21e8c26984cf032e4eb40a2419f82b632120a2c3b50ff102fe0b88779012a00cc1fd849309160294184916b0b6e4c44200886f111a12542bc8545051a16a417140a582e20e8494a407780ee375203fcfef0272029203bc077017e01dc03f80250362051467b8493043637a42498001033e11bc2368e3c833f1de40cf8579092a2d7481f41458046124c1fd8145034a33dc04b848f09fa0c2424980010a324834a8682490cea511c2bc903f08de379a0d8c0251bca05d616d8cf680ef355c0ba827300fe0094092813500ed05d66ab807f04e627f4012807f04e605d40d882671bce02541e5848d09fa00cc0b883410af2164494585c9025a52649fe810a836309cc94a807e82eb1ab46f2407788e220049a38077214901fe03f80bf1aae0094abc8dde80ff124c012807f02ea0004a994175804a01fc0ba81b11a0600cca1a8d048363124c0008d090046340c0d882932016063c01980a50d7e09da0d8c02309220a4c032830d201505d60128d212af2338a03fc0251bbe379c2378ffe80ef13b4a4a8820804b01dc73e807703720804114802506ea01fc24881b105ad01fe11b849300020a9c0328491012e08ac1188175008e1304889839717520e3416c896f1cda1dc4b208515293201fc38a80e126564cfc6228b208463124c00094a6845708dc2498001012e13f41d490a10cb64d8491594988453080403b8025057e0b4c6fb420180ee56120dcc077075906c69da9650802f224c21a800d002e1034850825c804b009403b8e82828b0b8c22881b1268901de648802500ee06e41008349092605141c542018372376410480a92a7905061e5814102bd06e60118077004a37640dc8201008e05c45898de48403080471886b31c690806b028ec080ef376401180770402082624980011bc9080603b82730d7e08dc6f141b18916025c27e83090cae1a548058519040106962458065012e0d8426794cd268901de6ec802304e600946ef81b9218e06c410481a522de01da0dac2fd0461069611481a5092a222c40a911502b2122c032804b0982444c5d481b508623e5480541b5809613045d48943036a10c2114c46f29dd0826693916f036201de2458065012e012c26091132aa2178c2e8835701ca00ac03b823c8363431c245809709fa469c11482091d9a11bc245809709fa469ca1b81410982444c41e865f1e1e06c488a8579207508a6245809709fa469c6848209a4fa2522100c4fd099e15841ab877f0a79076e2c888b70f4d06e66ef90c7060906d68898383296106c65e2834b0a7906962c08e3a831344dc531417f898257420b4d00f178900960128dd482bf2f1488e84c505524a4a0a8c70d213504e60af8da0804b00946484077abd6122c03281b900bb0994a6340259bb201dc0a880bf1bb201dc0a8802300ba0092076c747079d0176356802302a201749c7848b012e11bc0768da119f63422076c51104d258a40bf405d8d5a008c0a8846f0d06144461b805d092a222c40a80ed1a110176025848b00ca025caf581b5200604e40b4805d03360be4324802b20a2069421841698916019404b900b0516192401580e520a2545c1e68430827309a40b28139222e48ec94f413982ca04e2012c6ad004904e60c4848b00ca497c0d68169268a10c421a85ee81eb178c09c405d85fa049c218860f2ac619aa01dc33d0e8e076a012c065012e1444025803b02ee259c0d884352b1a565c9a28e950c0a08ac269805d206a065490e8229004a00ac20680f5040209f42f0801e84030d4410483df0f190096269804b086a009491a85e105ba041c9618efc80bb3a54acb8065012e402c14782c3057a080419d835106360b7418e9235005603d402e422b892630dc58f41b1807606c46f280970a22259c245846f129205fc25684f50b0e34da0bfc3f5129205fc94941b18a22259c0bb804b0916019404b846f0d0606c40159051086208aca5882f9034b183cab181a48457122c04b868320164b5434a81a5a872469a0b4c04b175202f625e84d68077012c34185110076056405e958d1b52342205ed25f01c601940d6804b091617bc2188ba9097a135c17d818906d6053a01dc68308de01940d6803b017a10d4acb93450c0a48d482a85e1097a0414208943f09ae0bdc15e94fa817b05a405e8a670e8e489a0b4c065035a11bc0718511186e12544458815222a096c03281ad0d06122c2378511186e12544458815222a038c0d2816929f6439c14782bd1a4e179c37a4169835a17bc21880e305ee0bcc16e822b09ae480c374850b251a05a212dc683091611bc2888c37092a222c44c8065012e06e4693823d095a131425e85212376111a11ec04b213659041168e5f021906e617b82f5234900ee03281ad0096497c0d884352b2e4d1430292350b622ea417782dd098a439c01d41b18a2230dc025848b00ca17bc21884951752) (ReplayFast.packedGroup 6 0x10cc0f641ad806a1a0c145847f086601bc9cd820f084e32446f08051032206b46d0428b8516376c2bd84f727420a3c14982bf10f219343ca8815194a576c55c8c9485173274a288e1c81eb1a0c0a593cf272a03d470f80cf055237d207ac683029621545248441019e0a2a056c6831b9239646e584f70af602b46478051005e06446d0804b051e371c23f843300de4dc4207849f01e90a3e23e82d6815b372c72c86830882052c9e78855015a371a145c6b50515098e1478de2815b4e5413140a582d200e405682a319ee36fc01a82b31bbe0b6c05284b307fe0c1643a881d02f63752052c0a5192d0b6e1598ddf0902111424d85791bb212cc4a68da11baa2b4c1af83bf1bb50ace30b821e854702b40b48aad02d202b44dc8de50d5637a2056c16900720b6c15180ad05660c0e18182ed060a38446fa94af193d0c1635a8c93231637aa181cb3b1bb2462c64842fb9c1a462c64d42b3807205a416d82a3015a033c1598de285db38c470691c71be10b8e15a8dd8815b11f46e48dc5006e12cc1ff886b10ea3d5c40e817b1b82033c647805111c602b434e815905d90a8e0b482e305f636fa148cded05220a8a17fc415054651445988df485f70bec6ed8433259a378c3588de885f7378c9d0887f1022037c64842ed82f241a2171c0cf1baa1ad46f142db82d233d468382db19fa0b8c2248c6a85c7341c06782dc85b7341c67a82db05bb1ad467c42db9a0e033c63582db0d62343216dd2cd0866514467f40bd825202f20f6c0510426037c4c081ed10150b5e14982bf27421a446c64291805e0a42168c5e3098a426a15fc47d2742132c43e42b580ae453c075429388fa02441f6924d274102965988dea807305a414982b5014a0afc6df8dd5050609341ae8ddb08fe10e4a838038857f29546ec42b594aa185c10f80a48553586c79f429382d202941498de3055236fc159cdd9238e3752154d07b2bca0a8c0178291054f37d46e094511bd90a8e64f8c931ede3262149c0a505260a8c59d80a505260a8c6df918b1bb10a8e6f195e51b7e51446ed4293819e3242148d0d9156d0a3e3548de4851737b42fc8df285133dbc6e3426b9bf6389c6fe4263949217e212ec4830001094e0188f64841f11fc21695df001a4dc20f5c47f086642d4026806f26e2175424f84d703d30bf43078c5c83b704ec0c58e9883732de415c8c10836f270c2f78c1906d9068e2c78c088187377c052c1db19ee06dc06180a50346355a052c43908fe0254052849b041e58ea0d1c263018611fc06584391baa0a0ca8381b9024a36840d186af1c7639249aa81ea834732940d18c9c837310e460c40c384c606e40f4823d05061a0c0618231024a066412e40c3847a025406180a50d5e096a0dcc43d01b106de67b82671aae06e40b480cb0d06094c52a81251b42066413e8283036e387412ed137053a2d6a0dbc25d1e7e32747078821104600cc0db42538b1e12040658a5504d506e60b48497093210fc065929502e209ac0928da104fa06e412e84fb193238241298b311c4209c46e341b9993a383c59881b91b96475c71d427d9bda1b446f9426b82e213f4865902f095a09ac139c6af1bc909ae6f68c931bd63c1c019912c84cf33dc131c0cd02d106de436880f10f606da12ec6631e7d008e0118e8e84b7008c715423d80463a0211bc0231d3908c60118eb48457008c75b421b80463aea10bc0231ca907a60118d6083b705a46f18cf7019a1ad46ea41bd837a1ad46f641bd9ede37520dcc03322562084436913b04a506de87a83fe8347160c0f441698046377206bc0231969030e24384fd061101fe0118eb2804b347c011c493004a008c06180d700fe05a411b8001037238d44a88e1480ff01fc06b849302d208dc00081b915a638540ed86cf1c9505a635d807e81af008ca3e80248047008c6ab407f9baa08ac011c0230926085c11b403f807e01fa064d39b0079008e06b80ab0192008a06bc231004602ac18740238156124c0de816901ae08c411b802323ae056413881b709f2068c6d041bd82d2377c11b80230156124cb0380d68193124c36d4023892608dc0008023019206f41518df915a61b3c725826303b7124c11b800126ea2b3c71e41bd892608dc00081b91c2a1aec6f540c98156008c1188403092608dc00082b48073375435c8de8804708dc67b84930372008c10d8001019238546e88e3d1c96160401c93e5266238d444580a5235245aa064c025019233da011c237092600046f38025037a11c401180c981920a8a011c023090e009402f843d085a18142ff8c27099e134c11b8493000206e467a8cfd1a1600e435d86b719f234340ed8302837b009412d80c9037a08f212dc493046e000468586b31a0d08f6249823700020a2211bc2370926026c55a82372a6608c20edc8b70b220e1c0ed423782d2530a099c2910266544a118c1b91bb108860b9854a841305cc279402789124184303805f086e41bc9638041012a3e7ca05815505fe0f2c7dd93bb004d06e60dc8221041108ae01280c31aad08a601e8da084431afc01180250ed206e20dec6bb0d6637d20dccde72a6e1acc6f182b3004905a601280c919ed03562b985710a0a141c0b4407f83722efa03bc0d50379009603b80250d8e01fa100c509061106e690c8bde8363108c2b640bf803e00aa03fcde500fe))))) (q (q (q (ReplayFast.packedGroup 6 0x36431a83db01a1047600092cd0b261e8c11a877b0ee6120c32a869f089e075c068844d057a181c2118f710be204748a041d78f46164c24185ab019e58840eb86eb0ff61cb417b9017218508d600084830caa1a7c33c87f90fea18c41918732805b00b4184421d973e168c7c142018002120c32a93d30df219e20f6c8550882033c38d8bc683d72e7c3d981d505f23f4a08ac50301320c2428c811483bf16dc8ba40b188f63d5c44080b10ab20a043c9826a83b302541e5812883af120c1f2821d17ea1e8c2c995bd0ae215cc2528d2f225107461f28bf510d106f6021809500da120c15290590982444caf28a5502e24a5424c854517520e3486794a9253213fc5cf911d0c52174a0b1c0952bca0f4c0b1405d8626196c2a0805c80bf21549e780df08822f1c7dd805f2b5607444d241bb85c2041a0dbc0e70151065e2c784fd212a4eba03fc58f00fd05ce2c7834082cf120c24c89a9281505160b98ae30ee2068a085c439036e2f42054c4830132140c0b380e320d6485c91f833f06724fd42e480a9021651bc2ca8378826712341508869024e065c120813308ce05120dbc48308722aaa0cec4c102e64cac898907f05ca523a073c58f09060264073417f95c61dc20b7c4fd0b1e120c260911302fe29544ea92110e1a23940b782a10ada1ea4879416f824e065c26c8133183d009e01392c72b9d058e2418047029a10cc9b882d90e2644cc92494390b52058c0ce823904d904ae3d185930255017e02f80de82bf197432d9293082504ae421964f08c621fc1d785728253012c21f89552c321032082c65d0375039e1e580a98a0602642e495d08043578c24184330042126a046c4332bc6012c25e80a9081d017e42a84bd08824f3c0208bc700be050411c905103ae023206fd2c701cd0086ade80208187196c84784c90ab9008625e80ad0096057c84786850d4a0b0415e81410042077c9c9810503b21e343a940a98e26120c24d80a92266423c2d4869f041e157c214407f888a4be2035c0ad2bc605bc25e815e80bb026402e83130796196c949405da136012c07183130cb617b438a810d1cbe590403540399362434406f4003815604ac061809b0072000c02e8683009204a40b4829d19220aa41418ad31bbe01fc1ae81b71bb501fe09580ab0186000c04d8039025201fc6ec41b788fe10ec9cc805f178e08d40db407fa2de466403f8441193504ae0b4812b0196000c648412b855202ac01c812902d233dc0018ad319222c0ca208dd8825309cc15440d9888a126a03ec4810401000e154800308fa02ac14194af03da030a001cdd904ce036400182a9166258ac0238db30d06396403e8288800703640948fc1055244ac41382670156097c061805d03d6315c0de80031bca04ac6d041eb8d5e3902094c2a9166236fa03ec0471b6602540a6847f08664dc4037939b097a04a403e84d6837b3f0434181eb03790aa602e8dd484cf01b402e868c83d711fc06981ea81b301b402e80ab01b1097e036805d0156026c06841ed95a6097a0b5d43b2c75017602e816b0156087c133416b82d2099c154802f013602ac01c804900ba11f434182b304ca376415a847f03da056415f8cb902d621ac43a8ddf1eae207434e90a5052648ba0f6d1dd241e081c0f642bf9bae026c0b08c5f034a377a0f6c6170b6e55740f642b5805e376c88d8f6510f2189c19842b380ba099c131d5331bb10176133809b015600e402e8267013602ac01c81691f82098a154cc910547033c0b442938a1614349c3929e80d70264035863e83db16dc0f693db03c10a4644f913484670134119428f88f60d6a09fc2c3027d05be374816e841f10cc10741d588c60752145c0cb0001097612e892484d730540004229818e0002101d2f9000107b62db89c6835b12fc5ab414b891e0ba2040c04d010103d67e2906681930d2c3c340ad8dca1b84b2a406b823201aa052ca9f0246043201ecff50f5e1d0c29e4039807205a40528cf7015a377c6df803d1bc20324068857b2732017c6ec84b3129a1c446d040c9806a03241a68dda819338241548dea807b33dc01e82b3015b00f40b48aad007205a4052803d19ee377c06480ad1bc2379427b843f08fe126c2bc825925620b7c40982851b42012c4aa937105d6375a064c0ad019237846f2857b09ee024432780f516ca376a07ac47d0122326402b84cb058a21e4451841f0d0e1552064d3cf10aa032406780f51c420aa46fb40f5895a1bec048864f0d5e39ec6f682eb1da6020c44b9134819338ec35780cf1be502b66e480ad155a373a056cdcb0af613dc34180ad0296323c028802f012606446e18da1009625541759370815b193c2bd84f708fa02446e382c529922d944518897191e495c10193cf10aa44dc1758dc2807b02940b4803919ee02b401e83031b7d00f605682630d06032407a81ad08fe10ec02f80cf273600f471c8e110af612cc4a68228807b00d435a8deb1be612cc27b857b25c600f404141ad806a06b471c8e11069a387a0d6c0350d6a06b46f58df3069a37b20d6c03508fa02440d684f70af60b8c70483eb0b7a12cc44e86fb07361d34135864d278906b670782b51c3903d606782ec819337246e58dc50af600dc259894d069a36846e3847f0876017c06440ad84c602b407a8ddf1bc61ad40d682ff048637cc649829109ee) (ReplayFast.packedGroup 6 0xd617d8dc8804f05a4241800f01560a8c0138067006a1954991826522ea1d342db807f1b4213e4052811d1572259c05480a7192e383c02886a6815333f4a738c6a814b13e4052815d0152325c70b802f0b12456a054d4e7006d01fe04c8293072100de01b84b3194a16242bf894d00fe3272052ccfd18d6343425982870b1215fc44e8d0509f201fe1b48da080cf003c6ef4035822e3422013c1751bb1003e0018de7001e009c0b98168804f003c04a8035004e00040b3825e804f009c01a800f012a02ac82c9113098205c40928da102d2120c52a80cd2bca12641c6827d29524a642a281bd0efa07aa013c035001e0b4c01a800f015604946d08027019657940544027812a035c118802706b100d60b4806700da003c0558171024a368401a810b054100d601a8de280cf00d4033800f015605c409280cb1b42327464f86d102163262033c00f0156035c118822b258e1cfc02b910f10fe209c092828e806b003c055861700ce01b401a8125014a01fc13381d6814b36840528dd9042a01440198a5d26021bc471d40a580a237ac6f98df720320a3a01ac03500ce003c0558001046e096c1188f8b10d63d5c092818880cf003c033816880ff099c0ff40678196324201ac0cd001d005e0018de6801f000c6f380ab00fe003c06840159e76376a007c06719ee01fc055800f002a0144017801702d2163c60c843f0866387c25b8c831c8a202c038804b222613040b7961f2bd204b40ce80a51f9e0c5c116401780ce003c03f8cf7002a036401780172bca0aa200bc22b0462005c39f898b0da204b46d0804b09823f9a00ac0d714aa327a007c06719ee01fc0558617006a123427e80eb01ee1954000836302fa30641178b1d0b1e003c21991130982168c1258fcf1c4a374c109801481ef00d403380ab02d23064219816e81d700d4033861719ee01fc05580d70b1e30642198c99096e329438e80eb06c608bc4ee8b1d1f9e163407b40eb82de035a01ac06719ee01fc01a80d9055257946d0802f0002096c118836708f644dc0119321227a1304109812d28ea085a06cc51700cd00d664e85171b420364650822f13ba323c64a803504ae067c9b1916681b3145c6d080d70da23264219950f0d7a3292033c07f015603440338cf70156087a033c07f015603446ec8067015601fc67b861701b23064226848d0b1e13f409a865503621ea41b1800f01d604cc58e8c91005e01448c59511101a01c40968199201a23741248dbf02b23dc48989386833304b425684ed035104d61318cf681ef0b244da40eb80ce33dc03f80ab01ee03441b480ab01d606dc11b40f780ce0da467b80ab0c2e06dc06c40a999321b4464e406780ce185c67b807f0156087c068406799ee036409a80a91b42019c71c86d11c3d019e03f8cf70156036409a80a9089a543c24180670caa080c58e80d10402087407b83888153120c05580890caa02a209ac0ab00fe33dc06c81350332327c7088e3901d644dc6fa8ad303e10666055807f19ee036409a806701a236844ee8c910332383c748918b02b6372c0ef91dc833344dc0c4882110da37640f889b304924a0a033c067033207447078e3b158e37ca0e8c02f08f644dc0c49321104208544368deb1f1637da0cccc971942412464940679b4202aca998c971c1e019c709802f08f60d9c9908dfb040e084c1108dc4826b02ac61180a881b3000411b822b04b64124a99823c80ff01fc83d816881130264281830880ff02ac1368da102d2120c14e8089019e036403f92c70af20a64144865503323682044c29d04da05a405582ad026a033c2c7811d0b562c740448deb05663842044c3630b1e19540558b291176074404441359b42033c09a8deb1c22383c3688e090876543c159c6cb1c2d04d606786550906368409a819983322b4c0bd8b29157e204c70e93631bf9066613e8da0826b033c05581990906195421d93992a1e181c58e82b315a63c8c2db917d026a257a159c0ab033237d46f98e8b226e1c745af42ad853a09b40b480ab1a0e0acc067811d055a33e2159c26d02d236840678cf9056610ec14c42b3aa1e0ab63658d0c853b09b40b4829d00fe4b1c154cda1054337843688dda85330a64682429d854633dc6ec93131ba90a663688cfe8513383c0338da51c1109b605580990a0609b424183090caa06da141cbe917ba2ef43eb8c4684db02ac0128001046e09b411592c70e7e03ac6ea851302f509b612d80252a6641246ea424b93ba14f49a18381014906c60d8869e810f12642074045846a05da021c0010906195404a830905a650e4af680cd00860114b1086850cda4a4c156940b03f603fc97e40458caa000424182d30b320b44af680950612033421995e300d212f428786850ece09ac14c8045010d07fe00084830caa025418480cd02e213fc125861f0c0e43341468544810f021c3fb41fb8d3e1a8c30f868503fe07ec336802a84cf00042418655012a0c2402181710b2a0e2427f85010a5212648eb8ba903aa19e47fd85a903d616e483787150655097e000820308662ab416886550906444c26085d121ca14f43bc821c80b7016c91c42358caa3dc41c7867880f300042418655043a01e437c41d7889a080a0bec0010906195422792cd0f4610cc068869f02fa0af47b8411d8002120c32a844f259a164c3d1869f023a)) (q (ReplayFast.packedGroup 6 0x22041a78416829744ccaf141438b121bda09ec42d0c0e06b2003c259005e4ac47a98007102d04e609d8a1501f504d629f94650a8904ce3ab85c10cdd04c6aa681a4825f12b4148412b9f66437c3fe4047a872011c874400b8492002c30d41258eea163c11288e5079202dc0ca827b0c7248a40a5412181da0d0a08ec18f08aa3d740a941178b2a1de40614113812e1214184410b8caa079a03ec09700fa1a541f941059bd6238c67c4101842608546e04053842608547314005a24205ea001c02f2b3a205c40788131eaa057410a90d320c60b2c098812f000a014c0a183a71f3a000a07bc7a31196235c35084670cb6048c0e640038226000a078d0cb093e4902075c481020200ec1dd93ae81bf118487740d983021ff206bc0c702d1034e7d981510f1d03461d883730075024630886a0811702443ec87cd17750146242809708c6022c0288576819f02acac58f70819b17442ec8f9503d2183c80582f90c1a066a007c36f0caa08a404b80a700023dc400786788023004420980970caa19e47b880f106de143411480a72526038ca7c80cc8023195433c8f7101e208a40538011009a033613a80cb9ee208d41bd9421029e02dc13540c38aa2092498d950b102e118c43784b50cf102f62428509031e1712058c4fd0b1e542a056c485012e088a055d30706dd02a633c862f0275029e04c8168804702648ed8022814b4fdc1a183bb01750266060806e812b43645b782b7170902465c587bf1711023626a84db0dca0bdc396407f812e0e8a03bc17920a5000e001818680df000c6ab406785620ae4542405d80320034083405b86122d04028856c80af1ba428380511f7e15b2028c5070e820c22023c79f2c41010e04c816a8083194432991268073397c1274007800e40c2018c20d0062203c4178076806f19543064035866a09040a74027864208ea00bcaad009610cc23f95e32332103c25e8243247225fc1fa804b086611fcaf1806f273602f2007c7850a5e459413a40018002120c32a85d9173e168c07d4003802e009c001800f02d22ab46f14021a526578a007c003004e003c0b4805b00a2195424180ab004200d47be880b2366376a01ac0270006003c2d08dbe801f003c01a868c801f00dc02d80030caa009c0b48483001e00e47e591e48073479c32a8cf51b9200bc8d988130d3a419c30682491ee100de6ed8035015605a4001802701a2016c02886550906003c01b80311efa203440a8ddf0072576c34e8dd70c1a555caf14039801e009c0b4800300b610cc01a80ab006e084c0288f7d1bbe202c0188617007205f458e8d0d0e3a28ac22f4039890610cc24d85790caa083c3038d0509ee02c40c9913720020a0430691a704d63dfc205403782d2000c0138433233236fa010c655090602540238433029a126c54a860d0085000e6f28169004e00d401080371922014401c8ddb000636fc6f19377101621dc3628db71bd226e46f0403982d2009c02080379bca1b04001c169000603346ea401595a645da001c037002a2bac010803500060244648805119ee00bc8338813102e3d5c43b880f1bb60fb423b8f5b249e36dc877937925be41141d581ef0622133442982f1116a20b42fd81850b4e16943ff813d105100de00a8aeb004200d401b8d091b9e32844e68e20806f005402d8cf7007236fa00ac02702d23f046f18037006a00846488de519ee00546ea403782d2009c7e08021006a120c00780ab015a00dc6ef805b00ce3424710802f020a015c409809d0d3a01746d4406782d2008401b8ddb00ce1af46f44067890604aa02dc0351921015e43b91b32666118c0614037804e008401a800f1bbe324401b8cf71bc215ec27b82a90126048201bc0510042009c0078d091c7638840178191221e368443c8261102a36a404e402182d2009c010803700ae058c0ec8de280af00dc0b4802700833f046f1403782d200840668dd50d823792010c02102d2009c01a80ab011a0342010c169004e01349b884ad00ce10cc2418035001e02ac24d80d10af233dc0358da109f205742908021112e0a146f04035801e05a40138441006a080c32a80411b664f3c2418037173e1a1442a85d1252500de2208203160601046d9828b019e21549e78bc7097a07b42ad855f23aa09ac0d0805b0ccd00d60b480cb004e05a4067803501be00dc6f18cf71baa37940b480270906376c23b80571b7e4ac44098f570d8a3d846f48281119a04a201bc02702d24f3c42a8713006a185c2f685a90882443400780df019e186c13c8041015626942418309093607ec1b28b9e806b009c0b493cf0baa3f0442a84410906003c24d8ddf19ee00dc01a805f0d122e7a02fc65d252500d65698034806f05a40678dd4806b4f3c2ea8855095a2f1c0aa806b00be19746d084f90069009e6ec8169004e025424180a5006e195418484f5019a019c03f8c911baa0d1c6df4037804e02940b48483006e019c2598de519223754028912310e206bc7c28dbf166e375c3ac82cf1bc2034c6d081390a490296065816880ff195413891d72be64ad40ac85b70e9a029a01bc169019a009e0138dd8806b16ac189857915423682013c027001e33dc6ef84b3060a4442013cdd9015633dc2018cf7026a0a8c013800f01560aac01a8dbf0966444443a881d0caa462caed8c95157209a401b874d2569) (q (ReplayFast.packedGroup 6 0x11e0468d06808b035c00880350036003c97c84332bce000c9e7824314662cac2ba8bc3008a112c02f80d700de090c22592f9090a044c351869f09420a540e180d8808b01bc06b92f9090a3ff406a86e70cb61ff4089852f008e51ac095402d81ae02640088124804f035c0088099024a00d400d92f90866579c9e78c91004e015470f80d7012e01540278207138e014cad7804d017e2f0a013c06f01ae081c00880350036003c97c84330132579c00193cf090a00b4013804d1786444c00f809101560cdc0228d068157025c1a58233070a5072048c0d7012e081c0138bc3009a1ff43fd834b0f4a12f403780970e1e007c0f186ec805b00b43fe8337040e324407b804d1786007c0468045938e56bc5a18044811b419c40988771c7236dc70f4045812e01bc07f915f098d00b604b911306960114025909b097a034c0b2815f00590116648802f040e03140268bc30466007c04f8817101e01c409681ba8023003c04c80b5012e01bc242800f01560d2c3a68655119e0dbc7b882490ef60ee401a801b25f210cc04c95e700064f3c6488bc3095a011c0d5866d0022013c05986ef029e081c0ac801d1a0a01bc1b784f50caa1214064857b1a0500d6037801b001e4be421980992bce4f6c01a80ab0ee61f84552825d016a56bcac4403580de035c001801b001e4be421995e7011a4f6c04c93cf19221214889804b213613147d693bf1f560bd4179832302be044c02380e32876143408381f7028e05940a4827f11d6062c73d8e910c0634b404a8b6d0a9a2d32007c01b2bce57a40378003090a011404880cf001e025c037865506de3dc41a5909b0cda171c8749149006a032a067c06f012e1214022834b22262edc84d409180de025c242834b00360194219840b027a080c993404580de006c0228433132d011604b806f01ae033c95180990036579c0018485015e03cc04880fb008a186c13c8a9a808b035c079809107ce01140268bc31686069c949409187660edc048854881ef031464840f381ae0bd417c83e681ab07e40e140cf8036579c9e78c9101aa4a8c06b80990036579c9e780cf086642d412182790c362da2067c0cf1921035606b8e8b042a3912067c0d71d1639146868e891c4903266818d0519fe149c0a68896816b01bc06b80ce810f035c1218fa307a23162022c6e70cba5882001c0030037012c0434003a136025c8d184332bce101c00590a10005002e0378097090a1e8c07b80b5016e15cc2b8846302463c7a001c06f0182025c06b806f279e579c8d18407098a12f47f5839d090a002c06a83e518663d240ab80c900060114686801b01ae050ca018026808b0924079400381ae03541f281572bce00342a393cf192201147458da11c6e000c72241579ee219541c28678808b035c9e780d518663d241f2800b008a006e9dc837d003609e2022c0d700de025c24293cf2bce468c20384c5019203541f2800b097a3fac256839d192203cc0228143280643620a1cb6f16ea1f445b940f381ae06cc30d40d5812e01bcaf384c51fd6121406a82491ee2032407980af01ae38a474540f39a1a01bc04b84852bce131406a82491ee203247f580ae81ab035c00593cf2bce468c2198feb095a324406a8d0d1a0e340c67c871d0b1208545d740d581ae324406a8e8b1c8a005471240d5801a011406a8da1005e050a06ac6cb1c61011606b802f1be200340a18da0801701bc04b80d7279e0034af391a3080e131425e8feb073a3244242820704862cac06a815902ee03cc02281f301920484122831f0dda002ca7c804f015e007468640d581ae01bc9e795e7146615d45958243234610cc1ce848502be1bb408994a503f20f4402e8157016e1a6c06a415780de56dc05d40c581ae03120a9c0d704f10476037807f0a32560202dc06f012e12142c784fd00b5024632d8090821b0bdc9034105812e1edc3a084a68203040462887c3189904063de87cf189d02be05782c681cf039c54886271551039e30c8621151d03462f385d9048503160808204817b33e410a8d0680a301bc2848113031e123c938857700a2164c1de945a80fb04146f8400d82d2003405e809700de142403e959709320d4c22a407d80de01949ee807c817b01bc00682970a12063c24780bd0246055c9c7803a817b025c037800d0a12063c24783530aed0036037818f091e02ec00c94b902d20304030800d28ba402c07380c5017a0da406b80d102a600ec08e8f5d04f61e340e2933f0932403c086919f027606341414153a71e01ba092cde5060e33da06bc0d700dd02c62a38511016254cc06340b1816204920a8c785043104960378097006601fc2c7848f09fa4954a8583910cea4034a88880d10f2049403780970b1e13f4247805b099e5432092cddb21ea379a063c0251bce09cc6ea402580de377c6f080b1004a030467b4025812e01bc1b195a1004902c604b8363016257e412d40b1812e0d8c06380b11bca1b046f140b1812e0d8c6f2809700de026c0a980c715a6163c97c900d095a057464891c10b6e02c4af0817b102e203c152839d06c629ac3628151024a36fa0a8c7891c4a374c1738150818f031c037415380de054c063c0c71ba90576062806e80f701b4152827907d2090c86c807b16e1054e569900d095a27520a8d195298a4c7204bc09700dd053623984cb10ee) (ReplayFast.packedGroup 6 0x264006808f07d62054436884f25b64c6c4d9815b049216dc33280b3289e0162012c16901320034288802d0a8e163c27e9511004a02b443c804d01ce4d74264805a81cf05a408b802d805a000c0b44077887201da072c15d1921019e036806681bf0a0403240d78066419c8068813102e21dc40791ea80fb035c03e40c781ae0492056c0d7018d01be056806e812f025c07640dd812e048201cc0d70071036e089806e814b0294037407f80fe01ba000c0970001036606b80f481ab025c1d240d3812e088a068c0970519033e06b871e819b035c0c640cb81ae071a039c07300dd02e605c806e8193025c86640c581ae30ca060c097072102fe04b838c817b025c1c440bb812e0dda05bc097023102d61b7806e8167035c73d40ab81ae3a2a050d59700dd024e04b836281234e8c037408da68a01ba043c0d72485020ea31806e8103402c0374077a72201ba03ac09701dd01c692f806e80d7025c8be4069919e01ba033c0d701b5019605d806e80c7018c037406180c201ba02fc49100dd016606b8df680af035c6fa405381ae37ca028c0d71be1013606b8df88097035c14d404781ae0f82022c0d707c900de04b81ce806b035c13d403181ae09d2016c0d71cf900ae06b8e7e804f035c122402181ae08fa00fc05900dd006e06b8242802f035c6e04011816e01ba006c0d719f1002e245806e80131214037400780ca01ba001c06f018205746488cf700de001c01780030b6e2b4c004800d001610ccacb85f70b520044720821520b20084af18e331f6a12b4833881b102e2014407862d00ea1ad42788e470dee01ac6d0401181ae001c00680030bce436403680d100162b4c03780970006179c21993452b2e01942428b690ce6126c089855b019a41440349641009600aa005c00d000e026c00185b70016179c86c803515a6419c8bb8011102d003600185d900173794004c0070d5e379c0378009087e002c0039079102621dc9c8800d1b8e36dc00d8dca801b01bc004843f2722001c83c8817101e08348778dda8013002c0039079102e203c56980030b6e436400490ef001a00460188dc6801b01bc33080030866565c303814a8017025c7e08009000e00bc04d800b0d8257940a0806b2bc638c413b812f1c71002e03780971f82002400185d50bd201340039079102e203c4098877103622e4569802f0136002c70f80551b6e01c471c812d001a0e7494986ed0a0a2b84072864d0306163c1bf400b95a645dc6ed4009800e1abc3608e42800f035c0048df5000e002c6fb80d70d5237e2005c0d700da000c2f380c5002e0112003c06f012e035c0178003090a001c6fb836f0caa17442f18b47006e13d48728df31b42020c6f8959d052215ec40984ad009605349b88dec800f01bc06b8009005e000c2db800b1be6007c003804d0baa02042068df1095a13dc2bd8093002239ec2a08082800f035c6e080c5000d007e037809701ae00bc0018485086610146f68db710f2205495880f5013a3704104943d0105002e06b80091bea000c013843309321024005801e804f035c0048df52b7a007e35e8e8a8013035c037802f000616dc21f8fc10bb237046fb92b1000e204c1088877001237e49c88ded1b6e37cc00dc39d0251002603780d7000617646fb8fc11b824ac440d88311172204c12c843f011e16dc242864f0cde1aac74589b92a0e37cc6f88a390eb204cc3a7800907e20fbc36f81bf100e507a007c0d71ba9000e0378a250182000c9e78c912226012c84d840f095a10cc24c800f01ae01bc062801b005e007c6fa8e1f1c62390c569805520ce204c40b881910ee203c7c28db7288a01c471c84c909ce49c49428da0803f035c0178207042a009c6fc8ded2236015443c887f102a204404e809f00e205640b08249025a150a00dc0d70179003e03780d70182000c016800f05ba342a007c0d700de4f3c6488a252136007c025840f0866000c51986dd005a2cac12184ad222600bc013800f00360564aaf830b01c6018c043400f81ae4f3c64880032226012c2078433005a289484d801f048e28cc013900f04861264028800f1b42529403b82ca805b01bc9e78a250096103c21980c1006a324200fc06f0096103c219909b222628940608003279e3244242802d277e007a016c06f0096103c219909b222628940608003279e3244242802d003f025c0378035138e53dc30995af05ea0be403180ff180a18fc06e801f02f23684022804719fe33d41298d0a808f2b4c0508026806b035c6fa8e1f1a0e43bc5699172805b025c03780d70096103c24c8433213628940608003279e324424293db1fd63eac3dc82f705ea0bcc191900f0c2600b402b800f00a207dc1a1829b006a01140238de3170e18641588b7c808f2eb42738ba6808b035c1538df8806b2a3c5438a8b15121c040339570805b00d4073802d151900d601a84e7174a2e9c30c8e1f1c86037c683403597462eac5d68619005b387c2658e38804f035c71a8e1b044e37c200dc01115a6028c40b880f21de38741488e1a8023035c6f882911be5003e0378097090a015c94940038132006caf38003279e4be421980350022009c0168045001e324406b804704f22dc43128b72801f025c0378045005a00d400d800f25f210cc04c95e700064f3c648804d1786007c02389c7098e03fc308865b0dad)))) (q (q (ReplayFast.packedGroup 6 0x3d8c9ff90130c6a01cc17b82f316c6035414f800d0192012c33a803f19ee004c29d801709b6006c1e382510f922f8a00dc003016237ea009c0090ef24ffc00e809900a618d406a80c90efe439402a4011803a014c04c877f0ef2004c23180110cee006cb25863500d2439200dc0110cee1de400984fd1d8e14cc297850308c602ac00e80e5008a014c04c80030efe001c7c690e500d218242118607007a007c00d802705e60c94221401f81362ed40268aa28023004c299850309fe13f423187791d3200740228053000600243b6867b003e001c008808300ca02940868351270e50a200fc63b2c95004e3bc8045003a00243bf80db018219d400f853b0052004c7b193ff0082005a014c01f02b2007404c8779019a036c33a80b51d3202ac02980e5008a000c3bf805b01d633dc8dd84cf1f1a001c815919f20260c0407784ed11ba385a00fc0db0cea0024060806b003b007c00e852b016a14e43bf877902d2002406d80c1008a195c33a80131ec64ffc17a82f3064e00ec027808109324bc200fc01d0a5602d429c877902d2002406d80c1008a19d4025954b002500762c781688023004c33880110a560072008c77f0ef202ec00986712b4e029c3bc877f017600443bc80cc80231de4763816901b6004427f852f16a608e4014401d81b605a2009c779000e3dc48b080d3006e029c00985390a76569c00e80cd003e012c03181e101f200a200fc779006e029c8b08f7101a6004c29c95a7019a14ec5e1801d000e007c33d877f00ca019c0298f8d002e049c01895d100f900c617996310051004e0038037003e1de48b08f710eda00c4009805723e60192009c04b010e004a018c0d30061004eb18806321f6466c0098109226206ca031c1f5004d007e031801f259242bc18c802680af001c7b8867b22c2029c3bf8065009e05a40729217036a558c01389c7176a0b5402b404f81d2043201bc77922c23dc40698007006e013cad3801d0156025486c806b0a7601b40b48099019901ae94f867b00ab146429f404f800e1de47b89161006e167429c809909322e4472c8e93019604545da8ada806f034c00d8031803a03942ce401dab4e039410d4007803a05a40048053183201cc02784630cae001c29a80c10cea14e432582cd2a1a023426890510dba1bcc87081d30211001e0b4801d00a6026402a8c19008a013c039806f01ca000c09d8ec700d6001c046905100e219cc01880370c9501c600e81690006039404c805500e63064029806f008a013c09d8ec700d6023432b865900124dcc340809102aa48dc08a8103297e039a035c04502760334047404f801202f4023cb9d01b500760b4800900e600742ca8779066e1fd4082851b00fd007624c80450006026400e80af1a1a030c752401d808e026406a8073010a1dfc3b6804701320354039843901ca000c00480c921ca19c433a8645040e01ac73583c32c4a019467b805b009e01e48318159101a0074a88807080d7011400180f1019a01aa06ac6eb0cae172c034950c810b01143b687b101e2026421c8009008e032433886750c8a033404c80e5000601ae06a805b010a4ebc24f899f0051011e31880d702d20024072843900d601cc30a865905fa0bd417c9631008e026424c929d0f6203c406681170cea146401441178932118c28c853c81af18c437586e70cae17fc2fe950d00fe19e48b587af049205a403f80090006039405e80450132569c06ac08f1d8d026e558801105a9023e6868e171c96035c7124069a94a00c2020c2f716c6136a012c09b1bc204640724015802a039404d811902f6204c43b80251d8e36dc07b402581ca026c08c817b102621dc0128e351c5e01dcb22402581ca026c08c817b102e203c4098ad30b2a010c877820b1bc221dc791900d0dfe023c1f5802508e64b7c9bc8829093a0102021c0550872376a012d00d095a13ecae88da0802b378c0728015001e471c8248ad3238216dc00486b51bca010c7258e371c4a00946e9404381ca003c0bd8817101e01640968015238e2b4c8e085b7201a12b404d8119022e38d46e48e1b0caa57f49518f71009209bc034877301aa110c021817681af11e406b40ff823603fa08fd08f01b504660588cf680a3003c0bd8817101e41240288e208163003c569900d016251da089d34906f605b2063c0a7018d025e04b80a4820f047c07fc3292c6103ee0728099001e1b1436086af1a1a391407b8255232903de72580771c4903ce31b80f281eb06e415782b1170503ce0fc8327004d03c624c95a681df2a4c15c8a8280db2dcc2758b6a80970bd4179804a804f01b4013402180da008200dc06d0035007e00f8c9081db11640f5405f80be1be2073c39303b503663dc81388083193c02040b3a652436a03cc58f01e100060008078815b05140b440858012065a00ac015001d01f60cd80808073021401c40718a6200b202cd0d3001d0156004950680a7002424d40519de6003a026c215001d002e003800b086100ae2d79240804b57f432a806a802f118c8ce91ba801b05a404c800d004a005c0b48099005a0fec028807d02b201c4aaf4025802e00b4015805129a6014a00bc169013200b401980090056003402a802500a611cc0268da1022a01642658db71006455c43c8017095a2054a1e80d8809b0154012805308e613eca8e802d02d2) (q (ReplayFast.packedGroup 5 0x1c1a2802319ed0006009800d0f7205a400480070f0a00a460c80010036034c09d801d0042005c003878500021ee40b48c190012006c069813b233e007c00c96312b364caa00cc08d02d2014c00480070f0a0bcc391804b004e019400c879101ba0e5429b852d095646ec06d402785e605a460c8009000e1e140cd8399011219cc0134021802e0234003878500021ee40b48c190012006c069813b003e0bdc17e872f0e56054401080b2802f05a460c80010036002400b84db245a01840438064802f05a400f80070f0a00043dc8c190012006c069813b020e467c0508037002e02a201bd64b2b8e1cba00dc7b902d2001c3c28073163a006a000c16918321ee400380c5006e00ec05a8073000213fc26b808c807705a402980372b521ee460c8009000e1e140698100806f05a43dc8c19000e1e1433c86812546118cb128763247a0402014c007023a001c3c281690932030c9308013003e00343dc8003001200a4069803702a200ec0628c45006200f401f8a9b049a394201fc00706fa1d8c02e403d800e1e1431d83232b36511a01dc13b03961904045820d1b8900de3dc81690012126401480d3000e49840018785010600c409d8f911fd6511a018c0c5027e27b403240298f7205a400180070f0a195405a92b5254601cc58e81d503ba017c05786070ec643943898134803f03940b4400d805a004c3dc8169000e1e140618b290b1e1954b1284990f7205a40038785020203948cf800d011a041c00bc0070a324caa009c1690006001c3c28de91bb216540614011816e1b72003c169013205a40038011002601fc28c92108027000c70780251a09001e0088169003e011c0b4801f01ca003c009859500e6151c00387b5233e005c001801108c600a4140804b010e1cacacd954b2c62175c0ac8681049202641438cf7019e4ce405182070c82206c42082bb0f9604da014c169003e03940098595000e467c0088099093200a404680a10102486c083862f01e64ce40674029802605a42ca8045003e001c0078499005218f407a402980221a0412481690006004c00f80e508c616540398547000e1ed400b8045013212641438cf7004e1cacaa581590146205c4078029040e04dc87787951c4500a607a800e804f0bd4193810b0c8d007e00b816900261654022854700221264007801b163a00763978f9b009603d200dc00901b204ec1e183c100de1eac0408655016a03b4951401782d2004c2ca8de8802700440b48003013233dc0618dd8802305a400e877f0ef200240018053008a0044009800701e2020c05d80651eda024c0fe4013802200740728779008a014c04c80090efe) (ReplayFast.packedGroup 4 0x3401a815305c2007c017801100ba002404b8c5901c2206c42080c7002e00b40248ae321de006c29a852f01b600ac00a816900060bbc0058e08803705a400481a3072a0f144f680df0575004e0b48009012e000404c800d006a054c57182e1002500460b48099000200340a98049003600740e08010803b05a404c8001001a054c024803515c60b8400481e523fa069c04b8013815a05fc06883950b2a004c018401b825a05a404c8001001a054c00f81c9211a01d200cc001018e05a404c800d02a600d400b801f00922b8c1708003001202fca3a9521021e04b4008805909ba42c4751401780920b84806931b095a205ca3a9521021e21bc00889b30b6e1372009c4c30a52047a006c0130019005600f81690132000c08c8dd8802705a40018dd9003e05a404c8cf70002031c98d881710de204c43b8003050e003c08880251972373c6db807b0d5e371c03b8dd0801b000406381690132000c00f800d06aa003c1438cf71b420dc404f815b0232204c74888771b6e237c3578dfd176a01dc703400d82d2002400980bf0002031c00380031bca37640068adf0a8a437400f800f0d5e56cc40b886f1f1605a400085110f121ee400a401382d200040638007000612b48068dd8801b003c0b48595008a2b6415c80fa800f026467b40018002))) (q (ReplayFast.packedGroup 3 0x144409887700161abc0068e1f00861b1407b400d90ee36dc00f400b803e00046db8e20801300240b4800380063762004c001018e001c98d881710de203c00581690006002400f80b901c641ac0068499002650f409893490226004401c80fd0f0604b407f8059153a396441f89b28027000406390928023485c9709348801b002c00080c7000e424cae84007800e05a2005c169013233dc00081690132003401a8153018e000c00f8017005a002c83c8e12801705a404c8001001a054c01a82e1003e00bc40b880f0032004462c805d018e005c00180130016081c02684dd0b9e3842005c817101e006400081690132) (q (ReplayFast.packedGroup 1 0xc072800f000200146ef400182d2000c0008de5000e002400790490d5e05a46f380771bc5002600f8033001e00240ac81690002029c67b809d004a) (ReplayFast.packedGroup 0 0x169000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34723 : (runProg 6 (evenMask 217) (s34723,get4 s34723 0) p34723).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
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
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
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
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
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
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h44 h56 h72 h74 h80 h85 h102 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6297 u16 16) u21 21) u80 80) u85 85)
  have u89 := (R (R (R (R Z6298 u16 16) u21 21) u80 80) u85 85)
  have u59 := (R (R (R (R Z6299 u16 16) u21 21) u80 80) u85 85)
  have u123 := (R (R (R (R Z6300 u16 16) u21 21) u80 80) u85 85)
  have good : Claims4 f s34723 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z980 91),Z4510,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5491,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2626,(R (R Z7439 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z181,Z3661,Z181,Z181⟩,⟨Z1148,(R Z4911 u36 36),Z1148,Z1148⟩,⟨(R u101 Z1986 101),Z6743,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z7570 u21 21) u85 85),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u74 Z501 74),Z4068,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1394,Z5115,Z1394,Z1394⟩,⟨(R u101 Z2310 101),(R (R Z6938 u16 16) u80 80),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2955 57),Z7765,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z742,(R Z4275 u36 36),Z742,Z742⟩,⟨Z1539,(R Z5353 u36 36),Z1539,Z1539⟩,⟨(R u44 Z2440 44),(R (R Z7103 u21 21) u85 85),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3384,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1016,(R Z4560 u36 36),Z1016,Z1016⟩,⟨Z1797,Z5661,Z1797,Z1797⟩,⟨(R u56 Z2654 56),(R (R Z7458 u16 16) u80 80),(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3750,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1199,Z5026,Z1199,Z1199⟩,⟨(R u121 Z2096 121),(R (R Z6790 u16 16) u80 80),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2854 u120 120),(R (R Z7592 u21 21) u85 85),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u91 Z550 91),Z4128,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1426 91),(R Z5151 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2351 u38 38),(R (R Z6965 u21 21) u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3089,Z7809,Z3089,Z3089⟩⟩,⟨⟨Z776,Z4324,Z776,Z776⟩,⟨(R u27 Z1559 27),Z5388,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2488,(R (R (R (R Z7294 u16 16) u21 21) u80 80) u85 85),Z2488,Z2488⟩,Z3240⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3550,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1037,Z4614,Z1037,Z1037⟩,⟨Z1857,(R Z5773 u36 36),Z1857,Z1857⟩,⟨Z2693,(R (R Z7483 u16 16) u80 80),Z2693,Z2693⟩⟩,⟨⟨(R u72 Z383 72),Z3828,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u72 Z1233 72),Z5077,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u74 Z2161 74),Z6824,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u56 Z2872 56),(R (R Z7620 u21 21) u85 85),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨Z642,Z4164,Z642,Z642⟩,⟨(R (R Z1498 u85 85) u89 89),Z5181,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R Z2379 u102 102),Z7003,(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R u121 Z3142 121)⟩,⟨⟨Z910,Z4372,Z910,Z910⟩,⟨(R u91 Z1597 91),Z5428,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2559,(R (R Z7399 u16 16) u80 80),Z2559,Z2559⟩,Z3268⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3614,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1132,Z4672,Z1132,Z1132⟩,⟨(R u101 Z1899 101),Z5850,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2753,Z7502,Z2753,Z2753⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3873,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u74 Z1350 74),Z5096,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u44 Z2226 44),Z6885,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2931 121),Z7673,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z691,(R Z4216 u36 36),Z691,Z691⟩,⟨Z1514,(R Z5276 u36 36),Z1514,Z1514⟩,⟨Z2415,(R (R Z7074 u16 16) u80 80),Z2415,Z2415⟩,Z3182⟩,⟨⟨Z931,Z4452,Z931,Z931⟩,⟨(R Z1653 u80 80),Z5462,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2583,(R (R (R (R Z7418 u16 16) u21 21) u80 80) u85 85),Z2583,Z2583⟩,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3341,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z992,Z4524,Z992,Z992⟩,⟨Z1754,Z5500,Z1754,Z1754⟩,⟨Z2636,(R (R Z7444 u16 16) u80 80),Z2636,Z2636⟩⟩,⟨⟨(R u72 Z186 72),Z3689,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1173,Z4940,Z1173,Z1173⟩,⟨(R u101 Z1996 101),Z6769,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u56 Z2813 56),(R (R Z7575 u21 21) u85 85),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u74 Z507 74),(R Z4084 u36 36),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u27 Z1398 27),(R Z5128 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2317 101),(R (R Z6943 u16 16) u80 80),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2975 121),Z7773,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z761,Z4288,Z761,Z761⟩,⟨Z1543,Z5371,Z1543,Z1543⟩,⟨(R u44 Z2447 44),Z7131,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3206⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3403,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1022,(R Z4572 u36 36),Z1022,Z1022⟩,⟨Z1812,Z5735,Z1812,Z1812⟩,⟨Z2662,(R (R Z7464 u16 16) u80 80),Z2662,Z2662⟩⟩,⟨⟨(R Z298 u102 102),Z3757,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1203,Z5042,Z1203,Z1203⟩,⟨(R u121 Z2109 121),Z6795,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u56 Z2860 56),(R (R Z7599 u21 21) u85 85),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u91 Z558 91),Z4140,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1430 91),Z5158,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2356,(R (R Z6969 u21 21) u85 85),Z2356,Z2356⟩,⟨(R Z3100 u123 123),Z7813,(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨(R u65 Z872 65),Z4334,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1566 27),Z5394,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2516 121),(R (R Z7301 u16 16) u80 80),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3251⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3568,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1095,Z4626,Z1095,Z1095⟩,⟨(R Z1866 u108 108),(R Z5780 u36 36),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2698 u120 120),(R (R Z7487 u16 16) u80 80),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u72 Z391 72),Z3835,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u72 Z1241 72),Z5082,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2170,Z6842,Z2170,Z2170⟩,⟨(R u56 Z2876 56),(R (R Z7627 u21 21) u85 85),(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z654,Z4177,Z654,Z654⟩,⟨Z1502,Z5191,Z1502,Z1502⟩,⟨Z2386,Z7027,Z2386,Z2386⟩,(R u121 Z3150 121)⟩,⟨⟨Z916,Z4398,Z916,Z916⟩,⟨Z1628,Z5436,Z1628,Z1628⟩,⟨Z2567,(R (R Z7405 u16 16) u80 80),Z2567,Z2567⟩,(R u56 Z3272 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1136,Z4684,Z1136,Z1136⟩,⟨(R (R u101 Z1904 101) u102 102),Z5872,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R u56 Z2766 56),Z7507,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3879,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1355 u89 89),Z5101,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u44 Z2233 44),Z6891,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2940 121),Z7679,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z705,Z4232,Z705,Z705⟩,⟨Z1518,(R Z5317 u36 36),Z1518,Z1518⟩,⟨Z2424,(R (R Z7079 u16 16) u80 80),Z2424,Z2424⟩,Z3187⟩,⟨⟨Z935,Z4472,Z935,Z935⟩,⟨(R Z1658 u80 80),(R Z5471 u36 36),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2587,(R (R (R (R Z7422 u16 16) u21 21) u80 80) u85 85),Z2587,Z2587⟩,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1003,Z4532,Z1003,Z1003⟩,⟨Z1762,(R Z5532 u36 36),Z1762,Z1762⟩,⟨(R Z2644 u123 123),(R (R Z7449 u16 16) u80 80),(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3696,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1183,Z4947,Z1183,Z1183⟩,⟨(R u101 Z2000 101),(R (R (R (R Z6780 u16 16) u21 21) u80 80) u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2821,(R (R Z7583 u21 21) u85 85),Z2821,Z2821⟩⟩,⟨⟨(R u74 Z511 74),Z4096,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u27 Z1402 27),Z5135,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2329,Z6947,Z2329,Z2329⟩,⟨(R u121 Z2979 121),Z7788,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z766,Z4304,Z766,Z766⟩,⟨Z1547,(R Z5376 u36 36),Z1547,Z1547⟩,⟨Z2464,Z7148,Z2464,Z2464⟩,Z3210⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1029,(R Z4588 u36 36),Z1029,Z1029⟩,⟨Z1817,Z5751,Z1817,Z1817⟩,⟨Z2676,(R (R Z7475 u16 16) u80 80),Z2676,Z2676⟩⟩,⟨⟨(R Z324 u8 8),Z3786,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u56 Z1210 56),Z5065,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2122,(R (R Z6808 u21 21) u85 85),Z2122,Z2122⟩,⟨(R u56 Z2864 56),(R (R Z7604 u21 21) u85 85),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u44 Z585 44),Z4148,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1470 u25 25),Z5164,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2362,Z6978,Z2362,Z2362⟩,⟨Z3105,Z7839,Z3105,Z3105⟩⟩,⟨⟨Z894,Z4346,Z894,Z894⟩,⟨(R u91 Z1580 91),Z5401,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2529 121),Z7314,(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1109,Z4644,Z1109,Z1109⟩,⟨(R Z1870 u108 108),(R Z5788 u36 36),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u37 Z2706 37),(R (R Z7491 u21 21) u85 85),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3858,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R Z1329 u25 25),Z5087,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2211,Z6853,Z2211,Z2211⟩,⟨(R u56 Z2880 56),(R (R Z7632 u21 21) u85 85),(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨Z666,Z4182,Z666,Z666⟩,⟨Z1506,Z5213,Z1506,Z1506⟩,⟨Z2395,Z7034,Z2395,Z2395⟩,Z3172⟩,⟨⟨Z922,Z4416,Z922,Z922⟩,⟨(R Z1632 u16 16),Z5445,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2573,(R (R Z7409 u16 16) u80 80),Z2573,Z2573⟩,Z3276⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3637,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1140,Z4692,Z1140,Z1140⟩,⟨(R u37 Z1962 37),Z6719,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2784,Z7543,Z2784,Z2784⟩⟩,⟨⟨(R u74 Z491 74),Z3883,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5106,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u44 Z2242 44),(R (R Z6917 u16 16) u80 80),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2947 57),Z7693,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z715 74),Z4252,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1528,Z5321,Z1528,Z1528⟩,⟨Z2431,Z7085,Z2431,Z2431⟩,Z3194⟩,⟨⟨(R u27 Z954 27),Z4484,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5478,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2591,(R (R Z7428 u16 16) u80 80),Z2591,Z2591⟩,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3376,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1012,Z4546,Z1012,Z1012⟩,⟨(R Z1787 u36 36),Z5596,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u56 Z2648 56),(R (R Z7453 u16 16) u80 80),(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3743,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1195 u85 85),Z4963,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u72 Z2055 72),(R (R Z6784 u16 16) u80 80),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2849,(R (R Z7587 u21 21) u85 85),Z2849,Z2849⟩⟩,⟨⟨(R u91 Z541 91),Z4112,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1422 91),Z5141,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2342,(R (R Z6959 u21 21) u85 85),Z2342,Z2342⟩,⟨Z2998,Z7803,Z2998,Z2998⟩⟩,⟨⟨(R Z772 u80 80),Z4316,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1552,(R Z5381 u36 36),Z1552,Z1552⟩,⟨(R (R Z2484 u80 80) u108 108),Z7163,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,(R Z3233 u59 59)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3512,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1033,Z4598,Z1033,Z1033⟩,⟨Z1850,(R Z5760 u36 36),Z1850,Z1850⟩,⟨Z2683,(R (R Z7479 u16 16) u80 80),Z2683,Z2683⟩⟩,⟨⟨(R u72 Z335 72),Z3816,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u56 Z1219 56),Z5072,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2148,(R (R Z6813 u21 21) u85 85),Z2148,Z2148⟩,⟨(R u56 Z2868 56),(R (R Z7609 u21 21) u85 85),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z618,Z4156,Z618,Z618⟩,⟨Z1483,Z5175,Z1483,Z1483⟩,⟨Z2371,Z6990,Z2371,Z2371⟩,⟨(R u121 Z3132 121),Z7849,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z901,Z4362,Z901,Z901⟩,⟨(R u91 Z1590 91),Z5409,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2553,Z7341,Z2553,Z2553⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3593,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,Z4662,Z1114,Z1114⟩,⟨(R u101 Z1895 101),Z5799,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2734 101),(R (R Z7497 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z3862,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1344,Z5091,Z1344,Z1344⟩,⟨(R (R Z2220 u108 108) u123 123),Z6870,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R u57 Z2915 57),Z7654,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z671,Z4192,Z671,Z671⟩,⟨Z1510,Z5221,Z1510,Z1510⟩,⟨Z2406,(R (R Z7070 u16 16) u80 80),Z2406,Z2406⟩,Z3178⟩,⟨⟨Z926,Z4440,Z926,Z926⟩,⟨Z1643,Z5452,Z1643,Z1643⟩,⟨Z2579,(R (R (R (R Z7413 u16 16) u21 21) u80 80) u85 85),Z2579,Z2579⟩,Z3280⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3644,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1144 u85 85),Z4722,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1972 37),Z6736,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7565,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u74 Z497 74),Z4052,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1387 91),Z5110,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2285 37),(R (R Z6934 u16 16) u80 80),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2951 57),Z7755,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z724,Z4264,Z724,Z724⟩,⟨Z1533,(R Z5330 u36 36),Z1533,Z1533⟩,⟨Z2435,(R (R Z7096 u21 21) u85 85),Z2435,Z2435⟩,Z3198⟩,⟨⟨(R u91 Z971 91),Z4502,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5482,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2600,(R (R Z7432 u16 16) u80 80),Z2600,Z2600⟩,(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3322,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z982 91),Z4512,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1737 u38 38),Z5493,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2627,(R (R Z7440 u16 16) u80 80),Z2627,Z2627⟩⟩,⟨⟨Z182,Z3663,Z182,Z182⟩,⟨Z1158,Z4937,Z1158,Z1158⟩,⟨(R u101 Z1987 101),(R (R Z6764 u16 16) u80 80),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2806,(R (R Z7572 u21 21) u85 85),Z2806,Z2806⟩⟩,⟨⟨(R u74 Z502 74),Z4072,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u27 Z1395 27),Z5116,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2311 101),(R (R Z6940 u16 16) u80 80),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2956 57),Z7767,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z744,(R Z4276 u36 36),Z744,Z744⟩,⟨Z1540,(R Z5363 u36 36),Z1540,Z1540⟩,⟨(R u44 Z2441 44),Z7112,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3385,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1018,(R Z4564 u36 36),Z1018,Z1018⟩,⟨Z1799,(R Z5671 u36 36),Z1799,Z1799⟩,⟨Z2656,(R (R Z7459 u16 16) u80 80),Z2656,Z2656⟩⟩,⟨⟨(R Z272 u38 38),Z3752,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1200 u85 85),Z5029,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2100 121),(R (R Z6791 u16 16) u80 80),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2855 u120 120),(R (R Z7593 u21 21) u85 85),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u91 Z554 91),Z4130,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1427 91),(R Z5154 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2353 u38 38),(R (R Z6966 u21 21) u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3093,Z7810,Z3093,Z3093⟩⟩,⟨⟨(R u1 Z840 1),Z4328,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1560 27),Z5390,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2490 57),(R (R Z7296 u16 16) u80 80),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3245⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3563,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1038,Z4616,Z1038,Z1038⟩,⟨Z1860,(R Z5774 u36 36),Z1860,Z1860⟩,⟨(R Z2694 u120 120),(R (R Z7484 u16 16) u80 80),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u72 Z385 72),Z3829,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u72 Z1235 72),(R Z5078 u36 36),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u74 Z2162 74),Z6825,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u56 Z2873 56),(R (R Z7621 u21 21) u85 85),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z643,Z4166,Z643,Z643⟩,⟨(R (R Z1499 u85 85) u89 89),Z5182,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R Z2380 u102 102),Z7006,(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R u121 Z3143 121)⟩,⟨⟨Z911,(R Z4382 u36 36),Z911,Z911⟩,⟨(R u91 Z1598 91),Z5431,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2560,(R (R Z7400 u16 16) u80 80),Z2560,Z2560⟩,(R u56 Z3269 56)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1133,Z4674,Z1133,Z1133⟩,⟨(R u101 Z1901 101),Z5851,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2754 56),Z7503,(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3874,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1351,Z5097,Z1351,Z1351⟩,⟨(R u44 Z2227 44),(R (R Z6886 u16 16) u80 80),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2932 121),Z7674,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z702 74),Z4224,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1515,Z5305,Z1515,Z1515⟩,⟨Z2416,(R (R Z7076 u16 16) u80 80),Z2416,Z2416⟩,Z3183⟩,⟨⟨Z932,Z4460,Z932,Z932⟩,⟨(R Z1655 u80 80),Z5463,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2584,(R (R (R (R Z7419 u16 16) u21 21) u80 80) u85 85),Z2584,Z2584⟩,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3351,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z995,Z4526,Z995,Z995⟩,⟨(R Z1759 u102 102),Z5506,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2639,(R (R Z7445 u16 16) u80 80),Z2639,Z2639⟩⟩,⟨⟨Z187,Z3690,Z187,Z187⟩,⟨Z1180,Z4941,Z1180,Z1180⟩,⟨(R u101 Z1997 101),Z6773,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u56 Z2815 56),(R (R Z7577 u21 21) u85 85),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u74 Z508 74),Z4088,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u27 Z1399 27),Z5129,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2320 101),(R (R Z6944 u16 16) u80 80),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2976 121),Z7774,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z763,Z4290,Z763,Z763⟩,⟨Z1544,Z5372,Z1544,Z1544⟩,⟨Z2449,Z7132,Z2449,Z2449⟩,Z3207⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3441,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1026,(R Z4578 u36 36),Z1026,Z1026⟩,⟨Z1813,Z5736,Z1813,Z1813⟩,⟨(R u56 Z2665 56),(R (R Z7465 u16 16) u80 80),(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨Z300,Z3776,Z300,Z300⟩,⟨(R u56 Z1205 56),Z5059,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2112,Z6800,Z2112,Z2112⟩,⟨(R u56 Z2861 56),(R (R Z7600 u21 21) u85 85),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z560,Z4142,Z560,Z560⟩,⟨Z1446,Z5159,Z1446,Z1446⟩,⟨Z2358,(R (R Z6970 u21 21) u85 85),Z2358,Z2358⟩,⟨(R (R Z3101 u108 108) u123 123),Z7833,(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4336,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u27 Z1570 27),Z5397,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2519 121),(R (R Z7303 u16 16) u80 80),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3252⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3570,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1106,Z4628,Z1106,Z1106⟩,⟨Z1867,(R Z5782 u36 36),Z1867,Z1867⟩,⟨(R Z2699 u120 120),(R (R Z7488 u16 16) u80 80),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u72 Z392 72),Z3837,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u72 Z1244 72),Z5083,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u44 Z2175 44),Z6843,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u56 Z2877 56),(R (R Z7629 u21 21) u85 85),(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨Z656,Z4178,Z656,Z656⟩,⟨Z1503,Z5192,Z1503,Z1503⟩,⟨Z2388,Z7028,Z2388,Z2388⟩,Z3155⟩,⟨⟨Z918,Z4400,Z918,Z918⟩,⟨(R Z1629 u16 16),Z5441,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2568,(R (R Z7406 u16 16) u80 80),Z2568,Z2568⟩,(R u56 Z3273 56)⟩⟩,⟨⟨⟨Z139,Z3632,Z139,Z139⟩,⟨Z1137,Z4686,Z1137,Z1137⟩,⟨(R u37 Z1959 37),(R (R Z6716 u16 16) u80 80),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2768 56),Z7509,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R u74 Z486 74),Z3880,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u27 Z1363 27),Z5103,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2235 44),Z6895,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2942 121),Z7682,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z706,Z4244,Z706,Z706⟩,⟨Z1519,Z5318,Z1519,Z1519⟩,⟨Z2427,(R (R Z7080 u16 16) u80 80),Z2427,Z2427⟩,Z3188⟩,⟨⟨Z936,(R Z4476 u36 36),Z936,Z936⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5472 u36 36),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2588,(R (R Z7424 u16 16) u80 80),Z2588,Z2588⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1005,Z4536,Z1005,Z1005⟩,⟨(R Z1763 u102 102),Z5535,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2645 u123 123),(R (R Z7450 u16 16) u80 80),(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3710,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1184,Z4955,Z1184,Z1184⟩,⟨Z2011,(R (R Z6781 u16 16) u80 80),Z2011,Z2011⟩,⟨Z2824,(R (R Z7584 u21 21) u85 85),Z2824,Z2824⟩⟩,⟨⟨(R u27 Z518 27),Z4098,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1403 27),Z5136,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2330,Z6948,Z2330,Z2330⟩,⟨(R u121 Z2980 121),Z7789,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z768,Z4308,Z768,Z768⟩,⟨Z1548,(R Z5377 u36 36),Z1548,Z1548⟩,⟨Z2469,Z7149,Z2469,Z2469⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3508,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1030,Z4592,Z1030,Z1030⟩,⟨Z1845,Z5752,Z1845,Z1845⟩,⟨Z2677,(R (R Z7476 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨(R u72 Z331 72),Z3787,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1212,Z5066,Z1212,Z1212⟩,⟨(R u44 Z2128 44),(R (R Z6809 u21 21) u85 85),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u56 Z2865 56),(R (R Z7606 u21 21) u85 85),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4150 u36 36),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R (R Z1473 u21 21) u25 25),Z5165,(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,⟨Z2365,Z6979,Z2365,Z2365⟩,⟨(R u57 Z3106 57),Z7844,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z895,Z4348,Z895,Z895⟩,⟨(R u91 Z1584 91),Z5402,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2532 121),(R (R Z7321 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3579,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1110,Z4648,Z1110,Z1110⟩,⟨(R u37 Z1879 37),Z5789,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2708 37),(R (R Z7492 u21 21) u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3859,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R (R Z1330 u10 10) u25 25),Z5088,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2214,Z6857,Z2214,Z2214⟩,⟨(R u56 Z2881 56),Z7640,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z668,Z4184,Z668,Z668⟩,⟨Z1507,Z5214,Z1507,Z1507⟩,⟨Z2401,Z7054,Z2401,Z2401⟩,Z3173⟩,⟨⟨Z923,Z4424,Z923,Z923⟩,⟨Z1634,Z5446,Z1634,Z1634⟩,⟨Z2574,(R (R Z7410 u16 16) u80 80),Z2574,Z2574⟩,Z3277⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3639,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1141,Z4700,Z1141,Z1141⟩,⟨(R u37 Z1969 37),Z6727,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2786,Z7552,Z2786,Z2786⟩⟩,⟨⟨(R u74 Z492 74),Z3884,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1379 91),Z5107,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6928,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 Z2948 57),Z7696,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z716 74),Z4254,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1529,Z5324,Z1529,Z1529⟩,⟨Z2432,Z7089,Z2432,Z2432⟩,Z3195⟩,⟨⟨(R u91 Z964 91),Z4490,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5479,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2592,(R (R Z7429 u16 16) u80 80),Z2592,Z2592⟩,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3378,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1013,Z4548,Z1013,Z1013⟩,⟨(R Z1788 u36 36),Z5601,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2649,(R (R Z7455 u16 16) u80 80),Z2649,Z2649⟩⟩,⟨⟨Z247,Z3745,Z247,Z247⟩,⟨(R Z1196 u85 85),(R Z5020 u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2058 u102 102) u120 120),(R (R Z6787 u16 16) u80 80),(R (R Z2058 u102 102) u120 120),(R (R Z2058 u102 102) u120 120)⟩,⟨Z2850,(R (R Z7588 u21 21) u85 85),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z544 91),Z4116,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1423 91),(R Z5148 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2345,(R (R Z6960 u21 21) u85 85),Z2345,Z2345⟩,⟨Z3052,Z7805,Z3052,Z3052⟩⟩,⟨⟨(R Z773 u80 80),Z4318,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1553,Z5382,Z1553,Z1553⟩,⟨(R Z2485 u80 80),Z7164,(R Z2485 u80 80),(R Z2485 u80 80)⟩,(R Z3234 u59 59)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3531,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1034,Z4600,Z1034,Z1034⟩,⟨Z1851,(R Z5763 u36 36),Z1851,Z1851⟩,⟨Z2687,(R (R Z7480 u16 16) u80 80),Z2687,Z2687⟩⟩,⟨⟨Z352,Z3823,Z352,Z352⟩,⟨(R Z1222 u8 8),Z5073,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u74 Z2150 74),(R (R Z6814 u21 21) u85 85),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u56 Z2869 56),(R (R Z7611 u21 21) u85 85),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z621,Z4158,Z621,Z621⟩,⟨(R (R Z1494 u85 85) u89 89),Z5176,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2374,Z6996,Z2374,Z2374⟩,⟨(R u121 Z3136 121),Z7852,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z904,Z4364,Z904,Z904⟩,⟨(R u91 Z1591 91),Z5417,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2554,Z7366,Z2554,Z2554⟩,Z3265⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3594,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1115,Z4664,Z1115,Z1115⟩,⟨(R u101 Z1896 101),Z5805,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2738 101),(R (R Z7498 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z3864,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨(R u74 Z1345 74),(R Z5092 u36 36),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R (R Z2221 u108 108) u123 123),Z6874,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨(R u57 Z2916 57),Z7657,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z679,Z4204,Z679,Z679⟩,⟨Z1511,(R Z5225 u36 36),Z1511,Z1511⟩,⟨Z2409,(R (R Z7071 u16 16) u80 80),Z2409,Z2409⟩,Z3179⟩,⟨⟨Z927,Z4444,Z927,Z927⟩,⟨Z1645,Z5453,Z1645,Z1645⟩,⟨Z2580,(R (R (R (R Z7414 u16 16) u21 21) u80 80) u85 85),Z2580,Z2580⟩,(R u56 Z3281 56)⟩⟩,⟨⟨⟨Z175,Z3645,Z175,Z175⟩,⟨(R Z1145 u85 85),Z4724,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1973 37),Z6737,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z7567 u21 21) u85 85),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u74 Z498 74),Z4056,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1388 91),Z5112,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2291 37),(R (R Z6935 u16 16) u80 80),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2952 57),Z7756,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z737,Z4268,Z737,Z737⟩,⟨Z1535,Z5333,Z1535,Z1535⟩,⟨(R u44 Z2436 44),(R (R Z7097 u21 21) u85 85),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3199⟩,⟨⟨(R u91 Z973 91),Z4504,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1712,Z5485,Z1712,Z1712⟩,⟨(R Z2616 u59 59),(R (R Z7434 u16 16) u80 80),(R Z2616 u59 59),(R Z2616 u59 59)⟩,(R Z3315 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3326,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z985,(R Z4516 u36 36),Z985,Z985⟩,⟨Z1752,Z5496,Z1752,Z1752⟩,⟨Z2630,(R (R Z7441 u16 16) u80 80),Z2630,Z2630⟩⟩,⟨⟨(R u72 Z184 72),Z3665,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1167,Z4938,Z1167,Z1167⟩,⟨(R u101 Z1988 101),(R (R Z6766 u21 21) u85 85),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u56 Z2810 56),(R (R Z7573 u21 21) u85 85),(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨(R u74 Z504 74),Z4076,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1396 27),Z5125,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2313 101),(R (R Z6941 u16 16) u80 80),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2973 121),Z7770,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z747 u16 16),Z4280,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1541,Z5366,Z1541,Z1541⟩,⟨Z2443,Z7114,Z2443,Z2443⟩,Z3204⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3386,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1019,(R Z4566 u36 36),Z1019,Z1019⟩,⟨Z1801,Z5696,Z1801,Z1801⟩,⟨(R u56 Z2658 56),(R (R Z7460 u16 16) u80 80),(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R u72 Z285 72),Z3754,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1201,Z5033,Z1201,Z1201⟩,⟨(R u121 Z2102 121),(R (R Z6792 u16 16) u80 80),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2856 u120 120),(R (R Z7596 u21 21) u85 85),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u91 Z555 91),Z4132,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1428 91),(R Z5155 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2354 u38 38),(R (R Z6967 u21 21) u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3096,Z7811,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z859 65),(R Z4330 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1564 27),Z5391,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 Z2499 57),(R (R Z7297 u16 16) u80 80),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1040,Z4620,Z1040,Z1040⟩,⟨Z1863,(R Z5776 u36 36),Z1863,Z1863⟩,⟨(R Z2695 u120 120),(R (R Z7485 u16 16) u80 80),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u72 Z386 72),Z3830,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1238,Z5079,Z1238,Z1238⟩,⟨(R u74 Z2163 74),Z6835,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u56 Z2874 56),(R (R Z7623 u21 21) u85 85),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z647,Z4168,Z647,Z647⟩,⟨Z1500,Z5184,Z1500,Z1500⟩,⟨(R Z2381 u102 102),Z7010,(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u121 Z3144 121)⟩,⟨⟨Z913,(R Z4384 u36 36),Z913,Z913⟩,⟨Z1606,Z5432,Z1606,Z1606⟩,⟨Z2563,(R (R Z7401 u16 16) u80 80),Z2563,Z2563⟩,Z3270⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1134,Z4676,Z1134,Z1134⟩,⟨(R u101 Z1902 101),Z5852,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2760,Z7504,Z2760,Z2760⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3875,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u74 Z1352 74),Z5099,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u44 Z2229 44),(R (R Z6888 u21 21) u85 85),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2933 121),Z7676,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4228,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1516,Z5312,Z1516,Z1516⟩,⟨Z2418,(R (R Z7077 u16 16) u80 80),Z2418,Z2418⟩,Z3184⟩,⟨⟨Z933,Z4464,Z933,Z933⟩,⟨(R Z1656 u80 80),(R Z5466 u36 36),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2585,(R (R (R (R Z7420 u16 16) u21 21) u80 80) u85 85),Z2585,Z2585⟩,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1001,Z4528,Z1001,Z1001⟩,⟨(R Z1760 u102 102),Z5507,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2641 u123 123),(R (R Z7447 u16 16) u80 80),(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨Z191,Z3691,Z191,Z191⟩,⟨Z1181,Z4944,Z1181,Z1181⟩,⟨(R u101 Z1998 101),Z6775,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 Z2816 56),(R (R Z7578 u21 21) u85 85),(R u56 Z2816 56),(R u56 Z2816 56)⟩⟩,⟨⟨(R u74 Z509 74),Z4092,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u27 Z1400 27),Z5131,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2322 101),(R (R Z6945 u16 16) u80 80),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2977 121),Z7784,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z764,Z4292,Z764,Z764⟩,⟨Z1545,(R Z5373 u36 36),Z1545,Z1545⟩,⟨(R u44 Z2452 44),Z7141,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3208⟩⟩,⟨⟨⟨Z35,Z3463,Z35,Z35⟩,⟨Z1027,(R Z4580 u36 36),Z1027,Z1027⟩,⟨Z1814,Z5737,Z1814,Z1814⟩,⟨(R Z2671 u36 36),(R (R Z7467 u16 16) u80 80),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R Z322 u8 8),Z3780,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1206,(R Z5063 u36 36),Z1206,Z1206⟩,⟨Z2117,(R (R Z6806 u21 21) u85 85),Z2117,Z2117⟩,⟨(R u56 Z2862 56),(R (R Z7601 u21 21) u85 85),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z565,Z4144,Z565,Z565⟩,⟨Z1447,Z5162,Z1447,Z1447⟩,⟨Z2359,Z6971,Z2359,Z2359⟩,⟨(R (R Z3102 u108 108) u123 123),Z7834,(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨Z883,Z4342,Z883,Z883⟩,⟨(R u27 Z1571 27),Z5398,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2523 121),(R (R Z7304 u16 16) u80 80),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3257⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3572,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1107,Z4632,Z1107,Z1107⟩,⟨(R Z1868 u108 108),(R Z5786 u36 36),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2700,(R (R Z7489 u21 21) u85 85),Z2700,Z2700⟩⟩,⟨⟨(R u72 Z395 72),Z3841,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R Z1249 u120 120),Z5085,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u44 Z2179 44),Z6844,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u56 Z2878 56),(R (R Z7630 u21 21) u85 85),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z660,Z4179,Z660,Z660⟩,⟨Z1504,Z5193,Z1504,Z1504⟩,⟨Z2389,Z7031,Z2389,Z2389⟩,Z3158⟩,⟨⟨Z920,Z4410,Z920,Z920⟩,⟨(R Z1630 u16 16),Z5443,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2570,(R (R Z7407 u16 16) u80 80),Z2570,Z2570⟩,Z3274⟩⟩,⟨⟨⟨Z141,Z3633,Z141,Z141⟩,⟨Z1138,Z4688,Z1138,Z1138⟩,⟨(R u37 Z1960 37),Z6717,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2771,Z7519,Z2771,Z2771⟩⟩,⟨⟨(R u74 Z488 74),Z3881,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1364 27),Z5104,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 Z2236 44),Z6897,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7683,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z707,Z4248,Z707,Z707⟩,⟨Z1520,Z5319,Z1520,Z1520⟩,⟨Z2429,(R (R Z7081 u16 16) u80 80),Z2429,Z2429⟩,Z3192⟩,⟨⟨(R u27 Z941 27),Z4478,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5474,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2589,(R (R Z7425 u16 16) u80 80),Z2589,Z2589⟩,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1008,Z4542,Z1008,Z1008⟩,⟨Z1765,(R Z5550 u36 36),Z1765,Z1765⟩,⟨(R Z2646 u123 123),(R (R Z7451 u16 16) u80 80),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3727,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1193,Z4957,Z1193,Z1193⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6782 u16 16) u80 80),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2845,(R (R Z7585 u21 21) u85 85),Z2845,Z2845⟩⟩,⟨⟨(R u27 Z522 27),Z4100,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1404 27),Z5137,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2335,Z6955,Z2335,Z2335⟩,⟨(R u121 Z2981 121),Z7792,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z770,Z4312,Z770,Z770⟩,⟨Z1549,(R Z5379 u36 36),Z1549,Z1549⟩,⟨Z2475,Z7159,Z2475,Z2475⟩,Z3219⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3509,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1031,Z4594,Z1031,Z1031⟩,⟨Z1847,(R Z5754 u36 36),Z1847,Z1847⟩,⟨Z2681,(R (R Z7477 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u72 Z332 72),Z3792,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u56 Z1214 56),Z5067,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u44 Z2131 44),(R (R Z6810 u21 21) u85 85),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u56 Z2866 56),(R (R Z7607 u21 21) u85 85),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4152 u36 36),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1476,Z5171,Z1476,Z1476⟩,⟨Z2367,Z6983,Z2367,Z2367⟩,⟨(R u57 Z3112 57),Z7845,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z896,Z4358,Z896,Z896⟩,⟨(R u91 Z1585 91),Z5403,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2537,(R (R Z7324 u21 21) u85 85),Z2537,Z2537⟩,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1111,Z4650,Z1111,Z1111⟩,⟨(R (R u37 Z1888 37) u38 38),Z5793,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u101 Z2729 101),(R (R Z7493 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u72 Z402 72),Z3860,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R (R Z1331 u10 10) u25 25),Z5089,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R (R Z2217 u108 108) u123 123),Z6860,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨(R u56 Z2884 56),Z7647,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z669,Z4186,Z669,Z669⟩,⟨Z1508,Z5215,Z1508,Z1508⟩,⟨Z2403,(R (R Z7068 u16 16) u80 80),Z2403,Z2403⟩,Z3174⟩,⟨⟨Z924,Z4428,Z924,Z924⟩,⟨Z1636,Z5447,Z1636,Z1636⟩,⟨Z2577,(R (R (R (R Z7411 u16 16) u21 21) u80 80) u85 85),Z2577,Z2577⟩,(R u56 Z3278 56)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3641,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1142 u85 85),Z4704,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1970 37),Z6732,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2788,Z7559,Z2788,Z2788⟩⟩,⟨⟨(R u74 Z495 74),Z3886,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1380 91),Z5108,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2276,(R (R Z6932 u16 16) u80 80),Z2276,Z2276⟩,⟨(R u57 Z2949 57),Z7721,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z717,Z4256,Z717,Z717⟩,⟨Z1530,Z5325,Z1530,Z1530⟩,⟨Z2433,Z7090,Z2433,Z2433⟩,Z3196⟩,⟨⟨(R u91 Z967 91),Z4492,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5480,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2593,(R (R Z7430 u16 16) u80 80),Z2593,Z2593⟩,(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3380,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1014,Z4552,Z1014,Z1014⟩,⟨(R Z1789 u36 36),Z5606,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2651,(R (R Z7456 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3746,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1197 u85 85),Z5021,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u57 Z2067 57),(R (R Z6788 u16 16) u80 80),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2852,(R (R Z7589 u21 21) u85 85),Z2852,Z2852⟩⟩,⟨⟨(R u91 Z546 91),Z4120,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1424 91),(R Z5149 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2348,(R (R Z6962 u21 21) u85 85),Z2348,Z2348⟩,⟨(R u44 Z3069 44),Z7807,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R Z774 u80 80),Z4320,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u27 Z1554 27),Z5383,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7170,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3540,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1035,Z4604,Z1035,Z1035⟩,⟨Z1854,(R Z5767 u36 36),Z1854,Z1854⟩,⟨Z2688,(R (R Z7481 u16 16) u80 80),Z2688,Z2688⟩⟩,⟨⟨(R u72 Z380 72),Z3826,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u72 Z1230 72),Z5074,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u74 Z2152 74),Z6819,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u56 Z2870 56),(R (R Z7618 u21 21) u85 85),(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨Z631,Z4160,Z631,Z631⟩,⟨(R (R Z1495 u85 85) u89 89),Z5177,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R Z2376 u102 102),Z6997,(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u121 Z3137 121)⟩,⟨⟨Z906,Z4366,Z906,Z906⟩,⟨(R u91 Z1592 91),(R Z5421 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2557,Z7385,Z2557,Z2557⟩,(R u56 Z3266 56)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3596,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1117 u21 21),Z4666,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u101 Z1897 101),Z5820,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u101 Z2740 101),(R (R Z7500 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z406,Z3866,Z406,Z406⟩,⟨(R u74 Z1347 74),Z5093,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2222 u123 123),Z6877,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u57 Z2923 57),Z7663,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z680,Z4206,Z680,Z680⟩,⟨Z1512,Z5233,Z1512,Z1512⟩,⟨Z2411,(R (R Z7072 u16 16) u80 80),Z2411,Z2411⟩,Z3180⟩,⟨⟨Z929,Z4446,Z929,Z929⟩,⟨Z1647,(R Z5454 u36 36),Z1647,Z1647⟩,⟨Z2581,(R (R (R (R Z7415 u16 16) u21 21) u80 80) u85 85),Z2581,Z2581⟩,(R u56 Z3282 56)⟩⟩,⟨⟨⟨Z176,Z3647,Z176,Z176⟩,⟨(R Z1146 u85 85),Z4728,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1974 37),Z6738,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R Z7568 u21 21) u85 85),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u74 Z499 74),Z4060,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1390 91),Z5113,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2304 101),(R (R Z6936 u16 16) u80 80),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2953 57),Z7758,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z739,Z4272,Z739,Z739⟩,⟨Z1537,Z5334,Z1537,Z1537⟩,⟨Z2437,(R (R Z7099 u21 21) u85 85),Z2437,Z2437⟩,Z3200⟩,⟨⟨(R u91 Z977 91),Z4506,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5486,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2621,(R (R Z7435 u16 16) u80 80),Z2621,Z2621⟩,(R Z3316 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3339,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z989,Z4520,Z989,Z989⟩,⟨Z1753,Z5497,Z1753,Z1753⟩,⟨Z2632,(R (R Z7442 u16 16) u80 80),Z2632,Z2632⟩⟩,⟨⟨(R u72 Z185 72),Z3670,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1170 u21 21),Z4939,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1995 101),Z6767,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 Z2811 56),(R (R Z7574 u21 21) u85 85),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u74 Z506 74),Z4080,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u27 Z1397 27),Z5127,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2316 101),(R (R Z6942 u16 16) u80 80),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2974 121),Z7771,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z749 u16 16),Z4284,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1542,Z5367,Z1542,Z1542⟩,⟨(R u44 Z2446 44),Z7122,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3390,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1021,(R Z4568 u36 36),Z1021,Z1021⟩,⟨Z1811,(R Z5716 u36 36),Z1811,Z1811⟩,⟨(R u56 Z2660 56),(R (R Z7462 u16 16) u80 80),(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨(R u72 Z287 72),Z3756,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1202,Z5039,Z1202,Z1202⟩,⟨(R u121 Z2106 121),(R (R Z6793 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2857 u120 120),(R (R Z7597 u21 21) u85 85),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u91 Z557 91),Z4136,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1429 91),(R Z5156 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2355 u38 38),(R (R Z6968 u21 21) u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R (R Z3099 u108 108) u123 123),Z7812,(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4332 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1565 27),Z5392,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2503 57),(R (R Z7299 u16 16) u80 80),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3247⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3566,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1041,Z4624,Z1041,Z1041⟩,⟨(R Z1865 u108 108),(R Z5778 u36 36),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2696 u120 120),(R (R Z7486 u16 16) u80 80),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u72 Z389 72),Z3832,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u72 Z1239 72),Z5081,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R Z2164 u108 108),Z6840,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u56 Z2875 56),(R (R Z7626 u21 21) u85 85),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z648,Z4172,Z648,Z648⟩,⟨Z1501,Z5190,Z1501,Z1501⟩,⟨Z2382,Z7013,Z2382,Z2382⟩,(R u121 Z3149 121)⟩,⟨⟨Z914,Z4392,Z914,Z914⟩,⟨Z1621,(R Z5433 u36 36),Z1621,Z1621⟩,⟨Z2564,(R (R Z7402 u16 16) u80 80),Z2564,Z2564⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1135,Z4682,Z1135,Z1135⟩,⟨(R u101 Z1903 101),Z5854,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u56 Z2764 56),Z7506,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u65 Z447 65),Z3876,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u74 Z1353 74),Z5100,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u44 Z2230 44),Z6890,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2939 121),Z7678,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z704 74),Z4230,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1517,Z5315,Z1517,Z1517⟩,⟨Z2420,(R (R Z7078 u16 16) u80 80),Z2420,Z2420⟩,Z3186⟩,⟨⟨Z934,Z4468,Z934,Z934⟩,⟨(R Z1657 u80 80),(R Z5467 u36 36),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2586,(R (R (R (R Z7421 u16 16) u21 21) u80 80) u85 85),Z2586,Z2586⟩,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3353,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1002,Z4530,Z1002,Z1002⟩,⟨(R Z1761 u102 102),Z5508,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2642 u123 123),(R (R Z7448 u16 16) u80 80),(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3692,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1182,Z4946,Z1182,Z1182⟩,⟨(R u101 Z1999 101),(R (R Z6779 u16 16) u80 80),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2819,(R (R Z7580 u21 21) u85 85),Z2819,Z2819⟩⟩,⟨⟨(R u74 Z510 74),Z4094,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u27 Z1401 27),Z5132,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2325,(R (R Z6946 u21 21) u85 85),Z2325,Z2325⟩,⟨(R u121 Z2978 121),Z7786,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z765,Z4296,Z765,Z765⟩,⟨Z1546,(R Z5375 u36 36),Z1546,Z1546⟩,⟨Z2463,Z7142,Z2463,Z2463⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3491,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1028,(R Z4584 u36 36),Z1028,Z1028⟩,⟨Z1815,Z5750,Z1815,Z1815⟩,⟨Z2675,(R (R Z7474 u16 16) u80 80),Z2675,Z2675⟩⟩,⟨⟨(R Z323 u8 8),Z3784,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u56 Z1208 56),Z5064,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u44 Z2119 44),(R (R Z6807 u21 21) u85 85),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u56 Z2863 56),(R (R Z7602 u21 21) u85 85),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u44 Z574 44),Z4146,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R (R Z1469 u21 21) u25 25),Z5163,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2361,Z6977,Z2361,Z2361⟩,⟨(R (R Z3103 u108 108) u123 123),Z7836,(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨Z887,Z4344,Z887,Z887⟩,⟨(R u27 Z1572 27),Z5400,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2525 121),Z7310,(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R Z3258 u123 123)⟩⟩,⟨⟨⟨Z88,Z3574,Z88,Z88⟩,⟨Z1108,Z4640,Z1108,Z1108⟩,⟨(R Z1869 u108 108),(R Z5787 u36 36),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u37 Z2703 37),(R (R Z7490 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u72 Z398 72),Z3854,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1307,Z5086,Z1307,Z1307⟩,⟨Z2207,Z6847,Z2207,Z2207⟩,⟨(R u56 Z2879 56),(R (R Z7631 u21 21) u85 85),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z665,Z4180,Z665,Z665⟩,⟨Z1505,(R Z5212 u36 36),Z1505,Z1505⟩,⟨Z2392,Z7033,Z2392,Z2392⟩,Z3166⟩,⟨⟨Z921,Z4412,Z921,Z921⟩,⟨(R Z1631 u16 16),(R Z5444 u36 36),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2571,(R (R Z7408 u16 16) u80 80),Z2571,Z2571⟩,(R u56 Z3275 56)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3635,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1139,Z4690,Z1139,Z1139⟩,⟨(R u37 Z1961 37),(R (R Z6718 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2778 u38 38),Z7526,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u74 Z489 74),Z3882,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u27 Z1371 27),(R Z5105 u36 36),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u44 Z2239 44),Z6899,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2946,Z7691,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z714 74),Z4250,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1527,Z5320,Z1527,Z1527⟩,⟨Z2430,Z7084,Z2430,Z2430⟩,Z3193⟩,⟨⟨(R u27 Z945 27),Z4480,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5475,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2590,(R (R Z7426 u16 16) u80 80),Z2590,Z2590⟩,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1011,Z4544,Z1011,Z1011⟩,⟨(R Z1786 u36 36),Z5587,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2647,(R (R Z7452 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3742,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1194,Z4959,Z1194,Z1194⟩,⟨(R u72 Z2044 72),(R (R Z6783 u16 16) u80 80),(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨Z2847,(R (R Z7586 u21 21) u85 85),Z2847,Z2847⟩⟩,⟨⟨(R u27 Z531 27),Z4104,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1421 91),(R Z5138 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2341,Z6956,Z2341,Z2341⟩,⟨(R u121 Z2982 121),Z7794,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z771 u80 80),Z4314,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1551,(R Z5380 u36 36),Z1551,Z1551⟩,⟨(R (R Z2483 u80 80) u108 108),Z7160,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,(R Z3232 u59 59)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3510,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1032,Z4596,Z1032,Z1032⟩,⟨Z1848,(R Z5759 u36 36),Z1848,Z1848⟩,⟨Z2682,(R (R Z7478 u16 16) u80 80),Z2682,Z2682⟩⟩,⟨⟨(R u72 Z334 72),Z3799,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u56 Z1216 56),Z5070,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2142 u10 10),(R (R Z6812 u21 21) u85 85),(R Z2142 u10 10),(R Z2142 u10 10)⟩,⟨(R u56 Z2867 56),(R (R Z7608 u21 21) u85 85),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4154,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1477,Z5172,Z1477,Z1477⟩,⟨Z2368,Z6989,Z2368,Z2368⟩,⟨(R u57 Z3118 57),Z7846,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z898,Z4360,Z898,Z898⟩,⟨(R u91 Z1586 91),Z5405,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2541,(R (R Z7331 u21 21) u85 85),Z2541,Z2541⟩,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3591,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1112,Z4652,Z1112,Z1112⟩,⟨(R u101 Z1894 101),Z5796,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2732 101),(R (R Z7495 u21 21) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3861,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R (R Z1332 u10 10) u25 25),Z5090,(R (R Z1332 u10 10) u25 25),(R (R Z1332 u10 10) u25 25)⟩,⟨(R (R Z2219 u108 108) u123 123),Z6869,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R u56 Z2885 56),Z7648,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z670,Z4188,Z670,Z670⟩,⟨Z1509,Z5219,Z1509,Z1509⟩,⟨Z2404,(R (R (R (R Z7069 u16 16) u21 21) u80 80) u85 85),Z2404,Z2404⟩,Z3175⟩,⟨⟨Z925,(R Z4432 u36 36),Z925,Z925⟩,⟨Z1641,Z5451,Z1641,Z1641⟩,⟨Z2578,(R (R (R (R Z7412 u16 16) u21 21) u80 80) u85 85),Z2578,Z2578⟩,(R u56 Z3279 56)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3642,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1143 u85 85),Z4708,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1971 37),(R (R Z6733 u16 16) u80 80),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2797,Z7560,Z2797,Z2797⟩⟩,⟨⟨(R u74 Z496 74),Z4050,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u91 Z1381 91),Z5109,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2278 37),(R (R (R (R Z6933 u16 16) u21 21) u80 80) u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2950 57),Z7754,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z721 u80 80),Z4258,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1531,Z5326,Z1531,Z1531⟩,⟨Z2434,Z7094,Z2434,Z2434⟩,Z3197⟩,⟨⟨(R u91 Z970 91),Z4496,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5481,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2594,(R (R Z7431 u16 16) u80 80),Z2594,Z2594⟩,(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3382,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1015,(R Z4556 u36 36),Z1015,Z1015⟩,⟨Z1791,(R Z5616 u36 36),Z1791,Z1791⟩,⟨(R u56 Z2652 56),(R (R Z7457 u16 16) u80 80),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3749,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1198 u85 85),Z5022,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2093 121),(R (R Z6789 u16 16) u80 80),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2853 u120 120),(R (R Z7591 u21 21) u85 85),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u91 Z548 91),Z4126,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1425 91),(R Z5150 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2350 u38 38),(R (R Z6963 u21 21) u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3074 u59 59),Z7808,(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨(R Z775 u80 80),Z4322,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u27 Z1558 27),Z5387,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7293 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3239⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3543,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1036,Z4612,Z1036,Z1036⟩,⟨Z1856,(R Z5772 u36 36),Z1856,Z1856⟩,⟨Z2689,(R (R Z7482 u16 16) u80 80),Z2689,Z2689⟩⟩,⟨⟨(R u72 Z382 72),Z3827,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1232,Z5076,Z1232,Z1232⟩,⟨Z2160,Z6823,Z2160,Z2160⟩,⟨(R u56 Z2871 56),(R (R Z7619 u21 21) u85 85),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z640,Z4162,Z640,Z640⟩,⟨(R Z1496 u89 89),Z5180,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R Z2377 u102 102),Z7000,(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u121 Z3138 121)⟩,⟨⟨Z908,Z4368,Z908,Z908⟩,⟨(R u91 Z1596 91),Z5424,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2558,(R (R (R (R Z7398 u16 16) u21 21) u80 80) u85 85),Z2558,Z2558⟩,Z3267⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1119 u21 21),Z4668,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u101 Z1898 101),Z5841,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2748 u85 85),Z7501,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z3868,(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨(R u74 Z1349 74),Z5095,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u44 Z2224 44),Z6880,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7664,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z681,(R Z4214 u36 36),Z681,Z681⟩,⟨Z1513,(R Z5274 u36 36),Z1513,Z1513⟩,⟨Z2414,(R (R Z7073 u16 16) u80 80),Z2414,Z2414⟩,Z3181⟩,⟨⟨Z930,Z4448,Z930,Z930⟩,⟨Z1650,Z5457,Z1650,Z1650⟩,⟨Z2582,(R (R (R (R Z7417 u16 16) u21 21) u80 80) u85 85),Z2582,Z2582⟩,(R u56 Z3284 56)⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3651,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1147,Z4732,Z1147,Z1147⟩,⟨(R u101 Z1985 101),Z6742,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R Z2804 u102 102),(R (R Z7569 u21 21) u85 85),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u74 Z500 74),Z4064,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5114,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u101 Z2307 101),(R (R Z6937 u16 16) u80 80),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2954 57),Z7759,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z740,(R Z4274 u36 36),Z740,Z740⟩,⟨Z1538,Z5350,Z1538,Z1538⟩,⟨Z2438,(R (R Z7101 u21 21) u85 85),Z2438,Z2438⟩,Z3201⟩,⟨⟨(R u91 Z979 91),Z4508,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5487,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2623,(R (R Z7438 u16 16) u80 80),Z2623,Z2623⟩,Z3317⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34723 ok34723)
