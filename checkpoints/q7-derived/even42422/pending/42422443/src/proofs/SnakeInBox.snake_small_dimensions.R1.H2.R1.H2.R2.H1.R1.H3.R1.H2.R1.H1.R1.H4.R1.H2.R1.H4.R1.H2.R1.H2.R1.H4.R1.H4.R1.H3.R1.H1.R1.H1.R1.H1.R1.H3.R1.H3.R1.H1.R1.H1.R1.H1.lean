import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s39905 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3358995) (lf 140750105870396) (lf 57349)) (node (lf 95119098552483) (lf 116561655914580) (lf 95119098552483) (lf 95119098552483)) (node (lf 9371810785588751483038) (lf 6420241642551826022428) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 66528037642343) (lf 78074720927756) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7379454317793297612932) (lf 3293521) (lf 9445732872617296904260) (lf 7379454317793297612932)) (node (lf 8560081976655523119240) (lf 92369446043676) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1044949476249731208) (lf 9372080983420424912926) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 110621361578709332567638062) (lf 8560289126291302236172) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14429659287) (lf 13087473688) (lf 14429659287) (lf 14429659287)) (node (lf 97318524526761) (lf 105565196386356) (lf 97318524526761) (lf 97318524526761)) (node (lf 14899929298) (lf 1116987273641852972) (lf 14899929298) (lf 14899929298)) (node (lf 16443547829) (lf 1261594) (lf 16443547829) (lf 16443547829))) (node (node (lf 88521357582479) (lf 107212987826206) (lf 88521357582479) (lf 88521357582479)) (node (lf 137451571470490) (lf 138555109113976) (lf 137451571470490) (lf 137451571470490)) (node (lf 140752589668560) (lf 5682227753418909384712) (lf 140752589668560) (lf 140752589668560)) (node (lf 1153061709118554302) (lf 127554087092256) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1597579) (lf 3440943) (lf 1933420) (lf 1597579)) (node (lf 8412490009117514285188) (lf 1144030866671910996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691323553) (lf 8264979100320919928860) (lf 106115691323553) (lf 106115691323553)) (node (lf 136904835899593) (lf 87970325725196) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918828891447050372) (lf 3359079) (lf 9445777915210640457808) (lf 918828891447050372)) (node (lf 97318390243469) (lf 94568603549726) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432077) (lf 1117002670025932840) (lf 14027432077) (lf 14027432077)) (node (lf 70926084202577) (lf 7231844330904412749838) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 12416393353) (lf 1638539) (lf 12416393353) (lf 12416393353)) (node (lf 12685090997) (lf 139650460008506) (lf 12685090997) (lf 12685090997)) (node (lf 1549304248956272664) (lf 9150539925943575281722) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8389615675) (lf 8560172040397571784730) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191210140077751713934) (lf 1116985075893731368) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723570810909) (lf 7822176175558769311768) (lf 68723570810909) (lf 68723570810909)) (node (lf 59930162520133) (lf 6051252706886319079432) (lf 59930162520133) (lf 59930162520133)) (node (lf 70926889590881) (lf 122056797306916) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1155205) (lf 3309881) (lf 8560172052492199690288) (lf 1155205)) (node (lf 15503581351) (lf 1035953271707844708) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933327044768) (lf 9150539909450900865052) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16040943843) (lf 103363488743436) (lf 16040943843) (lf 16040943843))) (node (node (lf 1237139) (lf 3375473) (lf 8781713150650979549278) (lf 1237139)) (node (lf 26941189316623) (lf 13423149096) (lf 26941189316623) (lf 26941189316623)) (node (lf 184724396580942) (lf 9150620980841263448104) (lf 184724396580942) (lf 184724396580942)) (node (lf 111225898279995991730552880) (lf 140747018862606) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 8043618172539944263818) (lf 16912572540) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1368215) (lf 16644636792) (lf 1368215) (lf 1368215)) (node (lf 69825364451359) (lf 1035953272043389028) (lf 69825364451359) (lf 69825364451359)) (node (lf 14020102025499227619436) (lf 96767761055776) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10625756967207516209176) (lf 1135001673426501676) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139101174472877) (lf 8486367048604578218008) (lf 139101174472877) (lf 139101174472877)) (node (lf 130307766132933) (lf 114358336749576) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304224751809) (lf 8191237164420267802660) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 747680011046158471) (lf 3293509) (lf 107764756545596) (lf 747680011046158471)) (node (lf 128104447402149) (lf 1144050657881211000) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412634141899923931268) (lf 9298194926834138529820) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104127590605) (lf 103363488743436) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14295474309) (lf 3539321) (lf 14295474309) (lf 14295474309)) (node (lf 8781505959783715618958) (lf 117659287601196) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916691) (lf 9371810775139363586092) (lf 14295916691) (lf 14295916691)) (node (lf 8121131093) (lf 140747018862606) (lf 8121131093) (lf 8121131093))) (node (node (lf 12684894365) (lf 109961632899100) (lf 12684894365) (lf 12684894365)) (node (lf 16711622837) (lf 125359358771296) (lf 16711622837) (lf 16711622837)) (node (lf 1144037465621479582) (lf 9150621006130030886998) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 1153060609606910140) (lf 8781442900588476366880) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1008911880453062808) (lf 878307492936286266) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8523358271) (lf 1026904285441196056) (lf 8523358271) (lf 8523358271)) (node (lf 7449944167) (lf 9445615746041636225032) (lf 7449944167) (lf 7449944167)) (node (lf 3227913) (lf 103365904662576) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 9518673074317735018500) (lf 3522845) (lf 127556503011396) (lf 9518673074317735018500)) (node (lf 125905692565667) (lf 126457260564582) (lf 125905692565667) (lf 125905692565667)) (node (lf 70922862567457) (lf 8264916049926136627228) (lf 70922862567457) (lf 70922862567457)) (node (lf 62129454227497) (lf 8707502790911056789516) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 122891) (lf 3277145) (lf 8781713136357328388164) (lf 122891)) (node (lf 1417261) (lf 105563585773596) (lf 1417261) (lf 1417261)) (node (lf 1679555) (lf 9297933724652820332584) (lf 1679555) (lf 1679555)) (node (lf 139654017663206) (lf 8707908114877520871436) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 14429708439) (lf 13087522846) (lf 14429708439) (lf 14429708439)) (node (lf 864788446912544936) (lf 12080513076) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6510272597) (lf 9372080991117006307372) (lf 6510272597) (lf 6510272597)) (node (lf 8658034793) (lf 130852219371546) (lf 8658034793) (lf 8658034793))) (node (node (lf 87421577519247) (lf 774711504212951080) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738222026797) (lf 6198808653873847435288) (lf 35738222026797) (lf 35738222026797)) (node (lf 140752589553824) (lf 76974940848136) (lf 140752589553824) (lf 140752589553824)) (node (lf 2105473) (lf 8560289137286418513952) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7158066364012550996100) (lf 3244337) (lf 129757271130206) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1117010364661170262) (lf 1368103) (lf 1368103)) (node (lf 106115557171361) (lf 9297996768450533867548) (lf 106115557171361) (lf 106115557171361)) (node (lf 1117020816129425608) (lf 8781370831999322030092) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9961448981879698046982) (lf 3309929) (lf 129757271130206) (lf 9961448981879698046982)) (node (lf 130304007577741) (lf 116558836432926) (lf 130304007577741) (lf 130304007577741)) (node (lf 663631) (lf 954855487496159272) (lf 663631) (lf 663631)) (node (lf 62129722695761) (lf 90169483231246) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 17044376608787) (lf 14362435670) (lf 17044376608787) (lf 17044376608787)) (node (lf 16443220149) (lf 123158187999296) (lf 16443220149) (lf 16443220149)) (node (lf 6376087579) (lf 9372062984415078187066) (lf 6376087579) (lf 6376087579)) (node (lf 16980599019) (lf 127553684439066) (lf 16980599019) (lf 16980599019))) (node (node (lf 53328528793629) (lf 783720902490964012) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557187757) (lf 8486258962213521129496) (lf 106115557187757) (lf 106115557187757)) (node (lf 64328745918533) (lf 87970057289736) (lf 64328745918533) (lf 64328745918533)) (node (lf 70926889394241) (lf 140748495257636) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1613957) (lf 3522875) (lf 8781587024572645507120) (lf 1613957)) (node (lf 26940786663433) (lf 1144039662764933220) (lf 26940786663433) (lf 26940786663433)) (node (lf 1859779) (lf 9298122869240100470812) (lf 1859779) (lf 1859779)) (node (lf 62129722712165) (lf 122055186694156) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 10537345171) (lf 3482023) (lf 9445795942803289505896) (lf 10537345171)) (node (lf 91277957943850287122137102) (lf 125355600674856) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 184725470445649) (lf 9150368781461153497132) (lf 184725470445649) (lf 184725470445649)) (node (lf 1007715) (lf 8560081961807954444302) (lf 1007715) (lf 1007715))) (node (node (lf 18143888236557) (lf 702645114081869848) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825639465) (lf 123159530176596) (lf 3825639465) (lf 3825639465)) (node (lf 105785658228184424664121374) (lf 1117019164847833190) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 14020088513050675347516) (lf 1310752) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 106113677910169) (lf 95666840666158) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100905971869) (lf 109961364242456) (lf 139100905971869) (lf 139100905971869)) (node (lf 128108474179749) (lf 129751499767816) (lf 128108474179749) (lf 128108474179749)) (node (lf 1157564759124410560) (lf 8560226089090658467876) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 1188972292462395396) (lf 3227975) (lf 130854501072956) (lf 1188972292462395396)) (node (lf 101716705222821) (lf 98966247473176) (lf 101716705222821) (lf 101716705222821)) (node (lf 179226167328774) (lf 9298275991627431346204) (lf 179226167328774) (lf 179226167328774)) (node (lf 1067481769849749676) (lf 8191237151226128269324) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 954862087519273106) (lf 3391869) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 62125695688749) (lf 11543642156) (lf 62125695688749) (lf 62125695688749)) (node (lf 8043744303020015894674) (lf 109962706419756) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566517) (lf 87971265249306) (lf 8389566517) (lf 8389566517))) (node (node (lf 1302559) (lf 963856091493089308) (lf 1302559) (lf 1302559)) (node (lf 12416524441) (lf 138553498501216) (lf 12416524441) (lf 12416524441)) (node (lf 6510338129) (lf 1035953266137808996) (lf 6510338129) (lf 6510338129)) (node (lf 70927023726687) (lf 8781496943784004911136) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 15235080355) (lf 1135009370007896122) (lf 15235080355) (lf 15235080355)) (node (lf 4228243487) (lf 8412426952121298173980) (lf 4228243487) (lf 4228243487)) (node (lf 131407277777123) (lf 9445669789237164769288) (lf 131407277777123) (lf 131407277777123)) (node (lf 3178765) (lf 122057602613296) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335429) (lf 3277089) (lf 1704016) (lf 1335429)) (node (lf 125905692598437) (lf 139651400097918) (lf 125905692598437) (lf 125905692598437)) (node (lf 96718788228421268288241712) (lf 9297933718055750565916) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13282196222757368004648) (lf 84671790792716) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1269899) (lf 3277151) (lf 127557308317776) (lf 1269899)) (node (lf 33538393350157) (lf 123155772080156) (lf 33538393350157) (lf 33538393350157)) (node (lf 1794243) (lf 9297996775047603634216) (lf 1794243) (lf 1794243)) (node (lf 1144045712696983726) (lf 9445795892225754628108) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 18143619768329) (lf 13087637548) (lf 18143619768329) (lf 18143619768329)) (node (lf 105564995961000) (lf 105565599039546) (lf 105564995961000) (lf 105564995961000)) (node (lf 6510272537) (lf 9297996781644673400884) (lf 6510272537) (lf 6510272537)) (node (lf 140754200461544) (lf 8191147086930162090010) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 122608365592731) (lf 954855489308098600) (lf 122608365592731) (lf 122608365592731)) (node (lf 33539064438813) (lf 9297861658262689251352) (lf 33539064438813) (lf 33539064438813)) (node (lf 15504023779) (lf 9445363544462503018504) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841345) (lf 8781713116566119088160) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4630585349) (lf 3391797) (lf 130857453863016) (lf 4630585349)) (node (lf 6912598055) (lf 1026943873429831776) (lf 6912598055) (lf 6912598055)) (node (lf 106115288670369) (lf 9371810766343270563868) (lf 106115288670369) (lf 106115288670369)) (node (lf 1117020815994978472) (lf 6936714439023520940044) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 96217938911367) (lf 3309933) (lf 130857453863016) (lf 96217938911367)) (node (lf 130304812884109) (lf 136350046027806) (lf 130304812884109) (lf 130304812884109)) (node (lf 778319) (lf 963862686750916648) (lf 778319) (lf 778319)) (node (lf 62129722499121) (lf 9445471634152094990350) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 85232590957989897410068490) (lf 15301959780) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 466983) (lf 136352327729216) (lf 466983) (lf 466983)) (node (lf 14698569883) (lf 1116998268758130752) (lf 14698569883) (lf 14698569883)) (node (lf 17114816731) (lf 8560289133987883630618) (lf 17114816731) (lf 17114816731))) (node (node (lf 35736342732825) (lf 878307491996762156) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100906021045) (lf 8264916047727113371672) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678058756990325784612) (lf 6493992579054663139336) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 70926084087873) (lf 8191147092427720228900) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 73735) (lf 3408193) (lf 130853695766576) (lf 73735)) (node (lf 57727649128457) (lf 1144040762276560998) (lf 57727649128457) (lf 57727649128457)) (node (lf 178127595151364) (lf 9371954881531346681884) (lf 178127595151364) (lf 178127595151364)) (node (lf 68726792429613) (lf 140746884644876) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14295474323) (lf 3424627) (lf 14295474323) (lf 14295474323)) (node (lf 131404458762415) (lf 138549740404776) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027423944) (lf 7084387488397454164012) (lf 14027423944) (lf 14027423944)) (node (lf 2007251) (lf 8191237152325639897102) (lf 2007251) (lf 2007251))) (node (node (lf 1279055281669775386) (lf 107212585173016) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 8120705081) (lf 138552693194836) (lf 8120705081) (lf 8120705081)) (node (lf 140202833862875) (lf 1008922872280514644) (lf 140202833862875) (lf 140202833862875)) (node (lf 139105067180221) (lf 130852622024736) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 123705863938201) (lf 878307492533633076) (lf 123705863938201) (lf 123705863938201)) (node (lf 9298023808194401697948) (lf 8265105198911463276568) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 134705543946405) (lf 96766150443016) (lf 134705543946405) (lf 134705543946405)) (node (lf 3162371) (lf 129753378816036) (lf 3162371) (lf 3162371)))) (node (node (node (lf 92919001325703) (lf 3162443) (lf 9445669822222513602628) (lf 92919001325703)) (node (lf 128105521160357) (lf 117657945423896) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455598217) (lf 7822194193255813709854) (lf 114912455598217) (lf 114912455598217)) (node (lf 1957999) (lf 8707800028486463782924) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 3539325) (lf 1237015) (lf 1237015)) (node (lf 35737416605737) (lf 98967723868206) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531287650685304900) (lf 9150539918246993887276) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16980582645) (lf 90170288537626) (lf 16980582645) (lf 16980582645))) (node (node (lf 52229017165839) (lf 1026927927893983260) (lf 52229017165839) (lf 52229017165839)) (node (lf 1414197357364871227) (lf 136354743648356) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 8657838161) (lf 1117018059967430756) (lf 8657838161) (lf 8657838161)) (node (lf 141304358985967) (lf 8781532972581023940640) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 29140078338083) (lf 1008911878976176192) (lf 29140078338083) (lf 29140078338083)) (node (lf 12953575583) (lf 6346436651858344083484) (lf 12953575583) (lf 12953575583)) (node (lf 1071984270166999206) (lf 130851011411976) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3293453) (lf 140749300564016) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335431) (lf 3408169) (lf 130855843250256) (lf 1335431)) (node (lf 125906229502117) (lf 1117009265149542484) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228420168508112928) (lf 8412499009715336232988) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 128108608659625) (lf 6051252709085342334988) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1206988891270258698) (lf 3375461) (lf 8781650092559614853200) (lf 1206988891270258698)) (node (lf 59927477723173) (lf 136349911810076) (lf 59927477723173) (lf 59927477723173)) (node (lf 1925259) (lf 9150449844055423057960) (lf 1925259) (lf 1925259)) (node (lf 62129856946225) (lf 84671925010446) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10268893321) (lf 12483387450) (lf 10268893321) (lf 10268893321)) (node (lf 11363716799950966136868) (lf 126456320278586) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8120868889) (lf 1144013269855240244) (lf 8120868889) (lf 8120868889)) (node (lf 140754200363192) (lf 103364428267546) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 8191075032088930599054) (lf 1026927928699289640) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723839311925) (lf 8486213926217247342616) (lf 68723839311925) (lf 68723839311925)) (node (lf 15504007331) (lf 6493947543058389352456) (lf 15504007331) (lf 15504007331)) (node (lf 70927023743073) (lf 103365099356196) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 9463472261) (lf 3359031) (lf 140753461313646) (lf 9463472261)) (node (lf 15503532199) (lf 1117015865977405536) (lf 15503532199) (lf 15503532199)) (node (lf 7121298999747529801888) (lf 1117002669220626460) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8255299691) (lf 8560027917512914272268) (lf 8255299691) (lf 8255299691))) (node (node (lf 95668115988618) (lf 3244399) (lf 140753461313646) (lf 95668115988618)) (node (lf 1062952877965025420) (lf 95668786282536) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6375989263) (lf 8486529186987256873000) (lf 6375989263) (lf 6375989263)) (node (lf 70926083956785) (lf 1163278) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 120409073885339) (lf 1138800) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515687) (lf 15034024032) (lf 1515687) (lf 1515687)) (node (lf 53332690034775) (lf 1035945575461994582) (lf 53332690034775) (lf 53332690034775)) (node (lf 9372081034554964132026) (lf 7674584212968361459744) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10625612834976808796184) (lf 1026927928967725100) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557138605) (lf 9297933715856727310360) (lf 106115557138605) (lf 106115557138605)) (node (lf 130307497681093) (lf 8707601867903835865096) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304358969569) (lf 103365099356196) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 8707908134668730171440) (lf 10134560903)) (node (lf 89464347826477860678582280) (lf 139647305891952) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 125908377215173) (lf 9298185919634883772444) (lf 125908377215173) (lf 125908377215173)) (node (lf 13429788193594314358828) (lf 8191147079233580695564) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 14295474329) (lf 3408249) (lf 14295474329) (lf 14295474329)) (node (lf 855780697969049742) (lf 102266124582956) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6107603027) (lf 9297996777246626889772) (lf 6107603027) (lf 6107603027)) (node (lf 137455329886418) (lf 122055320911886) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 10537361549) (lf 774704907143184412) (lf 10537361549) (lf 10537361549)) (node (lf 94300641436780481642561560) (lf 14362214486) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 140202833862815) (lf 9150593984532266614870) (lf 140202833862815) (lf 140202833862815)) (node (lf 139104664527037) (lf 96767761055776) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1008894837821505688) (lf 107214464221236) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1564735) (lf 1008889886931681304) (lf 1564735) (lf 1564735)) (node (lf 9003056068993060733092) (lf 107761266884616) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3547567) (lf 8707863092075386617892) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110512261243017) (lf 3178833) (lf 130855037943876) (lf 110512261243017)) (node (lf 128104984289417) (lf 136349643374616) (lf 128104984289417) (lf 128104984289417)) (node (lf 114362699776136) (lf 9297942726354516951070) (lf 114362699776136) (lf 114362699776136)) (node (lf 61030076833839) (lf 127552744914956) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5838725143) (lf 3441023) (lf 5838725143) (lf 5838725143)) (node (lf 11215908654132681343016) (lf 123156980039726) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1761367) (lf 9150548925446248644652) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 8781388854094412939290) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521357615255) (lf 1116999920441557020) (lf 88521357615255) (lf 88521357615255)) (node (lf 138001394393243) (lf 138553901154406) (lf 138001394393243) (lf 138001394393243)) (node (lf 141302345490641) (lf 1135043453861691504) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358756543) (lf 8707800039481580060704) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 55528894308389) (lf 1116998270033264704) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325179) (lf 8486258964412544385052) (lf 17114325179) (lf 17114325179)) (node (lf 1908841) (lf 9445732839631948070920) (lf 1908841) (lf 1908841)) (node (lf 3244303) (lf 122058407919676) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155653) (lf 3162395) (lf 114362363281476) (lf 155653)) (node (lf 99517145063587) (lf 117661167542358) (lf 99517145063587) (lf 99517145063587)) (node (lf 1581121) (lf 6862963500321660567580) (lf 1581121) (lf 1581121)) (node (lf 62129454243881) (lf 6493893502061884063756) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 900812294652502150) (lf 3342673) (lf 8707908145663846449220) (lf 900812294652502150)) (node (lf 8560118005452542083208) (lf 94568469331996) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 876623) (lf 6862963506918730334248) (lf 876623) (lf 876623)) (node (lf 110621361574202983892762670) (lf 8707863078881247084556) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10671546515) (lf 10470121500) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783085) (lf 13423247412) (lf 106114751783085) (lf 106114751783085)) (node (lf 122060220809366) (lf 1144008871808729132) (lf 122060220809366) (lf 122060220809366)) (node (lf 16443416757) (lf 122056126218266) (lf 16443416757) (lf 16443416757))) (node (node (lf 105014166282383) (lf 1116999920575774750) (lf 105014166282383) (lf 105014166282383)) (node (lf 137451705688218) (lf 139654620758136) (lf 137451705688218) (lf 137451705688218)) (node (lf 123709957996704) (lf 6051162634893771505672) (lf 123709957996704) (lf 123709957996704)) (node (lf 1153061709118423230) (lf 129753110380576) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 1335443) (lf 3506479) (lf 1949806) (lf 1335443)) (node (lf 8412526037914533249156) (lf 1008923977362178134) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197744817) (lf 8412553052910864777244) (lf 141300197744817) (lf 141300197744817)) (node (lf 136904835899561) (lf 8191075021639542636556) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 918828892453707914) (lf 3408231) (lf 9445795929609149972560) (lf 918828892453707914)) (node (lf 130304007577765) (lf 95668115193886) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906480325) (lf 7896161319033439420456) (lf 15906480325) (lf 15906480325)) (node (lf 70926084202545) (lf 87970459942926) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 101715631349897) (lf 1638595) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416622757) (lf 13423345728) (lf 12416622757) (lf 12416622757)) (node (lf 1549304248956256280) (lf 8486529196882861523002) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8523833435) (lf 114359544709146) (lf 8523833435) (lf 8523833435))) (node (node (lf 1318945) (lf 1116999921246863400) (lf 1318945) (lf 1318945)) (node (lf 68723570745373) (lf 7895963151853741735960) (lf 68723570745373) (lf 68723570745373)) (node (lf 59930430971973) (lf 87970057289736) (lf 59930430971973) (lf 59930430971973)) (node (lf 70926889590849) (lf 127554355527716) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 11074117765) (lf 3359035) (lf 8707746005082144538672) (lf 11074117765)) (node (lf 15503515783) (lf 125357412712548) (lf 15503515783) (lf 15503515783)) (node (lf 9445602263833815416992) (lf 9298113862040845713436) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16846282987) (lf 107761535320076) (lf 16846282987) (lf 16846282987))) (node (node (lf 1269907) (lf 3408241) (lf 9445795937305731367006) (lf 1269907)) (node (lf 61026184060943) (lf 116559507521576) (lf 61026184060943) (lf 61026184060943)) (node (lf 184725470322766) (lf 9298194933431208296488) (lf 184725470322766) (lf 184725470322766)) (node (lf 111225898279994892218925104) (lf 7231916388498450808846) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 8043618171440365453450) (lf 16913031292) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 104465954029718) (lf 16913072252) (lf 104465954029718) (lf 104465954029718)) (node (lf 69825364418591) (lf 125357748256868) (lf 69825364418591) (lf 69825364418591)) (node (lf 114852675792889672658419772) (lf 103364830920736) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88521357631641) (lf 1135014320024813612) (lf 88521357631641) (lf 88521357631641)) (node (lf 139101174472861) (lf 864774698855563288) (lf 139101174472861) (lf 139101174472861)) (node (lf 130307766132901) (lf 1114120) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304224555201) (lf 8707745998485074772004) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1122313) (lf 3342661) (lf 122058407919676) (lf 1122313)) (node (lf 97318121824393) (lf 1144052856904466556) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670170696942895236) (lf 1116978477548830748) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139104127590573) (lf 8560136003903971360780) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14295670941) (lf 3187075) (lf 14295670941) (lf 14295670941)) (node (lf 1071961176664227982) (lf 123156845821996) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698602707) (lf 954873083708735532) (lf 14698602707) (lf 14698602707)) (node (lf 8121131061) (lf 8707908115977032499214) (lf 8121131061) (lf 8121131061))) (node (node (lf 103914654638221) (lf 109964250284060) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953526441) (lf 126458870415456) (lf 12953526441) (lf 12953526441)) (node (lf 1144037465621446814) (lf 1117010363386036310) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 1139548161054703804) (lf 103364830920736) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1335331) (lf 954865384912748602) (lf 1335331) (lf 1335331)) (node (lf 4228341807) (lf 1035911484695953432) (lf 4228341807) (lf 4228341807)) (node (lf 7047274535) (lf 114358336749576) (lf 7047274535) (lf 7047274535)) (node (lf 3260681) (lf 107763951239216) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 129755526299716) (lf 1106053)) (node (lf 125906229436579) (lf 13423370352) (lf 125906229436579) (lf 125906229436579)) (node (lf 35737953509409) (lf 8412490002516081475612) (lf 35737953509409) (lf 35737953509409)) (node (lf 66527500738601) (lf 9445372553860781031436) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 221195) (lf 3162463) (lf 9445795923012080205892) (lf 221195)) (node (lf 33538393350181) (lf 13423050780) (lf 33538393350181) (lf 33538393350181)) (node (lf 1794253) (lf 9371720700947792756776) (lf 1794253) (lf 1794253)) (node (lf 131407344877742) (lf 8781695091172493295628) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14429642887) (lf 11275427880) (lf 14429642887) (lf 14429642887)) (node (lf 864788446912544936) (lf 136351522422836) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8120885333) (lf 963880283097710638) (lf 8120885333) (lf 8120885333)) (node (lf 13872528070710125199416) (lf 140747824168986) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 122606218076311) (lf 878296496611885096) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723839311931) (lf 7084252369413516525592) (lf 68723839311931) (lf 68723839311931)) (node (lf 1859683) (lf 8190984947447971807240) (lf 1859683) (lf 1859683)) (node (lf 70927023841401) (lf 8707908125872637149216) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1089541) (lf 3309873) (lf 130856782774366) (lf 1089541)) (node (lf 2751782947) (lf 1117010368419266646) (lf 2751782947) (lf 2751782947)) (node (lf 106115557105825) (lf 9371783744745506291740) (lf 106115557105825) (lf 106115557105825)) (node (lf 1117020816129425576) (lf 9445453618654073847820) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 9961593097067773902854) (lf 3178861) (lf 130856782774366) (lf 9961593097067773902854)) (node (lf 103915460010125) (lf 117658348077086) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376005711) (lf 9150539916047970631720) (lf 6376005711) (lf 6376005711)) (node (lf 62129722695729) (lf 7674584203072756809742) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 32437673631771) (lf 14362894422) (lf 32437673631771) (lf 32437673631771)) (node (lf 16443154597) (lf 125357211287616) (lf 16443154597) (lf 16443154597)) (node (lf 14967070931) (lf 1144024269400817728) (lf 14967070931) (lf 14967070931)) (node (lf 16980599003) (lf 129752707727386) (lf 16980599003) (lf 16980599003))) (node (node (lf 35736342749209) (lf 878300894926897196) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557187741) (lf 756688307798474776) (lf 106115557187741) (lf 106115557187741)) (node (lf 59930162274341) (lf 8560009900915381501960) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926621089889) (lf 6936768495413189017636) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 13221798021) (lf 3309885) (lf 122057602613296) (lf 13221798021)) (node (lf 26940786647049) (lf 126456924340326) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613893) (lf 9371909845535072895004) (lf 1613893) (lf 1613893)) (node (lf 68727060930661) (lf 127552744914956) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 12147957907) (lf 3539313) (lf 9445804950002544263272) (lf 12147957907)) (node (lf 97318524477583) (lf 126455112319016) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085556937) (lf 6862999537914772619308) (lf 123709085556937) (lf 123709085556937)) (node (lf 1666398940121808978) (lf 8707655914397899292686) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 33537319477275) (lf 878307490654584856) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120639541) (lf 125358553464916) (lf 8120639541) (lf 8120639541)) (node (lf 105785658228184424395685918) (lf 136352864600176) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 14020102025498824900668) (lf 122056528871456) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 123705863954585) (lf 107214061568046) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100905906333) (lf 7896161310237346398232) (lf 139100905906333) (lf 139100905906333)) (node (lf 134706081079493) (lf 130851011411976) (lf 134706081079493) (lf 134706081079493)) (node (lf 1157564759124213952) (lf 9445669804630327558180) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 9740061028098481635332) (lf 3260743) (lf 8707908141265799938108) (lf 9740061028098481635332)) (node (lf 97318121808009) (lf 105563317338136) (lf 97318121808009) (lf 97318121808009)) (node (lf 179227241070598) (lf 9372080982320913285148) (lf 179227241070598) (lf 179227241070598)) (node (lf 1135037413930401964) (lf 8560172032700990390284) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 954862087250788484) (lf 3416479) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 35737416622121) (lf 136350985551916) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 1117002670294368300) (lf 1744981) (lf 1744981)) (node (lf 7852564565) (lf 87971265249306) (lf 7852564565) (lf 7852564565))) (node (node (lf 18144022454287) (lf 963877533110681628) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622825) (lf 139653010145376) (lf 16711622825) (lf 16711622825)) (node (lf 8657838175) (lf 9150621013826612281444) (lf 8657838175) (lf 8657838175)) (node (lf 14093889002893577404478) (lf 107762877497376) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 124255955353763) (lf 1144021520219095098) (lf 124255955353763) (lf 124255955353763)) (node (lf 8523341871) (lf 711654510547943452) (lf 8523341871) (lf 8523341871)) (node (lf 128108608643239) (lf 122054918258696) (lf 128108608643239) (lf 128108608643239)) (node (lf 3195149) (lf 127555160834096) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597573) (lf 3326241) (lf 122059750096976) (lf 1597573)) (node (lf 125906229469349) (lf 963886881576763476) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788228421268288241696) (lf 9371720694350722990108) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196226605860028456) (lf 8191048000041778364428) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1155085) (lf 3318163) (lf 129756331606096) (lf 1155085)) (node (lf 59927477755949) (lf 125354795368476) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925315) (lf 7822284270745919422504) (lf 1925315) (lf 1925315)) (node (lf 62129856946281) (lf 9445804899425009385484) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 31338296188937) (lf 13087653934) (lf 31338296188937) (lf 31338296188937)) (node (lf 105564995944616) (lf 116560715481146) (lf 105564995944616) (lf 105564995944616)) (node (lf 8120885273) (lf 9298023803242437673012) (lf 8120885273) (lf 8120885273)) (node (lf 1153058410180968632) (lf 8560081968405024210970) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 122606218043535) (lf 954870334661230632) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570860077) (lf 9371648634557661675544) (lf 68723570860077) (lf 68723570860077)) (node (lf 15772459235) (lf 6493893499862860808200) (lf 15772459235) (lf 15772459235)) (node (lf 70927023808625) (lf 9445795903220870905888) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 2483134469) (lf 3424565) (lf 140753058660456) (lf 2483134469)) (node (lf 11342766243) (lf 123154631360608) (lf 11342766243) (lf 11342766243)) (node (lf 141300197695665) (lf 1026930676673052700) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925227) (lf 7674584201973245181964) (lf 1925227) (lf 1925227))) (node (node (lf 783713206178758790) (lf 3342701) (lf 140753058660456) (lf 783713206178758790)) (node (lf 846773498580074636) (lf 138549069316126) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 909391) (lf 9150548923247225389096) (lf 909391) (lf 909391)) (node (lf 70926084153425) (lf 103363622961166) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 87421711769747) (lf 15302418532) (lf 87421711769747) (lf 87421711769747)) (node (lf 516135) (lf 138551351017536) (lf 516135) (lf 516135)) (node (lf 16846119067) (lf 1135012667536048192) (lf 16846119067) (lf 16846119067)) (node (lf 17114816699) (lf 8707908122574102265882) (lf 17114816699) (lf 17114816699))) (node (node (lf 53328528777241) (lf 954870334929666092) (lf 53328528777241) (lf 53328528777241)) (node (lf 103916399599773) (lf 8412490000317058220056) (lf 103916399599773) (lf 103916399599773)) (node (lf 130307766132963) (lf 6936714436824497684488) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304359002361) (lf 8707655926492527198244) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 122887) (lf 3440961) (lf 8560289146082511536176) (lf 122887)) (node (lf 89464347826477860678582308) (lf 136348770959472) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1459221260487139332) (lf 8486529180390187106332) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 13429788193594314408036) (lf 6936768482219049484300) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14295670931) (lf 3473779) (lf 14295670931) (lf 14295670931)) (node (lf 131403519221903) (lf 139649252048936) (lf 131403519221903) (lf 131403519221903)) (node (lf 15034097868) (lf 7822257251347178405932) (lf 15034097868) (lf 15034097868)) (node (lf 2056419) (lf 8560172033800502018062) (lf 2056419) (lf 2056419))) (node (node (lf 10805813403) (lf 711654512359882780) (lf 10805813403) (lf 10805813403)) (node (lf 3825541145) (lf 139652204838996) (lf 3825541145) (lf 3825541145)) (node (lf 123710025195679) (lf 9150593983432754987092) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224719085) (lf 140748226822176) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 123708011454621) (lf 109964250480692) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298023808194401632412) (lf 8486466127796380549144) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9003074085041039229124) (lf 8191147077034557440008) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195139) (lf 130852890460196) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110511187370119) (lf 3195211) (lf 122058944790596) (lf 110511187370119)) (node (lf 128104447385737) (lf 123155503644696) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 7895981169550786134046) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826572574823) (lf 8781587004781436207116) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2080579607) (lf 3359103) (lf 2080579607) (lf 2080579607)) (node (lf 62125695672361) (lf 102266258800686) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916741) (lf 9298113870836938735660) (lf 14295916741) (lf 14295916741)) (node (lf 16712114405) (lf 90170288537626) (lf 16712114405) (lf 16712114405))) (node (node (lf 52228882915351) (lf 85771236016156) (lf 52228882915351) (lf 52228882915351)) (node (lf 11585104751533025091610) (lf 138553766936676) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6510223393) (lf 1144039658134306916) (lf 6510223393) (lf 6510223393)) (node (lf 141304358985951) (lf 9445615759235775758368) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 55528357404707) (lf 1026927930309902400) (lf 55528357404707) (lf 55528357404707)) (node (lf 17114341567) (lf 6862945485923151052828) (lf 17114341567) (lf 17114341567)) (node (lf 127558852821158) (lf 140746616209416) (lf 127558852821158) (lf 127558852821158)) (node (lf 3326221) (lf 107764756545596) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597575) (lf 3424553) (lf 140751448047696) (lf 1597575)) (node (lf 125906229436549) (lf 1117009268907638868) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691421873) (lf 9297942725255005323292) (lf 106115691421873) (lf 106115691421873)) (node (lf 136904835915977) (lf 87970325725196) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9887652997285959254020) (lf 3391845) (lf 9445732879214366670928) (lf 9887652997285959254020)) (node (lf 59926403915789) (lf 138548935098396) (lf 59926403915789) (lf 59926403915789)) (node (lf 1053962173263921290) (lf 1026930677478359080) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 70926084202601) (lf 6051252710184853962766) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 88520954929289) (lf 13087752250) (lf 88520954929289) (lf 88520954929289)) (node (lf 1387172460931514421) (lf 12483166266) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 8120967193) (lf 864793390553235514) (lf 8120967193) (lf 8120967193)) (node (lf 2056315) (lf 8560136011600552755226) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843104918) (lf 1035935127954047016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311917) (lf 711652311524687896) (lf 68723839311917) (lf 68723839311917)) (node (lf 15772442787) (lf 7231817306008113594376) (lf 15772442787) (lf 15772442787)) (node (lf 70927023743041) (lf 107763145932836) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1122437) (lf 3408183) (lf 8707709976285125509168) (lf 1122437)) (node (lf 11745419427) (lf 1135030264486920288) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933595545776) (lf 1135017067730141212) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040960235) (lf 8707601870102859120652) (lf 16040960235) (lf 16040960235))) (node (node (lf 783713206178758790) (lf 3285391) (lf 8707908159957497610334) (lf 783713206178758790)) (node (lf 1062952877763625100) (lf 98967321215016) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449731087) (lf 1026913081534218280) (lf 7449731087) (lf 7449731087)) (node (lf 111225898279995991999184976) (lf 127552879132686) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 120409073901723) (lf 1597552) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515671) (lf 15302459492) (lf 1515671) (lf 1515671)) (node (lf 69825498701911) (lf 117661166862422) (lf 69825498701911) (lf 69825498701911)) (node (lf 2072701) (lf 90170691190816) (lf 2072701) (lf 2072701))) (node (node (lf 10625756950164884652056) (lf 94567329038380) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557138589) (lf 9150395792063801491480) (lf 106115557138589) (lf 106115557138589)) (node (lf 130307497681061) (lf 96766150443016) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304358969537) (lf 8560136017098110894116) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 8781695110963702595632) (lf 11208302727)) (node (lf 89464347826477860678565896) (lf 139651063988336) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 117111478853765) (lf 9371972895929856196636) (lf 117111478853765) (lf 117111478853765)) (node (lf 139104127639781) (lf 8560081960708442816524) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 12147957893) (lf 3424633) (lf 12147957893) (lf 12147957893)) (node (lf 1071961176731410598) (lf 105564659515436) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5704933395) (lf 9371783753541599313964) (lf 5704933395) (lf 5704933395)) (node (lf 2007157) (lf 127552879132686) (lf 2007157) (lf 2007157))) (node (node (lf 12684861595) (lf 878296495806578716) (lf 12684861595) (lf 12684861595)) (node (lf 12953526453) (lf 136353804124246) (lf 12953526453) (lf 12953526453)) (node (lf 140202699579551) (lf 9371954913417183887446) (lf 140202699579551) (lf 140202699579551)) (node (lf 1153060609606975724) (lf 8191147090228696973344) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 8265006124671624773784) (lf 1116999922052169780) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4362592315) (lf 9150593950447406153752) (lf 4362592315) (lf 4362592315)) (node (lf 9003074083391570215076) (lf 8560172030501967134728) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3383707) (lf 8781695104366632828964) (lf 3383707) (lf 3383707)))) (node (node (node (lf 756688309476966532) (lf 3211601) (lf 140750642741316) (lf 756688309476966532)) (node (lf 128105521160329) (lf 138548666662936) (lf 128105521160329) (lf 128105521160329)) (node (lf 1044949476249731208) (lf 9150539910550412492830) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 69826438291503) (lf 129751768203276) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268893331) (lf 3473791) (lf 10268893331) (lf 10268893331)) (node (lf 11216124826914795126824) (lf 11677859886) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 712787) (lf 9298122878036193493036) (lf 712787) (lf 712787)) (node (lf 16980549845) (lf 96767358402586) (lf 16980549845) (lf 16980549845))) (node (node (lf 88521357615247) (lf 1134992877333479452) (lf 88521357615247) (lf 88521357615247)) (node (lf 104466222637210) (lf 16643981424) (lf 104466222637210) (lf 104466222637210)) (node (lf 123710025113761) (lf 1144050653250650224) (lf 123710025113761) (lf 123710025113761)) (node (lf 140204578824415) (lf 8781587015776552484896) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 55528894341157) (lf 1116999922857476160) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819226783) (lf 756690506821730332) (lf 12819226783) (lf 12819226783)) (node (lf 62129454243941) (lf 8707908112678497615880) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260687) (lf 127555966140476) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 155655) (lf 3195163) (lf 1605700) (lf 155655)) (node (lf 125905424130211) (lf 123158725681248) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738221944865) (lf 900814493943431196) (lf 35738221944865) (lf 35738221944865)) (node (lf 66527500754985) (lf 78074720927756) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 900812294652502148) (lf 3424597) (lf 8781695121958818873412) (lf 900812294652502148)) (node (lf 8560118009301034123400) (lf 95667980976156) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 876635) (lf 7822194198753371848744) (lf 876635) (lf 876635)) (node (lf 140203773485231) (lf 8781650055176219508748) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429642899) (lf 13087506460) (lf 14429642899) (lf 14429642899)) (node (lf 106114751783081) (lf 125356405981236) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430126230) (lf 9298276000423524368428) (lf 14430126230) (lf 14430126230)) (node (lf 9298276040562678857908) (lf 127553684439066) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 122606352326799) (lf 1134993976845107230) (lf 122606352326799) (lf 122606352326799)) (node (lf 1548349) (lf 139654889193596) (lf 1548349) (lf 1548349)) (node (lf 140752589668512) (lf 76974940848136) (lf 140752589668512) (lf 140752589668512)) (node (lf 1153061708313116862) (lf 130852622024736) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 1597587) (lf 3178801) (lf 2097280) (lf 1597587)) (node (lf 8412526040113556504708) (lf 1035945575126450262) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744801) (lf 837755300114546716) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108474212521) (lf 8560009903114404757516) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7527046286980775231620) (lf 3424615) (lf 9445804936808404729936) (lf 7527046286980775231620)) (node (lf 103915728511117) (lf 105563719991326) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758931085) (lf 8265096200508301541416) (lf 13758931085) (lf 13758931085)) (node (lf 62129856716849) (lf 8560009904213916385294) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 828750302635278472) (lf 14228217940) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685058213) (lf 116561118134336) (lf 12685058213) (lf 12685058213)) (node (lf 1794139) (lf 9150620990736868098106) (lf 1794139) (lf 1794139)) (node (lf 8523833403) (lf 8781587012478017601562) (lf 8523833403) (lf 8523833403))) (node (node (lf 18144022470681) (lf 1135014319756378152) (lf 18144022470681) (lf 18144022470681)) (node (lf 95509714830349899516968988) (lf 8264898033328603856920) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 59930430971941) (lf 6493974564656153624584) (lf 59930430971941) (lf 59930430971941)) (node (lf 70926889525345) (lf 129753378816036) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 13221601413) (lf 3391803) (lf 9445615768031868780592) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 1117018065000661092) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 8265105201110486532124) (lf 1614019) (lf 1614019)) (node (lf 1126030764565946594) (lf 114358605185036) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1728659) (lf 3441009) (lf 9445804944504986124382) (lf 1728659)) (node (lf 61026049777679) (lf 117659019165736) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513271053890756686) (lf 9371981909726180720680) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1007733) (lf 96766553096206) (lf 1007733) (lf 1007733))) (node (node (lf 8043618172539877081226) (lf 17046790270) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515577) (lf 17047289982) (lf 1515577) (lf 1515577)) (node (lf 105785658228184424664186958) (lf 1117018065336205412) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 14020102025499227619388) (lf 107762877497376) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 106113677910173) (lf 954870335063883822) (lf 106113677910173) (lf 106113677910173)) (node (lf 103915996946589) (lf 9371810764144247308312) (lf 103915996946589) (lf 103915996946589)) (node (lf 134705812644037) (lf 122054918258696) (lf 134705812644037) (lf 134705812644037)) (node (lf 141303956119745) (lf 9445615761434799013924) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 9740061028098481635332) (lf 3162439) (lf 127555966140476) (lf 9740061028098481635332)) (node (lf 128104984289447) (lf 85772107743256) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412670172895966150788) (lf 1134992876326748188) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1135037413930598604) (lf 8707709956493916209164) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 810733705035399300) (lf 3219847) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1450033) (lf 125355869110316) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 963880282963492908) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 8781713106670514438158) (lf 8389566565) (lf 8389566565))) (node (node (lf 12684861581) (lf 954848892238331932) (lf 12684861581) (lf 12684861581)) (node (lf 12953526425) (lf 15033303136) (lf 12953526425) (lf 12953526425)) (node (lf 1144036915530088606) (lf 1026943867859796064) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 1153060609204256956) (lf 8560136014899087638560) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 11208532131) (lf 954870335869190202) (lf 11208532131) (lf 11208532131)) (node (lf 4228341791) (lf 7895918118056491204636) (lf 4228341791) (lf 4228341791)) (node (lf 7449927779) (lf 8560226073697495678984) (lf 7449927779) (lf 7449927779)) (node (lf 3293449) (lf 114361021104176) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138821) (lf 3178785) (lf 130855037943876) (lf 1138821)) (node (lf 99517413531813) (lf 136352865214584) (lf 99517413531813) (lf 99517413531813)) (node (lf 70922862469153) (lf 774704905331245084) (lf 70922862469153) (lf 70922862469153)) (node (lf 66528037642281) (lf 6493947545257412608012) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1155211) (lf 3211615) (lf 9445804930211334963268) (lf 1155211)) (node (lf 26941055082509) (lf 116558702215196) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925325) (lf 810740299420041256) (lf 1925325) (lf 1925325)) (node (lf 139654017663150) (lf 9445777877827245113356) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 7895918115861830975622) (lf 13087604776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97318457409704) (lf 138550545711156) (lf 97318457409704) (lf 97318457409704)) (node (lf 5839167513) (lf 7084387492795500675124) (lf 5839167513) (lf 5839167513)) (node (lf 141303956283625) (lf 7231916395095520575514) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 105014032031887) (lf 783718703467708456) (lf 105014032031887) (lf 105014032031887)) (node (lf 33539064504365) (lf 8486204919017992585240) (lf 33539064504365) (lf 33539064504365)) (node (lf 6913040483) (lf 8559919828922833928200) (lf 6913040483) (lf 6913040483)) (node (lf 70927023841393) (lf 8781695102167609573408) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 872488965) (lf 3326257) (lf 140752387571806) (lf 872488965)) (node (lf 3154452519) (lf 1135024766928781398) (lf 3154452519) (lf 3154452519)) (node (lf 141300197728433) (lf 9150449837458353291292) (lf 141300197728433) (lf 141300197728433)) (node (lf 1049465172316979368) (lf 90169349013516) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9961593105863866925062) (lf 3195245) (lf 140752387571806) (lf 9961593105863866925062)) (node (lf 130304812884133) (lf 123155906297886) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449747535) (lf 8265105207707556298792) (lf 7449747535) (lf 7449747535)) (node (lf 70926084186193) (lf 90169483231246) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 50029859676187) (lf 15033524320) (lf 50029859676187) (lf 50029859676187)) (node (lf 1098981675520925860) (lf 126456722931776) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16846151899) (lf 1026926275673751616) (lf 16846151899) (lf 16846151899)) (node (lf 16980598971) (lf 130852219371546) (lf 16980598971) (lf 16980598971))) (node (node (lf 53328528793625) (lf 837764098019508268) (lf 53328528793625) (lf 53328528793625)) (node (lf 139101174472891) (lf 7822194189957278826520) (lf 139101174472891) (lf 139101174472891)) (node (lf 64328208785445) (lf 8707583853505326350344) (lf 64328208785445) (lf 64328208785445)) (node (lf 70926621089857) (lf 7231916400593078714404) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1105927) (lf 3350935) (lf 127555160834096) (lf 1105927)) (node (lf 57727649128485) (lf 1117019164512288870) (lf 57727649128485) (lf 57727649128485)) (node (lf 178127595274309) (lf 1008892085954936860) (lf 178127595274309) (lf 178127595274309)) (node (lf 62129722662957) (lf 129751768203276) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 14295441555) (lf 3359091) (lf 14295441555) (lf 14295441555)) (node (lf 131403519221927) (lf 11275206696) (lf 131403519221927) (lf 131403519221927)) (node (lf 123159329734856) (lf 7084360466799689891884) (lf 123159329734856) (lf 123159329734856)) (node (lf 2056437) (lf 103363622961166) (lf 2056437) (lf 2056437))) (node (node (lf 33537051025421) (lf 954870333587488792) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362543145) (lf 14227996756) (lf 4362543145) (lf 4362543145)) (node (lf 105785658223678075989245982) (lf 8265105231896812109908) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 141304224768237) (lf 127554087092256) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 123708011454623) (lf 1116999921649516590) (lf 123708011454623) (lf 123708011454623)) (node (lf 7084401006900703232156) (lf 8265096191712208519192) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 134706081079461) (lf 140746616209416) (lf 134706081079461) (lf 134706081079461)) (node (lf 1157564758855778496) (lf 122056797306916) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1188972293469052934) (lf 3293511) (lf 8781695117560772362300) (lf 1188972293469052934)) (node (lf 128104984289445) (lf 13423018008) (lf 128104984289445) (lf 128104984289445)) (node (lf 1468229559387799558) (lf 6346436652957855711262) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 9298226494919463764140) (lf 9445615748240659480588) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954862087519223940) (lf 3441021) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 62125695688745) (lf 138550008840236) (lf 62125695688745) (lf 62125695688745)) (node (lf 5704933445) (lf 7896161321232462676012) (lf 5704933445) (lf 5704933445)) (node (lf 7852564533) (lf 8560009910810986151962) (lf 7852564533) (lf 7852564533))) (node (node (lf 52229017165851) (lf 1008892087766876188) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711622809) (lf 126459138850916) (lf 16711622809) (lf 16711622809)) (node (lf 6510338081) (lf 9298194966416557129828) (lf 6510338081) (lf 6510338081)) (node (lf 14093889002893577273406) (lf 8191237162221244547104) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1351717) (lf 954868683447631936) (lf 1351717) (lf 1351717)) (node (lf 12953575611) (lf 9297870667660967264284) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777063) (lf 127552476479496) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244301) (lf 129754184122416) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138823) (lf 3309861) (lf 127557308317776) (lf 1138823)) (node (lf 125905424130181) (lf 1008922877850550356) (lf 125905424130181) (lf 125905424130181)) (node (lf 96718788228421268288176160) (lf 6862972507520915324956) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 136904835916005) (lf 8559982881516640485388) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1206980094170578948) (lf 3342687) (lf 140751448047696) (lf 1206980094170578948)) (node (lf 59926672416781) (lf 126454307012636) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925339) (lf 7896071247040891846696) (lf 1925339) (lf 1925339)) (node (lf 70926084202605) (lf 6493947546356924235790) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 2214797321) (lf 12080734260) (lf 2214797321) (lf 2214797321)) (node (lf 1482805) (lf 123157785346106) (lf 1482805) (lf 1482805)) (node (lf 8120967253) (lf 1026919678603984948) (lf 8120967253) (lf 8120967253)) (node (lf 140754200461496) (lf 8707655920994969059354) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 122608365592719) (lf 963877533915988008) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570860061) (lf 6862900447727854010392) (lf 68723570860061) (lf 68723570860061)) (node (lf 15369789603) (lf 78074452492296) (lf 15369789603) (lf 15369789603)) (node (lf 70927023808609) (lf 9445804910420125663264) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 4630618117) (lf 3473717) (lf 130857722298476) (lf 4630618117)) (node (lf 11745435815) (lf 123158389456992) (lf 11745435815) (lf 11745435815)) (node (lf 141300197695649) (lf 1035937875927810076) (lf 141300197695649) (lf 141300197695649)) (node (lf 7449976939) (lf 90169349013516) (lf 7449976939) (lf 7449976939))) (node (node (lf 86871016292486) (lf 3162479) (lf 130857722298476) (lf 86871016292486)) (node (lf 1062952877965025444) (lf 139648580960286) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 647183) (lf 9150593959243499175976) (lf 647183) (lf 647183)) (node (lf 70926084153393) (lf 107761669537806) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 102815008792731) (lf 15436177510) (lf 102815008792731) (lf 102815008792731)) (node (lf 1396149973103722518) (lf 139650862661696) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1126021967331868826) (lf 9298276011418640646208) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16846250171) (lf 90170691190816) (lf 16846250171) (lf 16846250171))) (node (node (lf 53330676293661) (lf 1008900883859898412) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100906021037) (lf 774702706307989528) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108474425541) (lf 90169080578056) (lf 128108474425541) (lf 128108474425541)) (node (lf 141304359002337) (lf 8781442902787499622436) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 319495) (lf 3522881) (lf 8707863098672456384560) (lf 319495)) (node (lf 89464347790445215167578120) (lf 136352529055856) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 125907840344261) (lf 1026906484464451612) (lf 125907840344261) (lf 125907840344261)) (node (lf 13429734148749317144620) (lf 7231916387398939181068) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10537345157) (lf 3252619) (lf 10537345157) (lf 10537345157)) (node (lf 131403384938639) (lf 95669054717996) (lf 131403384938639) (lf 131403384938639)) (node (lf 15034097864) (lf 7896044227642150830124) (lf 15034097864) (lf 15034097864)) (node (lf 2056403) (lf 8707745986390446866446) (lf 2056403) (lf 2056403))) (node (node (lf 88521223397517) (lf 756690508633669660) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120639529) (lf 123159664394326) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862871) (lf 8486511197877514797142) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224719037) (lf 7231916398394055458848) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 123708011454617) (lf 1026927929504596020) (lf 123708011454617) (lf 123708011454617)) (node (lf 9298010295745849426076) (lf 963853890657894424) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9003074085041039229092) (lf 103363220307976) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3252619) (lf 140748495257636) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92919001325701) (lf 3244363) (lf 127556503011396) (lf 92919001325701)) (node (lf 101716705222793) (lf 126454038577176) (lf 101716705222793) (lf 101716705222793)) (node (lf 128107132035209) (lf 774706004842872862) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129856897071) (lf 9445669791436188024844) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5838675991) (lf 3383707) (lf 5838675991) (lf 5838675991)) (node (lf 62126769446957) (lf 105564793733166) (lf 62126769446957) (lf 62126769446957)) (node (lf 16443416773) (lf 9371900847131911159852) (lf 16443416773) (lf 16443416773)) (node (lf 16712114389) (lf 8560027925209495666714) (lf 16712114389) (lf 16712114389))) (node (node (lf 52228882915343) (lf 107212853608476) (lf 52228882915343) (lf 52228882915343)) (node (lf 1414197357364863002) (lf 15435956326) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 8657838113) (lf 9372063007504822370404) (lf 8657838113) (lf 8657838113)) (node (lf 141304358887647) (lf 114359947362336) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 29140078370853) (lf 1035935129564659776) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325103) (lf 900812294920142876) (lf 12819325103) (lf 12819325103)) (node (lf 130857454854310) (lf 8560289124092278980616) (lf 130857454854310) (lf 130857454854310)) (node (lf 3162383) (lf 114361826410556) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204363) (lf 3457321) (lf 1818718) (lf 1204363)) (node (lf 6641602578041397330052) (lf 1135023663659057236) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691421857) (lf 900822190524940316) (lf 106115691421857) (lf 106115691421857)) (node (lf 136904835915945) (lf 6493974566855176880140) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 774704907278172292) (lf 3457381) (lf 8707908152260916215888) (lf 774704907278172292)) (node (lf 59927477723149) (lf 139648446742556) (lf 59927477723149) (lf 59927477723149)) (node (lf 14027432133) (lf 1035937876733116456) (lf 14027432133) (lf 14027432133)) (node (lf 62129856913489) (lf 87970459942926) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805780617) (lf 12886040640) (lf 10805780617) (lf 10805780617)) (node (lf 1387172460663054372) (lf 136351925076026) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 1549304248956272724) (lf 9298023806540972556346) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8523849851) (lf 107762474844186) (lf 8523849851) (lf 8523849851))) (node (node (lf 8191210140627843104910) (lf 92368305782824) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723839311901) (lf 9371657641756916432920) (lf 68723839311901) (lf 68723839311901)) (node (lf 8634112179769926238370) (lf 84671522357256) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023611969) (lf 114360215797796) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 11074084997) (lf 3424567) (lf 107763951239216) (lf 11074084997)) (node (lf 15503515811) (lf 1144037459983581280) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595545760) (lf 8412670146501176623132) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906726115) (lf 9445471633052583362572) (lf 15906726115) (lf 15906726115))) (node (node (lf 1204243) (lf 3309935) (lf 8781695136252470034526) (lf 1204243)) (node (lf 8707709976289488437388) (lf 102265856147496) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 9150611973642008690728) (lf 1712209) (lf 1712209)) (node (lf 111225898279995991999184944) (lf 129751902421006) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 6862900449933387776138) (lf 16644137080) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564839) (lf 15436677222) (lf 1564839) (lf 1564839)) (node (lf 53332690001951) (lf 1117010368754810966) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889607277) (lf 8560027928508030550048) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 10625756967207516225564) (lf 107213927350316) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139101174472885) (lf 7896071238244798824472) (lf 139101174472885) (lf 139101174472885)) (node (lf 125909316706469) (lf 103363220307976) (lf 125909316706469) (lf 125909316706469)) (node (lf 141304358772929) (lf 8707709969688055742500) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 10134610055) (lf 3227973) (lf 8781713125362212110384) (lf 10134610055)) (node (lf 97318121824421) (lf 1135043458626453624) (lf 97318121824421) (lf 97318121824421)) (node (lf 125907571875973) (lf 1035913683719208988) (lf 125907571875973) (lf 125907571875973)) (node (lf 130307900350637) (lf 8707655913298387664908) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 14295441541) (lf 3449251) (lf 14295441541) (lf 14295441541)) (node (lf 1071953480082833550) (lf 13423181868) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14430150867) (lf 9150449846254446313516) (lf 14430150867) (lf 14430150867)) (node (lf 8389599349) (lf 129751902421006) (lf 8389599349) (lf 8389599349))) (node (node (lf 103914386186381) (lf 837755301926486044) (lf 103914386186381) (lf 103914386186381)) (node (lf 12416622761) (lf 138552827412566) (lf 12416622761) (lf 12416622761)) (node (lf 1144037465621479638) (lf 1026938370301657174) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9445872513900345131196) (lf 8560081971703559094304) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1008911880453079196) (lf 1135014320561684532) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362592303) (lf 9371954879332323426328) (lf 4362592303) (lf 4362592303)) (node (lf 9003074085041038983332) (lf 8707745983091911983112) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178761) (lf 9445795905419894161444) (lf 3178761) (lf 3178761)))) (node (node (node (lf 900803497552822404) (lf 3244369) (lf 8560289157077627813956) (lf 900803497552822404)) (node (lf 6789194545579406164104) (lf 139648178307096) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 127556839309448) (lf 9298194927933650157598) (lf 127556839309448) (lf 127556839309448)) (node (lf 110621361578709332567834702) (lf 130851279847436) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10671562903) (lf 3539327) (lf 10671562903) (lf 10671562903)) (node (lf 11216124835161333678124) (lf 138550143057966) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 778327) (lf 9150593961442522431532) (lf 778327) (lf 778327)) (node (lf 16980549813) (lf 103364428267546) (lf 16980549813) (lf 16980549813))) (node (node (lf 105014166282395) (lf 878294296917508126) (lf 105014166282395) (lf 105014166282395)) (node (lf 137451705696443) (lf 16912449648) (lf 137451705696443) (lf 137451705696443)) (node (lf 141302345490593) (lf 1144052852273938544) (lf 141302345490593) (lf 141302345490593)) (node (lf 140203773386943) (lf 9445669802431304302624) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88255274378863047984037892) (lf 1135014321366990912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 9150341751067296202780) (lf 17114325167) (lf 17114325167)) (node (lf 66527500755045) (lf 9445795890026731372552) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293455) (lf 129754989428796) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 286727) (lf 3375389) (lf 122058944790596) (lf 286727)) (node (lf 99517413499043) (lf 125357748936804) (lf 99517413499043) (lf 99517413499043)) (node (lf 70922862567473) (lf 7822194192156302082076) (lf 70922862567473) (lf 70922862567473)) (node (lf 66528037642341) (lf 8559928838321111941132) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 106507) (lf 3227993) (lf 9445777908613570691140) (lf 106507)) (node (lf 8560118009301034107016) (lf 102265050841116) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1486246157188972554) (lf 774711502401011752) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 140203773452463) (lf 9445732841830971326476) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671546503) (lf 10604339230) (lf 10671546503) (lf 10671546503)) (node (lf 106114751766697) (lf 126455917625396) (lf 106114751766697) (lf 106114751766697)) (node (lf 14899929238) (lf 9372062976718496792620) (lf 14899929238) (lf 14899929238)) (node (lf 2039929) (lf 129752707727386) (lf 2039929) (lf 2039929))) (node (node (lf 122608365609119) (lf 1144021518340046878) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738222026805) (lf 5829873772398985314328) (lf 35738222026805) (lf 35738222026805)) (node (lf 1153045214564843680) (lf 6493884492663606050824) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1148555359906676926) (lf 140748226822176) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1597603) (lf 3211569) (lf 127558247841886) (lf 1597603)) (node (lf 8412526040113757855876) (lf 117660831318102) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557171377) (lf 9150422815860589019164) (lf 106115557171377) (lf 106115557171377)) (node (lf 136904835670185) (lf 8707583855704349605900) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1171471) (lf 3228009) (lf 127558247841886) (lf 1171471)) (node (lf 130304812916909) (lf 13423067166) (lf 130304812916909) (lf 130304812916909)) (node (lf 15906480269) (lf 8486457129393218813992) (lf 15906480269) (lf 15906480269)) (node (lf 70926084186217) (lf 8707583856803861233678) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1269787) (lf 14228676692) (lf 1269787) (lf 1269787)) (node (lf 134702859460773) (lf 117660629778496) (lf 134702859460773) (lf 134702859460773)) (node (lf 8255168603) (lf 9298194943326812946490) (lf 8255168603) (lf 8255168603)) (node (lf 17114833147) (lf 122056126218266) (lf 17114833147) (lf 17114833147))) (node (node (lf 35736342749213) (lf 1144021519011135528) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557187765) (lf 8412471985918548705304) (lf 106115557187765) (lf 106115557187765)) (node (lf 57731139018789) (lf 6936696422425988169736) (lf 57731139018789) (lf 57731139018789)) (node (lf 70926889525313) (lf 130852890460196) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1351813) (lf 3440955) (lf 114361021104176) (lf 1351813)) (node (lf 1384489) (lf 1135032463510175844) (lf 1384489) (lf 1384489)) (node (lf 1728707) (lf 963856089681149980) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 1146892) (lf 1941613) (lf 1941613))) (node (node (lf 14161240211) (lf 3457393) (lf 8781713156148537688168) (lf 14161240211)) (node (lf 11142328850567662002214) (lf 123156577386536) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1513271053890756686) (lf 1116985074618597416) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 958563) (lf 8191147080333092323342) (lf 958563) (lf 958563))) (node (node (lf 1286173) (lf 17047249022) (lf 1286173) (lf 1286173)) (node (lf 4362543157) (lf 117661971955796) (lf 4362543157) (lf 4362543157)) (node (lf 105784551419033653416149022) (lf 126457259884646) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 14020102025499227553852) (lf 114359947362336) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 123705863954589) (lf 963877534318641198) (lf 123705863954589) (lf 123705863954589)) (node (lf 139100905971885) (lf 1035937875659374616) (lf 139100905971885) (lf 139100905971885)) (node (lf 134705812644005) (lf 127552476479496) (lf 134705812644005) (lf 134705812644005)) (node (lf 1157564759124410592) (lf 114360215797796) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 1188963496369373188) (lf 3211591) (lf 129754989428796) (lf 1188963496369373188)) (node (lf 128104447402121) (lf 92369177608216) (lf 128104447402121) (lf 128104447402121)) (node (lf 179227241136206) (lf 1144000075715706908) (lf 179227241136206) (lf 179227241136206)) (node (lf 1135037413930598572) (lf 107761535320076) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 954848893111255172) (lf 3375485) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 26941189365801) (lf 126455380754476) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569875) (lf 1026930677746794540) (lf 14698569875) (lf 14698569875)) (node (lf 8389566549) (lf 9445804900524521013262) (lf 8389566549) (lf 8389566549))) (node (node (lf 846764701413228684) (lf 954870333855924252) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16711688377) (lf 136354475212896) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 9298194964217533874272) (lf 1843297) (lf 1843297)) (node (lf 2089087) (lf 8707709967489032486944) (lf 2089087) (lf 2089087))) (node (node (lf 15235063971) (lf 107214866874426) (lf 15235063971) (lf 15235063971)) (node (lf 8523341883) (lf 8264852999531353325596) (lf 8523341883) (lf 8523341883)) (node (lf 13208364209916567371814) (lf 8707800026287440527368) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3326217) (lf 1441840) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204357) (lf 3211553) (lf 140750642741316) (lf 1204357)) (node (lf 95119098552453) (lf 138551888470140) (lf 95119098552453) (lf 95119098552453)) (node (lf 96716463925156082222497824) (lf 9150359765465805717532) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 13282160193960349040680) (lf 7674539165976971395084) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1171595) (lf 3244383) (lf 122059750096976) (lf 1171595)) (node (lf 59926672416805) (lf 117658213859356) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679499) (lf 7822257249148155150376) (lf 1679499) (lf 1679499)) (node (lf 139654017630382) (lf 8781713105571002810380) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1253401) (lf 11543863340) (lf 1253401) (lf 1253401)) (node (lf 105564995961004) (lf 139650057355316) (lf 105564995961004) (lf 105564995961004)) (node (lf 8120967255) (lf 837768494254080052) (lf 8120967255) (lf 8120967255)) (node (lf 141303956185273) (lf 96767358402586) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 122606218076303) (lf 878300894658461736) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570860085) (lf 702645112269930520) (lf 68723570860085) (lf 68723570860085)) (node (lf 6778806307) (lf 8707493781512778776584) (lf 6778806307) (lf 6778806307)) (node (lf 70927023841377) (lf 9445777888822361391136) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 2483101701) (lf 3375413) (lf 129757942218856) (lf 2483101701)) (node (lf 6912548903) (lf 1144031966183538774) (lf 6912548903) (lf 6912548903)) (node (lf 141300197728417) (lf 9298023790048298139676) (lf 141300197728417) (lf 141300197728417)) (node (lf 1117020816129196200) (lf 6493992581253686394892) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 9961593105864873598986) (lf 3244397) (lf 129757942218856) (lf 9961593105864873598986)) (node (lf 130303739076749) (lf 10604118046) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465167) (lf 8486466136592473571368) (lf 5436465167) (lf 5436465167)) (node (lf 70926084186161) (lf 8707601871202370748430) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 85232590831888008332066826) (lf 15033983072) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 516153) (lf 12885819456) (lf 516153) (lf 516153)) (node (lf 14967070875) (lf 9150620994035402981440) (lf 14967070875) (lf 14967070875)) (node (lf 17114816747) (lf 140747824168986) (lf 17114816747) (lf 17114816747))) (node (node (lf 53330676293663) (lf 878304193461829676) (lf 53330676293663) (lf 53330676293663)) (node (lf 103916399665325) (lf 7895981166252251250712) (lf 103916399665325) (lf 103916399665325)) (node (lf 107598678076773038304280612) (lf 90169080578056) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70926620958785) (lf 96768029491236) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 129754184122416) (lf 1006706695)) (node (lf 57727112224777) (lf 1135033563021803622) (lf 57727112224777) (lf 57727112224777)) (node (lf 178126521409540) (lf 9298167905236374257692) (lf 178126521409540) (lf 178126521409540)) (node (lf 68727060930605) (lf 130851279847436) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12147990675) (lf 3391859) (lf 12147990675) (lf 12147990675)) (node (lf 105015240155279) (lf 136350717116456) (lf 105015240155279) (lf 105015240155279)) (node (lf 123159329734856) (lf 9297969755648862617644) (lf 123159329734856) (lf 123159329734856)) (node (lf 2007267) (lf 107761669537806) (lf 2007267) (lf 2007267))) (node (node (lf 33537319477261) (lf 1035935126880305176) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362543129) (lf 136353669906516) (lf 4362543129) (lf 4362543129)) (node (lf 123710025195735) (lf 9150548947436481200212) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224768189) (lf 129753110380576) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 106113677893785) (lf 878304193998700596) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808194401697964) (lf 9150539907251877609496) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 130307497435301) (lf 7231916385199915925512) (lf 130307497435301) (lf 130307497435301)) (node (lf 1157563659344150720) (lf 127554355527716) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1188972293469052932) (lf 3342663) (lf 8707800059272789360708) (lf 1188972293469052932)) (node (lf 101716168319113) (lf 116558433779736) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035269) (lf 7822176178857304195102) (lf 128107132035269) (lf 128107132035269)) (node (lf 1135037413527748780) (lf 8560226075896518934540) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 954862087519273092) (lf 3473789) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 62126769446959) (lf 139649520484396) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852433477) (lf 8265096202707324796972) (lf 7852433477) (lf 7852433477)) (node (lf 7852433461) (lf 8781370839695903424538) (lf 7852433461) (lf 7852433461))) (node (node (lf 18144022421519) (lf 1008913529384468508) (lf 18144022421519) (lf 18144022421519)) (node (lf 9150449853405299277976) (lf 15301738596) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332689952801) (lf 9371981942711529554020) (lf 53332689952801) (lf 53332689952801)) (node (lf 14093889002892771967038) (lf 8560172043696106668064) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 55528088969251) (lf 963877535526600768) (lf 55528088969251) (lf 55528088969251)) (node (lf 12953575599) (lf 9371657643955939688476) (lf 12953575599) (lf 12953575599)) (node (lf 130857454854370) (lf 129751499767816) (lf 130857454854370) (lf 130857454854370)) (node (lf 3260685) (lf 130853695766576) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1204359) (lf 3375401) (lf 129756331606096) (lf 1204359)) (node (lf 99517413499013) (lf 116561319690324) (lf 99517413499013) (lf 99517413499013)) (node (lf 96718788228421268019740704) (lf 900815593455075356) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 128108608659657) (lf 9445426597056309575692) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1206988890263601156) (lf 3514795) (lf 8560289163674697580624) (lf 1206988890263601156)) (node (lf 33538124849165) (lf 10469900316) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794187) (lf 8412580081105698816040) (lf 1794187) (lf 1794187)) (node (lf 62129856946257) (lf 7231817309306648477710) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10805780631) (lf 13087703092) (lf 10805780631) (lf 10805780631)) (node (lf 1387141674337476644) (lf 125356808634426) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 6510256153) (lf 1116991671688364084) (lf 6510256153) (lf 6510256153)) (node (lf 136905574121656) (lf 8781442897289941483546) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 7010483411371519295630) (lf 1008898684836642856) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738221977645) (lf 7084261376612771282968) (lf 35738221977645) (lf 35738221977645)) (node (lf 15772475619) (lf 8559928836122088685576) (lf 15772475619) (lf 15772475619)) (node (lf 70927023808577) (lf 96768029491236) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4630814725) (lf 3522869) (lf 140753327095916) (lf 4630814725)) (node (lf 11342766215) (lf 1117015862219309152) (lf 11342766215) (lf 11342766215)) (node (lf 141300197630113) (lf 109961632677916) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449960547) (lf 8191093036038052151308) (lf 7449960547) (lf 7449960547))) (node (node (lf 95667109314694) (lf 3211631) (lf 140753327095916) (lf 95667109314694)) (node (lf 1062946280693858444) (lf 94569274638376) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449862223) (lf 9298167911833444024360) (lf 7449862223) (lf 7449862223)) (node (lf 62129454063665) (lf 114358739402766) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 120407194837147) (lf 15436636262) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564857) (lf 14362935382) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 9372062987713613070400) (lf 1826911) (lf 1826911)) (node (lf 16846119099) (lf 6493992592248802672672) (lf 16846119099) (lf 16846119099))) (node (node (lf 53330676293657) (lf 1008913530458210348) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100906021021) (lf 9150359763266782461976) (lf 139100906021021) (lf 139100906021021)) (node (lf 128108474425509) (lf 8191093033839028895752) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304359002305) (lf 7231970443788607258660) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 8781650074967428808752) (lf 9597689991)) (node (lf 89464347826474012186542088) (lf 138551552344176) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 112713432342661) (lf 9150611967044938924060) (lf 112713432342661) (lf 112713432342661)) (node (lf 13429788193594314407980) (lf 96766418878476) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 12147990681) (lf 3375481) (lf 12147990681) (lf 12147990681)) (node (lf 131404458745999) (lf 98967589650476) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839167571) (lf 9150422824656682041388) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 9445615749340171108366) (lf 1859795) (lf 1859795))) (node (node (lf 103914654638235) (lf 878294296783290396) (lf 103914654638235) (lf 103914654638235)) (node (lf 8120639513) (lf 126458199326806) (lf 8120639513) (lf 8120639513)) (node (lf 123710025162911) (lf 1008923971792142422) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224653501) (lf 7674638256163890004000) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 864779649745649816) (lf 1035935128759353396) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9298023808193998979228) (lf 9150548914451132366872) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8707908163813707907236) (lf 8191201120230085984264) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3318163) (lf 8560289139485441769508) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110511187370117) (lf 3342667) (lf 129755526299716) (lf 110511187370117)) (node (lf 128105521225897) (lf 10201464856) (lf 128105521225897) (lf 128105521225897)) (node (lf 127557309112516) (lf 9150359766565317345310) (lf 127557309112516) (lf 127557309112516)) (node (lf 69826572574767) (lf 122055186694156) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 2080563219) (lf 3408255) (lf 2080563219) (lf 2080563219)) (node (lf 62126769446953) (lf 13423198254) (lf 62126769446953) (lf 62126769446953)) (node (lf 134154714497220) (lf 963864885774172204) (lf 134154714497220) (lf 134154714497220)) (node (lf 16712114357) (lf 8707601877799440515098) (lf 16712114357) (lf 16712114357))) (node (node (lf 86441664369572614550798358) (lf 1116978478823964700) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 105016045559963) (lf 136354877866086) (lf 105016045559963) (lf 105016045559963)) (node (lf 70925010214945) (lf 1117019159479058534) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304358887615) (lf 8560226086891635212320) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 55528357437477) (lf 107215269527616) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325087) (lf 8412471988117571960860) (lf 12819325087) (lf 12819325087)) (node (lf 130857387704486) (lf 8707863076682223829000) (lf 130857387704486) (lf 130857387704486)) (node (lf 3211535) (lf 1540156) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335435) (lf 3359023) (lf 1900648) (lf 1335435)) (node (lf 8412526040113757855906) (lf 1135023667417153620) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197744829) (lf 7822257242551085383708) (lf 141300197744829) (lf 141300197744829)) (node (lf 128108608430249) (lf 7674566187574735667212) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 918820095354028164) (lf 3539301) (lf 8781695128555888640080) (lf 918820095354028164)) (node (lf 103915728511141) (lf 92369580261406) (lf 103915728511141) (lf 103915728511141)) (node (lf 15906513101) (lf 109962437984296) (lf 15906513101) (lf 15906513101)) (node (lf 62129856913457) (lf 6936696425724523053070) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12416458905) (lf 13087801408) (lf 12416458905) (lf 12416458905)) (node (lf 103916265447589) (lf 138550948364346) (lf 103916265447589) (lf 103916265447589)) (node (lf 1549291054145634328) (lf 8486457139288823463994) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8389615707) (lf 8191237158922709663770) (lf 8389615707) (lf 8389615707))) (node (node (lf 8191210140627843072142) (lf 107213658914856) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570810925) (lf 900812294651707416) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876069) (lf 9445426594857286320136) (lf 1876069) (lf 1876069)) (node (lf 70926889590897) (lf 1343524) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 13221568645) (lf 3522871) (lf 8191237171017337569328) (lf 13221568645)) (node (lf 11745419399) (lf 1144037463741677664) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595480224) (lf 954848890426392604) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16846266603) (lf 96766418878476) (lf 16846266603) (lf 16846266603))) (node (node (lf 1234031379621265427) (lf 3342703) (lf 9445777922907221852254) (lf 1234031379621265427)) (node (lf 1433647) (lf 105564391079976) (lf 1433647) (lf 1433647)) (node (lf 1513271053890756686) (lf 1035920280788975656) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 111225344864161882050265136) (lf 130851414065166) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 8043492070650799079562) (lf 16644595832) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564823) (lf 1638512) (lf 1564823) (lf 1564823)) (node (lf 69825498701855) (lf 1144031966519083094) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889492541) (lf 8781388857392947822624) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10625756967207516225560) (lf 1116999921515298860) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115557073053) (lf 8265006119719660945432) (lf 106115557073053) (lf 106115557073053)) (node (lf 134706081112293) (lf 107761266884616) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304224751841) (lf 107763145932836) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 9445795912016963928112) (lf 11208351879)) (node (lf 92919941079177) (lf 1144050654123114616) (lf 92919941079177) (lf 92919941079177)) (node (lf 7822338331541218279556) (lf 9150620974244193681436) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 139104127639725) (lf 7231970430594467725324) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14295670937) (lf 3473785) (lf 14295670937) (lf 14295670937)) (node (lf 1071961176731410574) (lf 116559775957036) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14698586323) (lf 9298023798844391161900) (lf 14698586323) (lf 14698586323)) (node (lf 8121131109) (lf 130851414065166) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805813389) (lf 878304192388087836) (lf 10805813389) (lf 10805813389)) (node (lf 12416622745) (lf 139652339056726) (lf 12416622745) (lf 12416622745)) (node (lf 1008928926708973726) (lf 1035945569556414550) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 1153060609606975676) (lf 8707655924293503942688) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1008911880453079192) (lf 1144021519816441908) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4362592287) (lf 8486529178191163850776) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 8781532959386884407304) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 9445804912619148918820) (lf 3211529) (lf 3211529)))) (node (node (node (lf 900812293645844612) (lf 3260753) (lf 8707863109667572662340) (lf 900812293645844612)) (node (lf 8560118009301034123428) (lf 86871887822876) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 127557309112456) (lf 1134993975838375966) (lf 127557309112456) (lf 127557309112456)) (node (lf 110620845065368920025317422) (lf 140746884644876) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10268893319) (lf 10201686040) (lf 10268893319) (lf 10268893319)) (node (lf 11216124835161333661736) (lf 102266661453876) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 712727) (lf 9150620983040286703660) (lf 712727) (lf 712727)) (node (lf 16443547861) (lf 107762474844186) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606352326811) (lf 109961767116830) (lf 122606352326811) (lf 122606352326811)) (node (lf 1126004373065261210) (lf 17046683760) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 141302345375905) (lf 9372081032898448162936) (lf 141302345375905) (lf 141302345375905)) (node (lf 1153061709118554334) (lf 122056528871456) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 88255274414894044026257412) (lf 1144019867797536832) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325151) (lf 9297915703657241051164) (lf 17114325151) (lf 17114325151)) (node (lf 57731273498665) (lf 9445804897225986129928) (lf 57731273498665) (lf 57731273498665)) (node (lf 3326223) (lf 130854501072956) (lf 3326223) (lf 3326223)))))))
set_option maxRecDepth 524288 in
private def p39905 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b848678985a2ea0c6a0d7d1db1e2206bc4c289410f6a47624c2c1a3035e462c78891970f6a15e474a8984a32f3c444a08ff1208e465c49e51db835e068c8c591a1123947660d18588a08f0db48834f11a08e3c4424784d2a3af158476351d58122023c1f88109032d06be0d7891c9d8f068c048808f03323b1a8e9d1c91205411e788892d0ae6411a8e8c6f50e293c4678891cf8122473c0b58f0ea39f023c76249298a2624a2788cf11120d4726048808d23923c3a8e6c12b06e53c4678881a30122023c0cc8557239a24a448e83f10f8a065c49e80fd0a2623fa8e6c1a31e2246cc48e51cb8122023c8e3c33b066e065a8d9c091011e46ca788c1a3238e3fc43c88f1123162512788cf11120d471e3c48f1103460244046808f120e462c0cc8537128a1c748e383e10eda23fc47981b1069e23d4481884f02ce0e1420851c7928a1c7404881a3011e066429b808d01fa065c1ec83f71232471c3b6838b120623dc475884506e647260a48e56a38f024404780fd032e0f640cc8537128a46f438e876d109e471647a88f29e23100c0d18091011a05a41ef8f110f1246848c98167070a035c06c8915124a0d1c377831b22ea1042788cff10f4e24e2763c9071d2b02440478e951e2205ac7634e958122023c0b681711d29470e1b58712a38314a40ba812ea37f0cfc22051a7a34e025a8dec091011e03f406b8197122a0fdc1f88919219e24728ddc7f710b7239442d51b990ca22aa8dbc8af08a146d61fe82d8a3670fc4220833b032d46c601a91a9012946be313913ca35b137428251ab812e46a622791a78fe6213443151a587f60b648d1c341032d2f3e43488d50ff121568c589068ab7215442b88f0835f068c0488021003e003400a808f035e06642ad83ff032e2f3c49681b711fd06be48381af1259468648381ab11fd20ce46e8832908723d442151939206464c483519f923a24f43cb8944a33b08e42f9519b8b661b628ccc19d063543e62f486d894bf188c3894a5394a6297c3cc8a3694b31b543af49f987fa1a2a4f8c9f113f128ce51987ab0f2a296251ec253066a43e440b49ff8b8e088a4f8c9f113fd20de1fc8a3c8fb31f6441b5197923a1eb449c51958e4e1dfa8c9c1a712394646048808d003a003407380eb0792059a8c7c8f511ad46364a087a312392076464881ca31702440478559033128f60488733070527fe4ff87af1479462642988db91ba236a8c3c6f90ebd28ce5198793147927c63ca879713e145ee048917aa30b207446488de833b20c446c419983320cfc0ce518383761fac472880ea3031bf43af517f8fb221528becf291cf205247c0517b87da0dea8bcc6f322ee0ce438948cd8dee0d8438947db8fb6233436551778b2217ca8bac851106323ac41851738e661e0a41cc7db10720cd240dc8dd1035228647a88a0a2e31bc438948c79192231a207c84f081d45be1668342a2db1ccc36c516b9f2e3fb414d8e3ea2d30a747f0516787c645963908370a2c7228447a881685bf1c9c3c042dd85ba0cf416f5161976e14545d6515f83ca09123b2c17d02f20d0a3b0c7650d9a1d8264cc72d070132563798bd699271be43b189a18da617524cbc6fb0ec526464cb89a10a2a26422eec23d0b3217c22ebcc99192a142c64944438bae1b3c2ee443f88860cdc21f515d86d6456e37a8716a2b30cdc19e82829af734c46bc87911af5455e37f85d2a2ab1ef48a9c3f30f0545461b48284a29f010c871514d82be45228a5c0d922930234020809ea28f04940c38342a28b0d940e48124886710cc21183429153218430787d78fae22a28a1c08d055e129c02180a0915f22bc42ec8d510b9450619e843a8e330d9c38c42c985920cd441088dd107944fe0468045094a028289ec36b0e3127e652f8a370f3a27e289dc5a30d4e35c289cc6cd0daa13da89bc2a101410a1e11c85f485030a0419c828697af0dac38b4bcf81fa03ec2af849700512f365e68bcf17ae14245ed4cb586da1c62655c36d0e2d2f465e88cb3196a14246554bd197a232b42858ca497a3143c28a8ca2979b2f2c5e8850b17992f2e2878515179544d604780b6a26709042c885f0a2631bcc388512f80660a3404b882785f61fac4728826a1c70234871512d8b4600c4228512b812e1f563f687d510ba1142894c5a30ca9449e1ad843ca24b2bac572860715d1448e2d58450a24316ac01b8450a23f08f411d868aa23b00bc1278068a23718ec24d41ff806e11440ff911990c220564498814a22f14ac36c51158c7619a2889c05322230b0c882510f8a5e126a04bc087012d443601b910b849644260288068a20f1bc438a5105811202b2881c0190022440613c807ea1ff0d94220486591c6219287ec6990ca943ee19a882f21f323d441c50f787de0b8a87ac2bf061943ce02980aca1e309cc03f50ef893e1342870c3ff0e4e4382876c7e921d7238c3fa50e982360d0a401c8e31005439e40288e50fed439645888930fe1438e25080a0a1c315643da878281ab032406a8028842b08e41a14205840a085401450df87be06bc20b50dd8d0e436e12085f6858f19d411882c69983436c6bb86091981436e2fd85ff198d43662fd8d4aa1af08e42f850d58bf616342d750d38202140a868c27704ca0d0a867c347070e1042866c58d0bcd083e100820f00512eee1a3834f1775) (ReplayFast.packedGroup 6 0x43ce25a808921e54bc601f8460a3d702348f551dd87d647728f1c4e523c5297e1b58a5ea3d311148f451798c2a45e20a0c091028104f6048813c828702440a141458122051205dc08f01752eee1a88bba827f024409f44e9888e13a2051c08d0145029604680a4813b023404e445f888a117a2cec4490b391196222846488c711142314461888a118205ac08f0169028604680a0813f023404f4c958c463252448c8bb11214bbe1a1811f06460392976c85b0fbd4bae1368220a5d31c245bd40b3823a4a3c13a826323de02cc0eb52e785960d0a45ec89311794b962da85c50db14b8e222847f08c14b863b48680a5bf0b4c34540b3a3de023c21083050686017405952cf823a4b3a96ec43125a14b6e0238220815b014c04487df0fee219c0338069015602b423480f507d208b451e52d9806a0a6c2d5912aa5af02243ef87f700ce02ac087816903b14b4602c92d0a5ab10841688310a5a7177c31652cb810e4b2a968c05b06854b3e96780e6947b480c033835314794b3e00b807aa2c7458c12948af88a222bc32a52cd8a1a019a964c03525914b2e01692c88fcf21343f352c9812a1fce3f9884d1106130a963c29b1f31021613c80838106002c04252c580a2480a113c0512509087e1138011043d02de047805f05aa02da961c35d01c94b0626f8534a57f06241a152bd806a44aa95dc4b10966426295cd0db0c55497e13d8342907f0cd442b883e900b23944024811a4be2042791cf231ee94ade01180eaa56b0d8c21c52b38c6218bc2c885f6a5630afc12382f8a55f11e431652ad807a09cc11352ab888a127422f5295811e14bc0c79294a5533984953cf6302923c62952c2951c814a8e128806ca5431f7c3f5c8e50fd54a7e2bd84d2a53b0844140529b881a400294cc2951ff94a5e222804b08c149a60169268a41302449045295827e005c05a52939cee053479352918e621e0a947c057251b00ec03d528b8eee0b5c346528987ee0dfa943c7eb11ca1f7c942c11500cd4a0e0a391489dd73bac0a7814b1c213bae710814d1dd54a0636986430be61a4293fc4a109a549f659a8b290f2a2cc293dc6d10daa1d8c3e35279a43606e293bc40505f9229646e88a4905b2134416527586460872939c00b112d49c63e587630de21f32937c57d0eea1f2a936c26f024201ea935c70f068549a61289108919f233c36552678082056406180ec9e47052c791526589524042931c0190441225e00c821c9017225c405526182d202e292fc8bb0fc5497601a85a32255496e0248445093a119292cc40d165d495e08a806ca40f05b42b6811503751f8601a9207012d01be46a87e100db01bc000806ca4ab127423784cca4a70cfc21c525185fe493e3f088d5105146de89485a3236d4936222924ca28b03f48a2524d80921192925c1090a09492611a82daa433023c2af80b509ba4862923c057007201fa409c84d1025491632186410db1490e0c291fe8173023c05c5241880a06f291fc22306460d0a91ec10f01cd47fe2be91fea47700f4091826f010948e636786d30ec548de3ba868ca46b1cb41be523388921b62918c365087148be2d18450a45b04841a1522b89424532914c57f09a5489e08e807ca44b047c1a152238af2134a910c84d0fe5487e02b9134a43b1dc4346521b9176204241ec83d0669486602e8504a42f158490ac5630a561412909c573099148462bb84c8a4170234905520f888a129402285c908c14836047920b80ae02d2904c0c30a5e04fa903c7f3109a220c2645205805a025a454c8a908a1480e0168068a40315cc7b551ff8eea15828fec03f010147ee3a787550db147e6126912ea3eb47d404b51f7884a10d41a151f5a1ca195a8f9c5731efd20ae449882aa3e347c48f98569215947ce84a91f18ad615c484751ef8302060c1a151ed845e4332458c893116147ae25280a4a3d3012c23151e786d204928f2c4950abd478e0828502a2e70fe48b951e1875e0cb41bd8047040e030c01451df86d60a128eec71d0f1a19dc3b551db80ce1fd63fa88e30fb9476619d8337034146368c6893ca3af013c8eac09723a71fac47287df00cd21de43b8486a39f00d426091cb889e472642d887aa37b00d48d9c097234b13048d0c7f3109a220a8cfc3f706f5465e1f9843aa31f0ee40724f11812e3b1e3f68069135b23543f0495d8d9a1c524acc9ad12ba0e4c4ac49ad872a0e8c4d64e9585b2090434449f1801a00541b2836300f506be788894123a606bc0d183c3087e27c40d781a30f6e24a476349f19e2225048e781af03461f0c8d989069253125c2b091d50ab906be78881af128123ce8c788f291ff1fdc456c8e5115906be0d781a31d2a472c49489f103460244047849703321574084819707ee0f6429b892d123a251448c81b5036e1c9448188ff0eda23f48bf91bc93e31e2488389f092533c444a091971d2a02440d1808f0332155c8e581af233e3fc43df893d125223fa8cfc789220e467a8cbc1af128a3a540d18091011e03f40cb83f712321c94788894107b2066429b91970eda23cc8e488f51206213c8de51978f12411c8cf518b8122023c8d24e95835e3a5448e8ff11e2225143cb91a1127a411c4a04e95835e125c8eb891d23421e2478881a301220234483919312820f7c0b383b70f7e036406b8385123224f4492891506a2)) (q (ReplayFast.packedGroup 6 0x7aaa2ec053096a02aa243c869090d48f6018844f00ce13ac91e545b90b61142a2cc56d02e212e402984fd0a8e2254a2bc7ff27e1515610c832ca7a711cc9e95453a4160fec90f5451832a482aa27c2c3015d4fae0a193eb027d444625d9110a89b0d2c385473386820b6a1fcc73307f21e02a25c3f7028551264458742a88f0aa40505445910e21aaa21c59b03d5510640881baa87f14cc298943d8b72172c36c543b8a1211a2a1cc4b502d64be2a1bc23d0b3207aaa1ac5ab21f950be02b941d11ea50baa19c189031a23d4a18c343285f0484947542d8212141a87ec63521f9497e133925ea83f015ca0f9426a8570524294816d0a8e2234447880510d204bc0028468a83b02d4a0e91348fab1f5404d542985aa0b5c1a1542780ae4c1aa12c50d0375508e0c99421832a0d0aa0fc0b5226a048408c941d87f64b9a272c4e50a09506e0618142a83350541135337844e014425884fd266d505e24d81430e6a0df2a0ac7df0fd64c0aa09c20b0051504619b819aa81f05b4a06c529025d502e02f8342a7d3128c9f454098096122c299853126261192987c4b3261d4afe0c692bea80f0a8c10f5405a776126aa01c22f22c647b2a00d1370ac94ffe0279286a7fb13cc98953fb82424b429fcc01904454fde9508226a7eb486c3fd53f38fba43ac9f8c4b902e202aa9f7c053096a05ac0a480ab21da02529f6c63b221f024488753eb87ee48d29f4c5cf27094f9e1279108a7cb0d7c09253e3822a4c229f0c0350b464f7e3ea8094a7bb00e404f53db894e45329ecc4a7055e010c05253d7894e0aa405153d5851a025a9d1c6f727454f4e25185c125e14efe9df90f2a65f00f499753d189fa4f029e7c4fd279b178469c53cb897205d4057470381ca1c0c07353c9830a48329e3c0b7278b47bc90653c386ba0cb29e0c4b30bc2119a895c035051a169c89553bf8fee4ef63f58096a77718fc31e86d8a7730394073870306594ede08e9306a76b11ac15f85df0d154ece01f85cf054609ac110801926b94ec627e8468a75f007407353ad888a128c24d536189664d829d5c4b924394ea61238068a74f012423053a5a6621fd4032537f89724dfa9d1c3610e294e8606284e8a73f008c110539d851a092c9c0d38125894d9e2358bcf21e503be9b3806681d303bc00780e8a7370a341259399a40a4a8490153978a621b629cad2a1012d4e4e95d82d3016e060c0c091ef272343442188310a71f228c44485aea71b05ec991538b854609b49c4c0470442008c073538787ea48d299dc04926754e1631d82a30cd14e0e146910d27034a849025363a6c648129bfc17501554df687690f2a6f71fac04d537980ae070c0c1818126ef23d403d52f785464bda9bac7f70fd602629b9c2a9227d4dc602585cf08c94dbe3e787cd26db1c9c3c3519b87f21ccc3c345bf8b7e466a9b5c5af1077226c41d5369816a01741a1533189764cc29b3d2ed089d4bde01e826b061a4b5418982cd25ee43a609190e883e307c43e853618b4e4d829b2c5a708a14d8e01a92c503ee11429b0c4510bc221649afc86508d54d7608e807aa6b7170c33453598a8e4d5e448886aa6ab1bec3af535390ca1f729a8c04305420272997c27300f547fe8ff8775265d4d3e3ba855ca69b1cdc944534b86864d26081810700514d1e87580aaa68b12948a6534389d6113a9a0c01700f94cfe22f933d8dfe175299dc4eb08c94ce69768450a66f1f744328468a66b4b4403d5333894a011404f5331809e4442997c4950d114cb615d8312a6571e1c3e445b783ce16da994c43703ad4c9e21b81dea64b1824034532382a64c12990c6d50a094c7e13c831088db13e4236531d859e0df298dc15325dd4c6627986d8a62f10dc1885315909223f28d8c15323614c4e2de85d10db1185630a85910ba94c4608d88f4a5df011c977530f8bc211aa986c67f261722f44365307807a4c1a984c04f00cd4c1e135807aa60b030c09f52dd88424b72981c02d01294a3608e928ca6030b4c89a52ff806a113a97ed0d106214bee27e88eaa5f3013c05552f7a5ba01ea97ac2952409489608b9224a59717b431545b78b6e17a42ce52bb85a602e290ec04f220947062ad8744a363030c0734131800a04c28a3c0970002441289bc73307f20df286cc2c321e5433e0ba88bb000a02aa5e5c02301c928f631a82c30d0123d61318275068523ae029846891d3013c3f490eb220923960168a3c91c703f48a348dd8202489246ac4a92595234e25484c291a30a4c95248cf810e46c2464c643243922ee04591c0916b023489b48a78a362f2a098c08b026122762fe90d8825f022c09740af811202ba054c089015102ae04480aa910b0f6c8674095810e025204cc0870131026e043809a90af12a495d484990ae2122404c85710111b2e46e86ca907b237441e484d91ba22123ffc84d0ffd2006472880080132394004489b91922272449c8eb119d222e47588e8911323ac44d484591d6211205fc8f5017d207e47a881e86b3224c1ac484b9126212a443c8bb111121d646a88a690e72354443486991aa21a23e9c8e30fa51f4647187d090e3238c45a484191c6222a365c8d10d9520ee46986ca890f21d4243480190e6121a3e9c871090d0d664208358866b20ec19a40bf900202fa004c7d300111f463e88008a5e7055404f848b027d) (q (ReplayFast.packedGroup 6 0xc422755d98ae21302aebc47325e123ae43290eb00a623ac055953f89f254faaeac04f2a3e07dc90155d380a211aaae8c24b00d1573e14a8096ab9b02d40ef805d00be47daae5c1090a0557262e18666ab8f031c27455c58eae199aae1c42704d20c4aae0c4a127b956fe01695a2ab7b129422f55bb829a433aadcc04508c956de0288066a56f12cc2344cfd808e4adc1124cef99fa146467755b580624f8aad9c3f32b5556c612994cf063956be1be8142a34b469404a55ad82925452ad5c365087956a60808504ab4f0cfc19b8124ab4b222446c4a8f95322a342858a8eab47013c25794afa95e019a9fcc00b27f1568625686a509854756027802d23a9567e54c85151521567623594990985566e0b480baab3312a4acbc5730981565602380eb2b27008c11155918ade1302ac7d3f900f551ae01d946b00f556361c48b00ab1713e4ac4c4b511d5561e25784c0ab0b091c0365583852e026aac0c6fb0eb555fe2ac957d87fe1e1206ec0dd019a00a2abdc503114d55e6989955380961192650d5531942180464e5577854653a2674c04f268e01a2673cce919ce181c6755289a05e0a747fd4e65852245a47f64ccf999e33469448e64999f33348b48e3e999b3ef472e429999960a6472682971f490a666658299053a38b2665cccb19be333c1c38cd89997332c668838f1999332e1c58399199555d6149828f1f3155ce01893392add55c621781dc81f703fc07d8028aadf00c4033556d806a025aab5c4af220953ee25791db809e476c882537b959218345b75289852a3ef2867c80321d612e486748bba51253ec0ef4003a79622ec3fb800326f54f7e01a93dea077014ca754e538c0a2d026accd591ca53eae14e829b1f553ef67de903b052e3eca7dec291051a3ef2732cbb91cca55a61458e3aaacf040c01455659c7216ac7445563809e02a2ab0c71d29ea1d1444588f6aabf014c054555d8ad2131e25584c6aab712bc2614e31a392130a5dcc295051e0a4c7184bb397722ed43258bb2aab312542458664a89b1b8ca26555791b6231262ec60518b9555642188e6aaa718343018d48a35700d48d55491805e49960278068a1cf053404c4d59853238ba6a9c04701c9353e06080e49a9b0bf4932882b29212f3687590f291774f2c87388ba914f2f344538d4d0a2214346a94d4d9a9e145c6ac48a78a32229c2898d4caaa3185c8bb5477808e51dc073554fa5a20202aa6d54d2a9e350c3058d4aaa9f18243068d44aa9b327c65086071935552e27e8e58aa931adc46955478fd2025aaa2c635095a1f4aaa1c6b10989550614a86990cad54fe0b4855eaa7b101417c553b80a611aaa9cd51f240954de1fd82daaa6b128404f553382920a5404c553189421342a97c10701fa01f2a96c05b05b154ae01c94468a931da42a4552986d20a0aa93c4b109fa50aa9bbc11d00761084215843127724b440609376aa4b05ec05a552382f64832a90c4a72291547e016804f243a02ac901806707d203cc173822d11c95476090951b86420392a8cc7f10ffa025c00080aaaa2f01442345515806a0252a23c4a7288d544e3c2877f066e2572337c62717ad199e333848d0cdd5446393855522a9543e2978140aa1b15548aa86d521a5542e014823b06855426394872b0935541e1b68124aa0b0fac3b5550380160064112550185ae53fe0c180b8a1cb00cc2d290e4a9fb1c941b954fb87da0dfaa7cc6e70e8953de0e983bb087953d638e876aa9e71e441f08412a9e312749785289826a4a22a77c48310fa130aa76c6b111a553ae25784c329364412a74c63b0cd5539e3938782a807127c26651238fda1fac42e912328061142a72c0330536025aa71c4ad0d3a130aa70c5e129b5537e02894dda61e1a74a6c54db8c1e1f5c43654d9a932234aa6bc3ff0f0d53562749464a9a713a49dd48b5808622d2a01c0510fbe219c033806908d60d4ca0154d18c761992a67c81d1069512ea259304a98b094ca6285aea99b06140ef54cb892a19a2a64c2bf21e5531e86a94c591122062a61c05d086553063859189082152fe27a9318a97b14bca5dc159260952e602285c904da1194150821f01c60292a5bc9ad044d528e01694a2a96b12a4a59c5732963089ca57d48f09814d1e9a387dc82ff054c0bf9304a717170c9c554ad85363ff2a55c26d05460c4aa54c5c12229529e0c280b4a94b0afc05c54a3812e527e3f5949f10f61302a50c43703c1527e02887e90fda21944d680670a2211a2a4ec4370625526e3ff8882a92b1aa4a4a4487a61e18d4243549790f212faa4ac02f27ce234ca47c7e71105521ea43846a91ab12a4a4b88d4a80f173ca0353bd895200b4a4793bd29295266434887ca343468404a549580a21f7c4339494a92f014404a87e90fda21944d6949588d6180c9625493a7424912a48c8810985439632a90e5012d523e016948d91a6522e8d08096a577061495d5489a5760b4c8f7843104d20c22a43c5ff221152160d382fc904b43ac4125483a1d65172a40c017010151fe297819ea8fb18ec346547b806212d497c91bba3761142a2ac70128a951e6137825f041e51de0608342a8eb001c0345473805e4cda88cd11903f951c6123830ca8df5074a36c193016951ae00b80eaa8d313d4a33c4f328cb4eec33454638a5a14aca1e5461907e2382a2fc5950476) (ReplayFast.packedGroup 6 0x12c4a1556a1a32a5a82b4cc6e52d31530617b94c0a28f12bc8a344138f46104aaefc4b12bbd515e25a945691ab00b446a50e5853643929b0c03726c15d0e0189284947b1a6451e574188ea44020cec34b03395cfe2509228ad131e7cb4452fb896a4beaaeec02d2bb9439e14e90e69ccb0e147324fab852a3eaa8b4c29522d1547601d951ca58f0a7496354f786b653daa5cc4a529714d9601b9364a6b70a8c9ad510388ea440ab8bc59b2e2d5bfe25396fead530fc4b5450cd8bf64332afdc03b2bf55a161a59684abfb00f4afe553b896a54ea529c3e714a557ce37195f28147128405155078202541aa7ec3e729f947b62ff91ecad070ef4b41573d8f7e411aadec0452b7956e625295b8ae7704048d645b78c8216da52fc6f314bd5ce6192821eae6f2e0c59a87a317095cd6b9884c2ae6710ac18950f1807a43c2b98d1c908a15cbe2fb972da74618aab95c47521dd5ca607e819eae4f15ecb71572587de0b82b91c35b08815c8643d971f8ae6561ab8ec6990cfd5c6e22891c929c55c661398082ae2f1cd432257158f061a32b89c28106dd5c4624f9114ae1f00ec08e91b093f327e4344567b88ea021413c967b09a95c362c8861921ad58060239600abd71aa4af5570ba44a354ab84c4a5116947ae02291eaa9e311c4a7857078d62130ab82c0512add5c0e25495d2a86b0a3ca1a44c5895a1a742629364ae03055c1bb817d02794c46b80807d262201fab80c05b00b243a447a8082adff0ac405056fd82ca4f72b7dc63b0d155be62f0867eac8f15b427e84b10a8d489e01d9226a227014c25a9647222554de9069537243d5bde2fb862cadeb0db438a56f38bc222a2b78c03f08e64402b77c05328755bb601d92ceadd717845ba56e9856a44fab73c8db108d525e34b9545292d5b969668468adc7127c26952d7809e4b5ab70c0cb00515b7e8688312ab2312acac856dd809e4fc2b6dd3a30c6148ce2239232adb358ac3f653f3809e4fcc94256d782b24a520fec6f50e2101969da87dc800f019400381fcadab12b434b84c2ada711bcb6954a38952528aa38c2bf28e15b4e2e49296a63b14cc05c931d2d495b46345868f07fe190cb67c5590f054b8e02492e282ff14bc0bf56cd89464932b65c05127615b26251846f0b821182b63c0510fd221949d8537189464dc2b62c85910c6217487587e710fa441403482ed09854d3609d934ca233446422856c381860512b60c4eb25fd121e0448053090d5afe26e8500ad7b18d43498654ad771aa446956b988e25ade24e84d0ad6b015c98053a788de4e9ab59c28d01355ac616e8af6ad5f015cb56d20d2d5754bc90f56a9839256aab53c3b5270d4c561f3872506e24c543b5419dad0a0674a2640a5894e0292b52c0c3027905e60a9811702f258629d8c4b127615a8e2ec84a30ba95a863c2917307e60f4ab4fc68509351d163908744ad3b1b94390864b0e850c6e376831aad37024404692a99dd64aa2866c2310cea4332b4cc39b0ca21d0ab4bc497125207242b056958dbe182cb49c3550e1551860799460ad2312640478e9505b95a3e4219164ad1b0c9411254c1869a183437187ad29815a2e37a866ead131b74306870aad0f1ba418d441386a21b741c587210826156c3a156858dc60c62b41c35b2d031bf4196567f8f820d9c88354ad8e123a227cccf99295a3902b3ec6f10e2159ee0ea8312acf30ff43c256778e3a1db2b3ac3d12ce70fd41c1567181220ed464c566fa38a1daab36c6f3195559ae30d8688acd3222c46c56178976585a262d1c90989599e1fe94e694a71c943b64a339466294aa0ac02d009e505403456658b3e4f7ab2fc6f72cbd598e1f8843cacc31adc261565f86c21c5ab2ec3610dee0cb29dac4b52769596e3c18688acb30afc18856578eae19aab2ac14902d6254ab29c4472b5124b6497892d0051594608591acac9f0d9c3dd9196a5e705ec979964d802e02d2a97c3fb00fa01fca978121046a0d0ab25c1472609592637a8caaac8f2f3c98756459682590e65a913d010522563ff8894ac830da41a1563fa35e32d403d563d877e10fab1dc8eb10f158e617d834d05f94f5601993d4ac6f05648a456358516578ab19d331058658c641282faac5f204c0e0562d80860aac050562b935a495ab14c02f044d5836028960cac4f15ec267560dac1a234ab12c5fd159d585eb0b9104ac47014c9875621892600a2b0fc56f2c3b13f45aa5347a68e019ab0dc11d0105586606193230a621c0c27b80e6a4c7002c93156178ffa22f434053e7805e4f9ab0ac4b32ba54c36259930d2ba5584e2c885eeac234d4c035560f895e013c261960da91e01a2b05c8d3291e4b12b04c03921c54426028910926a64c3ab03c05704ea098c8f780baac0b209c04c560382c60272b00c325043957fe0ad9294abfb097c0f2821cabf7030408c80eaabf309ac18955f78b9a16ec36c54cb8916532aafac03f08c557ce1a5831c907f0f9441f55f1808e0c94111802303ca4bbaaf7c3c10ec1521e018887b10f221f442d8865135a521c22848eb896a23aa94bc49d252d57b625684c28c7318d431c936aabd738c491755e98b86129c1579114a76b014c8758865276a4412af3c3270db1579625382b10145578e20282fea8af4bec029945710dd578625088b4abbf014427e935908d157760a7809aabb7)))) (q (q (ReplayFast.packedGroup 6 0x18dc31c4cfd88a213ac2cf8cfcb07b0d6c1a1583b85363e5a8dbc6a9236d5e5e2cf92bcac07010cb0152f3af2e4bca0c9c193202160e689c8996b06f12dcbbe583581ca03a42e39833818a13dac18c6870c55064e0c98fe720421ac4031844b2feb11e459f579780165492aa2c0b5002e03941ad81d6862f0c8c074419383260c5c72354978daa14142b24317a0425fd46e193c900724bcc18b904b2f2e3c3c8288569011614a4a4b431780724bcc18b86b10896557443d887910b64484c18808b0a5255148115831afa23bca18bd3c90d62112c8558635062e5f447e657f5afea370ac17d55d305b52649d857f5aa0202dc02b803924160604c1690e92fe960b6225805708ee489ac15c32306dd580e1559602b05302dca80835b26d1609e92f90e9010560962948801116d608ec0484c2b043177c8ff581f90fa5572bb8c03d02465dc2c0ec23504fd606e1f7843aafa300f402b811d2fa160661f782da8327064c808581790ca5b2ac0ac4dd21a60392a07c805281d604e0118d52a96f18d425987d2a8eb18d42598800a23300c489085ab051e092c43191190fce51d2501c4fd0a02280a909c06700d2043c12395948327064c90994b6a2c700c4af54113a3da08bc0899162b0230afc3475213b022484ca588f40b023484c6dd580f8e6a0e02a58c573006212a4a585213a42660366e1980ba9da602643d885b2bb621f44d6887910ca12a4a8b98078a1a5c12c02c0c30335484e9098f4eaffb5c142889516a427370c90997fd29de3e7abfed59910fa26b47e8824b24ad4a160f3859ca42740843588dc3242600c443d885b2bb61144275859f2ffa220441586b11fee10149429276ab37052c0e05285857e220c409887d135a04542b99285037e0134acd58038c6a195ac00c223004603b2bffc59f08995ff602182ab02ca0c94bfdc0ed00460892bfcc46700aa4e3aa0dc15928354e3e2c6938f0bcd52dea5b8e3ea9df1ac4a7754b79c36064c7268d850d6200c446994b710f95fde1288e888327064c80857ed8c6a1a6418b57df82425f7a0c9ce472042064c7a44733867e1ccabe8c07d265e11dab55c3f1077e10e2abac5ab0b463cf20c9c1931fcd48b61cc819c903315bcac884fd10f22104be1419383261ac4be8419388961ac4bf684a903250c5e01b85ab051e22ba0c9c08f00ae00e4358945128da5fd490f82bf00c6130c43d888110b620ac8909277032648b4bfb82bf05b608a418b82892fd655d218bc5f905f658e412b881910620c5c584419380c61ac4b55805700725144a3697f500f2130c43d885b2242482c0b4810f1106204cbfd97fd243e064cbfc57fd8bf2167c30b8621089a2b345ba8b7b045e0d54370870b230a095abfdc40d0aee06fabfcc03900ae023cbfb822303ca0b6abfbc1210072035c06593dd0912542a0c9d451241602dc0c957f5a4be01eabe8c5832fa148b605b922cafe71a9449d57f18d3a5baabf7c44b2fdb11dc59f57eb82ca0272bf4c03b0232030407351c9a3924d92bf3c26f04be0d0abf2d12110ba21f4acc57d382b6050a936c19324da5f4abf1c4fd2f855f8607e8342afbf0c8c6a95277852649dabeec865261d5f6e89084a91c615f6608c80c1021953be89080370b560a3c42e94ef115d5f5e31a88aeafab1a9435b90c6afa75d240cd57d196ca5f3e2b791f2af970fd416d4193807a015c0c997caa4db00f402b926d257d49d601e826f24e95f36011821caf9749b41a1481582964902003c815135a001abe4c2670bda18babe3d54510f15f162f6915eaf8705b42948546866b211419a57c18186056c6a9577d81165df2b61c52f2d855efe2d5828f0ca95ef61f88438ad57015c01c96ab24155eee0ac96a4af73103417f57b780ae11f2bdac2cf01720fc418754138436504a9cfc00f273d4a9e1348323043d3bae0498eeb254d5ece5b68b6f2f6318045b857afad86059aa36c05d28d95eb600b8144af570c940b097a6af5311ec49157a788560f5abd2c48b092a19aabd1c3412f43017ca0e579f859e02e2bced069029a3cb2bc6c2a32f19418e0a3814f254e4a54831579b89ba13da8d4d1a901355e4ebc98fa6af330b3c0c180baaf2f12b425590aaab0b0c4cac281e0af2b10ac21b9000af270a5c7ff578daf1a0b2c1679791a6d25e3e218827706255e3689a80b9061a01740c190d0af1704749475789806a522ea4584c2af0f015c01d978588ee01fabc1c4b32a2d5e06254977f80a2521abbec5290fa533f61928cfd043e56160879584aef70144987546f80ae51ba880c05700764402bbcc56f20395dde08180fd1aa54bb6023821f044a091c0118d5301da043c275806d25da576abbac0b503125072bb9c18f01695dc6137807aaedb030c0ad976caedf030cbb6c047064a03b29cbc533272d5dae02b9226898f15bc2635769893e43bc3129114aecf0904883862aaecb025c25687f2aec7061405c57618bc24c32bafc013004e0872baec70106595d6e36686d30bb14da68f79368aeb30b4c31d92df26021a34186830f0172041c1ff836304295d5e0848342aeab0f3c09a83d6aea71d5ca73575186b6598ab8dc5a72e355d3e1b182828fa31f443ee52e1896e4b82ba6c6f90bb15d2e2138312ae93046494757478d361da45bf5745806a5cc44695119806e4462243c4b3090d58660a99618a857) (q (ReplayFast.packedGroup 6 0x59ac6d9484ba5b227fc17286710bf2212c6da49ff84f211d426a80830236048c0ea916f263d0e9675c80a9006a09b484a83a5242627fc6f9920523ae1fa4087886530aa5652909c5f905ca19c4c3d884b1be50e961369095277e3ae405482e50c8e0e944ff876121e23fdc891c695242543c62fc884b1be127fe1368475220600f4878923b00b64acc9d189ff0e290e9613693bf0bf20b94338987b224609b49df86470ec20e94909c73f16f90e96c3d826d277e19c42fc82e5074a448e6ea884ba24648121d2c26d277e191c3b092d5006a1cfcc3e804f240a475c95e91ab16861fc43f6810f0b3e13ac42589ad2b2a484c2f6861b062a0c8ca3b8b81028e1eb41d2587d9b8661ee13684752c35604ec099600a24700d489150959d7202a401a9095202261e635691b6a12b00d4c1b9094b0ef15ec26a580588ea600e08e8084ae174ec476c560f8d2a600a87acf9d053636bc14e803521ea091cb0786ad2f2a60128ddc3f52e1543d614490f5237561d6af58eb2afaf1a54beb586b861a10ac15d572d8b564af2891c4b5224559ae1629204ab2b4af48d5859f09d65cb4aca51b189d646c23f0c6ad0ae21f829dfc42b2cd502a6c358437015215fcc2f8eb9277e0a24189830f00f20afc0f08147006a4df404a53bfb0be15fc21b803530ea01e418882bf277d61d621b803503c24c9c0a38169013661cea4187e8b0b311dc04155eb853e5ce28dbc4af2915346e87481e0815302a468d8eb9236e0a6c7ce829b006a12bcaf58fa2a36f209c01a84af2bd64b647e74d1bb0d602a421b826b2bf20c441448d1b20220afc1358035012e12bc3f495eb2eca43ac818910525aa0b3402690e9260d346e75b843730d609acafc829f051202a401a9873309a1144430886310ba22c4910887d01363aec35491b70cb2120c25f8eb31d7e159c1ca839d25aa616468d58738152168c76d42c58976013c3f487ed21d626b40559105058a019ac35c0a930d661b6c36985eb0d702a4c35987330ea168c01a845110c61f9c42c90eb086e497414498770afa370401a804f00d2091c18582bf220a12e480958779b82168c01a845110c61f9c42c90eb009e019c9f08069021e051c12381db11cb2394185516fa5aa45bac3ac44b30e24052c39c0a930d6112c75b987188fa617ac37c29f2f5561b6225847cb0d702a475c8035095e57ac80f5869a5b23aa2c33c47530bd02a621b80a904f20c4c144931f057e00d49df8eb8b0cb18d434b86569bc718d434b86548153378c0549863a5b236bac30d3970289617e2bf84d4a397472c261585d88ea1352c2dc7f910d24beac2cd235226e1f2ac2bc62d30ab177ca9d4de384da10dc6f182890625378e75c80a91bc615fc26a985388ea370ac28c16903b9378e21b8de3263e0afcc27c035277d378e6f19845806a60de04b87e910ca12bc8de91ab30631424ac4566b853e0c4a67ed7fd0df218c2054c0a9086e33f475c92d930624b640278035240a46ac3f687eb135a21ec033966b1f8d33f6054843704da33f475c983705120a74c02830b308a3fd2c1bc04f306d611616682d1244a58040b08325302533f613680a9086e3ae4c228289053a60147fa830b057e33f490e84bb203133f601a87f70ff2216c4d68cfd089d611675c804f015260de01a920523561fb43f589ad10f6019cb3590108b8f171c37e821eb0633e74c02c04f051200d48dd82bf0616091cb0780690c9a4ce28ddc04f006a12bca75921d0c9a46eabfec6310c5e16442ed48e582d20afcab142c581e60fa416288e4acd7145cac35659b0621f32ac2c04f0fbe1fdc901921d048e5962054c57f086e00d496c80a9012e02541448147062656140ee826d0fba05a4a418ea8815302a421b857f09aa48a4246966b0eea19c42fc82e5006a448c25a84b11db102a62bf84d525b210dc0548289061e0c4c123826d0c4e1f343e783fd0e4e1e1c269848b258a1f744758eac815315fc21b8035012e3ae43f487ed009e43ac4d6920300ce091c087831103be0afc0b480a8acd759ac3e657c1847e542ab72c48909a53ec601d96ae9eb30c94be04e3180a25b920c9d8451fda60dc0c98e311eb200d425498090982130c326845110b2218c43287e72ff93d660c98e31006a025c3f689ad2356601428b97049c6361140c98e313076064cc2298371c623d6496c98431b624f247d84f59b0763d62c26c6972fad3d6696c98411e6d38c6c22844b1eb25f446dd44ad8d2e12b4718580583266014c1b4f5983266134c1b9845006a3d642b984a90982473c43d84eb0fd602540a491692eda3beac26c193306e61047ac57658d2e5d927acd8451eb160dec228fe4abe30584af857e9b06e1fa226ed7d90a021b4426e97e92bf6058419652cdaf06014496654258a125092c22d8452021612e246868ca3ff06148ff5849806a5232c11c4a93045611e02b9771278d61160c99021052a00d4358948cb08712ac2b491bcb08315ccc02c4a9237944a631a869322515bce2d196f2a45f00d491756f3806a3f2634996f291270304c0248278b424af2324c251221116a622481e7005116862d585a31f9114e612085f48a4f23cc3b544d9904e573a02ac6a90d2e00d404392bd012e46ac8de85a90b4219243f487d310ca13642938539112611a423388a300aa179ac1fc4ad2f1118e601a95ea8c6f) (ReplayFast.packedGroup 6 0x42847d0865700aa4c341369317207101560548827261a195c7d090392ec2215c84a902b00aa12aa986cfa1104e5cb27d0c0a92fd244d405c805f1f424c3413491eea61b5b6c0544fa18152195c413930d2fd23e8405c913500be5be40c1976306220a0c1b598130afe4dbac09c0352faf22bc85956f9886247ba986c0a92fd25d8c98680b903065f5c21b985f0afe0c44313936ea61b5fa4413930d04da4c5cb7c57e9904e5fa4c02c035203e22be31a85a30d2622babf7c53509355d9695e80352eca1682bf4c0a9059e0b2c7d097d7299b10dc2bf84d3091653349b7870f26d15f5e32b90249f43209c7d09010aec310dc136844b2ec15be632b8fa12035533616782cb030a533446e855ea61b209c01a96f9104e4c32bb0c2cf059615f4a66936908f20db495956f98b566134808530d9f8e3e8634b983e904f195c14488271f423bd481c50a19b96428480c4fa1853a0a2405482cb059e22e47d08ffea14340c4896885d10fa5aea77ac437061d209e413865705120a74bca830e904f18d414e829b015200d415f82cb059e209c77a90a10b461a4c2288861117a12ccb7c50a185123fec7d0d5c326d13bd631a8fa31b5e1a4cbb04ef188a234b642c88652ef5209e05482cf05960a24bc8465984da0c4a32bc0a92142015c9db88270152428490f82bf2a465ad49e486570c8e00d422584431de23bd47ed845110c2218c45892210136051c81886a71a5a1962778c087053622e47d08ef10c6a1a5498650a18152209c32b87890896428416980b72a025d8cbe3848d0d161a342f986d30f055f1e23e84d0ade7540405b82d305120c3c970c43126d1428632b90a1204602a401a86352de6168c228886110b222f443292e12f8e44d2970c2bf25c25f5cbbd8dc4afaf529cbe3c04d261d5bce32b901ea61b12dcc1292e0a1431a5435390309a5b1cfc81887891ffe10ac6964ef5806a18d4beb85ab0b463f5c77a97e9012d427e3c490a10d4e427a413d6f3261a195c05497c705a602dca80882726d210c4be8c26906215f1e98690190cae4c34b7980352fae168c80a56f3a61a02a4144829b2de602dca448f9cade74c3414e8ff508560a2432b8313048e4054b799018af035bcc7d1576f848e0c22b07d78111a5565639f960ea61b195c35697eea12b4e4c80c48b985363e9a438c2892b2a0c4a3f0d3a301d1195e05493930cae1a548114657a0464c3413680a90cae4efcbe39095006a5f5c2cf87e110e222e4b6dd135062202e402f8107255f1084218834291731da431a86470f121d8415f82cf25c21e1445c8d7d10d21cfcb658dd490e302a4986826d006a4254beb859f203a1f86a5381850af65d8ca36800b0032017c93182cf04460d0c181835f03bd195e32b86ad0d2a406232bd095006a5dbc98680a908965f442cf930d212a1e24054844b2db6195c3f084ab2031195e986826d01524efc22587890b3e5b6c84a8635307e3fd439f8657211e22ac25b876910e219f42ef92aeadb709b4a53800b003211e4b6d8222a61b02a49c99095006a4c342d5976fafae408a986c0a92ede5f1c84a80351fa636d431a97d70d2a167c98657c788ea483404281cb09a94c367e98087261a3f3425b96cb10ce20042928529271a3bca986d4a7030a15ecbb1946d00be0afc167834321a24c3421885df03be0db4315576f81524e4c84a972d006a5f5c2d5976e895712acbc447e18fc24262b96d72d1f4d5dbebb28f9ca12b0a7484a966b85363e7a983c2792f153f6e2d585a31fb54286349869521413eee00c801100f90e963b4878516fd0b16162809481530e940548d73a4ba407a6b2c5191701225e1359263276d02a614e80a91fed194e96e9306815335941448fbb0152191c2158161064a5e9c1e6872d1ae6194c18782d10eb60e0c37d976e8ca7168c144832502c25e9c39d803508a22184458865310c61f9c42c90eb085623946e58047023a09ac44b93069ae705842158d6505123eec1d280a9006a35cc228885910c643ac3f395f911ca371a89dc6ad2ab535ce215828902c20c941e697a70e5a011c323859f044a008cac080ec9acb0a747598035074a3eec75d85a308a221844588289008e02a4323842b02c20c94bd383cd0e761cb43298ebf277e570c187825d05a21d6c1a1922501821c0a329c6350d26194a696c6a70cb234b439d87a90f461e446b2913b1ae615ec466917307a1565621592c6ab0b051c9f048e5809e4c24901810f048e23940eb5347809e4d1a7ddc0a9074a3eec967d2bd247716ac91d4fbb8c8e112c221829b053a4b3c7dd90010b461a9c5b752cfa59e10ac14d82890c8e112c2218b3b1656561418991af16e21eb47d455858c8e112c2218b6ea59f0a6c91dc5a31f45484e32a8483097d45bebe396d4a2470c94c0950f180460044076484b8fbe1fdca8f43a59d720e94144829b109659ec87892c708560c3c18982bf048e36bc027920321eb2f343ee50f1853a425613693bf1fed212e1d2829b1d72212c87a829d05360a2413c97331f71212e13683a5053a02a442593bf2001212e1d2829d0512212c75c4db38fd6216c04a844f028e13ac967484b84da4efc1868ff5057e1ab481d43a59d7202a41d2909510964b647ea484b85ca212cc028db308564b647e984bb1b6a48143f595849b6717e432380350ec243c4beb91230b56))) (q (ReplayFast.packedGroup 6 0x1fc9fd80829fb70c3418983ef086656aa32bc5df30210e961d28657007a09e4a1393c51fb5509e75583a50cae00f413c8fdb08ea1354ba0808300b64accb9e9426addf4e8c38a86f304453f6e7ed9010a78b11d4ba084d10106016c02c848d02424e261a1913b062242561f9868c9fb73aacc2093c49f43025c3f5887b2b313ce625796ef2b0d3aae14e90951fed3a6e228844f0b3e13ac9c44657874a195c02b972104f2425401a803b2e823aacc208e9a9d57015479c909500aa191c01a80931f4216acc2690a119fb0aec1864657a5b20e9484a97210cae3f6c75586572e4233f41d2532d90ca615a755c03508ea3a6e7fa814f01361fb442e91211f8d33f613c8035012e4af43f4859f10ca18b42ef8e9b2e420e9413c8647089633f274dd53b1d55195e84a864701260aec1d28e9b25b200d4b9091ab012e1fac43d8657257a09e484a864701264cb4574864b2e9e2bb4b3f87c315d61454571513b859a44eaba7d71f1d613a6eb908055257a00d42d598371d355cb63f491bd10ca5bbab90d095258d4e46a37833b066e50ba909c7eb2e4142569c883a504d642549095391a7224254967558582b64c12a66c57909a94e461d29391212a191c225847504f233f626a808319fa509e95e9761167d4e467ed92d91f3a4254c205103885a0c4a84ac2892cd60e9488190948cb310b432c5103a84e09ac1929749024257f41a182cf0619425614483a50c8e112c84a85f92cd609acac2939099fb5cf467e5095a12a0a6c14483a500aa191c01a844b299a5cb413596012bd6165488191571d765db49f78f04ae5b0e9414d909508963e8c144864708ea09e41898427085a5cb459f864f16855cb68838cfca99b3cd4135960122063d329f0c85d10fa5c7a84ad66b212a0e9413580352bd6167c228885d10fa3ae4b8f9010a2770b441a15095806a0e94b35826b2bd6167c228885d10fa0a24b00801f0032008c192975f007a015474e8f4727c2556c89d81470d2e3d4c072951d1ea2425408c82d12a154f8601a809527be1fac326887b2ab54c3687986752a750e961d28dc29173434418643a5874a44b443187e7261a22e492e828927c202e489a800b0032013402f805d2406091c184821d07e260f29f0c2d31a5a408a9e2c0551e9134b6696912c91730e9498685a30bf2191c225844324ba0a245b78693117244d4187830d00be5d3a45cc2d311714c3689688630fce17e4323844b27c249740a38289053a4c34a6695b5278a3acaa66d12d10c61f9c92e829d261a015474e8f43225a218c3f3804f2406091c92e828927c2051c2fc864708964e429e2d391048e495a986d2d900aa3cd4ada9868a47f011c00c805d247d4b362138310874b4b341d28051006a025c3f689ad2e864f12966d72d074a53341368047261a4b32bb0c64b16854b368d584eb00aa5d849668f84aec30b4c05b930101720c4400b805d228a0fc4c1e80eaa59b46ac01a80970fda26b43f4886525995cb61d2930d006a025c8d587e910ca015474e91d72de71434ac454cd874a015498692d91e750e9680f94cd053a0a2402a809304da0e94186831305965bcc9ef859f0c9a498c10f8a97016a0d6c1dd92bf02cd5bce0a38ff704da0c4c1929601004600646a9914501690e9613683a5053a5bcc9ef859f006a02543f689ad053a56d4c3a56f385125bcab7cc59f08a2218c3f39742ade7051c1368eb91fee5b6e01a95eb064a58042cf802308a2354c431810f2c0f1f9c98454cda5b23e7aa44d28701290e9614e828900aa3f6ca448f4d04da5ed4186831305a60b2c7a18f512b8610b41a18f5328da1a541d28f4aa91301547a68fdb053a01541368289006a3a747a195eb064a58042cf802308a24f7c43181470fce354c0879308a78b01547a652f9812e1fac43d87e921d612bc8eb92f9035a561a9c8c047064a57acb00802303ce455c076531f82923c12986c03527ee025a983c8650fd13ce696c8f38a4275e5caf550c580be5f12850c2d31ea14256216830a9fb74b647d0c0551e693c4628b91bc834b12bc43d887910fa1fac87589ad26064be40d293089a3710b418748718ae646f232bc6ad242102a63b3927d0f2e1e745b340558152015432b96072f15195e054805500ae0b2c32b97712789195e05482cb1e22015402b97992d6a21c47d086571a353e86c0290949a3721c478880a900aa5ad4bb290188caf02a4438865700aa5ad47888fa1086e0b2c02b9799006a12f4bb28fdb08a22184431885d1162488443e903101361aa40a392130ace346a438cf1101520154b5a829b10e222e412397809f4300d481c97d705363ea2788c0a9260e01526ffd86b263d12ae0ab81d680ab02a4225805505a602dca809763095637fcbe3848d0d161a342f986d330e21e0a6ffc4ab01520154980804d05a637fc98b96f3048e00d4788925d1b8d37fe25580a900aa195c6ff8dcd20664ef480d4dff816e0a2414d94891f5112ae054939300ab195c054803508963e8402a84ab2ec644d405c805f030642846ff84511fb65be4be893689bff216443298711bfe5b2c86250a18172060c89a805d00be4e449b444ab80aa12acc368fa10cae40e284ac0a90cae00d47ed845110c6488404d8147207210dc2bf81dd03c206149b7882786da4da2255c0a9059e0b2c02a8fa10cae533485c40559f42) (q (ReplayFast.packedGroup 6 0x2bc7fb40f789724d1a057c1b3015e03dcb95901e836703dc0578289074a06cc81741f3828e59920d9c27908ea0c4c20d93c481ef407c07b80af0366091c132827709b63ae46e1849f051200d493294150fbe051c0a4885b08a2113c2cf84eb2996199c3ac8f0101865f4c98283772eae0ec20d9c4db1d72370c07b80af006a013ca44849f0292013c14480351e025be406191152996199cbe9875706ee0eb418582e3067206ca0bcc1491e5503de057828902f203dc0f98f6504f211d4186831307de4f120f9c2892cf63fea096c0c302a6039207bc179058a02bc8328247051200d40f9826d2ed23b3425a97931b7a013c03480f70fba114487588650b3e54ec87994cb0cf200d4043804f282a01a467481470fbe05a44009305025a3c62162c179058a05e47a142c5815e41941448313086e108418682bf2f1e00d40f9849f2e4e3acc0d9859f08a221648758865096a487497d8dd683674454333976705c505e605781790366109c13182c502c20a2408e842b03ae07842d6849f061e0fec171863b222a53a48bb90e10d11109e1449733058b3d340d9c03b051209e4ba083130836109c9684179815e06cc0bc814702c236ac752941527be091c2cf81f72bd63cf20bcc0af058a06cc14485b31e9a112c215830f046a196402383252f5609a41e6875107ea0b8c1c1817922751966215830f046a127c8ac828306d20c8407497a70df613dc36b82e30bb244522d9c2892e663d32162c0af0b5a06ce75c84db093e06cc0a381610b6609b416245b3893e0a240d49733058b4f7c14482e50b3e445416281f7282a368a162c0351b420b1479f41b389b60a240d98f4904ca09b424f842b2ed20c3c171833f07f60fd403081d703ba0f4c1e680db0af61d443ac80cb01be141c91983b10b6618940f5892100510ec6a6594d4815f02bc75c8659203e0e9401a83b11fea419c6d48289006a212c0d180351dd64f8406184510b3e532c9f586669b53051c42543b184f20a2401a84db0762051c9ef80950b3e1fa433390eb0786369ea64830a8763404401a83b11097484c04a43b1806a0a2401d81491e024f840618451089e167c27594cb0cce050c1d880ec8cb33ae405786591ff6212c80a4d97823a6162425cf4d02c2047421581d703c205a42b38807ab0e520c43c4659851209e432c8ff5095e3d0c3e8c03b006a0474186807b057e01348828db30fed196613c81b385125ccc7a441a98b8657aa057c1a9015e196480a8289036612bc01a80950fd21fb487589ad1b8237b20d9c1b31b8d196675d81a9815e06a47fa8289006a3acc2578659012a1fa43f690eb135a37046ea46599b7a06ce2578035034a02fc26041a985120e9401a81a904da1964af5859f0b86114442e887d03664f7c0a396db1bce37f42bb9586836709b4af585c303b506a675c90111b860a242578035034a03dcac38451017e0254a0a87eb03ee3aaa05fc1a903664d1a057c0af1ff602bc7fa8289074a00d405f81ed04da1f4474f8f671b4e12bc425830d01ee1fac15f844f012a53ec2758147021e4e2a3e8cecd1baa09b402382891fea07cc2e1822103ca12bc01a88070fa2051c04a88e58fd21fb487589ad1b811f4614481ed1fea00d43e88e9a900f489421083128fa312bc42d884a83e70e947fe40bf815e02fc7a140f790b2218c87587e71b8102fe0578ff51d6636f414484af006a02fc228885910c6217487587e710fa487493282bf048e0c2caec9794817f12bc01a80871f7207cc0fb80bf282902be1448035015e07b419280f70fa23a947bb8dab095e212c3f5885b012a11440a3859f25d91f461928289074a0584bd5842b079a1f44403872d1b2e4bb4afb8313061e031412e91ba900f05841928035100e167c22888630fce37b401a96db048e4992403d2ed1bd91f460f68289006a37ec84e8ee325da12bc2cf945b109503de19281ed05120e9401a826d043e167c2e1845110b2218c87587e701ee1f446d68f79095e547a3e8c26d277d03de13683a5277e3a9a057c289006a02bc75d80f708a24f7c42c886321d61f9c3e88f7721ea36aa3e8c8630fce21648758147051200d421587d111ca379207bc0f71e991f46215880681ef10ac0b082890fa203dc0fb94151bd91f463e88fa28b5b0e9481740af8b5a3ae4057803508a2218c3f3885921d60a247a38035095e36a46e0d26528e24872057c28908560c3c15f803502c2114443187e710b243ac472885d10fa37042579587015e159cc2850f5809e499425794712209201e43187e7051200d440382bf0616091c9328dc2900f12bc42c90eb243a370a2d6c2891d72201c87a81f70b5a50546d482e502c210ac5458a9715022a243138a9906a21eb43859189083143d679d8161085603da403ceb90512201c3e8c1f303ee1f42403cf3b08560c4c18782471b6a0afc01a804f21ea01a226dc3a5204102fe02780bf00d21f7c42d800909b6113a0edc3a51d7903de6da8035012a1fac43d87ed135a1fa4875930901ee043c0b481db0ace561c7e347d19b8600d4043804f00d21f7c42d8009089e136c80884af017d03de027956300d20afcbb740bf809e01a43ef800919d21f4407b8151017e201a755c84b1b69152625d852902ea15223e8c04f19d201a409487d0874b3aac92e83a5203d509e14e8ff6a7f75f7442c53c58076) (ReplayFast.packedGroup 6 0x3cf413182871e86030401481eb0dae14046aa4f439e7a14dc02b96b511ea141c1678f4301753cf629b80572d6a4a3cba481011e7a3d0e29b85830336355419e85f49e7b3cf405d4eab80ae5bc47a685371c72015cb7884450076023c80a856f1e8609d41318fcf018200a40f586d70a023aacbec4fcf8a6e141c7e74f438a6e38e47a14b639f92015c01d80c3088a023c01496f12d6a1774bb98e39202e409c2f08f4b0b06404cbe78b62a02f015cb7896b5088a00ec04780c300521774bb98e391f6e4a3c08085831f9e35547bace711ee935562f0856d1aa93f3e7a685832c3e40527e4c03b098a015c759921f241a5d0416582cf02d250bca19946d2012401c7a28e6f1dfd3ede13a80572ee93ace02b8eb322693e762b795269aab13f46aa4eb38076015c16582cf213a09e447a84771d653d0e27e928f0202160c5aa4f078b26191436685d49d53144c53a4e6f8a5239ba738c69d1c664f42737c4fd2c8e4d5c9e04e39807e11c4b574e3390d2607a70ccf9b0536390a4d5c9ab03f226e26d0c56909fa355a080c1010a0d21d614e829b1f6d20167f982971f351686153974a898b507cb5a85a110ea13144028fa69ac30a94bf54805900a168443a84c523765ad47a1827528de40d4890885d10fa4f849c5901890eb00ecbc5815f243e0c0404e44c590ea16842628d61111e3e7243ac5a1098a20142258d61097a5e1c123887528da4fea43ac6971f9e3cec7e685a30bc221d26b0c4ad111e4042262c5a1098a223e90f960910c30b2c1678301213913168dd8fa52376405c402844b2f0e09d48dd946f09891686b5a8f071c9e223cb5a805700761684ba0921f059617d48dd844b08860afc78388611c7217842d186931ad1218631a912110c2392c45e84b30bc21a4c33f488fad6a015c01d85a12e82487c16585f52376112c2218f071c764b9c74445a19d5246ec783844b100a5e1c123888f1c6639c473785a1006e3f22447c44b100a5e1c13a82471e0e223c34b8d611c3238e4a3785e10b4638dc43ac60f098e21d443e4d61a7223c1c6b0488f88962014bc3827523763c1c71d946f2201201613c8f42825f13f40b697c30a52052c446888f100a21a46d0812ea7f7015c13a941ca7c33d44818902b0d52131a9c5d6090602487a976c5a7215d4b9e2f085a716d94b4e01b971a898b00dc7a7902f098a40a2454c5e10b4e22a2256c4ad224144067138e8322023a226b0c6972242217443e8e1b098e3922657ccaf1abe18346b052b988921224249866b2e9a19a2936c433062535de2f087090d3635da8ddd52b1e0e391a880d3650d3a217443e84c6898b15bc26250f59cc6052c7124f07a43e48341678f07030223d4bc54f358cd6199c31e85d89e0f487c1678f0728da50ba783c3a5243e3cd47a782cf241a50bc0c48f0720523de62b695269e6b487c16782cb241a3cd4135926c9e6b3de4b5a844b243e0b3c79a96e322024e4487a5101a7224834049921f059e00ec8808189285d4406449819b02ce0cec07e93b8a1eb16142168f4703b61d5c64a975b26553cd623a91009d535e2c2258f351d5112ae0bd84aa94b31b4452c509dae9250c27cac69d0d663e527bccea908963cd47a14f7781824ee27b3d6530ab93d1e15391029e87487c79ed749251e048416792e68cfb22f433e4d1b854e346a79ac27908ed3c4607e819a91531a744544ee3828a04fc0ab837c9d53015c90f82cf1d5200ec03e811911e93ace08c807c9d57409c2b984fd257e50ac7824ea9a202112cbc34ea7828a04fc1d583b306253a962bc96e29d47058419283cc9d3f3a8c74dc14f1d9936b61928dac993f32846a58d470c0a327a6d6c0471b5937ee37f84f70dae17626f3d067029a3caa6f2d47f0285375e1e280ea9b834fec2284dbd84d209741a14db3a0ce053c7c14dad88a2113c2cf84eb2ff536ae9cf923c9b53169c7e84da3895213026d0c0052761356ea85823f0685212e19c884a84574c1c97d41ef83de08aa057c0af203d0b1697d90a6832304547a640af83220b14b958eb9015e611480848978cce19a488a8313061a18f4b3f92b8858b370c75c80af0589212e19b82e28fa311f426a476582c210ac0f0467987860c4a2d6c4fd0ad61da46ad43b18952527a0edc2a72b89064605783b103b606442d64653823a194c9bb45c78b3e4b4a0c8c2790076171c23a9741300601341d280351f064f1425a93ef1e56025ca2b87e9215243ac0c891052d860afc32cc3ed0621171e8d583a5006a424c04b84af2e59163e4329830845708ac2c794c4884f46ac01a91d7095e3c421d8c0af03b60b141d28dee858b00d48eb92050fd246ac0d9c8652de502be80f84db015e0a2401a81b32e560b142e188971d723d240a7809524264042162c297006a3aa4162814f012a1fac43d971f1f8d0b1614482971e6a09e425a87d08367136c14480af006a3ae4213804704da170cae48221273e171c0f281b3093e0b147a4814f119e025427587e907622194ac545b3a7fe02520d9c42704da0a240578eb9006a06cc0a78095061a1fa415f8bcc83670a2405784db084e16cc75c8dc3006a02543f689ad0fd243ac9ef81b3202116ce13685c3254e051c0a68f49008e170c11081e529963c043b29304884f02bc14b8f9e858b170c24f938504da52ac186842105c506ce25795d4815f))))) (q (q (q (ReplayFast.packedGroup 6 0x4c2c02a8035057e54fc162922f10b243ac8798eb8858b413476d82c510ce1facae7553f80aa00d4245953f0b46413476d95cf11d61fa2a9fc035057e114442c90eb10ca54fc75c54c98a0a1b5c2f9444d9c0a39dca64886710de216c3ff844d2abe13ac0ba970f1c214c2e2508e468967588c98584b2aa7f122caaf953f2b115c6e6be803d266a08d49b482d889671a4c2f08635096619fa9acc17526b154b601e952d00f5581635596049f7b3c3481f81751d85095e1a482569f573eac7de40118032004403f56ff851a0a547e84d7fa9060b6a6bec3ef07f6077a6bdcd7d1af635f46bf54b7adfe35ec6be94b6adff1e4c3cd878d1a6935fe3d38d7e9afb1eb43cb87a31af95bf604181d7060a0d8cc0d5565adfa55927d6c29b052a3eb2b7ec5a30b4e38eab18d63122093be677c87f89f9f14cc7e75647b05a13029abd3b126ae591ab7dc5690982526497d531785a64c5ab7cc03f25e2117c37f85930ba9543ebd7950eade743ac88856db8db213cc27456b58fee219c43d96b4ac4f11c4b1356b5a61a556ab46c15d252959960b29148ac535dcc0c78b6300be5f2c05c561f8d3249dab0ec18f0ac15846649899708c957963ab94e8abab00b4ad7d3f72b9d565e4218370ab2b00b404d4599847a16642f9558382d65172ab3c08b015d4d6625c84fd26b25622ab1c60d289955761b386f32a4f1f1438a54cf83aa56ac21f83ef061948b63d1922c84af0c64a678256aa3f030cbef8091227200f4968951f01be04641a197e703ca088c01486ff2465547e06191390e063d6427b84df2b5d53ee2e794f0a9b7319c631879518995366023968ca9ab03f407f80b4969347c45aa8b670a162d22a64ce7725f63812a5bc78b166552ce0548b6aa93f18f42ce548780a212a4a439660a91307acab38342a90744d41fd80b4a8ff1c941b852f98aa2126a05fc02d017e0a2497c546f959a2afc1778ab8a36f00cc8db545ba9b25c0a164c3f307da1ce207ac0f50591120e354803305364394241948aa883119c2ef91fea867058caf2543189fa24aaa17c08b03254ffe9ff8b750c0a2b32a0fcb77159e180c5bd53ff8c02183456553fba6f24f863ab82b2a28f21ec43c87eb21d6451a9c8c2ad079d4e2e03a807100514de625185c10cc94d8e09b8166a55b0ab42e192aca5cf011c1595213880a247a8ddc0412dfd26c620289b091cb1ac4b06482596022c441c78b32834b209493b40bf895e00b40d288e5098202fc98151b9805a4be28d2c14f013144a643c971ea2130a24880d2130131428623982792b7a452c04148e5805a12bc47250998fd6216c3f39362a0d701240144eab89523aaa815c2d32df5405e0b685292bbd26161c389851109404e08a8a689faf039c1af80ec901b510403641bb901a06ea7e7c0c306f25f4a7e4c4eb2ed93ede14e95949f3b1c0436c4f95806652327bdc9ad17953dd67a48f319e623da60458dc29ea3216c6d648af915e44a400097dd1155177614396130bba0882798cf510082511c798970920223da4259959710fa26b4b148fa49ed35b5443e89ad2c523e7a798cf3120093d4625990111d56391a7a1c0c302cd3cfe0a48f1c8cfb1da433e886c979700b4192804700a24b140338247021e2f2cb004f3d84da1724af54f3386ca0492798d4b1202135860208d60835309b40d44f258fda3be64d69742912f09b42e188969ddf14bc0c7855e9d6721f44694eab805a52ca719ce332d9539ce9fb95dc9cdf00cc25986970536522a70fd7ad0175383e43588910a893686297818f027d346e25382a9008202825b1c18f2d85223e017886090ff030cbe94861849e442242bc08b1b7d02ce01780b290331784349824f0b4a536cb0a44dd854a057405144c580a2093cb08930e897f4c3c8dc865484eb0d5412940b3844e0a6c9ca408ba83e022cb5a939120565ad404584bf007e38e49c880b304ea131442b84dd1ea22064b5a8f088a8f056499944c590ae39cc7bd90991ac24ccc2b68ff502b204bc7924275a722022cb5a902b098a02cc04596b509ba09d479f8f9d1df109d626e84c52d6a12fc71c939110ae02cc02b96f1011613f44308f8d1dde4284294856900ae5ad405d81690a8e223444887eb10fe09d4aae8f691f2a1aa468d8f9090c313f42b496b528563c2226ec4c5097e38e49c880b31f6e4a3c08085830ad25872262c4bf1c725ad40459018897f022c26296b52019022e26e888f2a5602cc9c880570b062d8cb78913f0512218405d942d2022022c8f9902909661a5c25f887b115a378c85385a51f99022e02b96f1011639c47c0408b80ae1294b7e96f1096654acbe78da1011614a47078e71025e41aa707c697098e52dc43c4da1a666056402b96f12a5636847388f329b431a5c6d04d55a66600ec03e80d92b792d8e26e888f1d6513760598b6284eb053475540b3a72200ec02b97992f1602cc47a827526f213725b1cd5516c64e447244b639aaa2d8c9c88f4a96c74e442598b6300ae3f24b788e391aaa383c70f94e310f621e43f58865261e000404a81491e4d387e7e48e391aaa4e448094e0f9d023e2484b8fd71e6215cc0198149234935565b18fc91c72355479e8e711c1e387c0b68e6e9e7b015cb788e789d5700ccac14d559f9238e47558f751f922d8c7558e3900ae5bc422285370076015cb5a808f0b06) (q (ReplayFast.packedGroup 6 0x2df40cd819724fe029c2bc85590aae598cb548b8516ba0d1453d867701e935961c28387161a038c06b965d16a2359453d548992860e1419d8341020e10f4a448b330d9e0e1cbd6c32d16195eae1bd837d018614cca0b57a7867a0cdc13e5799856a438aa02c44528c65012bcbd22b1ea55e56a31865d27595d3e46787eb2e9e21ec6d157938c764eb2bc3c68d0d1209042f9543d809250f42305781ab4e3c42bb8c47121dd5dbe0169336a8ff210ca3f576987e210eabb3d4992ab5405e2b69016a0fb014483e576591d65d8624a93b4ae9f163c3f4574d8a6614c497244e189c2137c0a1574b85aa4afaba4c8a511895a76aab86c08ab71e9c1c584110ab65a72b99c7210e860dceaaa8372a6db1b4c36a8503068217da3a5c35d2d011d1e3a386c50e95466634391329a1b0d741a149c987e207340cf441987fa4db220ac20d2cb90cbe20c832f082926ee1cf83931a1926a637191992899267620891892899263629b91f0931326244d4898d05d226724d4c2f305ce27224c4c9bb13120bb44d44d1187120e6c1cb8d10ae5b0ce41a08124a7e35644a4d93f0898f4fc4a4d84c6a21700bc885572184964c6e1288fa29ccb399498d571b89423f02a5bc767296d4ae622292b8a18b0984862509f8d5a427ab7ec6b12fa95aae0e296aaab870a7cae1441387b6104a51ec4bb1479512e061944aa8ff0f9ca3f56fb80b25f62b44c6f52f35572615195c889cb0d54b444105820a1392056c4b50159505e0489416acf71cbc24d56478186512ca8f56458e125912262c02f0989589e065821ca3fb00fc2e4827308c6087c06f91fcaba343acac15541805a54fe1d89302aa7300d49f7552d818605642978169027d530e29e8ff8a95f014c3ba93678d1a1a2415f85df26cd524625796faa91f12c4028944f8ad2591a9dcc08303424ee410680e4a78702dca809368a78315e47fc5341893a589a98dd1691ff94c463f487ed10ca2174a9d85fb08a14c2e2398b3ea41f11cc90752e3a28650ba850c4a5214147268e49660a4f300bcae8526f894e173caf492e2a45f00b41d851f9849652428dac4c3291e4c228c7c15f26a122e6980805d05a65ed445c512f874a064a845d301016e530a472c24b11c941f625494aea0cf1b5c2ea505f855e19a2822d0fd11fe43627e0c47509a13ef64fc82d89f771a244fc92909f5b0114b644d7d90ce21bc3f587e70ffe4f54a9c4d7b851246aa6a5d13926a934ae31a954099d71a7c16191f899cb1ad4bdc4ce3a26207f49264c738fea4a8a226c4bb289d0b1693c87fa8533080c9e141a1801e4d020c0c1a1058a0604265857f093e0474913803b0106005c02b805b1afa338c0a381d302c21d8415f84db089a46d414c444d89b600d4226809b18e64002671c0170076047407280e706ba352a639c29d0522417a226c7e921d643cc77041a18302132c24f84a103420474639808302c20c0415c4299a96e35ec69541a1858a0604265857b0afe127c24e84a1091a0afc08e922700763eec041801700ae016c02c85071afa068414c835d1a96039c0b08fad089a59ec6678ce319d6142c672444daaca11327d6c26b04e63eb47448e910d6a39727d6ce790b4611326a5c11d01c6352a14cc03b023a03ac072913903a605840a9958107020a641358273044a0b748bb89f92fcd0a6614c8e409afb4e8c1b58d5da3a203aa6a5d2d107de0fec0eb4c738302132c08e9227007631cc041801707f603941ae92d098e70604265857f023a489c01d81d72dfa005c8c74bc985ee2ada45dcae915da192c5724875879a0f5c39683828ecb04740b081d6858b0604265857f058a127c24e876510ea22ec84390830d2a4214168803b262122ee80786a720ed21d62bf96430af6068608e81a11a96144c5e447658afe15ecb21876510ea068427e907d1176420243ac87520821a9c82248bb8e12352a43ac6af0d56421a3b2d6432106422c82187090d6a352a162c49f093a402c0c084cb0af615fc24e84a130060b147368e691caa1abc27e81a0858b0604265857b093e1274250848b058a40fc08e922709fa020c02b805b00b209cc13d83430a0e3eb41f783fb03ae4c8c0b08fbd057a31ca162c181099615ec2bf849d057e0b1484086af023a020c1238273225e3f02162c4fd0302132c2bd857f093a0684357900e8343489c02c85071a7506066ae82c52616135423a849f093a12840d093c92a4648340c0850700ae520c045811d251e1d946be8235057a21d49b4836306d60d740f088a72272265c45d8ccb20c135f604580572ee25c6a0d0c2c5093a3ad415f8bcd1aba0b1498584d508ea127c24e87e90eca41840d0829d1f7e00cc04b4765823a00ec0b08d7d0eca0784214971b303a4cd20d0c11d1afa0684b8d826f2a59068608e8d7d00764edc135801700b6016496892dd05c64c6c19181df01d60dbc0d09139132e49bc0fe4d5d858a127c24e9076858b4c2c26a8475093e0afc01a82c51aba136c857904f1dba44ac8798fd10fee1fac42d8095012e051c14482911b5a419a6aec2c52616135423a849f241a060402b9483011642bc827811d251e5f9c8958fd0858b4c2c26a8475093e127416293c9241a015ca41942d203a01540c0922f10b2219427e901f0b464f047f386ab1aba110cc239022a45f44849178fa32fce5e2a162c4d508ea) (ReplayFast.packedGroup 6 0xa1e13284031ac20104a2387610f121284b1b8c99013e578417284bd011a1c1c14383110cb21ca42008abd0c1a558c46f88d9118e20c436095f30ce207e458b8c930df21d8c36985db21b611bc3174729993219641a8872907b60f8457f8b210dfa1c9c3b147298ec21e2425e87291576245c306872b0ec61b4436d86cf0e16237c46386c10ce21914269849b0af214d2395c9172a111ca638387610f1212f406b86fd0ec61b4c38d872b0e521c9c24d84d1003611144a3890d00f6176c306847d0c560444363c67121b519663b08789163624ec2008b090dfa54243b1440186a21002143c26506a2358402094470ec21e24250963719325784172874b050e2c6c2008b08850f57846b0874b04ca0d4402094470ec21e24250963719320b9414385f90c0e324c58b8b0508031b8c4c24287abc235843a5804121c60c041328351288e1d843c484a12c6e326417284bd050e10043da872709aa1d8c30f86db0e1623848bf8659110a2bc43638b068cb32bcc3638b1888030d44200865913520e1c590867715e519665788677161d100636088c51182236c8e2870b289a1b145789505161d0a1e6b0826508060104a2387610e0e0a1c3e68d610082511c3b085792bc21d2c871830104ca100c2509637193248ac04684d1080211f422295092c21100604584710332100447a98392bf50a1e5ae876084cb358402094470ec21e2425090e32bc20b9425e826506020c1c3a58af5165e2c0432c8b31069623eca2686c711be2cb446386c10ce219dc59a87b509aa187c14348fb8bf2181c6498b2a8cb318543b042659ac20104a238761094258dc64c90e32bc212f432c8265068a0d541a4968116161f0458046598ec21e241728abf159a2af43db83030f822b4c55c8acf07ce1c9433b81110bf2181c6498ac884cb358402094470ec21e2425096371932027caf082e5245602341328b2f16220c4432c8b310c1a23ec46b91c514f62d763da927e94f72cbc48f8789097a2cd43e683e70e4a15e40888673165a50dc529810b164e150c552819907f602c444980288217478c014810b0a0d23ee30695630e162c0437080e3164919663b084a10c2b1efc26942659ac20104a23876109421f0c26941118ed61b0446388fa81eb018c09240f180821284b1b90e31ac20b94915861517022df407a80f10f121e4c3d687ab170a2ccc5b4913707e60c0c1838b1f087a2bf456883e3067608b47b740f586a20d54599830715a103c65b98b7d094217e430a8b810082027cb1b90e31ac20b9491584bd1e0a235c46f88c70d8219c40888b3306060c1c57e8ad10cb21b1c33b822d163e2de45c283e307e620e407880f51566522407c878726da2d72088c2e5097a2dcc2fc8b7d0082128404f861517023c1446f88c70d8223848bf881d11ae438c6b0826516f219d43398afd170a0c0489b8ad1163e08bc44283db107209645868417022253da132c2e5097a2dcc2fc8b7d0082128404f861517023c1446f88c70d8219c4470917f2c6e438c6b095e104ca2bf418090db0cb21b3c58f888507b62c34208841701ae0cb453d833703563592132c4030ce22df417282bf0cee0c445c2826504ee44dc2fb8b1f0d9e2214bd64b738c2a2e0402084a1013e438c1728b7d17ae2b44180830715fa2ccc1a887ad28c2181c3008b7316f216448ce546196fa12f43638b7904723c1446f88c70d8219c42fa4f058e1651343708b0d01c62d42363c2310cea1b1a5ebcb7d0c2a2e0402084a1013e58dc8718d612bc20b9491584bd011a091c1aa860d17ae2de41178659163e3c141818afd0cea0f8c36387890f261eac5c28b6907e610f419d8f6f81ea2acca4485848d8f1b0446288a511b6179c363870a9e0b358402084a12c6e091c046922b2bc2438c04f861517022f5c5bc8b7d0c1a2ccc18887ad1ede40cc3e785791e9a409c7828ffb02da35966b28ab29edf2df45c08b330f5a0ff41688b850f9219cc865465986f60fd432c4bd79ede50dc1aa824712860b9425e8b7d17ae0d0419c833d048609041bd80d500522bf41889135163e29ec06783e3087a065c586878915665184ab14bd78be618347d186cf0b222dcc0fc8b0d065a0d6c5eb4f6f85ca12f4114822d15fa0c0c5be8bd796661eb430691770bea2dcc338969d2d29185630a8b428ddb07e47d14615abc23584b2e8b0d05ca185431095b10dda2dca30ad5e11ac25974586804121c6511c172922b097a18545688301060e5a2c5be8afd16660d1c5eb8b790cea32545b995b90bf6433445188a11062230418d86c10d7e1024aba8f6e97af46743678bd68c2b5ebc30a8b730c122df230ac6f30c2a2de43018b7caf5f59745868fa303f22dcc22186f308b232ac5a880eb14f604142868b5cab6317e431386210c362b445b98b79069207e411795b0a9ef035c53d5489894258dc0208d6106f62c7c4a1809f21c65784915808d16fa49fc268857929ee2ccca4490010f361eb45c28b8125f21cbc8d787810d0a0c42a7bc303060e53dcad5843d15fa2b445868a7b068a0d9c11680f3170220fc47095630f26144c5c2855516b952261c38b0d01ae597453d8b8103561eb47a94d65894258dc020838506f62c7c04f95e1245652246b28b32a913438caf082e5070a0234181830715fa2b4411683e301ea041ca4491350332598e2bc927e81eb))) (q (ReplayFast.packedGroup 6 0x330e06585a90be5330603980b900c13276500821519224ffa5f7c60516e9280610a8a0119222fbc1434c9187de0904c1e4bef940208542fc835f17de507a61cc60316ed2fbe89d913297cf28240cb4a3787e21084b5292a8946707540924a01940208541864a01842a271c44e85f906be08644988a45050e26fc2f985f50c824e2210ac89d04d64f9444e8213138e0d7c21082152f65271e44e85f901be0d7c2cf89c704d62804210821517de28a623e847f093a554a500c9c7113a09ac9f249c7946628042cf889d1452081c1818287138a45944df8073307a01841f880b8938b167c4e389c494532274023889d0b3e08840f28fdb1402167c2108a2909120a1c4df983c94672d043058ac0945b2fd43058c38945322742cf954d01be554c2fc89909403167c44e80df091e035c51095532a9a123c2fc969b1323075408e84d3090122761af975d2cba2644143899101be5a0c500848f01ae0d7cbae924d1262126419686cd2cba17e41658305060e1a2c51488f5145a075421b84d3090222743c08a332d2e40048f889591acd28b6b4d8902945317e48ac807917dd2646500835f2eba24c424c832d0d9e1b44b2e85f913220c1410a909521ad264606b80df14425a6c0ea89910c1628dc50c85090a0a28a2510c9770c162552500c35f065a1b3c06b96832cba5d742fc82cb140260f421983f317ce32442f98a2d1442348c6298d6b1ada35bc1c88c9b8f164002510ca2116e128b65169001193617fcb124c9b96ee182c661878b198932461af832d0d9e5974bae85f9050617cc03c8c4b97de35146a086011a852fbe44e8b3c97cf0d7cb2e975d0bf22f9c183828300f2339a5f3c35f065a1b3cb2e975d0bf217cc1434a0186be035c06580db2d065974bae8a0111e626fc1434a6198be17fc5fe4a2d945a0e4c1d18bf30c16309a516ca2d07222ffc3058c68945b349c2ff8c90944318145644a099bca04f2503cc5918460e4c60549bf847a26fa500c33d1402085447a84450bf211f4503889d14112806143824109261224332861c939b0e4c7cc49c78c16181c4cf49c5934629543048a448c3b452467e42cb86be0fb416593b906590a1e1438cc11ae218746b549bf84864592165c3ed06be035c5f382cb25a245124d9ce7909b641d24cac6972161264e372864b0cf64e3a2abc5571326180c6a049939936155e2fd860919390b2e165917b06be0fb41be834317de10e406b8be706f636f439a86d3226e48d49ab9165048a1a349b6835f087212246de95ab01be1a342f7935b1366264c96d86170aae067c04591448aaf1f1c29b8557188a28b44df86dd132a142c50049bf94c226fc52a89cd0cee0e8c83449938f8e36f41af82192eea067c29b8557145a264c5308a55148a273433b864b2169264e36e89950a16264c50b8a2107d627124caca2f138e265451383eb86aa0faa4d9c4391b7a186c9e2812485970d7c1f6837d06862fbc21c8735226e48d406b8be7269a56ac9ab917b01be0c0c11f82cb22ca067c244866b1ece1f142ab8c45136628b650f8a2d0a1629724d9c93f189626cc50b83a30c9e3ff2625c50b125531164b589670a1625e25f7c1c9039e2f9e1f68be7260a0dea5f3c4911edd2f965f28be7188a150c6284be78a7e14f46254be597ce2f9429d8beea8c3017c05a544980be0b2c05d540f8196036c06f9165125a249cb29850912554ee6366837ca6db17e42f75367969a2d642858b7aa6af07941a1531ba8265d72961c35f068608dc119916581b65b82479c23711e521164229164a3cb09ccb0d517591a65264ac450cf8a2256220d0c08303424b0c9dc41bb82d6433c0dd4685892a15948f2868507fa15e43c0511b8c86126a870c4f52af13dbe24597aa9e0b00c499b40f782e203da720c053261e1a74bb34d698c7602dc169902b2aa202e434690e10cc9359602984b526cd32f638891310de2199265dc039014132e602b80b700fa01fca4194d52c813266257885910ba43ac432887d192f5174ac4853d0981320625494af276a400443c86b311a531e67f983a51c812f5e106874a91e708cc014476f8dbe181c38543eb8cee1e4c1f5870b11e61dba5bcc72f0efd2dce19295fc96bb13f42b5851c965b127c3354b21811e446a58cc46f2d6d2c5e3bc83fb0ac1141e05a805d0a0d1b8e371944d28922362585cb0b1f5e4c6c6da4b0b961641341258dec961709341278dd08b4b16ac2d2907481e32c6458580f1162e1cfc9158f490942134c2b38b21025e4072590d66320492c6625096371e012c5e0209447204104be258812e961735847fb488d8ada14a40b684b12fc64d5c4468005281d2c16222847c960318243764af189ea56e24d0c6cd134129ee2ca81ea930b155ca1648fb8dae1b4c29a48c198fe31e433b8c808b37009c0f586d70da6166cbf7472b8dae1b3c27b472981fa15640cd46598c0617ec64b461d8c0632f2143c2870c3a32ec2fe8cbe8c3b182c3028d6888035a7438542878c1a18043038cb884cb555c38540f1894258dc0208d61288e02340788c9904ca0a1c200431b868e0c6a30ac61d233910063b082e5080219643b18615127e542232cc6f10dfa2c2a200c7610f120d1c20087630df21bc458e8b71063722141c39175063510063b087890e3610041ed8885070e565c427440192365422088c6730221) (q (ReplayFast.packedGroup 6 0x7244e0497992e60914245835f02021414368832d03ca227421996a90ac125ce122848b0912123c06b825d05960d7c0ea8a33138e132c0459165019627044b987bd0b061594219850503ca1b4419641ff83fe48ec8574973848a09740ea896d899616224b3c96d12ed18761c98c088b0f308462789cd181109161af8245065a1b4406f975d249a5a0cb2e80d7229215c412e82150b0e10dc219812500f201cc691862b2b52324411e8c450c3a459424c86648b0f5aa41af8245065a1b4406f975d249a5a0cb2e80d7229215c412e821512ce161c053897312b225ec21095a7132211d4ad4858912f1264684395671d1925ee2b880d7048a5974b41896712e625642c380a72d520d7c19686d101be5d749269149042a56ac0ea850512f11f463e8848092f32f942b18e87015e42024b9c35f048a0cb436680df2eba4934b2e825d07e622743c095ab132243449654959998a1e7c3c58c668b0f259c12e96a906be091419686cf0da2037cbae924d2d06597406b91490ae208544b9889d307a1084ad3808b00f225644b784752e5e31442c395a9271212542b24973ad520cf4a2495ab03aa25bc4b98c4d0f4231924b9c79f193925be76b80af1c15259e122965d01ae15c454c42458ae2035c12293a312de259c54c496f81ae15c406f8a8c92d7032c06d830307de35ba4b3c51512ce15c406b8a9092cf0d7c06f857101ae0cac4b3825d03aa28cc4e38079120625bc8b2424586be037c2b880d70656259c0f680cb01b6097410a82e5086e0494031807900e609144b587c312de00a44aa897312f60d54272918504b525be10381e51fb525ae122835f01be15c406b832b12ce097421b812500e625ac4b6c9650a2a25b2122c25d01b60d7c21b812500f201cc12280df0ae2035c4b74245acbe1884219861b03ca0914110496f86be0cac4b3897712d735b48b2496792ce594c4b5850b0a1225e4a93896e9bcb09b403c8203160a4592514c9bf0c5628a2122c3030489349e315847c98bf25944bb850b12d125660458e072ace3b4a2b8c571028e0b2c06581430916256251bc147186915c662f8147186a28dc62f857104ba0854693842101b6032c08e8b051adf0d7cc1e92c32f820c326a0ce7917f63fea61ac0db013908860f28220946f0d7c51b8d412eba172410580cb18be15c40a3825d05960d7c18683ef307a30d411f81d5023a35bc8b24a3798be051c16580db013a28dc8684d4198be3504315965d25b64e8c6b6c1e5086535066a08c5f828e317c6b6825d26664524250811d08f135b61af9455042a097462f81d5084210dc1838571023a4e8c6b68e79307a18ac4df84451adf5b9423c4d6d98be0b2c21081c91ada0474144835f021e35bc0a68d9d307a00b4a2491d71d3135be1a18dd5289200b48eb8ecc9adb051cb524c5f828e0b2c62f848b1ada032c0a14d6d98be123424483070ae2051c10a835f255230dc9a8975d065a5974367862b137e4e242fb4d67a2ca01cc0924c5f828e25644d9d149255125660a382cb06be032c8a48a37136660f22b8c57103aa5a6a2b8c959012202341af92a9086e15c4b4082a32bdd15c6048808d091e4aa421b895909a612640478215021e047462f90911bda39e48598edb0ae256fa62fc25d01be047423c9379249a086415d4959828e0b2c4ac83911fed25661af80df04ba12642478091011a5a044ac8a330f8601e4a674959a55210dc3b093712dc64d6c4ac425d924209725fdc14d1e5126ceb5281c92f422702231cc07183e0e4c6214423aaca39aa12ec25d0e02037c5fd80db08c6035c37b8215021e26cc26a8423084207249bb8437307a512462f90d10c61317e7d19075006e42448598ded1db615c4ad144239366035c06d825d0e021bdc37e821505960d7c62f842319fb31740924c5f89aa5aa4ad596a5067a0fcc67e83070c62359c8a482a9091a30dc9c48c5e9acf56ac1f98a371a8b314485949b384ba1c0406d80d70dee0b2c4d98631060e434467ec09d19f926ce0ea835f136603c409281d518ba108c2c449b3842a075406b80cb05960d7c092808b13825a944d94c5d91ea4f125fdc32b04b926ce6938a8a84bb0d7c62e84372746075426a811d0842032c06d80df13660cb49b882a31a8a60f40f297a904ba088498d823f061926ce1af832d18ba10dc9d18d450842032c06d89b306060c14c1e81e5047e08842d48bfb282526ce62e843706be0cb49d18d4501ae108410a80df26a236f4186821923d226ca6a2c26d0c6218bc10c8d409a872dac5aa85431559348e69190089a8332441864d279a4e43d470a4d279a4e3c6c0a78eec9a4f05340a48f649a47559c7254c5d98ba0b2c06b95ab06be0cb49a88cfd946e2a2a673d0610e7e41da662cc6518d21e4c6354c51a9b632743d2878d18a1327663487ab189d318e14e900a986f419461b8f8098bf40cca6d909f205d31761af832d18ba09ac0924c5d88464f149f24c3782963ca261ad351186908562fc965f042930d695497a114112ff661b8bf512c6180c4df8c3497f711142e94be7987630741c98c04940328045f38bf90c022fea5f3c60d18b928065fe8c630c06317a4f4c66b2f4a534a4e0c3f117cd256608e8480872325644e089e9072225ea4e3c073146513a627487390db122761f9983c842b327444e8215061a271c10c937b1401) (ReplayFast.packedGroup 6 0x18c21f5c35f0ae2035c1f5820a8fa32fd45f38c17180a0b9c7f042038bf20d7c13f915100ea01c403c820312c2258c0144425884a298462b4425884a2fdc2fe8bf8884b18143058c528723082c06b857106be0e441f5ca072eb90e462b880d7041628042fc835f07220cb436785f2872315c406b820b0fa2553450080df2aa60e4410585f9113a078c16580df06be0fac4e384248fa3288449844258b322f921f5c7c7087e04743e8439181be078c2b880d704160d7cb408425140e0e4406d85f922a201c403c8c4b12ce330a1c8c25d307a15c406b820b06be5a040f18425140e0e441f8889d07d62a62503c5f9042645dc500439181ae15c406f8a2884170d7c10586fd140e0e42514ca8d0dc22a62503c7c10e29240e02b80ba91ef19dca82439183c6082c212839101ae15c406f8a910a2a2a32212c1d50f8610fa1c8c57101ae2a621bacab51519082e105889d06ea078c1c8811d0f8e10fa1c8c0d701be15c4c1e835f024a10945a9420b86be082c06b8571113a0b2c06f86f72cba081c38a91f7024a0e4430ec90317c90e460398a8a86eb082c06b8571307a0fc412e889d03c60b2c0ea843f0f121f14542835f01be0f64a2a839106ea308c5f48c5b187a315c4d9817317ee0834bd3807918650dd630e8a9682e71c8411683552d26235c42191c5107259dc0b983748c3b0d7c06f83d928aa0e4447b8c2b0e3a187247bc721153a187632586e523ba23dc4458740872330a46358c1b188631646328c690e4a1bac33b876b11f2236cb498bff024a01e461d420b83c63f9c165825d0ae228a406b81e304160e44604861d05d231941c98c248c3b15c406b8a8288c73f849528ffc87233f842cf8a83254a199c7fe420b9452035c2b8825d113a078c165820b1fc20e44b2e861d0426118c6008bf105da303230ecc1918160ba462a43919fc2037c1af8a932eba084c1c88463a54a3ff42e18ffa872330446038c131806303c5f886e70f1651fc46b96928417035c2b8983d0596037c503846304160754212861d2746145460a420b86be5d74105839098431884b2f439181be0b2c2b880d7072222741af812517ca01cc5f34c15984e31a41c98c0e9813305460d8393180126ce37086e718d10fae5428a9d13662a5c5408a930c0e0faa514c57103c6037c514843f03aa073c5a9ca8d2746567a55ac515153128a62b880d7156a54840f180cb01b6452404e848901ae0ad45148a8a956b0d7c8fb8124946f31a4624850b18851876610861d189d28b65498a990c162a02514c043011a01cc0148207013926ce5488a7f0a7e2a72318ca2d186515c6c1e83f10596051cb52857103aa051c318848d136518c61af81e30ae2075421f87c3255218c451b94551452270625386648c6315c40ea92a9146e078c4e0835f28aa037c16581e3113a15c40ea843f0f864aa404687c5040e083431889c717c9270632382b48ae3051cc1e83f1059615c4b5289c1255128a67fe8f8302963caa4e0ca29028e037c4e082cb307a0fc40f18571113a0d7c5a98c3528aa3024adc8ab5200930260a395209673079c36c4ab5828e037c04696a5156a081c5f2807322922ce44b981011fee0c548f98f2297cb0cac06580db22ca16a424884932ca613a255ac35f065a1b44ad4856315692d4e5148147011a60f41f880db113a078c1af92830912129c2528973200a064c030809d22ca081c19686d10a062ad618a8fcd2096423ca7790a89453051c2b8835f2b8204924e0c14703c615c421f87c1059660f41f896a5028e0d7cb40808d01b6452404e848928aa2f5c1038d670c6355343188c3692f3053472b45879b3a36240a68dd48ae30b2c44e983d07e210949d181472d4a037c2c3856312f215c44e08a2926424602514cb51139b14545c049c193820e545898515163927068008f190f4204ac58e4979a7462c545b38b6b0ac214b48c08b69072a326a4b9c48b0ac1161e0a396a50b0e3fe422b952124561d848f88b15072a2da22c3c31521a61b4436a875f0b0e2c545568b6902560e5478c45878ae214fc5c1851516a515c655484818a2a2ac218acd43062a2ad429d8aaa88af4a4c7fc43158a7a14fc5af425d87de60f2122c0b505b108560e483f1033507fe1f7823f3079078e1228489091e09741af81e300e6049421092c304ba091422b81e306be01cc09284372746108406d80cb0912123c06f81ff042a51546b74215945260f20ffd75d307a090c69341e384ba0914244848f06be45940f1832d1bca081c4b5830c83c70914247848922ca078c1af80cb2636115c06b8215062a1bdc1958481094e30d41448307286e18ac80481ff1f45120619586f7048a123c244916506be032c98d80db08ae09742b8812508424b0cc1e823d1ade18ac15d849f090115c619580cb06be091412e86f7091e12248b2931b08ae085403c94370c56348a22bc0cb08ae0914247825d08aa1274244835f00e60494210843727464b0cc1e82430c5611fa22bc2cb01ae0d7c122825d283a25ec22b848f091200a4245848d275a127499989730ae225e42af89c1084210dcc1e876103ca0aec8f8858693830914245825d08ae123c244802912f225cc16580d706be50744bd855f091a4eb424e93330ae2085409284732cbe270444e843317ca1d8462890be93830794b4182bb1e9a161cbbc909092f7)))) (q (q (ReplayFast.packedGroup 6 0x53f4529876b024e14dc10a88c118fe32443398c7c938f01e451945718ae2054421681d507720eec1af8125064a24944c949bfa9fa294c093853704290b2e37382ca8ae3054406580db0f7a107c1dc83a7077a0e141af890f0ae224440ff4989aca6262220fc0771842107a4c9ce471fce0a347cf496192c2391a0ffc3ef03fe542a4c4c445089212244f485da92f30fcc3dd844092e30a547f349678e62445a03bc0df00ed0c5601e831492c7122c1f883f30ac9187630e916a924b00e404e42cb86e653e438e8cda82f305e47c1407780ee2cec0a883bd077201dc56e82cb0ca22d0a165c2cb2041108e39083eb2aaa0dca20fc6f702a20d7cb2f8715085e107c092983d04ce4f1203bc2cb02a20ee41dd83a7077a0e141af80770dee1c54b2f8789085a1eec30d80db064a0274211856315ca2bb456c8aef15ce2ba437283e70ce65582404c2952041082e6648c9119fd05ce25791b48257064c821407782a20ee41af812b00ee28cc2744077825605cc165815107720ef403b88bb209d01de105812b00ee2494165815107720eec1d3842b0836022c0658325141220242c484e89013136ca78847510123efc83b85a5181524960a883b90776108e04e8e46825705cc10582cb02a20ee41dd83bd0846249403c8077025602744b18e7f1cae39ec21586511c420c942ba8e3503ee32da4b1c2cb02a20c944b0cf9f128b0a6c8104925859605441dc83bb06be049406d8325085602748b5412b82e63f9c0a883bb0596082c0b9842300f210ac20d80cb064a0e9c045897b14120ef40958b610a2a2d2a404c4db04c1108e165815107720eec1d3835f03aa28cc2c4807900ee5824a78847501960c948b5841b01160c342118a09192224c4143917d12e235ba211c08b061a32441438fa3084602bc14d908282e70b2c0a883b9077605cc0ea80db064a02742f584e882e70b9410582cb02a20ee41dd83a7077a0d7c092844101b60c9403c83d907e20fcc1f7809d02e617aeb7f880882e72ba45758ab70c1a05ca105c2cb02a20ee41dd835f085e10b409280db064a01e4039820b0bd613a404e8563101339ec30ec28f1c6917ae1dc83bb013a0c948b584e995c62bac28a8ade841705441dc83bb06be10bc06d809d064a032c20f842d074e1ef427485eb050e187440484912a163e8c89a8a09041520260a883b909d20c942f582871f460eec06d809d074e21fc105461d9fce5a444c445eb82a20ca406580db07720e9c1de8c91307a08f430e84990e7248cc40444e982a20ca406580db07720e9c1de862b192260f42f5823d0c3a12642749653101326fc3e8c9891fcd126624c96208c3b125c248802882e72b545768ad915d62a845778ab70dba1e2c0b9419787e218740cb47459c32402a095cb81159e2dc4095865103ee3bda2b8c57115aa0f8c56c463187e2272430ec08b088115c656a8ae915da2bac57786770dba1e34ab04563adfe45aa1c8c449307a4b440f4802886eb07549f2431584be0882105d17d04150b2e0a883b9077a199a130cf3f1ed508de6c38e5b049e38ba095ca99163a04ac558423387ce5cca105ca81152607dc5414203894611920f1c563169105460f1835f04060cf421c81d502a2037c119823701b6032c1058261005224b449e851512490986010940e84175974130965e82a30d7c0f18203067a10e40e781c903aa10ec16580df04160544b4087b701b6032c1c88375062a412a1bacfe112e645244bc837487230cf421c81c9039e5a940f2843b0f821edc0ea8391090215c4121868f062a485c08e96a50202115c9a2922b2a4211e43178c9f212e5bf49b343158a6e040418a4571925a00a40469697128a241c29f8456890324ec48982ed12190e4619e823f2d2224b4a85892704bb145449f415184160d7c0f18203067a10e40e781c90596037c0a8965d2c9e5a9412e83910902079419e823f2d222f92240c481072a3c640958aa3153e0bb45574481957a2c6c1768af28723078c7f3425d86be078c101833d08720b2c0e481cf04162c7c1c8820302a259740f2825d15a10e461ba812b1565097606580db128625045be802905da07fc57e415184ba05441658b1d06be078c101833d0872075416585151629054612e835f03c6080c19e843903aa082c21d878903920e44373839506e623c4404815087d70f948e6415183460544095848115590e461af81e304060cf421c81d516d2273412e4375ad4a3c3a12ec0df16a2082c1af81e304060cf421c81cf03920b2c06f825d18f6348409583952d4a3c6212ec20b06be078c101833d08761e2421c81c90596037c36e825d06ea18141c883951fc2094408e8dd48723037c4f289e3137e347a1bac7890dba5a4c46c888b16260dce1ca874484bb31bc64783e502560e5439083730e89082e10581e304060d7c19e8439039e075406f83751521082e105835f03c6080c19e843b0872073c11482cb01be5974b2787c103da0794b2f825d07222f940ff83eb18422a6c54b8a85153a2a4c4c98a9487d718b4a2a87d087230cf400a969122bd09760f282430c39082e2fc835f03c6080c19e8439039e075406f811d2cbe259c2fc965f17fa280458289be8407082c2fc965f0416035c065857103c60d7c1018391091e122412e931b14590976c1e85710196035c10581e304060fc412e83eb1982) (q (ReplayFast.packedGroup 6 0x539a4aac3670f8a4742476c3f3252123a61928047300106d60da91c129e5239e1fd934a91870fecbf048c18dd20e6418c489d8dea5bd21e4c3c9230121de1dd9750909b007c1dc8341244a48c2424c135233d211e44d8834908b2de48ca866a9087039c075832502cd1f463e8805b00b2609a3e8c07d00fe099c87447498c6a12ec43b46cb8eea49c231cc14902d629fa318cb771d522d5a317c70909fa093c659458b822a29e2055c63900626114056885b015515c6300893a89e3178427e8cae89d311d4c3b44998d2a47d2229c88b1185108e15f841f91d2481220dc2db01710fae0168648872312749d34375858612ecb18437380a65bca1b8c34b1351098e2529664842b058c9994173961a0e1c58f40ab809e12bc89084510c9a130ca7581732c1a21e4116835321d6094c055881707d203cc41c420b8b9650120cbc04f2ae5007e00f835f00ee04920a8cb6716d21e2c5b5407782a20ee41dd8c3502a210ac0cb841f0772037c1928076803f047400f41ff80b601fa00fc151064a007a0f1c2f32099036e5f78b7a813b3f8c14a8e4280eb112424983e2803f037c0cb8151003e01d4216841f077201de4c984e880eb05441dc83bb1249007e0a88325003d01ce01a91a708a501c639c9232803f0d7c03b80cb01b6037c0388197083e1c040a883b907760e9c1de80750836078c00f862f307a2624968823d00521264247845f0cd60faa00fc1e302a20e9c1af83bd07760ee403b8701083e065c03880df01b6032c03a807308e60274186801f0932082c2ed83e30cd6123c014401f803e009c0ff41e382a20e9c1dd835f00ee032c1de83b90e02107c0cb807101be036c03a81e300e60c34a2f83bb0772085438083bd0932082cb51866b0ba9082e20d83bd07721b4c1c8913b0f02123c49484d30cd625848f889b483c7106c62e407588820cf41f883f307de2624b5287d100ea08540f1807322ee327c8be8d4483c70cf41b94075867a01d4039837080eb18bc2c880750bb6117c246868d256501d6a3e92b280e301dc380815107720ef41af821300ea01e4038820b01be032c131845f06ea09e422081e30bb619ac53d849883c70fc40cb80df113a135420f86d70a0a078a1bacf350885098e105807100ea108a0cbc0770e0205441dc83bd06be075406f8571032e084c4e380db01960dd4038820b04c6108e247837393120dc653d802884c713442c4420b867a098c22041978ae2075403b870102a20ee41de835f064a065c519820b0b120b2e23a84710885082e4b6866b0b1211d423885930bb1065e0a8832501b615c40ea80df00ee1c040cb85910416176c9558588841701dc1af857103aa082c22083ef032e16441f9833d06e5082e0a8835f03aa106c67e419782a20c94105819703aa107c1dc83a7077a0b2c1b843ebaffa110a1f3c78b15a50f8e22284890cd6176a1b9d47d0bed0b2e049862f193e3e8c165829b205d0dc620f807702a20ee41dd862f193e0c9410a8e4a85975e9443f917c842b47ac8dd84428417082c0a883bb083e2a62105c15107760d7c0ea857104160fbc220821512ae25544b5421582a20ef41dd841f01be08541058c911402065c1d38385059630a4632837312b231acb49837111ad0dcea868a36859705441de83bb083e075406f821506be15c41f7844107720e9c1c282cb113a543489d82290f021c6c1b9879f187e142c623437386aa0b941c2969311be236440e888b04a61d0c14d8d611ca10b2e10a89592d260f8c46c888b1392319c1f38844841705441dd8a85083e05441dd83a7077a082a10ac9b30dba310a105c38515022a6c54c8a8722ce211c46d84e5152d065e0a883b907762a0c0a883b9077a2bb420f815107722bac0a883b9074e2b640cb820b02a20ee455b87210dce05441dc838506aa08541f283eb108e212447883730f160b2c44e950d045220f407c8cf6859705441dc8d02842b1b9c0a883b9070a085421182cb15dd108e42488f106e60cd63c58aee842b15c40a883b9042a2a82165c7210f1653e447391c5137e31d20cbc0df083e05441dc83a7190a33c466983550e420b2c67a878b032d0b2e06f8151074e0ee46698571070a2274a868215045233b463883e507d603e419a419783aa037c0a883a70772334c390841f19e21b742b883bb070a0d7c1b988e710860fac0928c71019618c40cb95ff12f5082e06f841f02a20ee41d388c1041632146788cd309ca1b743cf966906e5082e0a88385074e0ee42b888c10dce082ca86821505961e7c21184e511b2222c1b9850b19a9108e641842318d90b2e373841f00ee05441dc83a7070a335c67c872109ae31dc1f588471092213436588f10b161d243238701064a13c422585da842b0fcc2ac87831f9e0852105c6e7083e05441dc83a7070a0b2c66b8d070f1a0f9cab086770ce6082a165c79f059623b447388db108647142728c8b19061c744df83eb18d9230606f841f02a20ee41d383bd191234146798cd906aa183437089cd1a121e4c46088d70e1527360a883bd01be0ee4679841f1a0a54342858cfa9183210c8e288c086e31c941f38843238a0dc43b58c1b0ce6324463049c98e42193c3a189b30dba31021f1cc03184a30a46158c1f184e193c38e89b30e8623b446d84e517e6271c60e437187c60dc2460c151077a0e141f3872507d6) (ReplayFast.packedGroup 6 0x144c4f74a5394a64002634c489002602841df809e94a70b9403b838514a5286e50d893a94a710fc9094a1b80ee286c5298f86980b245c1c3891a94a701dc1728b0d087e484c8004a1b8d6242da501d3b5225122a648f89430732245a227c4b5006a113c8d591cb10b20ba45e644afae9e545203bc445201e12248a68c7d143631c42578c7d1d1a01dc7f88a1b088a004c00d978504d638f45299364895f31f450180771fe2286c2228013003600d463b8c712f0a022c4c8824704d622a4257869d18d23f7c8009311180912be25780352ab65cd443c85a710ca588c7ef48a99dce22a47584c7798fa01dc7f88a1b09b631c42498449088a004c00d978525ee467463b4a5398fa3a3403b8ff1003621644328a531c16022c9808d912ef63a4a529ca53140531f603b8ff11436004c00d8c7d18f5294e2488c9914a63a1a63ec27926b931de34583012571280e50d8445140631d62fc84771245280e50d8c751cea01dc7f88445088e006cab380af08f2529c501909a98eb12248a640779436122403b8c75229a39d263ac0770912111463a914d1cd931d6244914d00ee286c2238c751d0e14042b484fd0b02288a63ac07718ee364400d8c75023a4cbc71e8037244e004c03d862709224f247058a53120224fc28c844e98ef111450d806318ed01de03b8a1b18f7111463bc479124501de50d807718ea0474491844520e2004c00d807b12024cbc3138fcb127e0a3428c91aa80ef31dc63a8923092612240138013095231ec0918079121a01dc49f93a30c42411cb778917126624ec33281f90d623f7203bc92318ea31dc2548c7b00f2243422395a91256046c2fc8c7f18fa0a44178819d123e01dc48b4c7f851a31f628591aa98f7248c2fc8013003601ec48086250c4e187c49d8933127e24dc358858d0dbe0d5c38588df113616bc146851b237931de63a8923088a004c00d84a9023a01ec480932f0c4e3f1449f8033051a146c8d94c759246286c222847698e31114bd44c6f84a22802636d08d0bc224da50dd6e50af6111c280943121592856222907a929b28544a68a1a9427004c00d963e929b111c28d850f129a56a45094c6b8df2174a634c4db04d60a9c95c425d84ba24b2633c08f0a5a446a105c4a30415085e10382170051319602c850498c30cec8df451fa88a147a62ec48d2df1316e012813f07660512097c56d025d316624f82a30cd5315e074983301c9315624f922898a74364a4d95a098a358ecac34c4f8bde313660491770d11312629695f6988f40041488ff097932f245744ad595d22adc1768ad4988b0cf42f989f89887597c8ae80ea98830f2c9aa4c3f8bb20a8c2e945f1867a1ddc2f84c3dad96581c43744d98d320a541ba82c3000213625f9c36917e51d7639386f10f661d721a5c34b0edd30ee20182f728dd0aae15591ea986f1cb43b14c35a2c2145c28d8cf0986749d401197de985714bcb0e4c298c2e584a613c4590dfe309626f84f690730fc41f780b881e703cc1ef883894c30fbc1828440908f0c1453048318632211c86a431d90620c72611c7a705ee10425ebc3c717ad30861d98848834300ec0d04c1f86c60c1c21d4c1d839e48c260dc363060e10e260cc60703f6067260bc35b077210e260ac351082e46243b746c18cea4334ba486c08fe71fcc04c4c13803a003407248ed8aa223b2608c0f3107d303e1ad83b90875303608b801e9817471cbde4c098d1209043464c078946173c3344c0580660a5c04b4c03894650f2600c5990be611240144bff8c761a222d2d0770b4a3efa3fac7f524c92ff63a6866497f30a347214bf7a43e08d4a9b45638c3a158c726446388c639941498e3e8c3b158c30e4b43807e4aaa58fcb43163d2fd60c2921897e708d44614bf1806a573a5f7c32521e22bca59cc7510eb24dc42e784f316722bca1ebc325055a0f5a5f4cb6916ce1e8c5944be78d620a54a454be589fa34f23e9c6350fa52ddeb098d3896bb1c245ae467d80a24ec425885e10cf92d86146948a96a7127c3344b5186760cdc0cf46618cb6198424d4b4b866e0cec0e3813503352d261e78ccb1fc12d0e5a18cdf0f1633725a1c7970f22341258fcd0919c21e8c6834b1d9bae039a58ad4632f252c4e1ad836304452c36249848905622bf656c866a95e70ab4a6c4ae58df613da56fc74d0ea648ca56cc7510eb248ca55ac24b005e2802559c33d066e0a1213ac22d05da09d2556c63b093e32f2550c02f29692a76297813e953700c402880690c065c0a54cc26b0022020c06b821c952f2164bb08a52952b09e496a87d0952711bc26849cd9b7a0c42459c635139922ae14a90fd115622cc875922122220004ae74a918d6e1aa47f0952b1ff92a3602784af00625b12543d38d02f6054c98e4a85a8ba526cb5d4a818f761e02530c363046a09f2529c85910ba23ac43e85671b4528de2509664945b14ac24d4a07806a281a514d48303352886018933924c92826ad0938f2e05281e9da95469403013c93287f5222127a602496c8897f18d434984be93cb0a6c90249cd8d2643924e4c68d0b2e17ca4e3c59f006a37024dfc5cf28d24dc24dac49f2dc635a426849b380a2019403449a98c06234a4c4c49d08de11824bdd52f0169225e151889692db44d402e830d2f6a36f24b5ca81152e0bdc544495987be43ec46049578f66))) (q (ReplayFast.packedGroup 6 0x37f4a588f9285bf25bc85982df1322282c166803509261224334859f08a221644328c6d2ef61a746f44c6d859a4ae424984890cd619a42238c8a92df25bc16fc99118b60b3424984890892111400d847b190a4324057866b226a520c4da893b05be436c6364c8589b632140288035059a124c24484470cd219ac95c859f08a22164432930f191757dc3938c4d207132164c88dcc98b711148078c85074a316a642cc5b059a0a942228027002639b4642859f0b4616ac74692eb1c79321622282a51cda26446c8803108a2218c3f38445054a39b44c88d91006201dc1138e2a98b70a947288ff1052a0b344884c51852a40da530d58909f250024d8cc471fe20b3403b89b1200126464c8901b18fe298401a82cd00ee009c6288ff112223d241468295188e566443d885b08a2167c85b8af31fa931465308077132231fc222808b015e17e423b8c5b141a3e1c25480352b3215cc43d8879239e216c432850b08a217f42334a61888a264463f807709223dcc83884a90ae6130443d87eb14c2022c76b9457210216246284a6180ee11147b982cd004e3fc49ea8fc514c2580413984770b122812530d001188e46924d8c43f136126461528449088a004c00d8a611fe25d044c88923142624ec49f860d0c022434641d19d126d29861668077122224ec17a82e905e6247c489890d06c6298262dc013003632d489e8080987f111c49f851b0a1e2404ad4892a942b009c009801b004a24b2166cc7f059a30fc50a84eb0922004c012887f02b60ebc0764a159af6285261fcf2f05122854ab687ed10ba5b041448a152ada1fb442e92ff142a00d4144956d0fda26b40098025059a2c7408795b713de05246f98013004a0b3458e8c3f13de0a2450a956d0fde486c22395a9241a05a4a12892a987f3b044f78289142a55b43f490eb006a0b349f7945d02d23c2c5e7c49118b5268e35887f290931a94a4542cd851201dc22484450026006c80088491276321463f82cd179e0c0486d89a3187e3dcc8439741190530fe424893b190a2f3c22482cd21b60c044d196e518fe006c05780b52afe30fc636ca53219530fe63f8849091232145e78289006a40044f7814f01361fb442e92ff09d611442cf8449059a436c18096e5054a124c0138013004a18ac9d1822305761994b9e80ea979f0b3463f8c851276212480082a500ee1224222801300362f3cba084d1191626445098c3f1ea6053c9ef8607127d30fe2228c6c979f006c89a82cd18fe24ec800828900ee11145e78c3f1ee6378476b908d2bba1fa4644d0eb10ca4c3261fcc7f190a02bc2fc8b04934717e422484451346266c304860d148230fc5264bcf909225be24484d0859b321449d884900ee124c2248c9b12de2f3c166868b233a17cc19c833d087a0c42166c4890892004c00d8301059a13442f98c89196a01ec5824bcf92de31fc6428445210e2f3c16980ae979f1114843801b226a02ba4b7cc9b18fe3214424900105120a9403b84450026006c2fc9741179e44d44b780af2a763dcc6f088670fd657725e7c01b1092004c64297410bf2326c63f82a5088a0afc169896f015e12d4a9d8de1179e487264dcc7f190a2124152807709261114009801b0bbe4b7c34582bf0602326c2fc9741015e25bc7b98de1096a045464ec02d23b5326e63f8c85127611144d180af210d268e22484450c02180c2fd89a3187e2662647c6010c06268a645c4490026006c8ce85f300f60cf412095ab06213226249868b149a0c04306899a987f1bcc61f4c8580ee10fc7f89001242627ba641cde1005a39ca63ec2390bed294e49b8673128d286e0a787f29093212450d82a50512294c800844518fa39b476b814f220131f61448a5318fa31fe1528e5098fb053c2578ee094a70a9403b84451c563dccc228e9c943701dc7c3884914a601dc800814f14360a2404c87e910ca124c222808b18fa37847989703211a177c96f4c7da96237ca529c077054a21242228e6d1c56294c04594b11b21294e15280771c56286c800484985120a9473a844520e200d480080771efa053c04d87ed10ba21245298ff109b602bc22882a30b4e3f2a424c07720023df44248a1b887e484c7f8484980ee006c7ba930121490a96152901b00ee212450d891f0912004c050809f288e58f250dc84918ee0aa41588a1a98ef122400980a093c31bfc076484981e2212403b84890026028404f963d123d2126424848913c258b480049e1abc2278250dd00113c33fc42029796909303c47f88849142a40dc7d491191b99212642490010912599243bc9d1071e2782424d5c100ee5824078963d1fe2484cbcb4677948626643068a44854b004c50d8ff1288e286c7f88489116a286c7f880770912004c050809f054a400433b884918fa246c48f887718ed19de50d8ff113de122400980a1054a400463f8913013e242433b891b1906247c183893b121a08b46428c77922e0e3c63b4c85acba035cb41893f1202250c1aa84e518222382641c1ab070e320a33bca1b1fe227bc244801301420a948008c7f0ced320e48080d7122d19de244801301420a9489b89471226124c49d868d0cee42e263fc48900260284152809f0606247c63e89090356240406b8917070e0e6448d96a7128531f62448013013e212448d838b18ef1d844a149ef80ee3d4a4a5c9fb1296) (q (ReplayFast.packedGroup 6 0x9540fb81f91222245c1d781ed2cb90ebe1dc83af123e246c1a683db0ab50956a63825493231114009801b04b6597c48b890d091211140138013003624ec268847d00f632ac379893304462c024c7c449045a08bc48990dd126d262e22484450db61b9436e85db148925e61aa8978930f0e641c589ce92f309648c284e492df0d341ed838b1845257e38e83e102212576224844514190a9615289ef0c1a292a4acc1a320c5135e04384d680e30fcc03849518de632da476c63f17f9228e0458bf6913b111c51642758c1a09d244cc2a72cad20d61b28a32887b12f421e439b873626ea417c03508a1205e1b389788fb7128ca54473d85aa431239dc47116851c663de88ec839f1cec0e740ad805a02b238ac4bd1a991bbe25a94ae8c2b047caa2450380be48fa26bc4a9259110f6323912e881f11cc8fe431d88921852166c1cf128503e607c8946839f01dc18e81ce8593144c4a842a5889217e44f785f31499073e0e78077059a29520fdc83f11c1073e0798367039e03e422481fb059210f419e83f307da326c91993a313be27ac2fb86db0de60e3c50891af074507ee0798367039e03e4152849309120e144918a13235e186c31093a30e2a32bc33286db0d9a0e8c1f9897915021a2c18184db18d238d40fac1f51332263c0fd898a8747296c4d38a511492277c3258349060f07e4418417582ea3ba20e7c0f3081e073c0e98cc5004a004c0ea80e6839f103c07c8491088e073c19f83f307e20fb4038841d147e27ac4c385610dee140c4ef8a2f071e530a0e7c1cf081e0c1c63b80770746124c244866b09ae158a1d1c9b70f4a26f2183c1cf081e0d9c21d83bf181e22720e7c077088a004c00d83a318ee318c18381cf2dca01ec23c8990874701dc07c87190842103c1b383a312ba2a021d1c40f092612241d183030d1645e4332840f07460c1c2158caf05750e8e37783a28e33296c3d28a3e8ddf103c26bd3a314090e8e215840f06ce59741d181cf19150e8e215840f2cba22721c9c39312b60e544d7439387460e4c4af40f381e6247a207c93f00ee0c763cf893a846308c448942df942a074c48240f981f2250c52e807680e3124c24883ed00e103e603b80f905be331420793a309ae277437787192aba17e418e8a0e89af01dc16f8cc5081e1b9c3c680f90e3255742fc8a0b063b46bc30d831c881f287c3c68a16863b01dc2078a4714ae27744d28a4f069207e433991ed063a228a207c78d0e3a2764521899f14960d240fc858d081e594c51384d70fb620bc44c83190e7e16ba207c4eb19090b7e16f878d0f1e28d216fca570f3228ea07cc0f300ee27f43c689f681e7100c03b82df01e603e45078621142503e60798077148e295c6628a1f0dd6283c50991af0bf2186c4d293a3149e0d3417b822f13ba16340fc8253298a332440b40f380ee335c0798c5b198a03e403b87a7089225bc50b8a43188e43743738a0b144e292c8d784d714c616344cf93a313b207e41a3882f106a1f6c44d873d0b5d03e603b87a70de65bd44b78a1712a2311c4d840f398b601dc07980f912de01dc3d3957f1416284c30d96d081f3335c03b40f380ee335c62d80770f4e1124223896f1396260462383dd144e03e44ac8a4314be1bcc4cf96f522da0d3411682eb12a2279c0d5838b01e6103a4acc0770f4e282c8d7899f27460d3411689d903f22562662c445088e331266dc3b3226d316e62d80768e530ffc0e5872899b30ffcb674a1394262c1266bccd714ae1ec451d4cd78f4e1ea451a4a05804e004c502822499ab189c1114c47888e311a669c7010bb53326450869523d9331637a84f6998711242228cc18de6176a65bc449088a174c2ed86232ebd32ce37887270eb526c62868a26913b01dc009802501ca03b40ea889d136132be013801306ce5bba1dec3bd224d326e2498c8f87de4252645c013004a35724dcc64b1371318e2448013013d27167218c631fe526ae521865114ad19de4e28676864f112422280270026110c2e983270439027604e900a86631114009801b04b75e14bd4425584b60cc412a41f5935607d40fb89d4990b004c01280ea9447142c5114c7f95ca285a636c4930912188c3324c5b8f4624fa628c3392281311e2aa850095fb29343038a4095b3124c2248c4493df323c4f78a5494c717ec2ff899e91831c9c9194347868e230252ec78b127d283637985d8900b20147214a0594be08724f7c605133d274e31089228593124c2488367059210f216fc2df14ae29543d189f6936326c451c8a3b0f3e28d24d8c9b114ae1eac52e49b18f4a1e8452a4991940a283c3d28a0a92df25bc3cd87a714c525be52d879114ad0b7e16f89fd0f3e27ea16fc7ad0f4e2972166c93f0f3e250a152c445200901de222900f18b626441668077004e0a942fc8c7f05be37f47c9896f1fe226c49c183851fba5364b0083250c4a297c4e98371141925be63f84db05bf26444f78df318fe00d424982cd091219a42cf845110c61f9c11342a593220a9416f8d9100623a3462d8e91059a124c24484470cd219ac95c859f2bee1c9c6268ef11d250b7e16f8c5b059a01dc249848912de3e3c8648afd136125be16f8035059a124c244896f0cd219ac2cf845110c64884ab68ad9188d25be4c882df1fe2316c6fe825118a24e0216fc99118b601dc4b782df2146) (ReplayFast.packedGroup 6 0x320a132c943039e01d42248265068a0d1c18e90dd0f910d1e0f681cf0f121124223893b1202247c4998937069e1b9486a889f1112226c3ec88d911de0d1c3b78917127e1bdc10686d912221c6cb4c434589261224332807900ea08d412a8445068a5c940c9904321125fcc837434580ea01e44a182350892149c1a285f28a4f073c24980270026006c01286890f761ef4360434b94a624ea165c23500360b2a132c07904ca0d161398c7a84cb006c03a8bf3016a08d412a82d915b20b7203cc943039e01d411a82550912111400d84d10c4601e423e86270f920ff413282cb97e60912132c93b128601d411a848909a2149c311844500f211f42fc86250c4e099416581ed0b5e083432886e5039e1e241a289f513f6274486a95a506950d163728bbb068a29344ed839910610d1637281cf0f121c2c91688df13ae226c86a42cb83da100410686dd0c961942132c93b09121344222807908fa189c49f8075046a095403c827d068a250c24484d1039e111423e862709261894332898b0c461f241fe85f92dca15e425e87890e16237c463826522721e1c33883330d75099603a823504aa01e413e835d1286122426881cf088a11f431386250c461f241fe8449088e1c1436c877105b508960e787890d8501e631184472dca250c0e785790a0201d411a848909a2149c25e878904aa111423a8079044a09fc19b834506d60d743e489910c9a0b2cbad86470f0e19c4164893f0ef2099435d47798c022894289894e859329541648a268c9b01d411a82550912134423a822504fe0dac29396e51286073c2bc84930cca1de41c9c64d072629523bcc779108724cc325893a8ef3111c280943121750e4e3268a4b0bfa290a112c48909a201e423a862300ea08d42938943039e5b942bf82550926112422280130036009445289f90d121dc412287b9072658b43bc866b044a084c8ab97551085089622480270026111caf382248ef307b41068211055a1de2452d53705b90e4e0f6848909a211d43118075046a149c4a181cf09261f241c9820d042219943bcc6dd0c9a194432590ae872701d411a801b04aa0ff412282d9249244dc2448943039e5b942bf84930922004c01280a10cd61de40a18393255225d23bcc26f2e96059a1c9c491004a0e4c0a18ffd2552193c4ad46dd949627dc52a8a43131e2762326cafd0bf618045224623adca250c0e78075046a1224268852704aa124c1f787bd0d120b6a293c44913610f7639283578a4e513203ac49307ba1a3431482551286251c489893b126e073c3c691dd11f2229446d90cd1266156c3e487c7127e1b74300870b289a0d5c48b890104261c040ea807500e2305a2adc6230c990f762ad83f301e61de449187b912860f7448f49238ab60fcc0798777128626dc489455b9286073c2ad87bd0f76257a314c44918f9156e4a181cf04aa124c01380130036009448f891312760bbc49189ab07ba0c743dc868b126e5b944968675209215bc82b43dd922624ec17783dd039e1e242498449127e1b741a8855b0d1608e42f985f90c3e186438595570c51156e1a886dd039e1e248cd891b0716156c208893310a65c3446d89370c021c2a4d5c91f039e004c00d8775135e26dc3dc85590aaa24fc484892b021a31ec0d3807d120a036428589269247250c0e789ab021a248a4dbc91f12760bbc0e782550f9e0c744dc49ab9226247c49d82ef07ba073c00d913504aa124c4d583af136e1f3c18e868b137324dc33a9050936f073c3c484450f7224fc36e8351082e214c46d8c750e1526ae12a8e9d1eb626acb728c47286126ae12a8f5b29223d5a086c9af088a006c012847708f226ac92f80790ab2155408649b18c3e17ca4d7c5792dc926ae22296e50f9e189c23b49a7888e572a4d2c06308f9264637486dd13b5263e2fe922c92f31224009809f18d230724b7c7010bb106de0138013003600940db495f804e004c00d80250d8106de48f892d036e2402470c0a1118b158c48846c3927e246c1a8870b07b60e2cb4788d68d8330fc49646bd888e492a328ca4713e6291491689d48b5f03cc3c48943126e24fc499891f12221b741a886510b1a1c2cad285ae8c9b124c2448449088a257437982110cd6174a200c401138626e44de44019356193c3268a46875f15fcb72425584aa250c1d78279080231ea314c5f91276073c3c48449126618a432585f70ce21af2200c5f9039e24ec3c482e5091212f426886250c4e187c499893f126e192c36086c31226231418288db123e0d443b743af891211141d797c718e10ebe2248255233a24dc49d826b075e18042fd893f12ba24ca1d7c08b04aa09ac224919d128624ec2498489088a004c1d7830112220284335864f210602bc74443af926e24ec24984450026244c3458675210a02bc74594470886431c199c64b12650956172890d12860954116c93f1276122422284e50c1a235c8e2822d12f2018c63d84d1075e11f2116c1cf0f121124199822d045e263c4898937128e436c33894f4875f1394470917f11be231c30686dd06aa073c3c48489097a5b9426884010d8615e4338864b1266185c52987bd2336247c4b7891a84ab073c3c482e5091226442fc893b03ee31ec25e96e509a21f143dc861b123e251c4af893683ef17e448680130036018c03f86210c3624cc49b86e50c96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2434116894283eb2194ae9410d80f201d40fa8677004e004c111810d1f4507d603c807504aa124c2248013088e006c01281f502c6250c0e7825b04ae0a9403d82c90be617bc19e8c090ee248c436c82df13c10a960fa82a500ea058c009801b04ae01ec1b2825b04aa0b7c21c83ef09010b7e1df82de854b01d4009801b04ae01fc22284770912004c04f807503ea1e240b180790926112422296e50f7a31346278943127624fc48b89470596294c0ce871d210a3a2c96c86e284af122412b425b888a004c00d83af04b507d62cf807900ea0954244844500260a9416f828903ea027c18e8307257a4102183c93b060e01e449f431d84aa396c49d893f060f01d4306890c83eb01d415282df04aa167c03c8449028e0efc07987c90f9e159c0fa8b0d04ca043c0e883071c3a396c16485f30bde17c41a080b70eea067c7018e5902e225f44c0860d13050c1e144807504aa1124222831920820b242f985ef0be20d0405b8775033e2f3c18e41f580f20a9403a82df077e03cc3e787c90766051c144859f04aa12442448449088a006c01284430ba658b4366826503a20c1c0a2855929ae03f41ff819f226a02dc86e81f51cb60c64820430780f203cc132810f0f9e159c3e4807504aa112400d8729016a0c1c16485ef0eea0c7470e8e591c0606ec706431d84aa111418c903f1d863c340dd8f54863300d43ea4307888a396c8208f5d1e2654e476442df892612243358326854b09547f08265054a0b2e4a1891707422412152c2551fc201e403a8449054a0b242f9833d183a22a2164c9ef1336292c3068a4c854b09547f088a9183a0cf464d905b22ee30741f9834a84cb01d42448013003601ec12bcb0509a231c20fac2a513de266a03cc07500f207d43798013003601fc03d8621195507d6244807903ea13443108b0483eb274c638407980f201d401380130446124c244866504aa043412b8fb2821b01d412c407980ea009c0098223092612243328079070a09540b183672c9e03e43e2810d0572027cb5581f504b3243448b81f9126507d624984890cca07d412bc843128507d624885610036009c00980251fb2251c496815d8a7e2422086c075004e004c11184930912199412a80a108020c7203cc07504aa124c24480790cd65d7c4a8815d08025b940fa8fb302c61f1416640799286124c244807902ba134412c86652dca159c03a82550892111c0e787b90f8a058c7f0825704ca1b6436d870d160a018c01085ef074604344cc899b14c6192c82c410d859227d44e8865902190b2638e81cf0f120d341f08c23109e21448e2888b29ea1d0c339864b1481008624980130042006c0128c0918021a22132c255092612442448013073e1ce212cc62112b9095e0e78789133e276452d89f706921ba438e83e10822214c428883311160c643a181f90c8e330c5214163921a24ec17b891e82bb01d42228013003631ec031807f08ee17e431089430c36057448689171266210c49b83490dd20c1a0aec99f1486276452581f90dca08bc12b410d821a1ba41a481cf148228c411787b90f8a09641d189f310360f844298c22821b07e43258fb280f301d4013801304461bcc244801b00f20cc42688b05195601ea03cc075004e004c11184890036188403f84d118f501d64a1816300ea01e40b1820d128501e6108884280eb01d40b186471286095403c82bd041901e603a81630c8e09542448013056a028203ac07900ea211c11a825506c609fc1f780130036043431282cb00f904364a1884302c501e60b1894300f2156c4214079821a0cec1328079079e01d44a181cf0f920ff43e781630c8e08d412a801b05b202d42ac815c84cb250c0b1864704aa0ea4106c20d1275043603a8943039e1f241fe823504aa09fc13e810d068508363278910821b250c0e780750f920ff411a825505b2250c0b180750026006c05a897b29aa1af43128333059101e60b1810d00f20f14323820d04aa1224009834e844b11242228cd2821b124c224840104261c041f1407986ba058c3238075046a095424480130036083420a827d057a453404f80d700fa01e41f78c1680f301e44a181cf00ea1f243e783fd021a160a0b1c49309120d14332866b02c608941ae9454844b122424983451286073c16f86650ab61f240b19137068e01e40b18ff504aa250c2498489068a19942ad899105be01d40e787c907fa19ac1328235088e006c159824524920b2c35e87710b7e4a74164894b152208920b1c0751286073c16f849309120d14332855b0f920ff422490dd0f1208d412a801b070a091492486bd0ee2058c16582c9127e245c3bc837082c711242238f9c82bb09541d482b707a205740b1819a868b099412a84890026238412a8265068a122400982b702ca027a1d4c48900260e7e1d9834f813e0ada1a2c26504aa0ad41a24347930e21da1a2c4890026028418ec31d12210b7e03a823504aa09941b1827f0bf2211c1f78943039e1e2424984890026006c16f86650cd631b4312893f00fa213448b8345070a0ea4371872112350d161f78013003601f44bc82b285bf08d41b1827f108e0fbc244801300360d1404f8c6912f2051c21c807d05be189c61f4345856e231218ecffd1f5655a466642659286073c3c4844903da09942ad8211042624ec49f8911122e0e7c0ce85f90c02) (q (ReplayFast.packedGroup 6 0x4f72164c013243e514c01c920b016e023484e827b2846166c47342a58e6e0e0213ac2772599099627e8e2284bb219c84c886e84b30fcc3db94e6823740ac3ed85df0512046a12bc05121d62194ab586572e05095615082d312d9094e25497352396234cb07945b2c1a1634375887d045e26b4a6283532e090916b9a91cb0dd64e3a121c249141108f636885348473046400f42318026030c835422d8d0e1062114c1532d4908961e39680842708e430c9176841b1acc908419fa67e4bc2083c01301860104a0d813f2896067c5a880fd020e1c0c8f080e483ef004c11e82430051073e00992912cf61e0a0dbc4a92b3906d65b7860b16f5058eaa69177193d05760a493752b0505564d4953a82375c0c9839204821b00b4763959481e700b44d940a1829e0a7404c409f8ee21f2203cc39d036901de03b90af209e1a7c85a407780ee4134349905080ef1a6435590b080eb0cec92940718d561a64836402782c25972012c29500430b0cc27401b86720d749594013802601dc03c8071123e24ec00d87ad127e1bc4460401b802601dc03c891f12761e6c4a34013802601c422484470f121efc3da815d0036177c0108351004a1bf4013809f1276251c52983e100ea104456f86d90e361cb43b5891b11f20e2446d891102aa03ca04fc5df089211142fc89ef0726084c2ec4075909e471442988db02ba0f840108351003601c43c4870b0d8a1b843b586730219009e012815d00e201e40134025802601c43da89470042006c2ef815d002601c43da878907c20094112820d0e4a24ec48b8a530c020d5a012c02100361e24012891700ea23e446d8571289901d60ae83e100420d4400d85df002601c43da87891276294c48d86010ed651344ce86c911ae0e5c45089110bce5a9c118402582ba0f84010801b0bbe004c03887bf0f12245c1a88449088a0e1c442899d10a617e41c988330df217640f696848043004c03887bf127d006e00980710f7e24fc49d8021003624dc012807502ba004c03887b50f1211242238947122e24341f0944d2982237c1cb8c05103a244439696a70db2244c37c825904e901d6012807502ba004c03887b50f12124c22484470c52186434691fb013e245c4998911072e306204fc15d00e25a9c1808c051fc101d60ae801300e21ed43c4807902c60894314820d128e245c33883db07b9009e0b18bd70449009600980710f6a057437e8449088e1b6439681f70e361e2401288d7238a251c47b876b0d8e244a012c0710dfa112422386d902ba0d443c484450e161b8489c89268037004c03887b50035008600980710f6a17e400dc021126d004e03a811b004e0094009801b125a1224050809f00e25b940db891701ae2f5c03d8c7a836f01e448f893b0f6201dc03880130912028404f83cb039e30fc37881b6839f01c400984890142027c1e5820d070e08b47fa41b780f2247c0388449088e3f8436c83870e5a246a08dc079123e01c4009848900ea028404f83cb05ca22d4a23895f2cba1d843ae86f1122e1e244a38c370ec65b9449d83e112361c6c122407580f201c42248447039e0b9448f895f0de2046c03b87b32dca24ec4a383e10db22b7c8fd871b0e5a246c122891706c20cb40db831300ea03ce0798932836f09b41358c7080eb111c038895f0de2046c03b844905ca5b948fd8adf0f66251c03c891f12761b6438d83e10e5a246c122891706c20cb40f68027004a004c00d892d00ea1db447e917f11f2206c4868311069a182486f841704a624240db8229118509161c388851fea3ff442786972cdd08b63588adf1ff90836038891b12765a9c177891283ef0f841ed89ea839f073c08dc11b125d073e0388449088e01dc8fd81cf00e2112422381f70e5a1b620fbc1f702ba0834112c91105ea24ea106cfe112220e2448d41f780ee01c456f82b8839f01c437e86f10df6004c01280eb129a594c0e78a390a1228aa0e7c5151445057603c891e82ab1b7c2fe870a823701e448f87b112750436222844718fd03e63db95b280f301c403c8445088e2b944934021889200842f7407980e211240138013088e006c012807900ee03e4393810d125a24ec3d586d90de224fa086c07101f2544449587270892111c36c86f10a1624fa07cc07900ee01c44a3893b0f2659fc49f407980e2009c009801b004a1f0c3e0825c80eb057429b853b134e24aa038c0f900f2597c038810d00ea250c49d81f718f503e6086822c81e70864112407184aa043403880f32dca15e422385012862412a038c489092601e403883b90cd60e9c01284910776050c634810d04aa03e44a1820d120a3d7c72e81491e2903e621782cc80e301e41ad825500e203e41d7811a81f3465c07c407180f20d6c03a8255089210e419f833d00e2326c00f87010dee17dc3158264823701d403c8c7b0026006c03d811b003d043603a890d1286073c3c4807900ea058c1ad825509261224009801b1276120417983ef1222305c1dc94550cca210c499810d1ffa1b9448d83950e422414b558c1d121201ec48083531bde1d041248c1111e10436244801306f60ae40aa809e80f3250c0e7878900f204342fc893f122e0dc412b8075121a24ec179891102c612041f7891712860954249801b070a0b2c1c7891b226e308405a824518120b7212dc1d521fd095e03c822d80ea) (ReplayFast.packedGroup 6 0x1af604985f9268a044a327c0930bf24f6c08942ab887e10245914255855a5ce2089c1c10226391c7a482ab04aa19dc32788b48d0f407437790248cef19843588fe68cc3014c9f884a9098621e4875901d2b065174a968f008c9f123450145b7a00a149ec068fe684ab0aac7a48255203e52e490784a52c5a149c7668d951d8a1014a7693330ae6045444181472c5d149e2e485b7094a58b429384a51fee15c409783dd2039149eadc84f315e212940468f010ae24914299834a84ab0aac32384bd0a4e3b6c83a82550325149e1558f490c9e149a32cc08b1d71193e139864f1d9e1cf4a29909c8c9f12f42b7d2e31d71149e327856f0a4e3b3a327d0050c8e12f40c98d9530163b122c1ce9903263c72155cf490556160c85784a700a64fc4853839505be3ca4859816b0c9b15dc40345fd8a5a190c1a54583abd2160a155c2ab1e91132625e850085570aac76e95e91db50aae26482ab241e1932155c4c9097a0aac93790ae855757a42db85c90bfa0aac7fe45fdab7212940468af109e615c492283dd069642a4299812f1e55132625e85fd094e0abc65d84c88bfb42bc280856f854222e2264d5e9099237b2280c19320ed044e089856f1c8e3d2475c85010d2e0224469887b10f251d487585252b0651740b494bb1e0114062b985008adf0704723914320411326a5890748227070426481131c8d15a615695c48557059415541138ad2044cb84856f0c9e407a2b7c56f0d2e38cc80e456fa16242ac828920f0d6238cc6f841138ad2191c7a484bd022617f4802411383da12f485590790ade4b8c0c98da31be20b9443d8879022621f22b4c64d1e9219642b4920f0cc237ba2b4c4bd228615a232cc6592042198615785c9094a554c57894668ad315a483b4657811e195a089c85b10ca26b408944c983821324723465780ae0202314c18f0a5e2d8caff94008993198426484a50c5212f432b8f750cd3022c6f84661899212947a48659a962401232bc647097a19460c99004899318a47a4901f0ca2483c6e184a90ae613044418813022a22d4b1696d71fee3f9c2648f008ca312f43239005116a064a314c6290c9b450c85746298c521932327d20f1b85193632590052042172415786690c7e18f42e485708c97129c25290768c5312f49718f492962370a2b4c0a70ad2064a2f7c5ef1bb9188e25e81931d79182e01788e48bfb3dd40c94037806e5cc4acc440989363fc42048fe088231e445bf42c9882215920e0c1c10592391a2f8cebb01163faa2f7ced50116410a240c4bd0901171e772942f21111206805942f1d790bbe757942f1f850b261648f490902407c2c182ef1f3e1294aeb859f0b8e42847f345c7894a014c358828f098e4074b8f887b10f222b487586552b0618cc1a68f0085df160c7cf85c70d2e014c802902305de4fc480e45c7afb64012256d005095a408a2d7c6ef2151160e02993f12152566443c90eb2b06160ca2e44818592407c7a485af0bce17bc23985c709024284762448181162cfc34b848120a117be2d797e52009179e25e8ead011650bc7d78fbf0b8f1ac498545af807212f476e8057285e41dc23996ac8b37112c91d844308f62cea2c4c15906a3030ca2583508b0754b479541a5a1b20b0c0d24571ab722bc498c44c9880a566a0d6c4790991044e028803120fa5c0c034811308a1065ea3d81ad032d15a685a8f751db9156e25e81931dba53bc762453f801e5202264c87d135a014401893a90a7d07060e084c92a56391a29fc87b10f2216c43284510b8e11aa264c1c11e9212f468d8e351b1200bc2b982270fba26b4432887d2e0613242ef853f1cfa18ec81593b51c0914fe7ba8c891c0914eea3990728a4f52c46ca42cb8bbe2ffa164cf9f1e922a846e141c183823d24164900527a6407a164cf9f1fce15cc25484c110fa26b48858dc283830704723901f1e925664a588dc3059218ec43c93b51d710b2625382cb059107060e091bb1c8d124e7e98faf18a63ab20e0c4931e92391c7f395991106204c440882b0ae607042808c531d71140676f8053100e4fc4224c449215507062538cbb27ba0a240a38ff7080a49040e08169021e240c958928e8927124c7a4449b880a4a6a249c493093652c46e8449bab3221f44d6910d1b85124ea588db48923445c1a544898ea643e2240c039197111260b4816b297a3cb2207d263081d111e35b9788888b0a7c88144178ad246ca20ac4a9012e46cc3f485672ec910463ba858911d510062398279007e17241f1d5f501be088a10bc3870a69004e009821687bb004c63343db802619821ddc01326910ebe0098d5a8753004c9c543a7802623ca07dc01301f50e8e00991648743004c98d439f80262c82085c01302150e5600993ec8727004c97c438f8026504a1c4c0132d3d037600980dc870f004ca8443578026542a1a8c013282d0d3e0099478869b004c8874205802608121a5c0130935035600980d4841f004c1074029802600a2040c01308e600fc13980810b9257d406e81e503ce5bda1a4c2951e810d1eb00847700210d1619292ac866701344e392628663219c42d882e864f0a8c2e195c9273e532c9f5423984724cd218ac26b01160a8c2e194ab061a0c5487b431d8bbe4d7a183c52926b10bbe54b912085bf18ec37742cd87f6468c17042cb8026482c2538b21026e))) (q (ReplayFast.packedGroup 6 0x361c6c1828f0c8e0af4574442f828e5504217431da40a46e48d987eb0d8a3d22089c113063a374414a86b1236e36ba18ec0091b09044e254831d0346044c8dc802d17ce60ea18ec4a91e920c74217c0091cae00243058e34863b00b45f38faf053653948d987eb0d890c5e2808edc8543031c0a242938efa1a32133d365201504ae0958eca841b21e41064263a48a0d2a12bd01f1d724f24c23901d1ce2408a10ac5fd0d9507be10a96e882bf3b6c0458dec80b312a4a27400982be002432c800903de010402c9709288e06820d6c08b1d6900260f78059094a099c9a28009228658b40d682571fce3fdc65d82891e92101438a82bf243d095e7f38059094a0024b168ff700b207bc0049143035a4d147a490211b865aec1498251110220acaf1400980b2002413184a5268a3d240f78fe719760a247cf86b7049a095caf18ff6801307bc0d0800900b22c2c9a28f4903de46ec7f38ff70d6e3e7c6e1963500a2493c88e426782be3ae202cc0592009095e41588812a91057e0f7826702be463c7a482570d5219820afc15f03de016412b8a85054212948a68f4902d64ccc0ac8f0085431aa400484430b4a2dba133c05903de057c80284a5035a19848a68f4884af057c81041ad8d521adc82741a1a0423e7ca4a8dc282bf0104a23914302bd065e78083952039057e0f784a7229a3d240af91bb00a612a4a6e93f10986220443c882b21d65174ac18449032e412c1ca8f0e832f3e7c7fb824d2c69057e34e86b70d6641447f8945705be412a02cc4bd00b206b4a178eb9035a01642258009008212f40af81ef032e0a849a884771531065e2258443032e1aa42d18b6e832f014ca6e90b51fa24d9464c8a972151057e0d6815f1e9219dc810415f801201640f781a1089612f40af811d2c06065c49241a19f3e4d9464c81a083df002480f41ad80b212f40d6856f1f3e024c253914d02263d242d38036835b024c02c84a7229a044c7a4952b00a64fc4a6e81a1035a4f640ac81ef2096414478782df02d619347f841ef8952598443c90eb2b063c020d6c0a70952124c7d78fcd2cc20e5443c95d11de5068602994dd095247249b2904b152e41420cbc4770341016604984a9035a044c02c91631b8501660f78093035a044c7a48059001212a46f7960f2efe537c35995911b4642d485b90a90ace1dd40cb8edd05a602dc6b0908b250249c20cbc4a92efe368cb07803100a2065c12b87dd264907be04981ad022601640f741ad80b212f4004844b08f606b40f7918f0886166c6d48b3a83df07bcb0794870d52413a0f7c44b0b6e37ba0d6c059001212f485781ad231e166a0d6c00900b2149c85740bd862e51da02cc04127b6511c04981131b86521c7f34009812617e4089914d094e4d1402c900b012617e40898009229a129c246805904ce057c25e942f1dba04749da887911a6368c2b381e10ca6413c35c94910b5e42da004c0930bf2044c02c914d0c96024c2fc811300b206b4133914d091a4e4c0af93d705ca010418e8edd006201442548089276a1f7442c88792ade4994aed923d08a2368c1a986eb017a159c0f7800925ad0c7604985f9022601640d6815f27ae37ba0d6cdc30ab6099caf4831d085e1a5c0d68da30bce2a34aed858f0fba160a0d6c44b095212f40d64697806246ec133863b094e014c04985f90226057c04682df0bfa2a5c9da95db08a21f74275859f2ade2704087918101d1160e2c185e7a922412a2c1d10b1f3d156e02c9020895b4bec854442f812617e4089815f097a0c74a9081931d710c7602c80930bf212b40894059812617e4089815f008212a43238583268a047402c918f1ac209e494696ed0ca6005c026872b03c21c0c07285db0ace5974260862b063a21e202cc0930bf2044c2c1914d091a04740af8267008212a402c93b510f2130c26086b10d5a159c6b28ff103c20fcc21a9335085e09cc7bb925e830f191c25e81932e0e3b1202cc0930bf2044c2c1914d091604749a2815f0c8e099c25e86970326156c76285e70d6209cc99796ed2ca2005c026805900b64bbcc178ed90efa061c2b246979d9e4f1c13d978a8b07024c2fc811302be099c2c1918f268a4534246869709524ed43ee885910f2130c26086ad0ace370c0299005224255bc7ea810f29411a5e9c98eb88c9f364c0c98dce8b071af42db44c98a5a0d2a133c0930bf2044c13384c9229a129c81a44c984ce193c04985f90226057c02084c9231e4f5c6b093451b92047413c928d2dda005c02d872b0e0603942fb85db2cba18aa264c0930bf2044c8a684a70d7a099c264858318a63fb22c1d14d094e3af2264c4a7099112b6325914c84cf12b42c186470c9e024c2fc8113097a1af434b81931bbe5e2ca29827b04ce4da234bc5831d7e3fbc02080930bf2044c0af85830c9e12a425e86b10986220443c882b21d62194a2e958902d213e46e5914d023a2494b7d81d703b20a2420182ff048e4a3400b805b01ca47dcc1e89630b01160e2c184ad812617e4089918f0d7a12b22c1c64f0d7a024c2fc81130c6a191c25484bd2daa21e4360869725e6064c2c18dd92efa1b1e9e490728d835b5443c90eb21b23f9a34bc6c11d89193e32786bd0d2e408a362c56725ad1a5e03184bd0d2e5fd2361cce720f512b62568f9e8d835b5443c90eb21b23ae2327c64f2041) (q (ReplayFast.packedGroup 6 0x4ae25481db090612f4821812b25a64d9464c82c1152e4152160d05d09b6422214dd76520fd09ee3348ede84bb00dc18e825c84f312a40ed8fe684bb12a40ed8033012e1fb442e93652079076e01986b716c103be3ee89ad19123aca01bc501006e3e7a032c4a90fd21fb443289ad10ba574c962970525fe20bc11783530b1a1baca62403780ca00d4254803700a20974c0484691b46144428480ee806f00dc03295671b85044e6db93d31fb101967cf8065203d02fe04b87eb10f61fa443284a9097a057c76d95d31e6246ccac885df216215dc85382d30d1e1dd48594065806e01948028113006602fc1658fa082273d24019803702260a2414d82970582370c4a285c10fb63fdc81181db08564094350827a82273d2401982792946044a13cd3d304f1044e04b87e921d6517443287eb2d6a044c6f842cb8536370c160d3d3204109ee25484c32c1a21e412390eb1b4d046e004874480cb00dc802827b1d7212f403290210236528c1449023291e3dd480e97b52f1e529ca36940a84f73da40198d9527a611cc76e829b1cde3e8476f827b1e910a3e42b8eb484f300dc13c80330012025c3f490eb21e60afc6ff427b807e2a52032c29b294500de13d80370012395a01bc27b1f5e09ec20b8065006e0c74c224037858209ec032828f05963fc47a484a90ae646f401b8289052e167c23542cb9e9200242548577132646f2147c27b00ca00d40048ec52792412c4c9828e8583019496c827b0896002425e812b0ac6611213dc50100ca09ec160831d1b6a090eab687eb10f61fb44d687e910ca46ac95e86eb095200d45f3824325890b0603284a9051a0b044388f4885830194146984504f60ec4254803527aa0a34a4586b9235646f43f48865273a37c46ca8df330861424a208dea84f70c7403283b105963e8c254803517ce112c25e91bd2916611495e86b905de167c236956d0fd22194160827b1fa90b2e254828d237a0b2c23691ab308a12a48de844b097a3b6c02b93c9016a50b423b8509166d0b2e01a84a917ce0a34c2293d5237a522c35c8623257a1fa4432846d0b3e611425491bd097a0b0413d91f127923b8213dc63b095246f42b382cb00ae4a2c05b913526d209ec38784352cb10b2e8d584a9237a610c2848ed908ce1dd416542c19dbe4f24c2190aa848b12a4469887921d62194879953b05820912236c5731e910ec62548065006a212418ec00913250196004831d1c7e0c74032905107620c7420b446bab8a3f8220bc0091ba2264ca5143b1863a3e5c18e8e6f0762413c9e9904c87633f8c18ec501063a0ec4019828d082d0ec61d8806520f10ec6280831d051a00cc1d884178d4a52321d8c501063a0194858939d006612a45f38df127a642d218ecf9b1f4614040328fa7063a0ec46d793d31fa10ec6a51804905123e9425185c128d2080a18ec6a52bda21e4432887b115a021c254829517ce45bc6f1986500021c7c37292b708d613ec2f2883b0b6101e631a82950d4a021c254805321b20b0c82287f70ffa585c8a387eb115a51d441595430132619439182fd2c721e3c372807885f713f45ac41c1a6a65e0a032c06503820bec18e8fe31f5e12a41d885f10066179c9e98f490ae646cc14d904e87633fac6e894a305120a6c293431d85f6019476242fb83820ec4146939d00660bec18e84a91bb20a3c8d986c724010ec60e082fb1f360c7618e93d50fd621ec146939d006612a41d8828f236615cc7a485e72792429a1d8c4a9051e57645f391b30ae637bc6f68deb1be63d2431d84a3073e4de48ff83dd0a56122218ecfa309520c742f393d31e9215cc260887b0fd60ec400080591fa20284a998fb91f9a57fc77943b197ce3f4218ec31d0fb60a24a518db4863b36d401683b12dfe481217dc0651d9e07040328ead00664e746ca8edb09524f4c5f38edc851f12a420b41c180ca002473380091cae002473c81c10b5e179c004831d051e14f4236863b0fb60a246c480090952092c88587e50fba20ac43295d30bbe1a2c15f82fb0d7239fa236c00908da15ba29ec53d011e47fc92185b70bd2122c24a852d0a5615bc24892e50ea61992147c009097a14dc1478581131a16dc2ad84a30b82182c35c8d9109fa166a305c53709fa4cec6ab96bf1aa1179e239976a851f00242db828f0ab516de004846c8b5f0024700459b8952442c9a995168b0712a40168be68adf00242548d8f1c123a0c125910b005e0614b0687dd0d72219474898212ba5156e0048e7a8a7b002472445278fb63fb2236c60b1b090c760048e2c80cb407c2808065200a014c25493d308da413c7d7829b006653943f490eb10ca4414a2e82bf02d25244c3c904b063a3fc2236d3d3001217ac2368fd1292200cc20a90a888db00249e985eb0d623e547cf431d8eea2324347831d0bbe11b42b245018012391a18ec48b0a564b94aeb406580ca370a089c4a923661054ac4853d1bd50196032802d0226051ca9f411380ca00b408984a90a02413c81e904d0fb60a2418e450180a64e742178fd11f7e3e8c3ed828927324814176937c892721ec43e87eb135a48141799202885f00b4254960b11a6522c43c82e7179901960048e570226002473d8e350c7601948fc428f8c764fec3ed4113822610bc6e88113085e0a3c0a3847b89520a544d1428f801207046c386b102c2) (ReplayFast.packedGroup 6 0x1a74a6e800129160a242ee97f08353057c08d81a9205d09760af904f02be046c629848082bf00dc12e811b0ce20c5401b825d011609ac08d850102be501c19293b31e9209ec74f814f1c82419213dc1a9203d057e01b825d0546022c08d850102be09ec16f907529ba390402693b71d3d0b7e08d81a9201109ee01b826b097a0d1a0afc0370546022c13585012ace39040d48333028e4edc0af8e9e84bb097413d8fe70236140401b95a110f243ac86c93d3058e3fdc0a782c984ae3d2213dc25d006e4f4c08d8501095206a482693d30d4a1fcc14882c71ff5097608d825d200a00dc2e1827304aa09ec7f3425d84ba40147f38501006a051c08d803709521a948e5974509d6167c5f7827b8a0212a401a82cb1091097608d81a9201206a428084d70d4a4132106d3bb069506a628094dd29c600048d041578b865712095c1a31b6609ec0bc411b8236055c8104129a1d651740b490f3057e04ac4b38128832f136c8054157832e00dc13582a302ae173c93193e9280e140419293b706a63d220cbc03704d6055ca0393d32cbe00f49f482a30bba4dc42e780e3084a42c20abc19702ae051c01b826b0a0208340d483272f3908360cb815720f2051c01b826b0a0212f40af835302c7365c7a4415f8a02559c01b84bd02c5055e01b814704d6140425e92f71e92053c0af815703520c9c775415780a600dc97b8f490c76140425e81572ace4fc412e8163854630cc13595eb064a058a0afc1470546022c13580631d3e06a4af583251866057c0b1c5cd2bfa11dc38b8162832f065c280820d095e4032106c08b1dbd065e31d803725ee3d24501865882af014c01b92f71e9218ec9f8907320ea0b7c9da820d20f5046e0ab811b204105de7e794bf2ed9046e0bb90231fce0c74251819702350a5ea4890a6832f14047fb814d2922065a08dd3d3006e0c7431d84a30b9e1404254866502361d3460382890fe61adc35c9032823718ec01b84a326e2173c28084a90cca1bec3af82df180e0a243f980990d6e1fac08d902682ef05dc14b8fee858f4dc427a84f327760b1a14bc037063a18ec25185cf0cca0cbc7624177a7a61404254829702ee0b241ac8f49068a5e74a918ede86b30d141a9c14f20d10d163f986b7216105de14b803727a6173c01e82ad0bba05dc1a2434f9afe44d21a2c037055a2ce401b84a326e2173c336863f297d0a5e01b93d30a0212a418e8297308e0d1401b84a30c7614042548c0705123b6c76686b72a920534a4588791d32000443283952e150d1601b831d0952140414b98470c764f4c60382890fe61adc76d4297a7a63d241a28edb1d9a1adc14b43458946173ca68832fa6e213d402b808f0c76128c2e7803d070e1d7ca5f928b03ce16a4603834f01a6088a18ec03705df18ec163c2ad180d055e0ab9004848b0a447f94157858e413c0ab8245097a0c5c163c157058e3f9c122c5f90a02611401a803703da091422782e921e61fe4875886910f23ce2163c2c720450b261488ffe858f3f9c0ab82c9058e3d22164c2c90a0212a443882cb85223fda164c345006d0a5e1488a1a82af40140ab8297209e42bc28084af028e00d401b84a92a92111c148887b05123d447fe4297852e41342809845051200d401b81ed048a0a4435c82e921e61fdc42d882f0b3e199c832875721650a5e7f38501095e051c01a803709525524223887b05120a4442d8dad1fed055e25e82971e920b1c2e3900d20623fbc280803709525524223887b0522216c0ab8ffe858f0b1c75c4157823a055a163d847006d0a5e80f84bd062e401414b86b71fcd0b063f5885b1b5a0a6e0a39514852f140401a80370952135cba291cb028e053c2cf84eb17de3fda147d6c3226e04aa13dd5eb2eda3f3c9fe42798ef64a02133c7091ac507c62898b4082af0c940b08d5301d2008c27597ff15e50216b78847300321004042414182ae0de40a041db801e564a0d0c63f099105de31e9284806f00dc280412b8aca1254348412990ca562427c90eb28ba05a4164411b89521fdc433887b192d021e2898d00806f3e7c01b811b049e582c25493e70fba2194ae986010bc626b443e84c12a2e1acc0288087006643ac3f288d5277a0a5c0ed8eab291e13fc288812b19d243cc1f482c71042208c40f883d1016213c0bb832f025207c41ac412b823600dc254824f27ce1f74b0589ad10fa130425e80630bf211fc43295172ba6177c09581a104ce40ac75c4267a9be408a0d0c1a1006d04ae2fc82811942155c3798cab0a222e7a08dc037023604ac251826704f209ec1478289222a524431d901d0d0e2c543598938851f00cc20a9491203909ee7b48eb884f309e4720902284f312f413d94dd009a39c475c808b1bd6529c7ba426784f200da12ecc811ff104ae01b84832041046e0198037023604ac359825d04ce0a3c9b288632442025c144829b2eb23ae214dc63b19321a1a147c63b1bb241ec0458ecf29221bbc83942678d3a408a095c11b006e234c43d887910b64d9409582670c7636fc04593b51d69099e469887b10b64d9480688d310f6216c9b28e41051d04ae01b88d310f6216c9b284a903b63f8a08dc0370256136c0198037090612a40ed82670d3a0b0414d811b012d0a6e25487e90fda1fac432885d10f64d9426085ef0ace4bec14d42678906234c43d885b04cd)))) (q (q (ReplayFast.packedGroup 6 0x1ed43af41ad921624e417b891c835302440618028830f1ed4a7341639f7a1a2a0afc23d0ebd055e0008eb682ab0244a1f834a8257093c7d94129825e3d7206dc0db0c1a30e208dc1e7008e023c28185a904460e8c06780d3017903ce02380eb1e8602f2077cacd1592181c56740bf870e1d7a056c7750af21582055c04121c50286b90823680cb00047224037867a45dc4fc4009894e32ea000c0370012140400080ad0156019490280a112e23cf4a1340a18a020004055806501424812055c0ab015a00040048501006e03bc05f80ad0a02000401684a901e60284a4540f38d52265205fc0ab0012140400080ad006e02fc077cf3d284e528a05fc0ab015a1404000802d00a212a405093bd2732522c05f82470d5a3d2485993171db5028605680010a020a7480f8ff711aa1aa40a380a08157140400080ad015625c490240ada04200040048501006e173c9b884a309e613d4a51828928c902ae280922f000102862808001005a00dc25484c3291621f41448f7a810b0ab488a40798122030c025829f064a05dc2d485bd2a0501962808051006e07b425487e90fda1fac8758865135a21ec87995d32406130c1768603015900260048001200a01e4280806509b600dc0f684a90156413a03cc0530a0210bc2278493308a368c179858f0fba4b12032c0a70a0212a4c118065015e5dfc03c92c514421f742fd81f480f314040aa8609066101962809823095e051c029803702360194023807920a2109cb5a80ef0512216c962923d048e4e7a03ccc53204501962809823023612bc0a38053006e18ec0238427051203cc9da82470fba21646d54009a00a002428084db0012000475c803705460b9428083a500ca051c01a81ed04a652c47a4978d2eb201e46d18567203e538c35990b9010310dca4e81dd03c22fcc187407989525dfc80f40658a0200dc0f6951511aa0192000c0011b8500260008501001201e481e90611bb20a44a5140798a0212a401a807917ce10f47624079810201e400484bd062e140401b81ed3046046c0428fe11d8a053c0a68f491e1e4e34a658289240a4ef403240858a0200dc0f694870596090a040c501006a002400084a9097a02043238be70c9d02062808001006e12a46e88dd5052255b48d59849237a4af43f48865010101e628084a92a2a1fac43d81870a0254543f5887b1b461fa443284d727be233c000803703da01e4040c6eb03da12a46e886a50d6e50ec28497f880f3235404080a080130004280800900f240f42c18dd880f300243238501095212f401a819317ce3b12004d0050012051c0008501006e12f401a8317055a36b4431885d0fce21f45e588d300f2055c042411b80a2140401b859f0b8620bc42c886310ca48843f38a9b240a078c9014009800200246ec95410a01002600084bd08f2140401b951527be1fac2cf887b1b4600247a48161151502861218064810b374435c8df281031404a8a87ed135a135c01b81ed00a2235490182f300c901e66e886b71bd9002625e94b10aee0c5c2b48df28003002403c8037010a000203cc0010a02020402cc3a520090026000850100b201e400480a102363d247fd8bfb02fe0a5a08dc14f20c902860458eda801301640a38009006e000413580812d7621e4432811b150a54ec0b485df01423d2408e96ed01064ca422c81fd050d028604096bb10f2219408d953b0bbe1404354903b057e45d427c8a851c82014c03c8059029e028208dc07900b2000401b85010592022c74d4059800200dc135850100b204a47a493b7023602643f490eb21e60afc96e83108253016428091010237016403c811b0102191c94485008237014c01b800104d6020428084a90d522a147209175207606dc3f9816909f20afc2ef8289053a5bec0508f49276e0c2402d92ae814305a4263816b1ff23ffc1478efc80f301640048001006e09ac14f96010b32407c01b800104d60a7cb008019276e3d24af585bd0ba2014c04084bd0d525aec5428e4122ea131c43c816b09f201e409481771e1101e60bb8f0280b319640004009800200dc13584bd02c601e4280808100020e9400480590a02020400083a5006e09ac323829f2bd6580480481e7150a455c0b5976d1dfd01e6280808100020e940d6405998f202843f5887b2d764022000c0011fcd004619281611aa5000601b800104e600f40af84730b925c6400883e28003407c08d8001023a057c04096bb10f61fac09580530d6214040db85df20760afc03c80590a023fdc87394911e0205fc80e4059828e00dc19280e909ea354c0629023248a01620afc0810d62140414a9849200904ae01b82570003407c04086b10a020a54b5d887b115a046c0008053036e22044158f49150a069c17f85ff0caa18cc2ef903b057e01e402cc68b204500062808f490292051c2808081052a1ac4a4680011e023ae402c92952039046e040847b0a01020628080370236057c040826b04ba06a40958f49023a4edc041804d08e6537413d41a984ba0204045803704d6057c28081a908e6600c7a48ebd22121724207427b82be40ba12ec15f0a02065c040c15f023619c401b803d0a02097413d847304e61724aeb95f5091e122c32b808124c64fe414483250646037c071954f2896379c04c87eb10f65ad4ad08eca84f7057c857811b0ce200dc01e85010952) (q (ReplayFast.packedGroup 6 0x11323a4c11509891d060b593468b5f16bcb114735809e1cd239fd7ed1ccd1cf62cf89888e73515c73b47379b1a444c6c347359df24cc2395c30b07364002088c053022243ca391c1710e451ca67d191131c5d1c8e0b58e128e434bec724471fa8ae39a238dd331022a31ca037c06f0ff11c567a4870b9c8e1c1691582528def2ad46ec455db0b64362088d6170ff21d9c434958b0ab9000600081108d7f000435f46bb80021aea377c00121251bae00090148dcb000480c46e380023f1a36fce6d0dbe3952370d4f108e2584c59e46df880e397a247c56b091d1b7639d847129e25afc5bb45698b8615a236dc04d244d1b2e0f580288d930a246d646239fc2188c7f843f182b60fc2363d1211c690fa60ad83e88d8b2ee46ac46c184d6586a26bc29f09ad1af602480d908bd130e87584c28d030dcc97a467f85ca158c15b97210502321a11ec2e50ac60adcb90823c8cd30b94b908281159918de93b8dd48c1756b40b5860a8c2b02d4005861485d30ba417987f52439163631b88010d0219fc391858d26d508a633482288d7310ccb6f414f9fc245a40a78f5e8d6f1ccc19746b3859e53fa358d34702d63c02356c84b0e2d1aa63a292048a3f5b2c27e851e8d4b1dcc3e546a1851251c234ec3f506f51a5e37c924c8cc32acc924452b80925b347eb852b01d9128e39a866082ab128c2e5815486f70df439a837a8d23039c7eb972d11c51a3e9cb93228d0f4894ae64155a7760552252c4a5070e265c64995b88cef43c4a6c466d848e448a2c4c52f0b1119a61bb92248cc31cdc1a54657864a0ab4bb6815b07d2547c395939706ee1d641ea4655a86a23fc22643e9864a0fa21f8c32518665614a2595fd2eee0d0a0d2c69903490fb61f683f12d85194e02b808f094e514490f914905b64924947823b01a9193e297950e8b4705842d1464d9e1e150482542fd85fa0262325c03d2fce01ea311c73f209d187614892988b4704742d146198002400a065c0cb03b5183614a8373012d182e876844c883b10741e883f70ec917de4688e651c9917c63818c2501cd123e24793ca8bdf1c2480f45e78ea219aa2f2ccb5274644f4898958e8b470c94240437386e61fa21cec5a306310bf6161869905221fdc3fe88ad105634ac1ce82fc8bc729dc5ac85130a1a2decb458b4c8b93178427e8d5e8b8f00ccb5945b78b3e199c3ab82ca8b6341840a68f1c8b5f21bc3ff955e8b4f00c49f9459b825a47622a0d5bb0fd2439a257c4af21b1130e2a084c28b1f0f0c09e4541947a15042264507a85a141a050d7210141161e8cc87c88b071c9c2a44581a3c6605407645778da2419a2b9c5e1197d15be08a91d48ac353849e841ffa2ee084c0ff455bad8e4bd22abd65f22ba088a257c7ff095d15263b189970ba2119229ec11d002114ae2e7975c8a4f2de43bf8731069514065bf967915f513fe448854a89f70b0c146984e891f22542a44175986a05d2227c6f1091e113a176c63d0bed0baea3782eb18760bb2175cb2f05d62bea27cc0011fe90dee1d3837b01220d2a26bc161023a448a149c2d70525119e26b846716f61e545bf44d796d62d9c3c98b648993024c2c3401b86c2006a0ddc149037511b6898846c810b170c04244c7955a094a118c0910461118e3238462898702243e944c18c8e187225ec7ad182912be04487488953454c1cc449383a2020a248c1ad1fe10bb61768af4891f4e8c8838271043d122636786d30ebd120e253905e8903076c6a9433595d60cd4576431f863e0f3a23fc7091a690e66647839882eb33bc5d8416d82da3b447b6816b1e3d05b60ba8ea102da3a5a23dc6d5227255ea21ac43508f61e9c3d68b8088f72cc43cf8b3288ef14ac624446d919a44f410f44278f4a109a054d27d015252cc3d78b82889f23348e1821e85cf2b542278acd05ce2bea235cb7b16fe1e2c5be44678f561e645c1444f85e60ba455c40cf92ee259428c8948801f033c0074447965e2c6c1c58b7c887b247448782f512711046597841116f9003e00797cc882f105c21e87ad0f362e0a21ecb7b0f2e2dfa21acb7d16f61e8c597442f986230bc3c58c2c884f1eac3d88d3483b30764bb481e087cf2b441f38ace884b0ffc0e74397806a46a20a1c0c3272e050a1c6c397071a56321cbcaff072e2c4220bcb2f16621e4c59a40ef81de06d60da860d0c122dc21cccc0905b21a320b9c82502e60e2c1cc8afe87f70ffc1fd868c882b400473f814d1e5d103e37d979a880325dc4b4851312910e6e1f98ccb0736344c1c68d1c861752dcb9b42d185a20c2a1f9c4031a22332a1f4c0c3008e591c076430ba8fa0fcc18543e38f861ef4626955887630a2c7f943a78e6e0df21bccff10e1241321acd7211eb90296020815901490d4e1ff94e6868f1fb44d69264868b0e1c3324333822a386a198c04f22390cbe51480b4864f00ec0d4431d88122b6a18bc2b30ccd045e023832502c2045c6a740a18142363218ad75b006e1e0c62643098b4e0c6217fc3a704fd0b7e01e811d2e1e054cb0c817d2a3d095e024825685931864344417582e205d213dc05304f50a5e0bd8228851f17f4248427bb0b64dfa12ec0011fc9095ea5f820284a700048084243a542565211ec281156d07d6bad88fb0a6a1b442ec40a1814209346c141e78ef61dc42c241e3818a030c29a41b78e4e) (ReplayFast.packedGroup 6 0x5f49e68dda85d3094c089847d30be068c38a92fb10ce418445687eb053a3edc9028de08227094c91581a3014e02fc80581a3014e02fc01587150226094c1748fe3115613642cf82470b450ba60d180a7017e00ac38a803305fa05fc0d180a7005602fc16f83730a523c3416182e886e712bc243904085fb45a481f8ff905860dcc17e90f28227029c0d180bf20ee029c015826b09ae044a174c4b31e41044e05381a3017e418405381a3005602fc16f81a30e2a04442a081a3014e02fc77f41118346029c05f8033200d027626d87148067068c01980930e2900ce0d180a71c8e00cc0f6859b013a044432380890226370a044c035058612ec044933118de107c17487f70ffa216c45e845109da4bfa160c6352e3904460d180a71c8e027401a859b058600cc08984bb02224cc420f87f705120b0430e4111806a1a0204ec1a3014e391c2cd82c304a615ec05f8033022612ec3cf809d0b8636fc016841f05120ba45a994cb0c66044204ec1a3014e391c2cd82c305ca02fc08984bb1b7e027420f479f8346029c723859b017e044c6df802d18de40223b5c02d18de1daa336c10f0cd9195e05f90048b37068c053859a8227029c0d187050225129604684a4898712ec26142c7858e195a334c0630cd1194ea9586528a93012c2a4410782b2041a3cac1172be1179601e85e48f170b9466845f785ca17da3b7c4951f751db6bb882528ecb1d94af240858eca021239ec3392f451cde3b295768e531d94a7446f78eca4e1236dc5312b8d1b064da82528d5b5c44129439f8eca0e7a34dd40304a50e563b283948d1f5b8c129467ba1de094a083c091020d044e2cd82c304a615ec0899113203d17be88990748b37391c05f900504a63f9cb9384da82ff11d48f240bf8066391c12996d3017e05fc2cd94fb1fce17bc016933118de1fe443496cb204d17be2ae91131be9166eb698fe70a7a160c016933118de1fdc3fc87eb10d24bd4b6590ba8a7b11c4a789227023a005c041853d0422187456e4255a2d248120bfd6d3268205fc2f785cf1fce166c0169331140231bc3fb82470fd609546a080948bdf4d04b698fe7222643643fb87eb1bda4bd485745b5a22642ba2cdcdbb0b07444c6e340bf84a6391c05f80328a030e1c3ad44fb8da21b34870448f83fa44c4aa9417d897616d207dc0fb00c102fe24e96d30ce21de40be955326e217442808ce3017d05f633896d3009605f42ee849d09ea5afc24784590a02160c67185ee891f5b4c33884f309ea12749538717091e519405fc671017d05f633896d302fa1274025828905460a7c27d95530ba208646e185010ec240948ea810f19c603a433d81d3086914062bf850089f75b4c02584f509f6597c0fe8cab0e2e15fc21b859b03bd17be2f78b4089f713d4151849d2da619c427d80bfa04a02fc34d8695215d19ee453810501d516d659e8b41166e2d14289867b1939160e3c590ac8a0310dc3568ef504220c4227dc49d009615fc21b848f0f9a1f3c151829f0b05123e2bf843708323bd222fc7951bd907760a981dc82fb11c436040818afe02020a0c533028100ce7a4802b84a6117c015803302fa1cdc72384fb051a0084161848f20e619c4c33907b0d461da428044fb8aba3f320becfe71c8e05f427d876c82fb41d46758fbe806700ac12980330e6e05f4723848f099f13ec7cf448f8dee3efa0bec2c30af6044e23a84cf03022bda019c0330f6e391a019c02b08be3ebc81e904d26ca216443296228057117c12987291c8e1dbc39b81130056044c4f48033156a1e7a015c9e9058612ec39e802a82270b0c23794f10e76619c2cf86ff0b6a22ac36d93d3007e018c0898fdd091e1f4477b817d0d1d1dbe1298e470e6e1eec3d8876f1b5d1eee238876d0db74f543f490eb0db644423dbc76d0f630dcc9ea4773a226429a3b6d1131f451cde22f8fe68e53094c39b87288e7b5bfc20f402b9b621db46dc802b0e7a22aa39bc57b24a91ca6129845f0e521dcc3d88ab50e6d1ec69a087b119d6371a3d8d3411b751dce9a087731b5d1cde4478fea8e531ca439b8ab50e521cdc4478e5a8e6f4d0439b476f805a1dba2d7cb0b0ce201dc2d780330f3e1ec414696328f634134459904e8f3f3744340c60d1bdd16be7e88faf0d0236d222fc2531c8e117c2d785f90f3302bc80245af8f3216bc2c6c58d200916be3388fcd1f4616bc7ea869b0e121da45bd951316fd16be7df80351f4615fc21b985f08fa047499381e125f605a40a388670b5e1fac15f809b05123bd23ccd7270f32065c02a88b320e91e667e880551f7d117e723845f04a502fe49c8527082e11ac21580be8d5b1ab420c47978b9613d4b6644198f9a10643e746758bc24f346a48513178d117e024849d0cea11bcb64929f30be117cb5f8b3f166e13f43cb46758cea1b767cf80331b86218480f467580924d0423894f10e76617c0ff96bf0f321e2c3b484fd0e765afc23886710dba34fc69d86752cf2342a3ccd0a7215a178434d8d468f2f42a434a90ac8f2b12cc6f7478ba79e42ca3bfcd8b10323a0a3bcc49d253d16360299361015d13b627684ef0b191dce0168f970edf5c84500476d9b6218346dc476b8c1a420a3b2c49f04a50be6202828b05f11d063a080f11df51d76017804f04964e923a9c16b154d1d366058af4858b10140b5814b058a))) (q (ReplayFast.packedGroup 6 0x561453096c280f301e481040a5a8ae42a203cc25300f2053c11c803527de0294826897124b9029623a825d04e6515c8258f0f0a5e0294ab692bd0fd2167c996414f80f200d411c825d1ba2013c08a97430fbe05648ea885b028e1b240a7425da5b23eba11cc4db00f3401412996b900f2065c6e1407980f23c02105c0211e5906960108f2d1be2065e0a48159805a16ca09fc6a725d1044e23a84cc8133460c04c407980f24014083d6b904a501e603c8dbb022a25c48ea4079820e401403c94270ade370a083c107022604fc12980a702b203ec0b2d4571bd503ee24e809101f60d342fe8641297d056608a966b23a903ee24e924d0092030c1a686410baa1c04075972d14f603ea089c253020e044c09fcdd9009e00b494380930d51044e0488049093a11bc4c492ab0b8a13ccba68262820f00846f880b31fa502fe234886b110e1482052c28907e245a202cc15b057500ae4f292a10661009637280218226009402c802b0ce2029c01091bb014a0b747f382c304a63c040b58aa3033205942b3927e814b00940108197089600ac0538253014a05648dd84a72b82097406181590082041c2f895a72e5204fa010c1970416391c3058f01017e009410581971c8e00846e182c7099d0086165802082cb059457c857908110096012902082cb2be457a8579087d00960128197041602fc12984a1047257040b281a51fed09ae2028f1884731a6416182390caa11346da87fd2c5a20ac31b423982d205ac0b88d9d297a37aa012c1970416009472341978416094c0cb82390bdd09768dd858884730b0c02c8671014e08e405f8582847311c4b58419784a6065c4f49004832f40140cb825304160b0c05f8059005619c405382391bde5704238815902ca3cac7fe8753080a0b343a6423984a6065c250820b0d3208e4b0495c108e20a2435e8d55010601341238374847302fc6e1419784a6082c05f81972016391c16184bb0d320a5445584d90472167c12382c10bbe17fc6df900908ea18b211cc8b7117e22f43f5882d2a32521404c4197858602fc7238239032e5b4ca78845e8473391c02c823904ba167c45585b484bb53c42d74239809226240cbc59f1156408207bc69316e902fe08980bf009e5d0c3ef87eb006212ec08a934702d605a42d3873500b2065c07b8e46832f54540a3904b24123c3a07bc0f7297a412a07bc059017e1cd412e8031097604543a040bf81ee1c5408a8197058a02fc11c82e1055e09aa11cc0bf26621ff441582c5032e094c17082c3094258b411c42e1817e04543ae81971f350b160cb80f71c8509ae8dd80a520c20b1478e4239a0ee587c83040bf817e065e08a82530472065c7d6826b0e361d748a18fa284d708e40cb914300b2094c11c81971f5a41344478fae8473094c24e80590ce2065c11c96d304160b0c38d93310ffa20ac03b90af24ee58b4832413f82b2030c09f83a72f7508e608a820b0eba3e7a105c0591fcd065e12980f704165b4c0cb871b1c95082e0318059014e00ac08a82530ce2065c161871b0eba3e8c2378a6d15ee569cb9682e0832f03dc02c8e3e81ef00ac7a480590976045464e82c31fcd02fe7f18059817e01646e140bf82260454019802d097602fc9f180f7268e1f7c80e81690fd614bcb258094817f00b408a86b080b3018c11c820b00b2029c3388197054602fa0cbc1970065082e02c825304d619c4b6994f108e253ec2e880831956082c81740598ce200cc12982fd00b10dce26d900485fb09acb6994f108e217440418cab0416407a11cc253047200cc053879905c72c6480f4239847200cc053858d1f3d09b615385e68473094c11c85f900665dc436e4239847200cc26d900b11663e6a11cc23904da37bc01988b31b5d09b602485f90ce253c439d84710aee584c99e859504da020c03e8c9518ca19d2136c4710e7617e40669649041624841d442398dde00cc45986e2841711c42fc8ac11ca61b8205fc04704d602fa089c02b1e91044629885332bee532a07dc09101f606a205fc313061a0fbc42582e3047257f204ed3c12001022624e889d041500ce72380f104a500ae04e86470346029c38a8093005607b408880bf006602247f340338066044c6e2855d022636ec05fc113014e068c38a8111012600ac05f809d006619c4151826d04a6127c1749871108a02bcba3902485d3127c44b429d8c0a2b02136c0332039044e05381a30e2a024c015809d0ce209b4089855d1fcd044e053811284db0274129972b006609b43b9904a84db02740d180a70e2a024c015867102270a8c13595f9061a10849db805b05c504460d180a70e2a024c32b409d813a044c088855d209d044601990a8813b068c04e81108227044c08881a30e2a00d414e826d1fcd0a760d18715006a18340198fe884db573c3f887e9117a130a089c1110346015438a411184a648ac0d180a7017e402c38581110346029c05f8113097636fc13682c3052a107a136c1a3014e02fc7f141118e16068c053802b022209b49df8635017e044c25d82e9005a0bf4830907b0d860a7424c42fd886e5274188828908450ba60d180a7017e37620bec72d0eb61bec37c86768223068c05380bf02261c540888dd90ed640f2088c2530222029c0d18715005602fc08980330ce211f4c2f82e9053e11b427e804702c20c942ee96a10b02) (q (ReplayFast.packedGroup 6 0x6be039806f08fa19ea039c06f04a6127c31d80fb00e602343b691bb2e360d2c8a1868f0226598c2a88c4d2f0e12244e0411384a6127c31d808d069623ec0fa85852f0e1ed44e0407384a65ae4037811300e5062e129849f0c760a3a089d72b04a501ce037868f014e01bc07d80730662044c0b392a904a6062c10a8409029d062e2638253093e18ec07c86650e6e31346fd855518be0e4a089c06f0d1e01bc31d825301f601cc198811306fe00dc626849f0ab215541c996fb031606bc0b58854835f06bc797840d123a27c4220418b854e1ca447a8678822701bc347806f00e6044c129849f0c7605940c586ad0cca0f04164430d8c763592164d193072635920c5c06f00e60cc4089816504a6127c31d8c4d006e0e4c00e951d0882464a0b2c253093e18ec2a985590696462ca3e41138c76094c24f82a70d1e1ab462680370ab215541c996fb003a23d4a8e913b0619041e159872880e701bc05380fb033201cc954816702ca094c24f8fc10c76094c24f803b02b205ac4a9834b11f65e1c3b887770a6a078c26f8fd701da0c9c96883a10cc901ce037863b04a601cc9e994f108e21cec34d84f3189a079c601407380de029c07d819904a6127c31d8377028e0dfc2cf8107022611d42b385850eae2cb4144873902b205ac04c810f031613ac0399004831700ec4bf834b163a078c29f87310591041e037837706fe062c01d810703750dfe129849f0c761ab41e58664837718ec1708315055a1ca2083c06f04a6127c31d80fb0eae2cb433282ad1bf607d41a581590e7200740d78b1d020e043c0dd4377870a029c07d819900de094c24f864700420ddc2fc81130b0a1e243ab873902b205ac0a48beb17da1aec229874686ef01bc0b280a701f606640378253093e18ec3ab8b2d0cca0ab40fa834b02b2595439c43758df216442ec434d84a6127c31d86650c4219ea07cc4892f0e15642aa8393232603e420043319d4a094a10bc21706950c9e31d88fb2f0e1ed4347417182d605c479342e1989a00dca7342d18c76189430b82d12cb50b76129849f0c76316418a866482130aac0109069080a0422155c02120a106e601081b881f703ec06b41b9a8ae42aa07dc06f072a03ea0c5c253093e18ec44c81658b0a1a3a0aec40500423cb422481b8821300846f890ab022a15b40b896dd27ea06fa037c06f01af00848114079a16a0a5473e406f80f20b94053825300de03ec06b821505ca10fc2bc8775125214bc1f6934f246210e419c835b06ce1f1c0848997081e12742fe410985ca499c079878b057a05d206bc07904a601bc0ae80fb021205942508589011a17f43b084a109360454031914914d6035cad3837f02e63ff4170900082130424911415d81f601bc129807905ca029c0ae84a10b12062c10ac43f00ea302c3ba8579242d062e0ae818b01f601bc1298079042a126c5978df30d5e37ba10ac4a1011a15e410a418b81f601bc12984a100f20b94911849b087e062c59485752049062e12980fb00de01e417284a1244610fc24d87610b12582425092232e3602342fe8537165e0e0415a85e5166210d404e903302e6181c10c8b2a82bb03ec037825300f20b940ae849d05b9057607d806f04a601e4172818b09161234193815d087e01d43ba8579269e1354344850508fa186c93d415d8212126c0ae82e509960aaa193c18b091a122c07d806f04a601e4172803b02ca10fc03a87750af24d3c91b8c8f0d1204148d68c91246203aa0b2c07900de094c07d818b02ca042624587750af24d3c4b9927102124c8216ed22309360dd20c5c0fb00de094c03c82e50316488c21f418b81f601bc12980792446059624d82e50661057659485751be5053e0b392a91511041e7e68e7720e644ac85340fba8ae4072037c06f014b28dc129406f84a601e40a781071632029403780fb1bde065c79540fb852a15bc0ae8d9c80df36247088e79022a09440379438814b094c0a78079014e041c58c818b014a127407d40a5814a0a542b781648317041c129814f014e2c6424e94571cee03ee1a680fb0c8205da083c107029d0566a2b8f26829f01e40c5814f05ba37bc73d817902b10b7616e8e4717e200d43f689ad2b6a4fbc6ce414f864e37bc83b8031029e0292193d005064e4b6414a856f23563f246da42dd9cce0b746ec43279b1200c4ada91190fbe38d442d93432ed905b6053819902da29fc38f81491b365dbc78f418ba04201e40c58e47052a0c9c03c818b1c8e3c040b5841e864f057478e41e9852a35ca0c5c25300f2030c0ad951d06ee14bc54e83e92896062c210847525a20d0c92f83270bda5f240f48cc10c59108617289931c8e4b3c802437782b6030ca8e803b0e721084b52958506ee12542f892d102320c9c88f8342884305a4a2b9073083f61cc5f841b9ab061fe43fd88692436205486781b887e320440dc43ef94d62c9c2868b2487532abc54f82f715490e9e0768fd72d010dd621f8331857217dc56d42fd881a0b863578b2e837715b40dd42dd852a15ba163c723058e045401884b5268d0b3627e80be858f362c6c0852928b101e67f3807900650b1642c88650e410b0e1c38548827f338c09f42c1891a190c32094bf08c909763ba8579244625cc245848d18124d3c3448109299108e60108e4e829f14bc25a8115044e4d1c3ee816910ca) (ReplayFast.packedGroup 6 0x1f9c934904e80a70054377402b802a00840018253093a00ac6fb847124522c648619645217500ae00a82530042372427e84710e765afc59b4015802a008458c8252802b391c029802b1fd200540399026802b00ac1298dc500421274723805300563fa414a8003245200542478117204d00ae723802b0ab600840298e470056094c001805b010600546e34083800614f46e3405b8042014c723802b04a6000c08480151b6a08ac9ea4015893a00fc2388c5d033e04749138083002a016c13f834b06ba04b447d4109805600847238253093a0a54084848f1b86045e02594f108e207fc56e8b41167a084414e41098042094c00180f9893a48a2015ce4700a6008407c904d005600b47d7827b2d9630f47878867021e1fac7ac825481f3094c6e8849d000648a4238873b2c865afc1bc8be4817f456496a40538042000c07d8253093a5ae49148b1909a6159c029804f215a04fc853404f809e5b2c433886f0fd61f9c3ff920524061a849d54053800637ac6f68df309721c2402984fd25f60c1c05f886b01f2367207dc0210006019424e96b9245239dc6c48b1909a639fc25c804f1cf2159c18387092d963844166886b01f3043c4438b5d009246c2010d00501f2013c72380fb02b2052c01081ed022e0424431886f04a2092497f882f09de12d49c795d282b303e4723816b01f5052e0ae87df24f23f42084c11710c600c40278069282a1f7c0a387eb02b2481207dc25301f603e472384db209e136c96c814b02123eba0a5c0030af600c4431886f25fe12d4bb287dd1c6103ee07c8e4702c605ac0a58031000603ec30e811702c2218c0ac416b80620a54ae791ab23aa06cc3f4416389b6413c96c8faf021221bcb65904a82bb1fac2f59204822f488414d811682b30a246d6861c822f00c491087e7240a499498482890cda1872084c031009e48843f3920504aa545498480690512051c33640f981f204246e4811701f20424c31411781f23614084c2530006042408b815909d2052c00189ff209d056626d904f1fa244ac857414b8bd603ea08bc2530212045c7e0848d08ea052c0ac8295140d05660018055167616ac7d7414b84a6042408b80031f8212340c0868b0bd211d426a85db04261bfc24996ec822f48ec4178863244200d4ae7800300aa3f9a084c1091cf50446a5686b50c250426001825302121b1c42c8865253e12340c098550d15042616286c681f3370c07c8e4681f755b43f48865095903e6810800304a605fc129800300aa047407d82df1cca0ae4084857b04ba17940ba84eb072e051c07c4109800601540f4864d1fc103ee08e804702c2045c192801101d2315c00b86fb083a192a07ccc3303b102be0b0951a80e700b497a8251068d01be048811107b5000e0018f48804b136c70d4003804201bc07d800300e6009405780f90a6e3cb49b991bb00424144834814b02b903e69b991bb021102be07d8003004a069411c402580e601bc0019771004901ce00180fb00de00840398025041602bc8dd80f120f20084828816b004237c483481152b6a052c20283f080e701cc29b800301f601bc057952b23760094ae0814700420aac0ae9068815f03ec001802120f2008411c803527de3cb2039c1b9000701bc347800300de18ec129849f0af201cc3cb80af011a46ec2fe875f0e525e544e040af80de000c039863b01f602bc2a88d64815f094c2bc89e9098e127c31d9793015e1ab4332811302b24aa407c40af8b725e4c00e825313d21e5c31d8c4d0ef61554b6d4073800601bc129857900e6127c31d80fb014e02bc04691bb01e20d2c2fe889d07260854204854f28fa30240b189c105b24d54ad383ee82c718ec2df8c4c815f01bc129863b000603ec039816d0d5a127c3328113015e1544344854f0a5a125c33d847d0c3617a40b140af84a6127c31d80af069505b603780030c7606bc0b685510d1205be30b867a82db01bc0b6866304a6127c31d834b035e17e432380210cf6189430b862112161a2449a8939127a215448782f306aa20dc11786bf02de246441f88ca82db01bc129849f0c760d2c03781af069a18ec33d86250c2e242c3448935127224f442a894106aa20dc117816f09ca07ec48c416382da000c129857901f6058a0b6c7590315058e9aa816725522a3a057c2530af202bc89c935502b30a9c1e081652325044e1bf8166815f003400e919101da1a44ad383bd2325000e03780fb014e000c057868f04a6127c31d808d069623ec7d680f100825e1c0f381e3297e15c4ade811303ee5542057c06f0d1e01bc00191bb00e603ec05380af2bd21614129849f0c7602341a580f1008219ec08986170bda50dc4e088ed0f6a078ca3e802905b20cfc03041138d121a2c0b181e7047e08ec0f18028815f094c24f863b011a0d2c47d81132f0e0abc24185cd036e1ca2001c06f0d1e01bc129800313d21e5c05380fb033218ec24f81710b0a241c1a588fb2f0e1dc43dc94bf0db22ac455484e30a162aaa001c06f0d1e1614037868f014e03ec0cc807302da000c0b3863902b1000e0378073014e02bc33d80fb02da094c0d78199093e18ec3b287570512199431286170d121a2c0ac877122aa0afc0b581490006065c1d48dd2815f01bc129849f0c7603ec44c8167015d05b6163871e815f06bc2fc807301f6029c0b680af058d))))) (q (q (q (ReplayFast.packedGroup 6 0x32c23b928d112503fe01e962680ef094c6e1972b204100fe1728671007e1a3c03b985d0ddd00fe0018671007e3ae417280ff020f129c8a48057241a487c0e387330ca658dc19740ff80ee5c6c377403f8d3e00fc172867100ca03fc03b86ef08ea3ec207fc69f0d46094c02b808f0ace19c4906921f2e56520c29c8e792166261462a85791f02429c27e942b16ae00ec4498f290ce600a40c48b5f04760d5ca6b909d06ba048489c80ea807f000c01f80ff02ae3b74b648eda81ff00fc07d84732d5d03ee71c86ea80cb000c75c40098006370c75c800910120a2403296091c8d019614482e503261bbc30c8295227e0192004c0fb00ae0a241728671243e520c00482db16e60b2a004c2890012264a07dc2890012019433896092e56487c73c85392dd503b6296872f0695031e36b86451139007600e80c7272e0832073c7712f0d036e24a835081af18d4349867c817f06d461480da814f3144c0c40a182f651245438153085608a40eb409185225772041c40d080a1d0a039c4770d5901860508236809f1ab48c38728802b07c459b400d8e9e1a92001c0d700061c1400a8083002a1a3c00a867b002a094c02780a700060244030800d2d9215fc2bd863b05c2080c37d80bf06fe01ca05fc1b701cd01ce00180150c76094c048857b0afe013c0538061001a5b2423880bf00e60b8435696711262068c17783c70502304c0e58919127224f448e8907035a0f9425e406180c219ea067c253093e18ec2e080ce80c3094c2bf857b0c764eb43b7846f05c201841bf84892f0e17cc19e94e680c318ec129857b0afe4eb423782e10d5a1dbc2cc8471093e0e1c07693552582116c0f183c7035207dc07280ff00c103b6129857f0af618ec23782e12d9902fe129857f0af618ec23782e10d5a11c49f480bf054e539c073c4892f0d024600a868f002a19ec04880fb002a094c001857f0c76013c9bc849f0cca1ca42388459253a039c0e9810881cf003400e80031fce03b40738c0d0359024607d8091003a005412980030afe15ec2b3804f093e18ec33285cf0e520a249bc864703465dc426880bf054e11641bd852b03a646340838117027e475428c893c827f37e41838d9e822f3a1c1838e16820f28644f18a1d082627b207dc0150c76094c02780030af615fc24f866526f2033e6268037039d013e0018705009e0054041c0030d1e094c24f863b0af615fc65e812d0cf5013e00a8253093e000c94f8015009e1a3a039c2590731013e027801504a6000c2bf8073019e007400681611a96074407583c90e4e0c32039c0150cf6013c12980030afe033c03981070d5a170c30b808301f5041e00a8073019e094c001857f009e19ec083849f1f8218ec053811722724d54254838501060f1c2f6861f182648941ec8915127224f448594c11239045e1448091001a007400180ed01ce1bf460683c7021e04040db8c5f027e4754264410784a6127c31d935b01f60a9c13682d10d5903ee006801d1a960e9a027c073002a094c24f863b0cca000c2bf8567019e0244006801d0cf6185c5ff89f90f0644e407d81d3231a013a07dc253093e18ec332867b0c2e2ffc2e1872901da3f5c0738c0d2eba0a9c08b40cf802a1a3c00a8253093e041c1c3863b0696000c2bf80cf02a605840af40cf8006005408382530afe127c31d834b02ba01cc3b785ed0cf6187c30b86ad02960e1c0f180cf23024b9c07640cf8006005408382530afe127c31d834b02ba01cc3b785ed0cf6187c30b86ad029617a42b3875907824e5c07d80ce8297094c24f83870c760a9c96a8a592302489410b815301d1041e00a82532dc601cc00a8253093e18ec332834b000615fc0b7876e819f412c1838f0e80e70054129849f00064a7c00a868f002a094c24f863b000615fc067815302c207440e981070d5a199452c8d4b042e007400680eb00e62f5c07781ad209904fe20b8e7e80e7041c00a863b04a6127c00180cf0cca15fc35681d300e61bdc05f94e728fa0c0407784172065041e00180cf02c20054129857f029604fcbad9187020d04fe0018015019e05840e9814b04a615fc24f85cd027e198c8c381b7070e10f420b8ff0827f00541298003019e127c0e881d3029619ec2bf863b0e520864108813f184e04241a5413fa8d611f2067c01504a6000c2bf849f0c76033c64781d5029604fc3568665181e0f046a580e8827f18ec64781592eb637ec8a98c090d12164409f415d8df63092067c01504a6127c31d80a70006033c332814b0afe05740eb83fb06a63a54a3e415d802a19ec001811d08f90566129849f008e173462b832504321ca48c39139275e0e1a067c67b08fa094c2bf849f0c76047418a81bb189a00dc17081d705be33640e7918d082a44e4067414b84a6127c268807308f904fe05e896f01d101ce129857f25ee01ca096c253093e18ec30d862117fe27e44ab8664822f185c312876f13f20d2ca738109a31a1242039c63b05ba0c5435682a700e503ee6b2822d05d5020e31d868913f25d4a039c4892f0e3114a73405ba7463352029c1fd226256e2027d0ad060e3cba00ac253002a48ac0014021b01e0a941a5401584a600540108779000500ae5638acf0a2a143c28d8ac3158a5cec5334015802a40a40108053163212e4015801501f6013c02d90591afa5b2a02dd6cb10de) (q (ReplayFast.packedGroup 6 0x4bc05c83af05a608e458c90d1046e07ec75390ef2566006c31482bb2a0e5a24079423980ca063c05c82d30a5e08cc00b814500ba08e4bdb94cd07f2525c032823300ba063c05c82d3047e141436b82392f6e43bc36885d3002e3684297814502e20df41d583b70a721e043888c4b04830c2c859423f80ca14bc0c78eef0aca15e4094423980ca063c119852f002e05c46d08145093a056c1bd423780ca08cc02f805d02e20d0c0fd88b921a20c4c1b392b284675dcc03241fb80ca022c297818f030a005c02e814508f205c48688ea703f6132c0ec40c7811e1b54063408f811e0192117c09300c608f2116c30b231a073a115c6f10e2d08a6016817daef64d4c113408182c210ac14f83251d4661bc040817c83e3520c1ab913482a707c40bd81530c2a4f0a073c8fb01ce4b02112c289063e158a09dc3f70276066a10ac18f054108462bc81ff83fe134a106d2230e7a0b4c26980b92da215644e4405980b20022105c6a704cd080e251838283ff135424e847c83f7063c61591370c9d07de39e8757054e22642168f472f6a18fc141836b265507d6bdb84d083e305ec05c94612f960a5a0f4c08f0695078e31d82ec83b30dec0c683f5017106ee12782511e6d0616032825328da15ec0ec81bb030a4a7c24589730abe4c8409441c183824b120ecc1850afa51b4bb181d9162e0ff490a41d98afa0614a30868683ab363c71d84c51d1d04aeb90812a83970d8c686839a837706ec0e5849d04a5072e94f82528377094c0dd848b253d06eea53805f0016005c0c281bb039615eca80855f11ba077cc1480ea83970e7c95d865083772fd42bd825283731b5c06286ca836f265c34b8762836b1bc43ad41b3892a54940bd8017017205141fa8ee2835f412c85383eb1ced06b604784950d0a03b42b2410b82164f8435641a58ece00fa0b7c76902dd05b662a80b7163205b20d0d501278602dc0ccc42902c248940ca857f03c106562148161244a0c8425580e9001244e489a95812ce905d61a0805d069d03de2f080f682e30654bcf416f896e13f42f093d110da21ac45e88910a8a152c2428169294a1a0a097c4a1031e2d8cb46869d017102b6297818f015901062509665008203c4bcc41298f0206540ba410baab20e7a046c019162610ec142926307724fe2044cdf71fb242ec26290c0806f094c2a380372b7206041c284a7011a13cc044863b13820e1c9aa9663042d022602280652a6a00dcadc80e309e61e5c9ed8181070a129c04680212d924dcc044818b0032017c2fa816f293e20e436c838702e5022601b95b9008a0194a9a80d101b2038c3cb93db2d9244fc3b6914326e606041c284a7011a134ca3691ad03420a042bc843f0e2231041b78665011244d405c805f28410226342819501620d5a01bd13f008a5b249b9876d22860a040c08385094e02342e5865d0cc64eb493f84d1184e4f6cb1b8021006e022408596630a9e10fc38881a4821700dc03284a72c6e4f6c046913f0cba4eb4268927f184e01142e5876d22864dcc0c083850b0a062c0cc801700be02e40b79781066e05c2044c129021636946cc812f0112374a094c0890251042e7cb8f410e923fba01bc181070a129c046804500ca58dc010913f09a219749d6927f184e159c29286632d924dcc3b69143050202dc626803714f61d9c2a8871925221cc408581e30f7200a402681a51fd200fe258803e82533c4c0949052834b069407f82f7088d06962eb8abd07162b420cfc63b07c5066603296632e7e1db4022913f2a6a5b248a19373094e02340cb9461016a0b6cc0c8017066e569c1fe85470f2e0cb438b80eb0f9213cc32f8216832f1ccc058832f069e04cc11d802883270ff40e740bbace60e0c1fb80ba83171adc89a4181a3763fda0bfd4d70f0e05d61fe80b882e30cb4075416f869e01740cd841a82db17cc3b7416b95664ad2034c02f00a21014928806882c71bec280415f89620b320acc2d3260202e4845805d031a27320abd1e714c9052e19581da827f04fc5d78cf90a3233b209fc13f175a144c678413f8a1a142c5db411788aa0f7498941098d3e1582083cacf05e22baa07fcb251662142c59340fb968e2d6c28c8a70819703245a7851314dd0326286850b14f1002600b800b01c9000e0048fe71b86000c32c40778e7a549495f81890b0a09a4936403f89fa383c9d840099b8600fc34c800904a6019402b808f00ee00f41728671243e520c451873305b601fc03d8339047611c41ab83a30192088ca9a859f1c8e4af4802407780063ae412980cb00ee015c32382e50ce2487ca4182db048238e422188af0bc216945b640cb8ce2094c23a88a30196491c7cf86990c6a1cfc9ea87f111625efc80240cb88ea5ada03bc0031db603ec7d197ed20e900fe6e1803f001201dc810825300ca015c1728671243e228ca41873305b6090406580ff15ce178480f40ff85ca19c402b94831c72127c906808f007e03fc1a581092eb6198c26984d116fa041c2a98c2705661e1c0fa8b4d070a2dfc093952302761b9c2c28b1b0f1208ca084c67105ca03fc90f805729060b6c12083391146127c5ba8acd0cca2dbc11285ff0dda2c2207fd21f00ae520c16d8241114619745ba8acd16de17fc80f40cba43e08ec02b9483093e4834047803d0c9600a407f81090696197406541098c96) (ReplayFast.packedGroup 6 0x2e4c5c883df0c061c74000401380ca009458c873d0bea036c24e84d30afe159c00d805d031a022c6e191350142076409995e100ee0c0c1a1808f0512012c24e80c3046213ec2d4820f00260824926814309d6051c06c836f0e0e061c09381151c4200b404d87ed10e6147427e8f4a830f061c0c8d5951c95061e3f688730322148a03bc065016a1274269801b00ed04ce03280a1004a1cf406d849d09a2006c02e809902660aec11881eb0d9e1b4c91c843302fe0c4c33787c88267023c03280b5093a4ccc0228137026600a4a2181e88143056c050413b9d0a1dfc7404127849e08dc5d4860917bd028603280db085a0284189813b078e44d4b538025093a134c3df801b031a061c22284dd070a2c6439e85f50afe1e24093808b1b860b941188a7b050e3e8c0c481ff03f234546468d191a1e345ca7e96e72d2907e61b88d7103f2331a0ffc1ff0ce62c3c1b88d291aea0c6c69b41ff960e0dc46978d25063635aa09dc06501b610b405a8025093a134c2bf801b00ba02640c6873d068604ec0f481ff10fd04ee032805d0a6604ec0bf83d106c21f22127cbe3175617fc5f042378bf6180c5d340a180ca036c2169135016a009424e84d30afe006c02e8099060202841e6813b03d207feb8b8230814301741ae8236804b03c47238065004a006c0458dc301425dbc839402580ca07fc06d801b00ba02640c6873d004a54940bd857f086e02e41278154814301940458dc30036026412c976f0142009212cc3a5215100960128f6a849f49ac20c41ff80ca036c02e8099031a1cf4045930105a610cc0ac92fd04ce0c3c23e95291a1a54c402c41d189625b2c27e84ff10d5036e032801b01b60b4c05c817b03a2017404c818d0e7a0d0c45c90d104ea07fc2c282bb09a6123412c41d180ca4c042c28154831342f4745976f1f19057e028815e81b70624078801b01b606343c28099163207440fb90b683a3019400d805d01160744245824f0b0a04941b683650151093e9c6806483a3019400d805d031a022c26988350b0a54940bd81d1002e02e409e90d100ca1cf418996a7104e0c2a0c4c06504f6026400d818d0f0a0a0c0c4828f0b0a141c2d690a88313019400d81ff04f6062404c818d0f0a036c58c824e8507019400d81ff04f6062404c818d0f0a036c58c8291049f0284032808b1b86161412781150aea0a0c5ee87930f362f6c1b38bbe849f093c714429180ca006c34a828f0b0a2d9453b85070a222d62147c0a100c90a0e0d181150aea16145ec427b8036036c58c8099216e07dc0ffc06525e6161493f41f7a01e0e94728418980ca063402e873d06850176032805d031202d206dc06501b602d400d8155014216120aac06509a6135424e97b681b701940bd801b011616140ff409980ca063424f96e30132006c13d818902f6036c0fb858481b7019413d817b00365b8c2c28065031a0264877808b08fa0194047827b02f600dc0aa879709e6036c9b193bb2759036e032818d093e09ec0aa80990d821cf42fa90ef08b2030c22d816900365b8c2b3808b06a2036c29294cb0cca0a8c3df8283050e54a43a580e4850701940458dc32bbe429a0aac27b003650b4b6686db02a909ee032801b031a0264877849f0d821cf404580b50bea005c005801904f607640a2847d0f2e0a3c6138282851f051424a859d30c10a0ea1f846484f7019405a805d031a1cf413d95c3068509ee032818d093e026405a805d03ee0a9cb71827b0cd618fc0d9858484f701940c6849f013202d402e81f72dc6022c15380170e7a0a0c189952904f50a0e1d6858e83ef0194360808b03ee36f47a3427b895616120c6c065059e063405c409980ca0a0c13d80b503121cf40b4834321a21684a92801b2dc6159c24f808b0b0a10ccb6f82891c8e370c04c828f028e0d4429295de851f00b4b63809a813301947bf811512b20262141c06504f602d40c4873d2a4a006cb7182a90d72161213dc06500ba005cb71849f0e7a0d0c86885a103b209ec62a817b0862051409e84950a6214cc0e885bf0cca46043af86f106dd09ee032849f00ba1cf41a190d10b4207640059447002e006cb7186c10116370c2c284330e1e0c44b6f80b10512051409e85310a66051c2df862b0bbe391caca87eb04f63e14bb790aa84f7219cb0a426d8b9e170414042698b4a48ec9768fd084cf099c03241bb83760d62133c2d306210966032873d05a64c0412a83110016006426a95511625095696f8064849f3dc41d28f908493010ca9a41fb803602b40fd423f8a322d6a11cc509174508dea0e8064846729dc53582f714cd06b670e82511c49063e032852f03d2063c7778565035a15e41fc8e1e83f758a403240ad80ca006c297818f072a094c0fd84a1015a5614097ce6508c63932056c06504a607ec250812f015a0e5400d81852bfe10fc15c831c83f7019412981fb05ae14bc0c781e9035a04140a2958506f504be03281fb05ae14bc0c78233025e04140a295ff06fa1b54a368504825f023c032809303f6094c1ca801b0a5e063c0c28eef0aca0e242658b63252a336c0978adc8467019431480650a5e063c082958500ca07ec0c7852f028a0b5c129818506f6128471041fb80ca063c05c4171abfe0192097cf4f01e70d2470d401b84a6023c032823300ba017c0058017011614bc0c7818502e2))) (q (ReplayFast.packedGroup 6 0x614056811302ce51b405b857901160efc019821f1fe249141c985630669022e032836f248a0a4c1a14033811e00040c280ad0226059c2bc83bf043e49141c98563045e0cd4019408180ca00042bc81fd015a0614040808b0132025441c972281330004077904c81170194047808128da15e40fe83dd015a06146e1808b106a49141c9841700023fc404ac96b01de45f2045c065000215e40fe81850012120405a81650ab256042b182b7066a00cc1178ff081030004032946d016e2acc8a88d0d248a00240f485530169015608680339d2238ac74680011fe21aac08a8a76804f00040dd401b856e000602a8001002706147a44001800201547a4400180ca1cf400980b3012a0004153979080030254040801b00ca00041298013093e1b04218827706220264bc78289163248a4059873d244a009c0eb8169200a019412980132dc6159c3608033012600040458dc30142105422b979d0ed20742050c03306320e5c2cf84eb0fc218aa013c0650002094c009849f0d8210c413b831101325e3c1448b19245202ccb718033028e071c05a801700160284013862b0b3e198c18c822d201d02861298b19006603ac27583972009006e03280b30035025603280b30e7a4b8403280b30e7a4da4032808104a61cf4009808b21de11f404a952906ba004c050863d0c7e52fc05740a180ca094c009849f000207a447d80a1015f019412980132dc6012407480eb038e5932050c065011e094c009849f03d202bc877409580ca023c045801304a643bc23e849f2452000404a81e9197a23ec05080af984e0d14a5f40a180ca004c12983130e7a1b042fa808b21de11f4283849f245202ccb668663045a40b405084f12065028603282530026127c91486c120710256032825300260c4c04590ef08fa18f431f865d04ad0206032801304a60ba4151849f21de022c4df847c80ab000478080650116370c019802d01ed009608f80ae8027094c03280950e7a02cc8108185002600cc02a80b126d2022c0498081014211f4c2f802520e902860328095016202cc39e803301260284bc7408181624084019809500aa024c04089c500ca061401980550116370c01680010b62026c3f488652d9641ca058c065012a02cc39e849d163248a46719369244a0cec21880b11b7a60aa058c065011e000404a80b3093a061439e922504064da421892291632338c00985270162005c062913501e2493427a80d301a214041b783d106021caa078c06513423c1c29a81e88163023c0328095030a127439e800101664894101936908620cec9148b1919c601240098527204200cc04980af0ec24b1c15d8b1f2002072c18940959e9203c404a80650066022c6e18b19005a02c407bc149283102c6032808b1b8600cc000976f1e1202c4781409581e22c64032808b1b8600cc0168001044e05f43ef87eb263e0252078c3730065036e24e84d281671acc03240a183320aea00dc73d26d1004e00d849d0025006e03295012726061426992290035004e03293012a024e4c0c2873d03ea123412a80a10be61b4c00987828143028403240b180ca1cf404582d304224c0413c80b9041a055466c984a81430b4c346409980ca436c2cb808991f607a203bc33b282101665f4842700b21ea43d08d3080b3109c69987af1af100060008252804b01940458dc303ee00941d28d2d1cf9009683980d720f1006e032873d05a602e4b6885f30da61904b8a40138afe0552000c0650002017406d8025093a134c2bf82d300ee056439e8433061e06341338d0d00ca4c0404c80f100b1000606d8025093a134c2bf8f4900ca0094009800b00320004058873d00ba036c0a393330866028458c801b0132022c6e1808901ee5dbc0598fcc81ef009458c8001028e4ccc72580650132036c0128b1900260064000814726661cf402e84330142002c058808b003602242fa80f71c9d02c6047806500ba1cf40c6834301b612740a384331632006c04c95c305860d4403285310a6605fca0493130aae1f22044cdc301125dbc0ea8e888003019406d805d0e7a10cc00080a180ca03c4009805d031a1cf41a180a1021e002c00b815b2a35028603280250026005c24e805d013206340ec8127016202840a283130a6214cc15d93130a05049e188830f1b7a0aea000c12702b6019406d8001004a1274269857f0116017439e815724d9049e03280db004a127402e873d000249b400981d9014210cc18740a180ca036c24e84d30afe022c02e91e70016005c58c801b013202c418281450a6605fc0db8c430f9100060328289002601340128b190e7a17d406d849d09a615fc2b3801b0a0e017404c818d0116000405c807708660c4412383431b7a0dac05084dd2666129409b87c903d21cbc0bf40a19b8602840938133027638da099c02d048601aa093c4fd02be2f543008bd28143370c7d1802f00d61f7c3f5819080ef0194045883523ce0c42000c0650026005c0128b190e7a17d406d849d0036141c172878900ba02640c680b106020c0c03b80a1028a14c4299817f00020364078815b2af20aea000ca6700022f145e08bc3172e049c5de400185ca04cc5ce8b9b17322e5439283e10c060002099ca7714e229d453e81278c06150c33990bc814301941d981d880ef1e2409e919b2d4e1f241a1836d170e2e2c5c78b8d1712) (q (ReplayFast.packedGroup 6 0x1a9c6b184fd1fd1037e000904e81a300047a0406b800200b403180330b3e12740688f611632037c7ae85e100a25dec436886f0fae1f9c078861100d6183c28c869309a23d7c22c826d194d03c60008f5d2ef6219c45680930b3e009c2e78f5f01e65af2068c0010066034407185c1209d038e24e92290002061406f80e3006644c47f880f11aee414a078c0011fe20194000856b02de4132071c06500020614031803320ba415c2e7826d0b8231547da905b0a0e44c43178ff081a3127454980650002061406890570066127482d850709fa134c2bf913104163fc206bc1612ae103460c28b19093a48a40008ff10002413406b904a811b00041149050810300040d6404b8a1a32b2024d6cb2ef63a12019c49d152600040408049252e00cc06f804b093a554c04694f1050e02548a880d081b738a46bb8e2a81a30a1caa980d10c62178c2fd97b0811b597c8ae80a081030124019849d2aa6034427580db0ace53c46e180f70102023401b934501c603667c480d905f5038e08a851f214d023604080f7009200cc24e955301a2036c06f94f11b8602340c480e31cf200b40009337035d0236047808101ee0124019849d2aa6034406d804b29e2370c2bf848f0a4e023420b90cb1d1a03c427e902c81e32d6459382f70381023603280010afe073441c80b528c20232071c1891c4a3e2427e81c116ae2d6417b86a30ce62c9c7c787bd16bd020607b804900661274aa980d101b6012c2b394f10a6e06140c78579010245f4078800100ca370c08a80d3064a0284123866124c22032069c001087e126c0a7408180020194024849d01b615e424794f1030a554c0258033006e44fc99980812c7a038c0508661017255fc12040498002034c82680650002036c08585790afe034ca7882810066037c24e82872cbe1f143df924d22b60cec19c8337009228dc2a38fe1033602e4be581728093019400080db021615fc2bc94f1050200cc06f82872cbe034c024849d249a59248ad8337021a0ce43df87c5083600045a5807702b60c5c15980b116910436032800901ca224c05a410b800253c4140803301be12740858ce3050d042e06980f780024132069c0650002034ca788dc32e420a0401980df093a0a1c07b9483226a0b6c19c915b249903de03280010066037c14380db093a002c02f846522b6255419b82db28dd037e03285390bea017c89a40d3a9e2370c7d1802f0066127402880d301be4e6c07340f19f02061485340e79d161a643518e891d1a3a9462a8e81266e389206fc0011b865c8414080372b72037c06c81152296299a06fc001006e07ba06ccf8d0d323e2a069d4f10cd2370a04fc0650002027a068c065235a51b4b5f40b381662e92062c5170a22328a059c239174102c60008cce815f019404781f081430194000822327f207941a7409f8442498c1a7409980ca00040ba409580ca017c11a913480eb000472b405580020ce419e8440806700cc06d4045811e01942128193017100ce02a9345011e000402a93332b722c6424e913f008a00dc01994f10b0a28dc15a82c301c6151c044807500324fe42ab8ab318361f240f3857080eb019400085472b7202d4197807700ea456c04f857080ab019401980550b0a1274926809501c6051ca7880990d5a0e7c089837f01660a2409b80b5017201349fc82bf048e02840008dc31c4258ac4148e612a7a395a050c10d1b85026601980550b0a12740248989012a02843e187bd013202bc0ad808905825e1a057c065000220e405b849d249a01244c494f102d60ae409794bf117602ba050c065000200cc02a8585093a012423080b7249a262404a80e329e202c4b4587bf0f72456c160833703d25e1c0738139015e046c26082b701422d22058c08f093a493427a8095006602c41c3876302b60224a5f40b180ca0004a7880491312127405b803300aa161404a924d01c603643e481e70eee52fc160808903d2056c02e813705720d0c05a95032e250156032808f000212740248989012a493407184f5006605840e9950124520dec0e78ce300aa140415c872a814308f46e14095893a493404a804905810256032849d03d2137c04a928b006653c42688b19016e039c02e853309ea030c36c80b1023602cc05080ae81670194000810a8163000414091511a1a354a057c0650002370c08d82b70ac642bc0958ab681430194000928b016e116c1a184f50f12191c05080af2c92454406f811b056e158c0588763070a03bc575837115ad02c600086470ac60adc45d40af8002191c0728321036e0ae40978bb281430004323810f01ca0c840db82b9025e22ea04ac49d012a4932044c0650c82022204cc6d30c865e1a04ac0650066127404a86d30c8607a43b78731009230244c485f2812b023c019849d09e613d42c2808b0a6a098a045c00102a60192040c08f02c50156047800100ca00cc24e839f0c76137c332858502a6085a019c39100ca02b406d925b0af212741ee81fd006600dc999958101c6008432085708043023c0009333093a28dc01081850af244fcb1e853707260c2c0b9809c80670194047800101b615e4056925b03fa12741ee818529e2370c02484f309ea02dc040814702ce036407180d102265604019824705022acc14283630406089492286d9072616a4185804d00a900ce04780650002) (ReplayFast.packedGroup 6 0x40942bc901c812300cc2e780071c9a0054b5c8dc3022a0b8c95187dd10ca1f943eb8251000e2c64019859f0d56184c38496cb0122394412e8e4881235ae46e18015022a4a8c3ee886500a24c3c0038e4e811b0054b5c8dc3022a0b8c1288b19034600cc24e913f266658b409e8a672b4e066c1358abe800f00cc58c80072d72370c04697210b9e094400a802d2b5e42ba046c007002a5ae46e1802d163200cc0ba85cf27ee025a003d6b9006603040488007002a370c046976f035a045a060c007002a5ae46e196d9012f370c01680df0312025a048cb19000e03da047c01701820742003c033011e173c00a96b91b8600b40498b190346167c0ca8fa3051a045400380910b8e419499b917d02e2429a0cac033011e173c00a96b91b8600b432481951fa606b4bb78fcc832b0054b5c8dc3005a19240479473006640740d69022811f4084b5c8dc325ea1fb44d69257002901960ca806480030004032808f032d062e000818b00c907f604784a2825304a403241f980020d3c03241a1834201920dcc08f037102ee05d8064836706cc03241f7842a01920fac1f500c903b604780ec83e3141c03240a78002029a0f7c08f058507ae00086c483d3000436f41e78002188a0ecc08f00020bfa0ebc08f0a4d07569e1806483a30cbc03241cf800210220e5c00104b5070600092488377000462841b7800231820d7c08f07b506b60478b14834b0004607419b800230720ccc83900c9064e047889c8323023c1dd418f811e0eba0c6c001102d06260008970830f00044c94183aa4a01920bfc08f074505f61cf806482f75184032417580022c2a0b7c0011fc105b60008ff082d753540324165a90601920b1cb6300c90566a36806482af508c0324155a85201920a9d36900c9053e95f80648293023c1c74145af6e01920a1c95900c904fe0478388827b000494e413b800258f206ec08f01b904e604783868267540403240b7816e0192097d1ef00c904ae047820480bf017c03241278002415208dc00120a5045e000904a822700047f3411180023c4a085c00120a10426000905681ff023c1a540d5811e035207dc00105b503e60008f1681e70b5c03240f185aa0192071c001087d036e000844081b3000421d40cf80020ae2063c001057903160008fe28173000413f40b580020a12056c00104f9015e02b8064810300041404029811e00a2035c0b900c9018605a8064807f44d4032402782f60192010c18300c9001e3f880070fd900560109345093a13440008021030a5ae46e1806b006611bc00a80271cba038c2dc806502da0e7a013c00100ca023c01996b91b8601ac2378015004e00840c2850708b200fc74485cf04da172c62a80f31f46033c01780e6807f0004032808f00665ae46e1806b08de00540138021030a141c22c859f007e09b42e58c55019e018435a80f280c340b40848e92807f00ccb5c8dc300d611bc00a8027093a00840c2859f1d065b2c43687d7022248a474840278002370c03085cf2fee397200ac001011e00ccb5c846f1b8601ac00a80610ba2191c24e8021030a02048988045007e009c280846a810303e4010403f80023fc41288e8c804f000435786a71cb50056032800100420614283803308b211bcb5c8dc300d6042c00a809523be4544aa580fa80432c6424e84d3011e0194b5b8033004e173c2e8845908ba5ae424e803f0af251b4280848f004204142aa89850a0a02e4063806528da50a419180eb1e66036a010c0012d6e00cc01385cf0ba21164b5c8dc300d6031407880211c3a38940408e270d5603ca010c08f2d6e00cc06c8027007e02b424e8579091e17442e7850108b244fc10c8021092a4e8408b806481b3023c00096b7004e127401f8579091e00cc2e885cf0a0216f4b5c8dc300d630a40c780d9227e4ccc10c963d0042191439780db86163d4a06cc0db1c4900fe01f80650002009cb5c8dc300d65adc01985cf0a0e30a42e88459018a03c406c80ff02263d7c34f8f9081b3000406c8f5c8227000407f86ab0d263d8207fc00101e609447ad85c91ec103ce6548cb10a1a142c5d58cab198d03160008289227e03cc713403f80ca0004b5b85070066009c2e784592d72370c035803f1c3a38940408e2704ca1aac65880f301e100fe03296b70066141c2b380270ba21164b5c8dc30a8e3ba4059876700a23d2c294803e8167313424a9492804f032c013404b97a21bcc65580b3018a012c6524027800203fcb5c8dc32d6e01ac0288e251c3a0a040138033093a134c2b38113185238a434f85728227023c03285b90c762c541cf97871c4614940d240ff80025ae46e1806b1c4a387471386ab0cfd032e01b804080d712740358f491526018c01980cb0b9e5c8400a40cb893a032c26940d181a214242868a7281a32d5428b8a708197023c0198063002a0944b9085d1030a12742bf9131008a1404859846b0d5e42ba00ac06500020614283803301a2032c5608095192a454400a8a6c8197019400081850a0e00cc22c810b012a32548a8828506c6032c07f82f516b1034603281850a0e00cc068845901e2042e5628ac30a1214342858ac714ce2b3c2bf8cb481e3000404a929d192a454409f40d180022b0494e8adc80d701ac068808f00ca000458c8033030a141c24e92292262033c7f880df000206147f580010e12)))) (q (q (ReplayFast.packedGroup 6 0x1620a6c5b11ccd041ec298710811b02340a68aee811b094c3c4808d01bf01d4022408d95d2094c24f808d15b61eb43d38aeb01be2bb2046c10704a606345758add0f56132c5714075811a01d42694133893e023403a868e820f094c0038789030a016c024814d15de45cc02980450266075424f94e715da339c21483cf15b60d741b087a3020d0536574878d0f261e6c5768aeb2cfe2b6a0a2c3c301c504de0af83d4826308ec0d4412b80ae110c095803d00f5040601e811a81fb03f407a40db80b6094a068c367017903260a2818a80c7017c02b950324c60d740314039807e018401c953521c60004081817d026e074205ec19901b5025e0b2975700c102260cc809680fb00ec0b84079807601ea02dc18500b6127c62a804500fa015c062818300f2022400190b08113016c03e818500ae060c062849f18aa011403c81f10006042c85c81730d6a1c2401d810100f644f46b1407d80b6068c382817680b7016c8104079893e18ec044978680cf04040f0405b8c8e016c0208e4680b7016c04a80b700f2044c14a92bd0b3e024c323809f0321016e03c8113052a46ac03e92f50fda26b401881910312016c087922500ce01340b2405b808e06140f884eb01a215fc05e8019009a016c03380c9047d02f60b28061038e02f203ec07902264bd43f6885d225a407a03cc647030a015c0018061030605a403e9853032a066c03c80ab072e001c780814d01fe3fda03cd2ff10be221c42c884110ca200c049864721563cb4858817300f214a41ce8b5d09624ec42a6814d262a04c20cdc647032f010c72341958e0a391c0cb800300ae01f4080803b00f6025438281650c8e01e40ca8152832f01f432380ab03aa0656090819480fb00ec080807c832b06442758647000e614c1348319028e00ec080807b01d202541ae80b88323061490292d90fd2605c7e64189aada1fb44d691ab030a07c4c038b3682ef044c00981772046004c723849f18aa01140c490ef03e204b45ff861703aa1ab4144956d23561fb44d6819116b61464b824191823e03220c4c007134a19ea0bbc17718aa1a8c8124177893e31540228b7f203a1da4812407380e605f20bac09500c505ce27e90aa82e3040403d4121807a048408d404384a60106810922b022605c402084a12cca038c17e9024808301040218171a4563d22021c043000e598c80e8f052009010e250985309a101060208043000e2694a9840438492010c02b812702ca05c48a7804300ae0184081812702da05520b8c1f9038208ec06a807a82db047408dc11b00f502ae144816d0156094a0b6ce47031240820b1c057023a02ba0afc1fd017505061b680f482070cec08180fd032201ec10081d8827f02540fc413d80ba02dc1a140b186da0d8407540a18162011c05040b181d2039462b86ff0296028606780b11505027e0238091013e081c050410986720cdc07d407f807a0424c29807e824f015c01f41258382027a091c0570076018401f80b580fe2fcc03e406380c602d2056c06301590206031808080fb01f46e1407f80fe370a03dc07b1b8504860918dc2823304646e1411d8242370a08dc26f1b85044612f8dc2821309cc6e14101823a370a01cc0391b8500ee01d8dc2807b00f46e1405780ae370a069c1a301a503fe0d0825280df198c037405b8c42016a03cc079021503e63348112811f030c047408d811a075a07bc245009103b61d8804880e301c40b740e797f2012200ac65b0029037e3d98cb2813b027427c40cba84e07aa03ec05700f901fe02b807e80f7015c03d40c5ae56370a060c027028102ce1288112812f0d8c06d40418082094a048c047013e088c19280ce811b03b409440758aa2156409f806a80d312549d093ba80a755f4b3c806a8093031401bc00704a500ce0be81f8805f0f4c1e88325003500aeb6c92f4802b164c6354007800e00dc02080150066001c24e802f227e4ccc01b802b034658b410c816f03de49fc02485850f7a336c0b94049805e00cc24e804909a211642e88b1903e202ca024c02f03e200ac58c80152d72370c02980692d72370c0288007227e0a2401b802f005600cc2cf80750092049a03ac0152d72370c08a8b190066584c0039333028e44fc09e802b0ada057c446870709e203e2034c111202e046a029c547000d012625f8108805f00ac58c80f700561274003922302da2c640298015034644fc999813b006e28dc02081cf03de079c23f4007800e01d4015c09716325ae46e180492e42020400a8007012202340158fa31cc600bca39828b00d2039c12e8e8080572c6400a96b91b8601240409721012202343c481a3022a4a8c53387dd02d604944328f3306da5b2c55f802b080a0272048c38516325ae46e180492e42020400a81a300660244b96816b1e6604948bb8abf06da0d7c565840d159e2aec1b886010cd1025e02480ca811b068c0e780e3157d012600a96b91b86045417192a30fba219401985bd0ba2001c0d1849d011a151c048939701fe05dc0618dc3012e5b6c0fe864302c6012204bd5a72b5204041bd81f681230b8cb5c8dc3002a04540198091192a29e41098a750c0229da048c2e32d72370c00a811504a2299a046c0152d72370c08a82e325461f8c90d87e51056094401985d11632024489f9333011a0a2409e814719ca299c9038cab0056) (q (ReplayFast.packedGroup 6 0x5200cc0170eae100c15683d703e6571200bc009204900560af93908023015c09881f8801f0024807400584a63d240028009000e002e02d900e800b3d241298403000a002c02b8061038606140f8807d012a00ec02b80610afe001c097812106d606e44538ae50f9d002e7a48253000a15fc2018066800b3d24129857f18aa1c54049805b0092001c201800f00420014005824701660bdc17890750afe078408f8c5500b601240c2985f05d62ba491281d50476006c9b786210121002e2bf81e1021e00b462a806d01564e52002cf49030a094c003805b18aa100c2bf800b0e2a003c0b4814726061fa440190071e3a503400282531e92016c38a8c55028e4c0c3f689ad0092058430e8093019e2ba417b9202801f002c01680490126035c0ef80610c3a0534087804d23a6026a005c02703b900263c48253001202ac00a82890e52002c0078113002e044c1298009002a002c00780111e92103405b8b2e8023044c3c48253001202ac00a82890e52002c0078011002f066402a808901f60b9a008c78904a60024055849f01be00540058101001f001c02d80ab004a50cc0768f9a8017005400482890016199c055400b80120a2412980150f1202ac24f87290b9a170c06f8011001e002c10d803f00c207e4084801700aa06ec0e28183026d005e3c48713082d00463c48253001202ac24f80df002a0a243948095238607e402b817506c60c2a007c253002a002414480ab0e5202642e1849f0f12003c0fc801724e6233400c819906b6007c06c8011017900663c4804f04a5003e1298009051202ac3c4849f0b76170c2e6805f0672079401f80290e26087400e801900b61e2412980090156127c06f801505121ca48a78007064a003c0a680a701ee07a421740198b9a1e242e183390e26094c24f80df002a0154185401580a61e2400a833922e2006402a8253001202ac24f804f81be105a00ac253001202ac24f81390f120a24027805300c613440038015003257dc037807303260322031c6ad00c607e2029c78904a60024055849f01be0a2402780190b86113c5a98053082d01ce34780730b0902161298065800e4012027c009009e061a029c055011203440f1862a809f094c00480ab093e04e400c82890f12438c0518181001605141e48385007e4e1c1c640458006042a00cc00904a6001c02d8705003200960738f9a80331e2412980090e0a01140c282890032060c01380c1002e017c03580ab03665c0407d808505c21ab200cc78904a600243828045030a0a24055849f0ea2006403080bb004a013c0d784d30a6a073427381490799013e00482890156006401f81650d5a011c0924025893e071c26940198f12094c0048705008a02ac14480570032002c00b960129b200942e18174808b016c14480070ec2201424f81392302461c027821f2a0604fa017c0b315810026022808d0f12094c0cc81a5005e016c00380090c8e014c03284290e0a06640038153012a05ec0e4801b01d21e5402386ff18ad019638281a501b2307c1b2808b029a0282029c705077e033a004c78903320694004825300b6001c269849f20ed00260cc81d3039a072c0048060808b094c017805b000e0194022849f20ee094c02d80490d5e094c02d8185000e1e245be841119ce03fc029404580ca00bc0c28789008a0c2c01781850f12094c022806500b6012426891af014a104456882f7166502963c48185008a10443d3878d166901d602180ce80cb094c017805b00920614003878900ea441cb3e836b00ca43bc096810905d5019619b833900ca1d8203ac02f0f12061409d8416805f02341298789014a00bc0a584a1016201d406981390ebe1bc420b40d384a602c43c484a100ea044c1859531082246bc05b82f70f4e2b42058c2530942052c3c48585008a041c071402f814a1e2401780b10b0a03cc08980d31651041eb71876081e715d42b58f7e81a71e240e784071ec502c60fd87890226034c009402f814a023401780b101e6004c92c811281e7044c05b840d002502de129878916661e343d28b35165201d42658b228163094c003878907960f1c0589047220e03a400483392272057401981b481631e24129802f082e0f1c1e5815902661c9c094875b016e1df437d86f90686006c074836911d102a6c298122805f00bc3c4858504a6001c05480e30de2411c9d1910707960ed419d80e90012074427084f680b3015c01d8029047607e2017c253011e1e242c28007008a014c8b9813b020e127c017801b078a011c0798783227203ac0b580f501620162079c3ff01e601aa083c057024e0594083413bacce0d4c03541018b0a038e0718b3516661e3c59440e381c62e143d48b6a81c71e443ce8b68814b023412987890276066407180bd011206941e0836706ca040405281710f12161403c811307ce054412585751e7505c60478d5282970ac402140a58f12023409d82530112038c05e836706ca04040cc81a500aa001c052800901d205cc62b80e50dfe052c0b841738f12023409d825301c602f41b38365020202940cc81a500120154023817188ce01842a980330035040605e836503320694044813b02e201d42508133000e0024030855909aa006c0808481008e60d44d24171817a0d941b381b7000e161423d9152820f094c3c485852cce1e0c36684d5020e) (ReplayFast.packedGroup 6 0x2400580170092007c3558011007a0094023816d00260d0408880f10476063c03d809f020a035406e966d151d004e006801d001e004c003809702ae0d0c461808f020601e45da8cf71886021a012c00700260484097811100f9007e00d80178016004480f925d0011004600080aa801700040028001002e001c004803d01b63e0c0b6801e801300040cb4003808600060068017000e012c3478331007e00e40f88001000639dc0278e7c8003001c00b800100960cc40f8868f022e013c0224001802e003c00380090662000c00090ab1ef23cb401d80108003001c00b8031004e00d4004804b0d1e159c0be800b033e203c0128017021e0cc40f8802b0a26000401686f50081009e003801700960cc40f8868f000600a4013804f82fa13f40cf802a806305a40094023857e003a00ec00d02c9004e0068060801f001c093400d80ae001e0038113001a004c0078027030a00c401195d50039004e00386470086391c00980070226014479292f48027036c00680131efd003600680db1e923c14006c113000e00342ad801c801b001c3238042800f4084003800c803f007c129404d8152094a01bc0370e8900e601c8252809703141294047806e0982020c0371849000600083ee807f31541294033806e09a2018d66304a500be00081bc805b0004598402b80022c9a014c03720f1009e01b9072804b00040df4023806e3d12007c037001d007601b8e42803700dc8044015806e3efa006c0150013094c01b8009001a41ec62a8f6a802b391c0048253006e450c00a907b1f7e3a9429d40158012094c018914303024cdc00a8fd51d4a3f3200ac25300020144ba187e324361f9441581150226092c17c82bf00d649fc0b48567037d0036129805b1e91002e3f5885b2ada114414485b6800f002401b82532042001c62a800a800f3d248108037200a002401682270fbe216c3f5976f2ada545422882890286167cae29024800b00dc805400184a600140d1801700020034054801b008600140d18017001a02a400a84050076015c0038029011e097402240078046003401d8001003201e4003801d01c9001e0068023003201e4093823b000a068c00b80010152005400d805700c2059401d800702ce04d402e814f1a1a046c07580c72272265c1f940218046043400ec7030531006601d80188037015c030803b024e001c752808f0072006a00ac00d00ae018401d81270002005c0038005034600540c08ea5011e006e014823b00664d8c2f880198232058a00ac043001a000400b8ffd02de02a400a825d11a23fe40f8807509fa2b8200ac0011ffa05bc00680a900e2006406380148033003402b81650076049c00080050346100c0b680250382059c954896a802b3ff40658ae8801b00040028113080a00341238113002a3ff4021802b1cc1005600481812dc63984bb7809c801b00140008113080a001c83080050002044c202800d1cc200b4010801c801b06040204001801a00540008081022600140d184030042006c00c804b008d0066004800d002a0004040840302260bac07c9721070a005c0038019007e0dc430080ef15960dd42c34019802a00340008081022628dc00c8015022600340009721010200142058385002e191c3ab96e315a21ee4374968715a61f6438e88f1010500060048015070a005c2fc802f004e1d5c026804706e200fc3868000809b005401780210036044c00281a30806012e19083c512d6069c0d883a901fa08ca000c0171d4a07c420190ef093e001408982eb03461c3c09686210132199407a8069046606c40d5896b075203840004047808e044a017c0090bf2001400a800d070a005c04a80ad0e1e0c841b4802f06e2404a017c015001a025405683690b160012013c00d022628dc00c402182260bc417a8acc80372f2408940198156006c5e440158152015c03081650076049c0068017000a068c00c801502b6008403d802701a9008602b806102ca049c04a81c1004202e200cc127064200640178079012a02e2017c05700c20594093817f004f3c4411d825d03f1005600a805700c2059401d8127001a28dc00b8007000a068c2018c57023a00647888ea5003621d200cc03b0049005601d8329002a030c0ad805d02c6039200ac329002e1d54366805700c200ec0068a37000a068c20180bb079e006c0818ea503a10036004832503da28dc1c28005034600640068333002a2c0c536816b028203d45a08369005e067200ac009000a068c51b8019001a0ccc089832503da0e1420180150bf2009c0b5814101ea09c401f819d008f2aec17b8b08807f044c56782f716f5009e00485f914d208cc0ce862714f1008612e8076802b001c4d2800d946e00642018017002a02ac1928047000a068c02b812700fe05b40108165004a39e401380fb0316070402c823b0af201ec0ed810501aa03340258579001a02fc1159674804f015c0308165024e005c0038005034609740aa808f1e22040c095807918864492012c05702ca04f4008402180ae018409380470169006600c804702da01fc2018017002a0014032801f8156407c92e800300ae05940d190b5027a09747958179111a42a200cc403002e00540038005022600b400c95af20ed0056003849f0ad207d400a4019803200c400280ab003b4fdcab64015864a1d5c1eb815b093e))) (q (ReplayFast.packedGroup 2 0x54543f687ef10ba486c00180150612448402690ae802b004400580311f9a3cec2b6802e80070004001896080270174002401183f60016003804d000a002e06d8084800b000c00080090046002c0088049006e011c002801500360934b02401180020024005801100664af2005c01d001e000c0068001000e) (q (ReplayFast.packedGroup 1 0x4c002800f000e000401e80c302da063a000c001028e0014009800d000e002c00e8011007606a40618019015e01e4a8d8020800302140008009000e) (ReplayFast.packedGroup 0 0x3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39905 : (runProg 6 (evenMask 217) (s39905,get4 s39905 0) p39905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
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
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6427 := (m.poolC false [20, 45] [58] 0 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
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
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h46 h72 h74 h85 h99 h103 h108 h110 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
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
  have u25 := (R (R (R (R Z6425 u21 21) u46 46) u85 85) u110 110)
  have u89 := (R (R (R (R Z6426 u21 21) u46 46) u85 85) u110 110)
  have u59 := (R (R (R (R Z6427 u21 21) u46 46) u85 85) u110 110)
  have u123 := (R (R (R (R Z6428 u21 21) u46 46) u85 85) u110 110)
  have u35 := (R (R (R (R (R Z7599 u21 21) u46 46) u85 85) u99 99) u110 110)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s39905 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3401,(R (R Z7587 u21 21) u85 85),(R u1 Z3 1)⟩,⟨Z910,(R Z4556 u36 36),Z910,Z910⟩,⟨Z1603,Z5088,Z1603,Z1603⟩,⟨Z2652,(R (R Z6888 u21 21) u85 85),Z2652,Z2652⟩⟩,⟨⟨Z191,Z3694,Z7762,Z191⟩,⟨Z1038,(R (R Z4752 u8 8) u72 72),Z1038,Z1038⟩,⟨(R Z1870 u108 108),Z5312,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2830,Z7027,Z2830,Z2830⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z3976 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1228,(R (R Z4827 u8 8) u72 72),Z1228,Z1228⟩,⟨(R (R (R Z2217 u99 99) u108 108) u123 123),(R Z5503 u120 120),(R (R (R Z2217 u99 99) u108 108) u123 123),(R (R (R Z2217 u99 99) u108 108) u123 123)⟩,⟨(R u121 Z2981 121),(R (R (R (R Z7326 u21 21) u46 46) u85 85) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z755,(R Z4240 u120 120),Z755,Z755⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z4901 u8 8) u72 72),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R (R Z2482 u108 108) u110 110),Z6715,(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩,⟨(R Z3259 u123 123),(R (R Z7475 u46 46) u110 110),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3539,(R (R (R (R Z7620 u21 21) u46 46) u85 85) u110 110),(R u65 Z30 65)⟩,⟨Z932,Z4620,Z932,Z932⟩,⟨Z1640,Z5131,Z1640,Z1640⟩,⟨Z2687,(R (R Z6940 u46 46) u110 110),Z2687,Z2687⟩⟩,⟨⟨(R Z296 u72 72),Z3784,Z7814,(R Z296 u72 72)⟩,⟨Z1133,(R (R Z4769 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u101 Z1935 101),(R Z5379 u36 36),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2867,Z7072,Z2867,Z2867⟩⟩,⟨⟨(R u74 Z605 74),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u74 Z1345 74),(R (R Z4848 u8 8) u72 72),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z5677,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 Z3112 57),Z7358,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z776,Z4302,Z776,Z776⟩,⟨Z1519,Z4943,Z1519,Z1519⟩,⟨Z2547,Z6779,Z2547,Z2547⟩,⟨Z3276,(R (R Z7496 u21 21) u85 85),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3586,Z7648,(R u74 (R u65 Z66 65) 74)⟩,⟨(R u91 Z980 91),Z4676,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1657,Z5162,Z1657,Z1657⟩,⟨(R u101 Z2738 101),(R (R Z6960 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3826,Z7846,(R u74 (R u65 Z434 65) 74)⟩,⟨Z1154,(R (R (R Z4789 u8 8) u36 36) u72 72),Z1154,Z1154⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5409,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2884,(R (R Z7106 u21 21) u85 85),Z2884,Z2884⟩⟩,⟨⟨Z668,(R (R Z4042 u8 8) u72 72),Z668,Z668⟩,⟨(R u91 Z1390 91),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2398,(R Z5774 u36 36),Z2398,Z2398⟩,⟨(R Z3179 u46 46),(R (R Z7411 u21 21) u85 85),(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨(R Z803 u8 8),Z4362,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1541,Z5007,Z1541,Z1541⟩,⟨Z2579,(R (R Z6810 u21 21) u85 85),Z2579,Z2579⟩,⟨Z3303,Z7526,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3639,(R (R Z7691 u46 46) u110 110),(R Z139 u99 99)⟩,⟨Z1019,Z4728,Z1019,Z1019⟩,⟨Z1761,Z5185,Z1761,Z1761⟩,⟨Z2796,(R (R Z6986 u46 46) u110 110),Z2796,Z2796⟩⟩,⟨⟨(R u74 Z503 74),Z3864,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1199,(R (R Z4805 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u121 Z2100 121),Z5463,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2949 57),(R (R Z7162 u46 46) u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u74 Z709 74),(R Z4150 u36 36),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1424 91),(R (R Z4883 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2432 u103 103),Z5829,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R Z3208 u110 110),Z7432,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z829 u72 72),Z4472,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1560 27),(R Z5043 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u35 Z2600 35),Z6847,(R u35 Z2600 35),(R u35 Z2600 35)⟩,⟨Z3353,(R (R Z7567 u21 21) u85 85),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3458,(R (R Z7593 u21 21) u85 85),(R (R u1 Z18 1) u33 33)⟩,⟨Z916,(R Z4572 u36 36),Z916,Z916⟩,⟨Z1622,Z5095,Z1622,Z1622⟩,⟨Z2660,Z6898,Z2660,Z2660⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3729,Z7766,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1095,(R (R Z4757 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u101 Z1890 101),Z5325,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2853 u103 103) u120 120),Z7031,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z3984 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1248 u72 72),(R (R (R Z4834 u8 8) u72 72) u120 120),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 Z2224 44),Z5508,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u44 Z3069 44),(R (R Z7330 u21 21) u85 85),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z761,Z4254,Z761,Z761⟩,⟨Z1502,Z4905,Z1502,Z1502⟩,⟨(R (R Z2487 u108 108) u110 110),(R (R Z6725 u46 46) u110 110),(R (R Z2487 u108 108) u110 110),(R (R Z2487 u108 108) u110 110)⟩,⟨Z3264,Z7479,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3547,(R (R Z7624 u21 21) u85 85),(R u65 Z34 65)⟩,⟨Z936,Z4638,Z936,Z936⟩,⟨Z1644,Z5136,Z1644,Z1644⟩,⟨(R Z2694 u120 120),Z6944,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R Z321 u8 8),Z3799,(R (R Z7834 u46 46) u110 110),(R Z321 u8 8)⟩,⟨Z1137,(R (R Z4775 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u37 (R u35 Z1959 35) 37),(R Z5386 u120 120),(R u37 (R u35 Z1959 35) 37),(R u37 (R u35 Z1959 35) 37)⟩,⟨Z2871,(R (R Z7082 u21 21) u85 85),Z2871,Z2871⟩⟩,⟨⟨Z619,(R (R Z4018 u8 8) u72 72),Z619,Z619⟩,⟨(R u74 Z1352 74),(R (R Z4852 u8 8) u72 72),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u37 Z2291 37),Z5706,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3136 121),(R (R Z7384 u46 46) u110 110),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z781,Z4314,Z781,Z781⟩,⟨Z1528,Z4947,Z1528,Z1528⟩,⟨Z2558,(R (R Z6787 u46 46) u110 110),Z2558,Z2558⟩,⟨Z3280,(R (R Z7500 u21 21) u85 85),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3596,Z7665,(R u74 (R u65 Z70 65) 74)⟩,⟨Z995,Z4692,Z995,Z995⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5170,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2754,(R (R Z6966 u21 21) u85 85),Z2754,Z2754⟩⟩,⟨⟨(R u74 Z486 74),Z3830,Z7850,(R u74 Z486 74)⟩,⟨Z1173,(R (R Z4793 u8 8) u72 72),Z1173,Z1173⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z5428,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2923 57),Z7114,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z673,Z4050,Z673,Z673⟩,⟨(R u27 Z1396 27),(R (R Z4869 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2406,(R Z5780 u36 36),Z2406,Z2406⟩,⟨(R Z3183 u46 46),(R (R (R (R Z7417 u21 21) u46 46) u85 85) u110 110),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z809,(R Z4406 u120 120),Z809,Z809⟩,⟨Z1545,(R (R Z5017 u36 36) u120 120),Z1545,Z1545⟩,⟨Z2583,(R (R Z6815 u21 21) u85 85),Z2583,Z2583⟩,⟨(R Z3312 u120 120),Z7542,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3645,(R (R Z7721 u46 46) u110 110),(R (R Z164 u8 8) u36 36)⟩,⟨Z1026,(R (R Z4738 u8 8) u72 72),Z1026,Z1026⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u36 36),Z5190,(R (R u35 (R Z1787 u33 33) 35) u36 36),(R (R u35 (R Z1787 u33 33) 35) u36 36)⟩,⟨(R Z2802 u120 120),Z6996,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u74 Z508 74),Z3874,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1205,(R (R (R Z4809 u8 8) u72 72) u120 120),Z1205,Z1205⟩,⟨Z2112,(R (R Z5469 u36 36) u120 120),Z2112,Z2112⟩,⟨(R u57 Z2953 57),(R (R Z7294 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z724,Z4158,Z724,Z724⟩,⟨(R u91 Z1428 91),(R (R Z4887 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2440 44),(R Z5853 u120 120),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3219,Z7442,Z3219,Z3219⟩⟩,⟨⟨(R u65 Z872 65),Z4506,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1570 27),Z5067,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2621,Z6862,Z2621,Z2621⟩,⟨Z3372,(R (R Z7573 u21 21) u85 85),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3472,(R (R (R (R Z7606 u21 21) u46 46) u85 85) u110 110),(R u65 Z22 65)⟩,⟨Z922,(R Z4588 u36 36),Z922,Z922⟩,⟨Z1628,Z5100,Z1628,Z1628⟩,⟨(R Z2671 u36 36),(R (R Z6926 u46 46) u110 110),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3754,(R (R Z7804 u46 46) u110 110),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1109,(R (R Z4761 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u101 Z1898 101),Z5361,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2858 u103 103),Z7035,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z570,(R (R Z3992 u8 8) u72 72),Z570,Z570⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z4838 u8 8) u72 72),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u44 Z2230 44),Z5596,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R (R Z3099 u108 108) u123 123),Z7338,(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨Z766,Z4278,Z766,Z766⟩,⟨Z1508,Z4919,Z1508,Z1508⟩,⟨(R u121 Z2516 121),Z6730,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3268,Z7486,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,(R (R Z7628 u21 21) u85 85),(R u1 Z39 1)⟩,⟨(R u27 Z954 27),Z4652,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1649,Z5147,Z1649,Z1649⟩,⟨(R Z2699 u120 120),Z6948,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z343,Z3816,(R (R Z7838 u46 46) u110 110),Z343⟩,⟨Z1141,(R (R Z4781 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u37 (R u35 Z1969 35) 37),(R Z5393 u120 120),(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,⟨Z2875,Z7094,Z2875,Z2875⟩⟩,⟨⟨Z644,(R (R Z4026 u8 8) u72 72),Z644,Z644⟩,⟨(R u27 Z1364 27),(R (R Z4856 u8 8) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2320 101),(R Z5747 u120 120),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3143 121),Z7388,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z789,Z4328,Z789,Z789⟩,⟨Z1533,Z4959,Z1533,Z1533⟩,⟨Z2565,Z6794,Z2565,Z2565⟩,⟨Z3284,Z7507,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3615,(R (R Z7676 u46 46) u110 110),(R u35 (R u1 Z92 1) 35)⟩,⟨Z1008,Z4708,Z1008,Z1008⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z5177,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨Z2771,(R (R Z6970 u21 21) u85 85),Z2771,Z2771⟩⟩,⟨⟨(R u74 Z492 74),Z3837,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1183,(R (R Z4797 u8 8) u72 72),Z1183,Z1183⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),Z5443,(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩,⟨(R u121 Z2933 121),Z7132,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z694 u10 10) u46 46),(R Z4108 u120 120),(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨(R u27 Z1401 27),(R (R Z4874 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2411,(R Z5798 u120 120),Z2411,Z2411⟩,⟨Z3193,(R (R Z7421 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨Z816,Z4428,Z816,Z816⟩,⟨Z1549,Z5029,Z1549,Z1549⟩,⟨Z2587,(R (R Z6823 u46 46) u110 110),Z2587,Z2587⟩,⟨Z3317,(R (R Z7554 u46 46) u110 110),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z175,Z3661,Z7747,Z175⟩,⟨Z1030,(R (R Z4743 u8 8) u72 72),Z1030,Z1030⟩,⟨Z1857,Z5213,Z1857,Z1857⟩,⟨Z2806,Z7013,Z2806,Z2806⟩⟩,⟨⟨Z512,Z3879,Z512,Z512⟩,⟨Z1212,(R (R Z4813 u8 8) u72 72),Z1212,Z1212⟩,⟨(R (R Z2142 u10 10) u46 46),Z5478,(R (R Z2142 u10 10) u46 46),(R (R Z2142 u10 10) u46 46)⟩,⟨(R u121 Z2973 121),(R (R Z7307 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z733,Z4168,Z733,Z733⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z4891 u8 8) u72 72),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R u44 Z2452 44),(R Z5857 u120 120),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3239,Z7451,Z3239,Z3239⟩⟩,⟨⟨Z888,Z4526,Z888,Z888⟩,⟨(R u91 Z1585 91),Z5073,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2642 u123 123),(R (R Z6872 u46 46) u110 110),(R Z2642 u123 123),(R Z2642 u123 123)⟩,⟨Z3378,(R (R Z7577 u21 21) u85 85),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3509,(R (R Z7610 u21 21) u85 85),(R u65 Z26 65)⟩,⟨Z927,Z4610,Z927,Z927⟩,⟨Z1632,Z5109,Z1632,Z1632⟩,⟨Z2677,Z6932,Z2677,Z2677⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3775,Z7810,(R (R Z271 u8 8) u38 38)⟩,⟨Z1113,(R (R Z4765 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u101 Z1903 101),Z5370,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2863,(R (R Z7062 u46 46) u110 110),Z2863,Z2863⟩⟩,⟨⟨(R u74 Z593 74),(R (R Z4002 u8 8) u72 72),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1329 u25 25),(R (R Z4844 u8 8) u72 72),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u44 Z2239 44),(R Z5649 u120 120),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R (R Z3103 u108 108) u123 123),(R (R Z7347 u46 46) u110 110),(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨Z772,Z4292,Z772,Z772⟩,⟨Z1513,Z4932,Z1513,Z1513⟩,⟨(R u121 Z2529 121),Z6767,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3272,(R (R Z7490 u21 21) u85 85),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,(R (R Z7632 u21 21) u85 85),(R u65 Z62 65)⟩,⟨(R u91 Z971 91),Z4664,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1653,(R Z5154 u36 36),Z1653,Z1653⟩,⟨(R u37 Z2714 37),Z6955,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3821,(R (R Z7842 u46 46) u110 110),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1145 u85 85),(R (R Z4785 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1973 37),Z5403,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2879,(R (R (R (R Z7101 u21 21) u46 46) u85 85) u110 110),Z2879,Z2879⟩⟩,⟨⟨Z654,(R (R (R Z4034 u8 8) u72 72) u120 120),Z654,Z654⟩,⟨(R u91 Z1380 91),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2383,(R Z5763 u36 36),Z2383,Z2383⟩,⟨Z3155,Z7403,Z3155,Z3155⟩⟩,⟨⟨(R Z798 u8 8),Z4348,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1537,Z4964,Z1537,Z1537⟩,⟨Z2573,Z6803,Z2573,Z2573⟩,⟨Z3296,(R (R Z7516 u46 46) u110 110),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,Z7682,(R u65 Z116 65)⟩,⟨Z1014,(R Z4718 u120 120),Z1014,Z1014⟩,⟨Z1752,Z5181,Z1752,Z1752⟩,⟨(R Z2779 u38 38),Z6977,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u74 Z498 74),Z3859,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1195 u85 85),(R (R Z4801 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u57 Z2070 57),Z5452,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7158 u46 46) u110 110),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R u74 Z702 74),Z4130,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1420,(R (R (R Z4879 u8 8) u72 72) u120 120),Z1420,Z1420⟩,⟨Z2418,Z5820,Z2418,Z2418⟩,⟨Z3202,(R (R Z7428 u46 46) u110 110),Z3202,Z3202⟩⟩,⟨⟨(R Z825 u72 72),(R Z4456 u120 120),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1553,(R Z5038 u120 120),Z1553,Z1553⟩,⟨Z2591,(R (R Z6842 u46 46) u110 110),Z2591,Z2591⟩,⟨Z3339,Z7558,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z187,Z3689,(R (R Z7757 u46 46) u110 110),Z187⟩,⟨Z1034,(R (R Z4748 u8 8) u72 72),Z1034,Z1034⟩,⟨(R (R Z1866 u99 99) u108 108),Z5233,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2819,(R (R Z7023 u46 46) u110 110),Z2819,Z2819⟩⟩,⟨⟨(R u27 Z531 27),Z3883,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1222 u8 8),(R (R Z4819 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2170,Z5485,Z2170,Z2170⟩,⟨(R u121 Z2977 121),Z7318,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z751,Z4180,Z751,Z751⟩,⟨Z1483,(R (R Z4896 u8 8) u72 72),Z1483,Z1483⟩,⟨Z2469,(R Z5869 u120 120),Z2469,Z2469⟩,⟨Z3247,Z7465,Z3247,Z3247⟩⟩,⟨⟨Z898,Z4542,Z898,Z898⟩,⟨(R u91 Z1592 91),Z5083,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2647,Z6877,Z2647,Z2647⟩,⟨Z3385,(R (R Z7583 u21 21) u85 85),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3441,(R (R Z7589 u21 21) u85 85),(R u1 Z5 1)⟩,⟨Z911,(R Z4560 u36 36),Z911,Z911⟩,⟨Z1606,Z5090,Z1606,Z1606⟩,⟨Z2654,Z6889,Z2654,Z2654⟩⟩,⟨⟨(R Z192 u72 72),Z3696,Z7763,(R Z192 u72 72)⟩,⟨Z1039,(R (R Z4753 u8 8) u72 72),Z1039,Z1039⟩,⟨(R u37 Z1880 37),Z5315,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2832,Z7028,Z2832,Z2832⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z3978 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1229,(R (R (R Z4828 u8 8) u36 36) u72 72),Z1229,Z1229⟩,⟨(R (R Z2219 u108 108) u123 123),(R Z5505 u120 120),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R u121 Z2982 121),(R (R Z7327 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z758,Z4244,Z758,Z758⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z4902 u8 8) u72 72),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R (R Z2483 u108 108) u110 110),Z6717,(R (R Z2483 u108 108) u110 110),(R (R Z2483 u108 108) u110 110)⟩,⟨(R Z3260 u123 123),(R (R Z7476 u46 46) u110 110),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3542,(R (R (R (R Z7621 u21 21) u46 46) u85 85) u110 110),(R u65 Z31 65)⟩,⟨Z933,Z4624,Z933,Z933⟩,⟨Z1641,Z5132,Z1641,Z1641⟩,⟨Z2688,Z6941,Z2688,Z2688⟩⟩,⟨⟨(R Z297 u72 72),Z3786,Z7816,(R Z297 u72 72)⟩,⟨Z1134,(R (R Z4770 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u101 Z1937 101),Z5382,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2868,(R (R Z7076 u46 46) u110 110),Z2868,Z2868⟩⟩,⟨⟨Z608,(R (R (R Z4012 u8 8) u36 36) u72 72),Z608,Z608⟩,⟨(R u74 Z1347 74),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z5693,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 Z3117 57),(R (R Z7371 u46 46) u110 110),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z777,Z4304,Z777,Z777⟩,⟨Z1520,Z4944,Z1520,Z1520⟩,⟨Z2553,(R (R Z6780 u21 21) u85 85),Z2553,Z2553⟩,⟨Z3277,(R (R Z7497 u21 21) u85 85),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,Z7649,(R u65 Z67 65)⟩,⟨(R u91 Z982 91),(R Z4680 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1658,Z5163,Z1658,Z1658⟩,⟨(R u101 Z2740 101),(R (R Z6961 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3827,Z7847,(R u74 (R u65 Z437 65) 74)⟩,⟨Z1158,(R (R Z4790 u8 8) u72 72),Z1158,Z1158⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z5410,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2885,Z7108,Z2885,Z2885⟩⟩,⟨⟨Z669,(R (R Z4044 u8 8) u72 72),Z669,Z669⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R (R Z4866 u8 8) u36 36) u72 72),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2401,(R (R Z5775 u36 36) u120 120),Z2401,Z2401⟩,⟨Z3180,(R (R Z7412 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨Z804,Z4364,Z804,Z804⟩,⟨Z1542,(R Z5008 u120 120),Z1542,Z1542⟩,⟨Z2580,(R (R (R (R Z6812 u21 21) u46 46) u85 85) u110 110),Z2580,Z2580⟩,⟨Z3306,Z7528,Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z141,Z3641,(R (R Z7718 u46 46) u110 110),Z141⟩,⟨Z1021,Z4732,Z1021,Z1021⟩,⟨Z1762,(R Z5187 u120 120),Z1762,Z1762⟩,⟨Z2797,Z6988,Z2797,Z2797⟩⟩,⟨⟨(R u74 Z504 74),Z3866,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1200 u85 85),(R (R Z4806 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2102 121),(R Z5464 u36 36),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2950 57),Z7167,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z711,(R Z4152 u36 36),Z711,Z711⟩,⟨(R u91 Z1425 91),(R (R Z4884 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2433 u103 103),(R Z5832 u120 120),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R Z3209 u110 110),(R (R Z7438 u46 46) u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z830,Z4478,Z830,Z830⟩,⟨(R u27 Z1564 27),(R Z5047 u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u35 Z2604 35),(R (R Z6857 u46 46) u110 110),(R u35 Z2604 35),(R u35 Z2604 35)⟩,⟨Z3355,(R (R Z7568 u21 21) u85 85),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R (R Z7594 u21 21) u85 85),(R u65 Z19 65)⟩,⟨Z918,(R (R Z4576 u36 36) u120 120),Z918,Z918⟩,⟨Z1623,Z5096,Z1623,Z1623⟩,⟨Z2662,Z6900,Z2662,Z2662⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3750,Z7767,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1106,(R (R (R Z4758 u8 8) u36 36) u72 72),Z1106,Z1106⟩,⟨(R u101 Z1891 101),Z5326,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7032,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z3986 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1249 u120 120),(R (R Z4835 u8 8) u72 72),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u44 Z2226 44),(R Z5543 u36 36),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R Z3074 u59 59),(R (R Z7331 u21 21) u85 85),(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z763,Z4256,Z763,Z763⟩,⟨Z1504,Z4910,Z1504,Z1504⟩,⟨Z2488,Z6726,Z2488,Z2488⟩,⟨Z3265,Z7483,Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z35,Z3550,(R (R Z7625 u21 21) u85 85),Z35⟩,⟨(R u27 Z938 27),Z4640,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1646,Z5137,Z1646,Z1646⟩,⟨(R Z2695 u120 120),Z6945,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R Z322 u8 8),Z3810,(R (R Z7835 u46 46) u110 110),(R Z322 u8 8)⟩,⟨Z1138,(R (R Z4776 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u37 Z1960 37),Z5387,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2872,Z7087,Z2872,Z2872⟩⟩,⟨⟨Z621,(R (R Z4020 u8 8) u72 72),Z621,Z621⟩,⟨(R u74 Z1353 74),(R (R Z4853 u8 8) u72 72),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u101 Z2313 101),(R Z5716 u36 36),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3137 121),(R (R Z7385 u46 46) u110 110),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z783,Z4320,Z783,Z783⟩,⟨Z1529,(R Z4948 u120 120),Z1529,Z1529⟩,⟨Z2560,Z6789,Z2560,Z2560⟩,⟨Z3281,Z7501,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3603,(R (R Z7673 u46 46) u110 110),(R u65 Z71 65)⟩,⟨Z1001,(R Z4696 u120 120),Z1001,Z1001⟩,⟨Z1712,Z5171,Z1712,Z1712⟩,⟨Z2764,(R (R Z6967 u21 21) u85 85),Z2764,Z2764⟩⟩,⟨⟨(R u74 Z488 74),Z3832,Z7851,(R u74 Z488 74)⟩,⟨Z1180,(R (R Z4794 u8 8) u72 72),Z1180,Z1180⟩,⟨Z2048,Z5431,Z2048,Z2048⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7115,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z674,Z4080,Z674,Z674⟩,⟨(R u27 Z1398 27),(R (R Z4870 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2407,(R (R Z5783 u36 36) u120 120),Z2407,Z2407⟩,⟨(R Z3184 u46 46),(R (R Z7418 u21 21) u85 85),(R Z3184 u46 46),(R Z3184 u46 46)⟩⟩,⟨⟨Z810,(R Z4408 u120 120),Z810,Z810⟩,⟨Z1546,Z5021,Z1546,Z1546⟩,⟨Z2584,(R (R Z6816 u21 21) u85 85),Z2584,Z2584⟩,⟨(R Z3314 u120 120),Z7545,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3647,Z7727,(R Z165 u36 36)⟩,⟨Z1027,(R (R Z4740 u8 8) u72 72),Z1027,Z1027⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u36 36),Z5192,(R (R u35 (R Z1788 u33 33) 35) u36 36),(R (R u35 (R Z1788 u33 33) 35) u36 36)⟩,⟨(R Z2803 u120 120),Z6997,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u74 Z509 74),Z3875,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1206,(R (R Z4810 u8 8) u72 72),Z1206,Z1206⟩,⟨Z2117,(R Z5470 u36 36),Z2117,Z2117⟩,⟨(R u57 Z2954 57),(R (R Z7301 u46 46) u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z726,Z4160,Z726,Z726⟩,⟨(R u91 Z1429 91),(R (R Z4888 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2441 44),Z5854,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R Z3233 u59 59),(R (R Z7447 u46 46) u110 110),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4512,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u27 Z1571 27),(R Z5069 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2624,(R (R Z6869 u46 46) u110 110),Z2624,Z2624⟩,⟨Z3373,(R (R Z7574 u21 21) u85 85),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3475,(R (R Z7607 u21 21) u85 85),(R u65 Z23 65)⟩,⟨Z924,Z4592,Z924,Z924⟩,⟨Z1629,Z5101,Z1629,Z1629⟩,⟨(R Z2673 u36 36),Z6927,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z247,Z3756,(R (R Z7805 u46 46) u110 110),Z247⟩,⟨Z1110,(R (R Z4762 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u101 Z1899 101),Z5364,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2860,Z7036,Z2860,Z2860⟩⟩,⟨⟨Z582,(R (R Z3996 u8 8) u72 72),Z582,Z582⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z4840 u8 8) u72 72),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u44 Z2233 44),Z5606,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R Z3100 u123 123),Z7339,(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z768,Z4280,Z768,Z768⟩,⟨Z1509,Z4920,Z1509,Z1509⟩,⟨(R u121 Z2519 121),Z6736,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3269,Z7487,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3566,(R (R Z7629 u21 21) u85 85),(R u1 Z41 1)⟩,⟨(R u91 Z964 91),(R Z4658 u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1650,(R Z5151 u36 36),Z1650,Z1650⟩,⟨Z2700,Z6951,Z2700,Z2700⟩⟩,⟨⟨(R Z347 u72 72),Z3817,(R (R Z7839 u46 46) u110 110),(R Z347 u72 72)⟩,⟨(R Z1142 u85 85),(R (R Z4782 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 (R u35 Z1970 35) 37),Z5394,(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,⟨Z2876,(R (R Z7096 u21 21) u85 85),Z2876,Z2876⟩⟩,⟨⟨Z645,(R (R Z4028 u8 8) u72 72),Z645,Z645⟩,⟨(R u27 Z1371 27),(R (R Z4857 u8 8) u72 72),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2322 101),(R Z5748 u120 120),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3144 121),Z7392,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z790,Z4336,Z790,Z790⟩,⟨Z1534,Z4960,Z1534,Z1534⟩,⟨Z2568,Z6795,Z2568,Z2568⟩,⟨Z3291,Z7509,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3616,Z7678,(R u35 (R u1 Z101 1) 35)⟩,⟨Z1011,(R Z4710 u120 120),Z1011,Z1011⟩,⟨(R (R Z1737 u33 33) u38 38),Z5178,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R Z2774 u38 38),Z6971,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u74 Z495 74),Z3839,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1184,(R (R Z4798 u8 8) u72 72),Z1184,Z1184⟩,⟨(R (R (R Z2061 u72 72) u103 103) u120 120),Z5445,(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R (R Z2061 u72 72) u103 103) u120 120)⟩,⟨(R u121 Z2939 121),Z7133,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z698 74),Z4122,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1402 27),(R (R Z4875 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2412,Z5799,Z2412,Z2412⟩,⟨Z3195,(R (R Z7422 u21 21) u85 85),Z3195,Z3195⟩⟩,⟨⟨Z819,(R Z4432 u36 36),Z819,Z819⟩,⟨Z1550,Z5031,Z1550,Z1550⟩,⟨Z2588,Z6824,Z2588,Z2588⟩,⟨Z3319,(R (R Z7555 u46 46) u110 110),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z176,Z3663,(R (R Z7754 u46 46) u110 110),Z176⟩,⟨Z1031,(R (R Z4744 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1860,Z5214,Z1860,Z1860⟩,⟨Z2811,Z7014,Z2811,Z2811⟩⟩,⟨⟨(R u27 Z518 27),Z3880,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1214,(R (R Z4814 u8 8) u72 72),Z1214,Z1214⟩,⟨(R u74 Z2152 74),Z5479,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2974 121),(R (R Z7314 u46 46) u110 110),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z737,(R Z4174 u120 120),Z737,Z737⟩,⟨(R Z1470 u25 25),(R (R Z4892 u8 8) u72 72),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u44 Z2453 44),(R Z5859 u120 120),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3240,Z7452,Z3240,Z3240⟩⟩,⟨⟨Z890,Z4532,Z890,Z890⟩,⟨(R u91 Z1586 91),Z5076,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2644 u99 99) u123 123),(R (R Z6873 u46 46) u110 110),(R (R Z2644 u99 99) u123 123),(R (R Z2644 u99 99) u123 123)⟩,⟨Z3380,(R (R Z7578 u21 21) u85 85),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3510,(R (R Z7611 u21 21) u85 85),(R u65 Z27 65)⟩,⟨Z929,Z4612,Z929,Z929⟩,⟨Z1634,Z5113,Z1634,Z1634⟩,⟨Z2681,(R (R Z6933 u21 21) u85 85),Z2681,Z2681⟩⟩,⟨⟨(R Z272 u38 38),Z3776,Z7811,(R Z272 u38 38)⟩,⟨Z1114,(R (R Z4766 u8 8) u72 72),Z1114,Z1114⟩,⟨(R (R u101 Z1904 101) u103 103),(R Z5376 u36 36),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨Z2864,Z7068,Z2864,Z2864⟩⟩,⟨⟨Z596,(R (R Z4004 u8 8) u72 72),Z596,Z596⟩,⟨(R (R Z1330 u10 10) u25 25),(R (R (R Z4845 u8 8) u72 72) u120 120),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u44 Z2242 44),(R Z5659 u120 120),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3105,Z7349,Z3105,Z3105⟩⟩,⟨⟨Z773,Z4296,Z773,Z773⟩,⟨Z1515,(R Z4933 u120 120),Z1515,Z1515⟩,⟨(R u121 Z2532 121),Z6769,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3273,(R (R Z7491 u21 21) u85 85),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3574,Z7640,(R u74 (R u65 Z63 65) 74)⟩,⟨(R u91 Z973 91),Z4668,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1654,(R Z5155 u36 36),Z1654,Z1654⟩,⟨(R u101 Z2729 101),Z6956,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z352 u103 103),Z3823,Z7843,(R Z352 u103 103)⟩,⟨(R Z1146 u85 85),(R (R Z4786 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1974 37),(R Z5404 u120 120),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2880,(R (R Z7103 u21 21) u85 85),Z2880,Z2880⟩⟩,⟨⟨Z660,(R (R (R Z4036 u8 8) u72 72) u120 120),Z660,Z660⟩,⟨(R u91 Z1381 91),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2388,(R (R Z5764 u36 36) u120 120),Z2388,Z2388⟩,⟨Z3158,(R (R Z7405 u46 46) u110 110),Z3158,Z3158⟩⟩,⟨⟨(R Z799 u8 8),(R Z4354 u120 120),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1538,Z4988,Z1538,Z1538⟩,⟨Z2574,(R (R Z6806 u21 21) u85 85),Z2574,Z2574⟩,⟨Z3297,Z7518,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,Z7683,(R u65 Z117 65)⟩,⟨Z1015,(R Z4720 u120 120),Z1015,Z1015⟩,⟨Z1753,Z5182,Z1753,Z1753⟩,⟨Z2784,Z6978,Z2784,Z2784⟩⟩,⟨⟨(R u74 Z499 74),Z3860,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R Z1196 u85 85),(R (R Z4802 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u57 Z2074 57),Z5453,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2946,(R (R Z7159 u46 46) u110 110),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z703 74),Z4132,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1421 91),(R (R Z4880 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2427,Z5822,Z2427,Z2427⟩,⟨(R Z3205 u110 110),Z7429,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z826,Z4460,Z826,Z826⟩,⟨(R u27 Z1554 27),Z5039,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2592,Z6844,Z2592,Z2592⟩,⟨Z3341,Z7562,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3690,(R (R Z7758 u46 46) u110 110),(R Z188 u72 72)⟩,⟨Z1035,(R (R Z4749 u8 8) u72 72),Z1035,Z1035⟩,⟨(R Z1867 u99 99),Z5282,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2824,(R (R Z7024 u46 46) u110 110),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z541 91),Z3884,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1224 u8 8),(R (R (R Z4822 u8 8) u72 72) u120 120),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 (R u35 Z2172 35) 44),Z5486,(R u44 (R u35 Z2172 35) 44),(R u44 (R u35 Z2172 35) 44)⟩,⟨(R u121 Z2978 121),(R (R Z7320 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z752,Z4182,Z752,Z752⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R (R Z4898 u8 8) u72 72) u120 120),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2470,(R Z5870 u120 120),Z2470,Z2470⟩,⟨Z3251,Z7466,Z3251,Z3251⟩⟩,⟨⟨Z901,Z4544,Z901,Z901⟩,⟨(R u91 Z1596 91),(R Z5084 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2648,Z6878,Z2648,Z2648⟩,⟨Z3386,(R (R Z7584 u21 21) u85 85),Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3443,(R (R (R (R Z7591 u21 21) u46 46) u85 85) u110 110),(R u1 Z9 1)⟩,⟨Z913,(R Z4564 u36 36),Z913,Z913⟩,⟨Z1620,(R Z5092 u36 36),Z1620,Z1620⟩,⟨Z2656,(R (R Z6895 u46 46) u110 110),Z2656,Z2656⟩⟩,⟨⟨(R Z193 u72 72),Z3710,Z7764,(R Z193 u72 72)⟩,⟨Z1040,(R (R Z4754 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u37 Z1885 37),Z5318,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2847,Z7029,Z2847,Z2847⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z3980 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1232,(R (R Z4832 u8 8) u72 72),Z1232,Z1232⟩,⟨(R (R (R Z2220 u99 99) u108 108) u123 123),Z5506,(R (R (R Z2220 u99 99) u108 108) u123 123),(R (R (R Z2220 u99 99) u108 108) u123 123)⟩,⟨Z2998,(R (R Z7328 u21 21) u85 85),Z2998,Z2998⟩⟩,⟨⟨Z759,Z4246,Z759,Z759⟩,⟨Z1500,(R (R Z4903 u8 8) u72 72),Z1500,Z1500⟩,⟨(R (R Z2484 u108 108) u110 110),(R (R Z6718 u21 21) u85 85),(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,⟨(R Z3262 u123 123),(R (R Z7477 u46 46) u110 110),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3545,(R (R (R (R Z7622 u21 21) u46 46) u85 85) u110 110),(R u65 Z32 65)⟩,⟨Z934,Z4632,Z934,Z934⟩,⟨Z1642,(R Z5134 u120 120),Z1642,Z1642⟩,⟨Z2689,Z6942,Z2689,Z2689⟩⟩,⟨⟨Z298,Z3787,Z7817,Z298⟩,⟨Z1135,(R (R Z4773 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u101 Z1938 101),Z5383,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2869,Z7078,Z2869,Z2869⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4014 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u74 Z1350 74),(R (R Z4850 u8 8) u72 72),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2276,Z5699,Z2276,Z2276⟩,⟨(R u57 Z3118 57),Z7375,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z778,Z4308,Z778,Z778⟩,⟨Z1526,Z4945,Z1526,Z1526⟩,⟨Z2554,Z6781,Z2554,Z2554⟩,⟨Z3278,(R (R Z7498 u21 21) u85 85),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,Z7651,(R u65 Z68 65)⟩,⟨Z985,Z4684,Z985,Z985⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5165,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2748 u85 85),(R (R Z6963 u21 21) u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3828,Z7848,(R u74 (R u65 Z441 65) 74)⟩,⟨Z1167,(R (R Z4791 u8 8) u72 72),Z1167,Z1167⟩,⟨(R (R Z2035 u8 8) u38 38),Z5411,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u57 Z2915 57),(R (R Z7112 u46 46) u110 110),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z670,(R (R Z4046 u8 8) u72 72),Z670,Z670⟩,⟨Z1394,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1394,Z1394⟩,⟨Z2403,(R Z5776 u36 36),Z2403,Z2403⟩,⟨(R Z3181 u46 46),(R (R Z7413 u21 21) u85 85),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z806,Z4388,Z806,Z806⟩,⟨Z1543,Z5011,Z1543,Z1543⟩,⟨Z2581,(R (R Z6813 u21 21) u85 85),Z2581,Z2581⟩,⟨Z3309,Z7530,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3642,(R (R Z7719 u46 46) u110 110),(R Z162 u8 8)⟩,⟨Z1022,(R (R Z4733 u8 8) u72 72),Z1022,Z1022⟩,⟨Z1763,(R Z5188 u120 120),Z1763,Z1763⟩,⟨(R Z2800 u120 120),Z6989,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u74 Z506 74),Z3868,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1201,(R (R Z4807 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u121 Z2106 121),(R Z5465 u36 36),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2951 57),Z7170,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 Z714 74),Z4154,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1426 91),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2434 u103 103),(R Z5839 u120 120),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R Z3210 u110 110),Z7440,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R u65 Z859 65),Z4480,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1565 27),Z5065,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u35 Z2606 35),Z6859,(R u35 Z2606 35),(R u35 Z2606 35)⟩,⟨Z3357,(R (R Z7570 u21 21) u85 85),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3469,(R (R Z7595 u21 21) u85 85),(R u65 Z20 65)⟩,⟨Z920,(R Z4580 u36 36),Z920,Z920⟩,⟨Z1626,(R Z5098 u120 120),Z1626,Z1626⟩,⟨Z2665,Z6920,Z2665,Z2665⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3752,Z7768,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1107,(R (R Z4759 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u101 Z1892 101),(R Z5348 u120 120),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2856 u103 103) u120 120),Z7033,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z560,(R (R Z3988 u8 8) u72 72),Z560,Z560⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z4836 u8 8) u72 72),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u44 Z2227 44),Z5587,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z3089,Z7333,Z3089,Z3089⟩⟩,⟨⟨Z764,Z4258,Z764,Z764⟩,⟨Z1505,Z4916,Z1505,Z1505⟩,⟨(R u57 Z2490 57),Z6727,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3266,Z7484,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3551,(R (R Z7626 u21 21) u85 85),(R u1 Z36 1)⟩,⟨(R u27 Z941 27),Z4644,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1647,Z5145,Z1647,Z1647⟩,⟨(R Z2696 u120 120),(R (R Z6946 u21 21) u85 85),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R Z323 u8 8),Z3811,(R (R Z7836 u46 46) u110 110),(R Z323 u8 8)⟩,⟨Z1139,(R (R Z4777 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u37 Z1961 37),Z5390,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2873,(R (R Z7089 u46 46) u110 110),Z2873,Z2873⟩⟩,⟨⟨Z622,(R (R Z4022 u8 8) u72 72),Z622,Z622⟩,⟨(R Z1355 u89 89),(R (R Z4854 u8 8) u72 72),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u101 Z2316 101),(R Z5739 u120 120),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3138 121),(R (R Z7386 u46 46) u110 110),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z784,Z4322,Z784,Z784⟩,⟨Z1530,Z4957,Z1530,Z1530⟩,⟨Z2561,Z6790,Z2561,Z2561⟩,⟨Z3282,Z7502,Z3282,Z3282⟩⟩⟩,⟨⟨⟨Z88,Z3613,(R (R Z7674 u46 46) u110 110),Z88⟩,⟨Z1002,Z4700,Z1002,Z1002⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R Z5174 u120 120),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨Z2766,(R (R Z6968 u21 21) u85 85),Z2766,Z2766⟩⟩,⟨⟨(R u74 Z489 74),Z3833,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1181,(R (R (R Z4795 u8 8) u72 72) u120 120),Z1181,Z1181⟩,⟨(R (R Z2058 u103 103) u120 120),Z5432,(R (R Z2058 u103 103) u120 120),(R (R Z2058 u103 103) u120 120)⟩,⟨(R u121 Z2931 121),(R (R Z7122 u46 46) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z679,Z4088,Z679,Z679⟩,⟨(R u27 Z1399 27),(R (R (R Z4872 u8 8) u72 72) u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2408,Z5789,Z2408,Z2408⟩,⟨Z3186,(R (R Z7419 u21 21) u85 85),Z3186,Z3186⟩⟩,⟨⟨Z813,Z4412,Z813,Z813⟩,⟨Z1547,Z5022,Z1547,Z1547⟩,⟨Z2585,(R (R Z6817 u21 21) u85 85),Z2585,Z2585⟩,⟨(R Z3315 u120 120),(R (R Z7552 u46 46) u110 110),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3649,Z7728,(R (R Z166 u8 8) u36 36)⟩,⟨Z1028,(R (R (R Z4741 u8 8) u36 36) u72 72),Z1028,Z1028⟩,⟨(R u35 (R Z1791 u33 33) 35),Z5193,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨Z2804,Z7000,Z2804,Z2804⟩⟩,⟨⟨(R u74 Z510 74),Z3876,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1208,(R (R Z4811 u8 8) u72 72),Z1208,Z1208⟩,⟨(R u44 Z2119 44),Z5473,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u57 Z2955 57),Z7303,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z728,Z4162,Z728,Z728⟩,⟨(R u91 Z1430 91),(R (R Z4889 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2442 44),Z5855,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R Z3234 u59 59),Z7448,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z883,Z4518,Z883,Z883⟩,⟨(R u91 Z1580 91),Z5071,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2627,(R (R Z6870 u46 46) u110 110),Z2627,Z2627⟩,⟨Z3375,(R (R Z7575 u21 21) u85 85),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3495,(R (R Z7608 u21 21) u85 85),(R u65 Z24 65)⟩,⟨Z925,Z4596,Z925,Z925⟩,⟨Z1630,Z5103,Z1630,Z1630⟩,⟨Z2675,Z6928,Z2675,Z2675⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3757,(R (R Z7807 u46 46) u110 110),(R (R Z269 u8 8) u38 38)⟩,⟨Z1111,(R (R Z4763 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u101 Z1901 101),Z5365,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2861,Z7056,Z2861,Z2861⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z3998 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1307,(R (R Z4842 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u44 Z2235 44),(R Z5639 u120 120),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R (R Z3101 u108 108) u123 123),Z7340,(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨Z770,Z4284,Z770,Z770⟩,⟨Z1510,Z4925,Z1510,Z1510⟩,⟨(R u121 Z2523 121),(R (R Z6742 u46 46) u110 110),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3270,Z7488,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3568,(R (R Z7630 u21 21) u85 85),(R u1 Z42 1)⟩,⟨(R u91 Z967 91),(R Z4660 u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1651,(R Z5152 u36 36),Z1651,Z1651⟩,⟨(R u37 Z2703 37),(R (R Z6953 u46 46) u110 110),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3818,(R (R Z7840 u46 46) u110 110),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1143 u85 85),(R (R Z4783 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 (R u35 Z1971 35) 37),Z5400,(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,⟨Z2877,(R (R Z7097 u21 21) u85 85),Z2877,Z2877⟩⟩,⟨⟨Z647,(R (R Z4030 u8 8) u72 72),Z647,Z647⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z4858 u8 8) u72 72),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R Z2325 u110 110),Z5750,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u121 Z3149 121),(R (R Z7398 u21 21) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z793,Z4342,Z793,Z793⟩,⟨Z1535,(R Z4962 u120 120),Z1535,Z1535⟩,⟨Z2570,(R (R Z6800 u46 46) u110 110),Z2570,Z2570⟩,⟨Z3293,Z7510,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3619,Z7679,(R u35 (R u1 Z104 1) 35)⟩,⟨Z1012,(R Z4712 u120 120),Z1012,Z1012⟩,⟨Z1750,(R Z5179 u120 120),Z1750,Z1750⟩,⟨(R Z2776 u38 38),Z6972,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u74 Z496 74),Z3854,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1193,(R (R Z4799 u8 8) u72 72),Z1193,Z1193⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),Z5446,(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,⟨(R u121 Z2940 121),Z7134,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z699,Z4126,Z699,Z699⟩,⟨(R u27 Z1403 27),(R (R Z4876 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2414,Z5818,Z2414,Z2414⟩,⟨Z3197,Z7424,Z3197,Z3197⟩⟩,⟨⟨Z822,Z4448,Z822,Z822⟩,⟨Z1551,(R Z5032 u120 120),Z1551,Z1551⟩,⟨Z2589,(R (R Z6833 u46 46) u110 110),Z2589,Z2589⟩,⟨Z3322,(R (R Z7556 u46 46) u110 110),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z181,Z3665,(R (R Z7755 u46 46) u110 110),Z181⟩,⟨Z1032,(R (R Z4746 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1863,(R Z5218 u120 120),Z1863,Z1863⟩,⟨Z2813,Z7015,Z2813,Z2813⟩⟩,⟨⟨(R u27 Z522 27),Z3881,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1216,(R (R Z4815 u8 8) u72 72),Z1216,Z1216⟩,⟨(R u74 Z2163 74),Z5480,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2975 121),Z7316,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z739,(R Z4176 u120 120),Z739,Z739⟩,⟨(R (R Z1473 u21 21) u25 25),(R (R (R Z4894 u8 8) u72 72) u120 120),(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,⟨(R u44 Z2454 44),Z5861,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3245,(R (R Z7462 u46 46) u110 110),Z3245,Z3245⟩⟩,⟨⟨Z894,Z4536,Z894,Z894⟩,⟨(R u91 Z1590 91),(R Z5078 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2645 u99 99) u123 123),Z6874,(R (R Z2645 u99 99) u123 123),(R (R Z2645 u99 99) u123 123)⟩,⟨Z3382,(R (R Z7580 u21 21) u85 85),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3512,(R (R (R (R Z7618 u21 21) u46 46) u85 85) u110 110),(R u65 Z28 65)⟩,⟨Z930,Z4614,Z930,Z930⟩,⟨Z1635,(R Z5128 u36 36),Z1635,Z1635⟩,⟨Z2682,Z6934,Z2682,Z2682⟩⟩,⟨⟨(R Z294 u72 72),Z3780,Z7812,(R Z294 u72 72)⟩,⟨Z1115,(R (R Z4767 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u101 Z1932 101),(R Z5377 u36 36),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2865,(R (R Z7069 u21 21) u85 85),Z2865,Z2865⟩⟩,⟨⟨(R u74 Z602 74),(R (R Z4006 u8 8) u72 72),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R (R Z1331 u10 10) u25 25),(R (R Z4846 u8 8) u72 72),(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z5661,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 Z3106 57),(R (R Z7356 u46 46) u110 110),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z774,(R Z4298 u120 120),Z774,Z774⟩,⟨Z1516,Z4936,Z1516,Z1516⟩,⟨Z2537,(R (R Z6773 u46 46) u110 110),Z2537,Z2537⟩,⟨Z3274,(R (R Z7493 u21 21) u85 85),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3575,(R (R Z7646 u46 46) u110 110),(R u65 Z64 65)⟩,⟨(R u91 Z977 91),Z4670,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1655,Z5159,Z1655,Z1655⟩,⟨(R u101 Z2732 101),Z6958,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z406,Z3824,Z7844,Z406⟩,⟨Z1147,(R (R Z4787 u8 8) u72 72),Z1147,Z1147⟩,⟨Z2011,Z5405,Z2011,Z2011⟩,⟨Z2881,(R (R Z7104 u21 21) u85 85),Z2881,Z2881⟩⟩,⟨⟨Z665,(R (R Z4038 u8 8) u72 72),Z665,Z665⟩,⟨(R u91 Z1387 91),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2389,(R Z5765 u36 36),Z2389,Z2389⟩,⟨Z3160,Z7407,Z3160,Z3160⟩⟩,⟨⟨(R Z801 u8 8),(R Z4356 u120 120),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1539,Z5004,Z1539,Z1539⟩,⟨Z2577,(R (R Z6807 u21 21) u85 85),Z2577,Z2577⟩,⟨Z3300,Z7519,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3635,Z7685,(R u65 Z125 65)⟩,⟨Z1016,Z4724,Z1016,Z1016⟩,⟨Z1754,(R Z5183 u120 120),Z1754,Z1754⟩,⟨Z2786,Z6979,Z2786,Z2786⟩⟩,⟨⟨(R u74 Z500 74),Z3861,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R Z1197 u85 85),(R (R (R Z4803 u8 8) u36 36) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2093 121),Z5461,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2947 57),(R (R Z7160 u46 46) u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z705,Z4142,Z705,Z705⟩,⟨(R u91 Z1422 91),(R (R Z4881 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2429 u103 103),(R Z5824 u120 120),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3206,Z7430,Z3206,Z3206⟩⟩,⟨⟨(R Z827 u72 72),Z4464,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1558 27),Z5041,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2593,Z6845,Z2593,Z2593⟩,⟨Z3351,Z7565,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3691,Z7759,(R Z189 u72 72)⟩,⟨Z1036,(R (R Z4750 u8 8) u72 72),Z1036,Z1036⟩,⟨(R (R Z1868 u99 99) u108 108),Z5305,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2827,(R (R Z7025 u46 46) u110 110),Z2827,Z2827⟩⟩,⟨⟨(R u91 Z544 91),Z3886,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1225 u8 8),(R (R Z4824 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 (R u35 Z2175 35) 44),Z5491,(R u44 (R u35 Z2175 35) 44),(R u44 (R u35 Z2175 35) 44)⟩,⟨(R u121 Z2979 121),(R (R Z7321 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z753,Z4192,Z753,Z753⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R (R Z4899 u8 8) u72 72) u120 120),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2471,(R Z5871 u120 120),Z2471,Z2471⟩,⟨Z3257,Z7467,Z3257,Z3257⟩⟩,⟨⟨Z906,Z4548,Z906,Z906⟩,⟨(R u91 Z1597 91),Z5085,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2649,Z6882,Z2649,Z2649⟩,⟨Z3388,(R (R Z7585 u21 21) u85 85),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3451,(R (R Z7592 u21 21) u85 85),(R u1 Z10 1)⟩,⟨Z914,(R Z4568 u36 36),Z914,Z914⟩,⟨Z1621,Z5093,Z1621,Z1621⟩,⟨Z2658,Z6897,Z2658,Z2658⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3727,Z7765,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1041,(R (R Z4756 u8 8) u72 72),Z1041,Z1041⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z5323 u120 120),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2850,Z7030,Z2850,Z2850⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z3982 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1238,(R (R Z4833 u8 8) u72 72),Z1238,Z1238⟩,⟨(R (R (R Z2221 u99 99) u108 108) u123 123),Z5507,(R (R (R Z2221 u99 99) u108 108) u123 123),(R (R (R Z2221 u99 99) u108 108) u123 123)⟩,⟨Z3052,(R (R Z7329 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z760,Z4252,Z760,Z760⟩,⟨Z1501,Z4904,Z1501,Z1501⟩,⟨(R Z2486 u108 108),Z6719,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨(R Z3263 u123 123),(R (R Z7478 u46 46) u110 110),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3546,(R (R Z7623 u21 21) u85 85),(R u65 Z33 65)⟩,⟨Z935,(R Z4636 u120 120),Z935,Z935⟩,⟨Z1643,Z5135,Z1643,Z1643⟩,⟨Z2693,Z6943,Z2693,Z2693⟩⟩,⟨⟨Z300,Z3795,(R (R Z7833 u46 46) u110 110),Z300⟩,⟨Z1136,(R (R (R Z4774 u8 8) u36 36) u72 72),Z1136,Z1136⟩,⟨(R u101 Z1941 101),Z5385,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2870,Z7079,Z2870,Z2870⟩⟩,⟨⟨Z618,(R (R Z4016 u8 8) u72 72),Z618,Z618⟩,⟨Z1351,(R (R Z4851 u8 8) u72 72),Z1351,Z1351⟩,⟨(R u37 Z2290 37),Z5700,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3132 121),(R (R Z7383 u46 46) u110 110),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z780,Z4312,Z780,Z780⟩,⟨Z1527,Z4946,Z1527,Z1527⟩,⟨Z2557,Z6782,Z2557,Z2557⟩,⟨Z3279,(R (R Z7499 u21 21) u85 85),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3593,(R (R Z7661 u46 46) u110 110),(R u74 (R u65 Z69 65) 74)⟩,⟨Z989,Z4688,Z989,Z989⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5168 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2753,(R (R (R (R Z6965 u21 21) u46 46) u85 85) u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z450 65),Z3829,Z7849,(R u65 Z450 65)⟩,⟨(R Z1170 u21 21),(R (R Z4792 u8 8) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2036 u8 8) u36 36),(R Z5412 u120 120),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨(R u57 Z2916 57),Z7113,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z671,(R (R Z4048 u8 8) u72 72),Z671,Z671⟩,⟨(R u27 Z1395 27),(R (R Z4868 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2404,(R (R Z5779 u36 36) u120 120),Z2404,Z2404⟩,⟨(R Z3182 u46 46),(R (R Z7415 u21 21) u85 85),(R Z3182 u46 46),(R Z3182 u46 46)⟩⟩,⟨⟨Z807,Z4392,Z807,Z807⟩,⟨Z1544,(R Z5016 u36 36),Z1544,Z1544⟩,⟨Z2582,(R (R Z6814 u21 21) u85 85),Z2582,Z2582⟩,⟨(R Z3311 u120 120),(R (R Z7540 u46 46) u110 110),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3644,(R (R Z7720 u46 46) u110 110),(R (R Z163 u8 8) u36 36)⟩,⟨Z1025,(R (R Z4735 u8 8) u72 72),Z1025,Z1025⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u36 36),(R Z5189 u120 120),(R (R u35 (R Z1786 u33 33) 35) u36 36),(R (R u35 (R Z1786 u33 33) 35) u36 36)⟩,⟨(R Z2801 u120 120),(R (R Z6995 u46 46) u110 110),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u74 Z507 74),Z3873,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1202,(R (R Z4808 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u121 Z2109 121),(R Z5467 u36 36),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2952 57),Z7172,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z721 u110 110),Z4156,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u91 Z1427 91),(R (R Z4886 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2435,Z5845,Z2435,Z2435⟩,⟨Z3211,Z7441,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z866 65),(R Z4500 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1566 27),Z5066,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2616 u59 59),Z6860,(R Z2616 u59 59),(R Z2616 u59 59)⟩,⟨Z3359,(R (R (R (R Z7572 u21 21) u46 46) u85 85) u110 110),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3470,(R (R Z7596 u21 21) u85 85),(R u65 Z21 65)⟩,⟨Z921,(R Z4584 u36 36),Z921,Z921⟩,⟨Z1627,Z5099,Z1627,Z1627⟩,⟨(R Z2670 u36 36),Z6924,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3753,(R (R Z7803 u46 46) u110 110),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1108,(R (R Z4760 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u101 Z1893 101),Z5354,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R (R Z2857 u103 103) u120 120),Z7034,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z565,(R (R Z3990 u8 8) u72 72),Z565,Z565⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4837 u8 8) u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u44 Z2229 44),(R Z5594 u120 120),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3096,(R (R Z7337 u46 46) u110 110),Z3096,Z3096⟩⟩,⟨⟨Z765,Z4264,Z765,Z765⟩,⟨Z1507,(R Z4917 u120 120),Z1507,Z1507⟩,⟨(R u57 Z2497 57),Z6728,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3267,Z7485,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3563,(R (R Z7627 u21 21) u85 85),(R u1 Z38 1)⟩,⟨(R u27 Z945 27),Z4648,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1648,Z5146,Z1648,Z1648⟩,⟨(R Z2698 u120 120),Z6947,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R Z324 u8 8),Z3813,(R (R Z7837 u46 46) u110 110),(R Z324 u8 8)⟩,⟨Z1140,(R (R (R Z4780 u8 8) u72 72) u120 120),Z1140,Z1140⟩,⟨(R u37 Z1962 37),Z5392,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2874,Z7092,Z2874,Z2874⟩⟩,⟨⟨Z640,(R (R Z4024 u8 8) u72 72),Z640,Z640⟩,⟨(R u27 Z1363 27),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2317 101),Z5744,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3142 121),(R (R Z7387 u46 46) u110 110),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z787,Z4324,Z787,Z787⟩,⟨Z1531,Z4958,Z1531,Z1531⟩,⟨Z2563,(R (R Z6793 u21 21) u85 85),Z2563,Z2563⟩,⟨Z3283,(R (R Z7506 u46 46) u110 110),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R (R Z7675 u46 46) u110 110),(R u1 Z89 1)⟩,⟨Z1005,Z4704,Z1005,Z1005⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z5176,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨Z2768,(R (R Z6969 u21 21) u85 85),Z2768,Z2768⟩⟩,⟨⟨(R u74 Z491 74),Z3835,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1182,(R (R Z4796 u8 8) u72 72),Z1182,Z1182⟩,⟨(R (R Z2059 u72 72) u103 103),Z5441,(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨(R u121 Z2932 121),(R (R Z7131 u46 46) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z685,Z4104,Z685,Z685⟩,⟨(R u27 Z1400 27),(R (R Z4873 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2409,Z5793,Z2409,Z2409⟩,⟨Z3188,(R (R Z7420 u21 21) u85 85),Z3188,Z3188⟩⟩,⟨⟨Z815,Z4424,Z815,Z815⟩,⟨Z1548,Z5026,Z1548,Z1548⟩,⟨Z2586,Z6819,Z2586,Z2586⟩,⟨(R Z3316 u120 120),(R (R Z7553 u46 46) u110 110),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3651,Z7745,(R (R Z167 u8 8) u36 36)⟩,⟨Z1029,(R (R Z4742 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1856,Z5199,Z1856,Z1856⟩,⟨(R Z2805 u120 120),Z7012,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u74 Z511 74),Z3877,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1210,(R (R Z4812 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u44 Z2131 44),Z5474,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u57 Z2956 57),Z7305,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z729,Z4164,Z729,Z729⟩,⟨Z1446,(R (R (R Z4890 u8 8) u72 72) u120 120),Z1446,Z1446⟩,⟨Z2444,Z5856,Z2444,Z2444⟩,⟨(R Z3236 u59 59),Z7449,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z887,Z4524,Z887,Z887⟩,⟨(R u91 Z1584 91),Z5072,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2641 u99 99) u123 123),(R (R Z6871 u46 46) u110 110),(R (R Z2641 u99 99) u123 123),(R (R Z2641 u99 99) u123 123)⟩,⟨Z3376,(R (R Z7576 u21 21) u85 85),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3508,(R (R Z7609 u21 21) u85 85),(R u65 Z25 65)⟩,⟨Z926,(R Z4608 u120 120),Z926,Z926⟩,⟨Z1631,(R Z5105 u36 36),Z1631,Z1631⟩,⟨Z2676,Z6931,Z2676,Z2676⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3763,Z7808,(R (R Z270 u8 8) u38 38)⟩,⟨Z1112,(R (R (R Z4764 u8 8) u72 72) u120 120),Z1112,Z1112⟩,⟨(R u101 Z1902 101),Z5367,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2862,Z7058,Z2862,Z2862⟩⟩,⟨⟨(R u74 Z592 74),(R (R Z4000 u8 8) u72 72),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R (R Z1328 u10 10) u25 25),(R (R Z4843 u8 8) u72 72),(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u44 Z2236 44),(R Z5647 u120 120),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R (R Z3102 u108 108) u123 123),Z7341,(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨Z771,Z4286,Z771,Z771⟩,⟨Z1511,Z4926,Z1511,Z1511⟩,⟨(R u121 Z2525 121),Z6744,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3271,(R (R Z7489 u21 21) u85 85),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3570,(R (R Z7631 u21 21) u85 85),(R u1 Z45 1)⟩,⟨(R u91 Z970 91),Z4662,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1652,(R (R Z5153 u36 36) u120 120),Z1652,Z1652⟩,⟨(R u37 Z2712 37),Z6954,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3820,(R (R Z7841 u46 46) u110 110),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1144 u85 85),(R (R Z4784 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1972 37),Z5401,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2878,(R (R Z7099 u21 21) u85 85),Z2878,Z2878⟩⟩,⟨⟨Z648,(R (R Z4032 u8 8) u72 72),Z648,Z648⟩,⟨(R u91 Z1379 91),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2382,Z5751,Z2382,Z2382⟩,⟨(R u121 Z3150 121),Z7399,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z796,Z4344,Z796,Z796⟩,⟨Z1536,Z4963,Z1536,Z1536⟩,⟨Z2571,Z6801,Z2571,Z2571⟩,⟨Z3294,Z7512,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,Z7680,(R u65 Z115 65)⟩,⟨Z1013,(R Z4716 u120 120),Z1013,Z1013⟩,⟨Z1751,Z5180,Z1751,Z1751⟩,⟨(R Z2777 u38 38),(R (R Z6976 u46 46) u110 110),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u74 Z497 74),Z3858,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1194,(R (R Z4800 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u57 Z2067 57),Z5451,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2942 121),Z7136,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z700,Z4128,Z700,Z700⟩,⟨(R u27 Z1404 27),(R (R Z4878 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2415,(R Z5819 u120 120),Z2415,Z2415⟩,⟨Z3199,Z7426,Z3199,Z3199⟩⟩,⟨⟨(R Z824 u72 72),Z4452,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1552,Z5033,Z1552,Z1552⟩,⟨Z2590,Z6834,Z2590,Z2590⟩,⟨Z3326,Z7557,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z182,Z3670,(R (R Z7756 u46 46) u110 110),Z182⟩,⟨Z1033,(R (R (R Z4747 u8 8) u72 72) u120 120),Z1033,Z1033⟩,⟨(R (R Z1865 u99 99) u108 108),Z5219,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2815,(R (R Z7022 u46 46) u110 110),Z2815,Z2815⟩⟩,⟨⟨(R u27 Z524 27),Z3882,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1219,(R (R (R Z4816 u8 8) u36 36) u72 72),Z1219,Z1219⟩,⟨(R (R Z2164 u108 108) u110 110),(R Z5484 u120 120),(R (R Z2164 u108 108) u110 110),(R (R Z2164 u108 108) u110 110)⟩,⟨(R u121 Z2976 121),Z7317,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z747,Z4178,Z747,Z747⟩,⟨Z1476,(R (R Z4895 u8 8) u72 72),Z1476,Z1476⟩,⟨Z2455,(R Z5863 u120 120),Z2455,Z2455⟩,⟨Z3246,Z7464,Z3246,Z3246⟩⟩,⟨⟨Z896,(R Z4540 u120 120),Z896,Z896⟩,⟨(R u91 Z1591 91),Z5082,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2646 u99 99) u123 123),Z6875,(R (R Z2646 u99 99) u123 123),(R (R Z2646 u99 99) u123 123)⟩,⟨Z3384,(R (R (R (R Z7582 u21 21) u46 46) u85 85) u110 110),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3536,(R (R (R (R Z7619 u21 21) u46 46) u85 85) u110 110),(R u65 Z29 65)⟩,⟨Z931,Z4616,Z931,Z931⟩,⟨Z1636,Z5129,Z1636,Z1636⟩,⟨Z2683,Z6938,Z2683,Z2683⟩⟩,⟨⟨(R Z295 u72 72),Z3783,Z7813,(R Z295 u72 72)⟩,⟨Z1132,(R (R Z4768 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u101 Z1934 101),(R (R Z5378 u36 36) u120 120),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2866,Z7071,Z2866,Z2866⟩⟩,⟨⟨(R u74 Z603 74),(R (R Z4008 u8 8) u72 72),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1344,(R (R Z4847 u8 8) u72 72),Z1344,Z1344⟩,⟨(R u44 (R Z2245 u36 36) 44),Z5675,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z3111 57),Z7357,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z775,(R Z4300 u120 120),Z775,Z775⟩,⟨Z1518,(R Z4942 u36 36),Z1518,Z1518⟩,⟨Z2541,Z6778,Z2541,Z2541⟩,⟨Z3275,(R (R (R (R Z7495 u21 21) u46 46) u85 85) u110 110),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3579,Z7647,(R u65 Z65 65)⟩,⟨(R u91 Z979 91),Z4672,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1656,(R Z5161 u120 120),Z1656,Z1656⟩,⟨(R u101 Z2734 101),(R (R Z6959 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z3825,Z7845,(R (R Z429 u10 10) u25 25)⟩,⟨Z1148,(R (R Z4788 u8 8) u72 72),Z1148,Z1148⟩,⟨(R (R Z2032 u36 36) u38 38),(R Z5408 u120 120),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2882,(R (R Z7105 u21 21) u85 85),Z2882,Z2882⟩⟩,⟨⟨Z666,(R (R Z4040 u8 8) u72 72),Z666,Z666⟩,⟨(R u91 Z1388 91),(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2392,(R Z5767 u36 36),Z2392,Z2392⟩,⟨Z3173,Z7409,Z3173,Z3173⟩⟩,⟨⟨(R Z802 u8 8),Z4360,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1540,Z5005,Z1540,Z1540⟩,⟨Z2578,(R (R Z6808 u21 21) u85 85),Z2578,Z2578⟩,⟨Z3302,(R (R Z7525 u46 46) u110 110),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,Z7686,(R u65 Z126 65)⟩,⟨Z1018,Z4726,Z1018,Z1018⟩,⟨Z1760,Z5184,Z1760,Z1760⟩,⟨Z2788,Z6982,Z2788,Z2788⟩⟩,⟨⟨(R u74 Z501 74),Z3862,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1198 u85 85),(R (R Z4804 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2096 121),Z5462,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2948 57),(R (R Z7161 u46 46) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z708 74),Z4144,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1423 91),(R (R Z4882 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2430 u103 103),(R Z5828 u120 120),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R Z3207 u110 110),Z7431,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z828 u72 72),Z4468,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1559 27),Z5042,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2594,Z6846,Z2594,Z2594⟩,⟨Z3352,Z7566,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3692,Z7760,(R Z190 u72 72)⟩,⟨Z1037,(R (R Z4751 u8 8) u72 72),Z1037,Z1037⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5308 u120 120),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2829,(R (R Z7026 u46 46) u110 110),Z2829,Z2829⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z3974 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1227 u8 8),(R (R Z4826 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 (R u35 Z2179 35) 44),Z5500,(R u44 (R u35 Z2179 35) 44),(R u44 (R u35 Z2179 35) 44)⟩,⟨(R u121 Z2980 121),(R (R Z7322 u21 21) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z754,(R Z4214 u36 36),Z754,Z754⟩,⟨(R Z1496 u89 89),(R (R (R Z4900 u8 8) u72 72) u120 120),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2481,Z5872,Z2481,Z2481⟩,⟨(R Z3258 u123 123),(R (R Z7474 u46 46) u110 110),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z908,Z4550,Z908,Z908⟩,⟨(R u91 Z1598 91),Z5086,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2651,Z6883,Z2651,Z2651⟩,⟨Z3390,(R (R Z7586 u21 21) u85 85),Z3390,Z3390⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39905 ok39905)
