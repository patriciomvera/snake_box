import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s20893 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150620972045170425880) (lf 57349) (lf 57349)) (node (lf 132503030849709) (lf 7305631310497920057364) (lf 132503030849709) (lf 132503030849709)) (lf 53332690051105) (lf 70926620958785)) (node (node (lf 95118293049477) (lf 8855446054063609479208) (lf 95118293049477) (lf 95118293049477)) (node (lf 139100905906333) (lf 8117414157129253093408) (lf 139100905906333) (lf 139100905906333)) (lf 8120770601) (lf 3391797)) (node (node (lf 1286173) (lf 8117206978352254140424) (lf 1286173) (lf 1286173)) (lf 127008023044231) (lf 7584194641) (lf 10470121500)) (node (node (lf 160535408869380) (lf 8117288045344570212364) (lf 160535408869380) (lf 160535408869380)) (lf 16443416725) (lf 17114816699) (lf 15436447846))) (node (node (node (lf 1409392645) (lf 837764099160358940) (lf 1409392645) (lf 1409392645)) (node (lf 134152768102548) (lf 122055723565076) (lf 134152768102548) (lf 134152768102548)) (lf 141302345474209) (lf 9482770506747171700960)) (node (node (lf 1204243) (lf 864793394579767354) (lf 1204243) (lf 1204243)) (node (lf 17114325179) (lf 114361021104176) (lf 17114325179) (lf 17114325179)) (lf 1639378441600868458) (lf 3211591)) (node (node (lf 121508719763613) (lf 96766150443016) (lf 121508719763613) (lf 121508719763613)) (lf 745551) (lf 132507057660081) (lf 1135039056821846128)) (node (node (lf 3288670217) (lf 122055186694156) (lf 3288670217) (lf 3288670217)) (lf 16846151899) (lf 139105067049149) (lf 131954281152576))) (node (node (node (lf 9597689991) (lf 9371954881531346681884) (lf 9597689991) (lf 9597689991)) (node (lf 8120639513) (lf 1540156) (lf 8120639513) (lf 8120639513)) (lf 893029) (lf 3326217)) (node (node (lf 117110136316053) (lf 8855446067257749012544) (lf 117110136316053) (lf 117110136316053)) (node (lf 141300197728441) (lf 129754989428796) (lf 141300197728441) (lf 141300197728441)) (lf 1135037413930598572) (lf 3195229)) (node (node (lf 122606352326799) (lf 129751499767816) (lf 122606352326799) (lf 122606352326799)) (lf 6375989263) (lf 2007157) (lf 131951865233436)) (node (node (lf 129754184654988) (lf 87970459942926) (lf 129754184654988) (lf 129754184654988)) (lf 139103322218653) (lf 14093889002893577404478) (lf 131956697071716))) (node (node (node (lf 9740205152083657170948) (lf 1135001675372658728) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16778772667) (lf 1818718) (lf 16778772667) (lf 16778772667)) (lf 6913040457) (lf 3326241)) (node (node (lf 14429642887) (lf 9372063005305799114848) (lf 14429642887) (lf 14429642887)) (node (lf 14295834757) (lf 130856648556636) (lf 14295834757) (lf 14295834757)) (lf 1144046262788374758) (lf 3309935)) (node (node (lf 88521357631641) (lf 81373255860236) (lf 88521357631641) (lf 88521357631641)) (lf 6107586579) (lf 16443416757) (lf 116559507521576)) (node (node (lf 131404458745999) (lf 129751902421006) (lf 131404458745999) (lf 131404458745999)) (lf 140202833862875) (lf 70927023841393) (lf 8855139800492854706200)))) (node (node (node (node (lf 1106053) (lf 7895918118056491204636) (lf 1106053) (lf 1106053)) (node (lf 132504104607917) (lf 8781370836397368541204) (lf 132504104607917) (lf 132504104607917)) (lf 70925010313297) (lf 141304359002353)) (node (node (lf 94568470126730) (lf 8486529186987256873000) (lf 94568470126730) (lf 94568470126730)) (node (lf 9298023808194401632412) (lf 122056528871456) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 893035) (lf 3408183)) (node (node (lf 33537319477261) (lf 81372987424776) (lf 33537319477261) (lf 33537319477261)) (lf 1035945575462789254) (lf 62129722499121) (lf 12080734260)) (node (node (lf 15503532199) (lf 96766418878476) (lf 15503532199) (lf 15503532199)) (lf 122609976533143) (lf 2072701) (lf 17047060606))) (node (node (node (lf 10000343173) (lf 7084360458003596869660) (lf 10000343173) (lf 10000343173)) (node (lf 1515687) (lf 9445804903823055896596) (lf 1515687) (lf 1515687)) (lf 1153045214564941984) (lf 9482770504547611443392)) (node (node (lf 1220629) (lf 1117018063457157220) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 122057602613296) (lf 1581121) (lf 1581121)) (lf 139104396091627) (lf 3162443)) (node (node (lf 121508719730829) (lf 8781442887394336833544) (lf 121508719730829) (lf 121508719730829)) (lf 1925339) (lf 1085498367919390896) (lf 11543969816)) (node (node (lf 96768366002312) (lf 9445732841830971326476) (lf 96768366002312) (lf 96768366002312)) (lf 12839366271999406669852) (lf 141304224653501) (lf 117661166649416))) (node (node (node (lf 10134610055) (lf 9150620974244193681436) (lf 10134610055) (lf 10134610055)) (node (lf 16711622837) (lf 114362497499206) (lf 16711622837) (lf 16711622837)) (lf 134156258156770) (lf 3260685)) (node (node (lf 7822230220957885309074) (lf 9150666030031676768320) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106115288670369) (lf 9445669823322025230406) (lf 106115288670369) (lf 106115288670369)) (lf 110621361578709332567834702) (lf 3318163)) (node (node (lf 855771900802154638) (lf 8707854069482969071624) (lf 855771900802154638) (lf 855771900802154638)) (lf 12396716473473078771784) (lf 8389566517) (lf 98966650126366)) (node (node (lf 4228259887) (lf 8707655914397899292686) (lf 4228259887) (lf 4228259887)) (lf 1135030266232520860) (lf 141304358887647) (lf 136354877866086))) (node (node (node (lf 900803497552822404) (lf 7084387486198430908456) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 68723839311931) (lf 122060555403356) (lf 68723839311931) (lf 68723839311931)) (lf 8121016393) (lf 3309861)) (node (node (lf 88520954929301) (lf 9150666049822886068324) (lf 88520954929301) (lf 88520954929301)) (node (lf 14228717700) (lf 140752387571806) (lf 14228717700) (lf 14228717700)) (lf 1144045712696983726) (lf 3252619)) (node (node (lf 123705863954585) (lf 96766418878476) (lf 123705863954585) (lf 123705863954585)) (lf 14698602707) (lf 140754200461496) (lf 126455112319016)) (node (node (lf 1071961176731410574) (lf 9445804900524521013262) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 140202699612375) (lf 70927023808609) (lf 8264898033328603856920)))) (node (node (node (node (lf 1204359) (lf 7084306414808068325404) (lf 1204359) (lf 1204359)) (node (lf 1080969475564880040) (lf 8781442893991406600212) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 123710025212113) (lf 141304224751857)) (node (node (lf 1216014783430770703) (lf 9150620980841263448104) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8523358271) (lf 8781650066171335786528) (lf 8523358271) (lf 8523358271)) (lf 16846266603) (lf 3522875)) (node (node (lf 51129237020685) (lf 1114120) (lf 51129237020685) (lf 51129237020685)) (lf 44535120453641) (lf 141303419363565) (lf 711654512359882780)) (node (node (lf 15503581351) (lf 8117414146134136815628) (lf 15503581351) (lf 15503581351)) (lf 122060220711062) (lf 70926889361469) (lf 123157382692916))) (node (node (node (lf 1220741) (lf 8265006121918684200988) (lf 1220741) (lf 1220741)) (node (lf 1368215) (lf 129753110380576) (lf 1368215) (lf 1368215)) (lf 15772459235) (lf 3252619)) (node (node (lf 86321931657363) (lf 8264979113515059462196) (lf 86321931657363) (lf 86321931657363)) (node (lf 70922862469153) (lf 8191345257408394657840) (lf 70922862469153) (lf 70922862469153)) (lf 139104127639725) (lf 3342667)) (node (node (lf 990895282853224588) (lf 108860778528776) (lf 990895282853224588) (lf 990895282853224588)) (lf 5436465223) (lf 1666398940121808978) (lf 131951596797976)) (node (node (lf 19999309870) (lf 81373390077966) (lf 19999309870) (lf 19999309870)) (lf 123709890978005) (lf 139104127525053) (lf 138551887888456))) (node (node (node (lf 13356032135) (lf 9297915704756752678942) (lf 13356032135) (lf 13356032135)) (node (lf 12416524441) (lf 129755660517446) (lf 12416524441) (lf 12416524441)) (lf 131407143297191) (lf 3211535)) (node (node (lf 10268893331) (lf 9372062987713613070400) (lf 10268893331) (lf 10268893331)) (node (lf 7121298999747529801888) (lf 130855172161606) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 140203907735787) (lf 3309929)) (node (node (lf 999903581552427150) (lf 78074720927756) (lf 999903581552427150) (lf 999903581552427150)) (lf 1513271053890756680) (lf 16712114405) (lf 136350046027806)) (node (node (lf 3154436111) (lf 108861181181966) (lf 3154436111) (lf 3154436111)) (lf 69825498701911) (lf 140203773386943) (lf 138554572243056))) (node (node (node (lf 900812294652502148) (lf 8855301938875533361192) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 35738221977629) (lf 130857722298476) (lf 35738221977629) (lf 35738221977629)) (lf 7584129097) (lf 3244331)) (node (node (lf 101715631349909) (lf 9372063014101892137072) (lf 101715631349909) (lf 101715631349909)) (node (lf 1630279) (lf 8781713149551467921500) (lf 1630279) (lf 1630279)) (lf 62129856946257) (lf 3219847)) (node (node (lf 8265006124671624773784) (lf 120955675049996) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1744981) (lf 8523849851) (lf 139649252048936)) (node (node (lf 62126769446953) (lf 108861583835156) (lf 62126769446953) (lf 62126769446953)) (lf 1144037465621479638) (lf 70927023611969) (lf 9150341748868272947224)))) (node (node (node (node (lf 729663413244969092) (lf 8486258964412544385052) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 103916265447573) (lf 8117459186528457113620) (lf 103916265447573) (lf 103916265447573)) (lf 123710025113761) (lf 141304224686273)) (node (node (lf 86871016292486) (lf 837768498280611892) (lf 86871016292486) (lf 86871016292486)) (node (lf 12953575583) (lf 7674737344151785357360) (lf 12953575583) (lf 12953575583)) (lf 1941613) (lf 3440961)) (node (node (lf 103914654638229) (lf 140746616209416) (lf 103914654638229) (lf 103914654638229)) (lf 13490512009) (lf 141303419363505) (lf 1080969473014235200)) (node (node (lf 3288670217) (lf 114358605185036) (lf 3288670217) (lf 3288670217)) (lf 14967087323) (lf 141304224768237) (lf 131953878499386))) (node (node (node (lf 2617319431) (lf 8265105201110486532124) (lf 2617319431) (lf 2617319431)) (node (lf 3825639465) (lf 120958090969136) (lf 3825639465) (lf 3825639465)) (lf 15772442787) (lf 3178761)) (node (node (lf 117110136283283) (lf 9371954894725486215220) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115691323553) (lf 108864268189756) (lf 106115691323553) (lf 106115691323553)) (lf 139104127590573) (lf 3260753)) (node (node (lf 52229017165839) (lf 8707800026287440527368) (lf 52229017165839) (lf 52229017165839)) (lf 6375989319) (lf 2056419) (lf 98966515908636)) (node (node (lf 130304007577741) (lf 122055320911886) (lf 130304007577741) (lf 130304007577741)) (lf 121510733455517) (lf 9335178535360133824700) (lf 131956428636256))) (node (node (node (lf 9740205143286557491204) (lf 1026915284315570216) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1414197357364871227) (lf 129756331606096) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 130857387475110) (lf 3326223)) (node (node (lf 10671546515) (lf 9150620998433449492552) (lf 10671546515) (lf 10671546515)) (node (lf 9445602263833815416992) (lf 129756331606096) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 140203907735727) (lf 3342701)) (node (node (lf 10625756950164884652056) (lf 81373255860236) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 16107839688) (lf 16980549845) (lf 98967321215016)) (node (node (lf 105015240155279) (lf 114358739402766) (lf 105015240155279) (lf 105015240155279)) (lf 69825364418591) (lf 1153061708313116862) (lf 139654889193596))) (node (node (node (lf 147336437276676) (lf 8486403086197690269736) (lf 147336437276676) (lf 147336437276676)) (node (lf 106115557073053) (lf 96767761055776) (lf 106115557073053) (lf 106115557073053)) (lf 6778593321) (lf 3211569)) (node (node (lf 828750302635278484) (lf 8781280757807751200776) (lf 828750302635278484) (lf 828750302635278484)) (lf 98531217785703672605851654) (lf 7584210993) (lf 3359103)) (node (node (lf 15235080355) (lf 6493974566855176880140) (lf 15235080355) (lf 15235080355)) (lf 14295916693) (lf 16980599019) (lf 12886310976)) (node (node (lf 1369155863667154990) (lf 129752305074196) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 1144036915530088606) (lf 70926889525313) (lf 8486529178191163850776))))) (node (node (node (node (node (lf 155655) (lf 9150666008041444212760) (lf 155655) (lf 155655)) (node (lf 106114751783081) (lf 87970862596116) (lf 106114751783081) (lf 106114751783081)) (lf 70925010329681) (lf 70926084087873)) (node (node (lf 774704907278172292) (lf 9150593959243499175976) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7084401006900703232156) (lf 108862389141536) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 13282160192310947151912) (lf 3424565)) (node (node (lf 18143888187405) (lf 81372987424776) (lf 18143888187405) (lf 18143888187405)) (lf 126458200129735) (lf 7584194609) (lf 10604339230)) (node (node (lf 160535408967684) (lf 8707583855704349605900) (lf 160535408967684) (lf 160535408967684)) (lf 1098999269653364884) (lf 16846250171) (lf 16107536496))) (node (node (node (lf 106501) (lf 864785696924631068) (lf 106501) (lf 106501)) (node (lf 134153036538004) (lf 129752305074196) (lf 134153036538004) (lf 134153036538004)) (lf 141302345375905) (lf 9482770506747171700928)) (node (node (lf 10134659219) (lf 1135009372222488634) (lf 10134659219) (lf 10134659219)) (node (lf 12819226783) (lf 8707800048277673082928) (lf 12819226783) (lf 12819226783)) (lf 1639378441399517284) (lf 3227975)) (node (node (lf 103914386137229) (lf 8117360100739585015816) (lf 103914386137229) (lf 103914386137229)) (lf 876623) (lf 141303419117745) (lf 1135043454868357240)) (node (node (lf 97318121824393) (lf 129751768203276) (lf 97318121824393) (lf 97318121824393)) (lf 1126021967399051474) (lf 141304224719085) (lf 136352327729216))) (node (node (node (lf 10134560903) (lf 8855464061865049227292) (lf 10134560903) (lf 10134560903)) (node (lf 12953526453) (lf 120958896275516) (lf 12953526453) (lf 12953526453)) (lf 7852630117) (lf 3178765)) (node (node (lf 117110136348821) (lf 9150593972437638709312) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115557105825) (lf 130854501072956) (lf 106115557105825) (lf 106115557105825)) (lf 1135039063399366828) (lf 3277149)) (node (node (lf 122608365609119) (lf 130851011411976) (lf 122608365609119) (lf 122608365609119)) (lf 7449731087) (lf 8389599349) (lf 136349911810076)) (node (node (lf 1062952877965025420) (lf 7305703364793423233038) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 139103053717661) (lf 14093889002893577273406) (lf 136354743648356))) (node (node (node (lf 110512261111941) (lf 6862972514117985091624) (lf 110512261111941) (lf 110512261111941)) (node (lf 1548349) (lf 1933420) (lf 1548349) (lf 1548349)) (lf 6913040425) (lf 3178789)) (node (node (lf 7895918115861830975622) (lf 9372081019704308629600) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 15369576581) (lf 140752253354076) (lf 15369576581) (lf 15369576581)) (lf 1080995317913796782) (lf 3342703)) (node (node (lf 106113677910173) (lf 8117234002149041668108) (lf 106113677910173) (lf 106113677910173)) (lf 14430150867) (lf 1693423836756607032) (lf 117659019165736)) (node (node (lf 855780697969049742) (lf 130851414065166) (lf 855780697969049742) (lf 855780697969049742)) (lf 123710025195679) (lf 70927023841377) (lf 9371648634557661675544)))) (node (node (node (node (lf 1138821) (lf 8264852999531353325596) (lf 1138821) (lf 1138821)) (node (lf 864788446912544936) (lf 9445453623052120358932) (lf 864788446912544936) (lf 864788446912544936)) (lf 53332555735073) (lf 141304359002337)) (node (node (lf 1171471) (lf 8855464068462118993960) (lf 1171471) (lf 1171471)) (node (lf 9298023808193998979228) (lf 129753110380576) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 909419) (lf 3424567)) (node (node (lf 51129505521677) (lf 96766150443016) (lf 51129505521677) (lf 51129505521677)) (lf 126458200121478) (lf 8657969233) (lf 15033524320)) (node (node (lf 11745419427) (lf 8191147079233580695564) (lf 11745419427) (lf 11745419427)) (lf 122060220809414) (lf 68727732019293) (lf 105564793733166))) (node (node (node (lf 1122437) (lf 9297969746852769595420) (lf 1122437) (lf 1122437)) (node (lf 1515671) (lf 103364830920736) (lf 1515671) (lf 1515671)) (lf 1153045214564843680) (lf 9482761497348356702400)) (node (node (lf 29138736029715) (lf 1144050656337707128) (lf 29138736029715) (lf 29138736029715)) (node (lf 35738221944865) (lf 129754184122416) (lf 35738221944865) (lf 35738221944865)) (lf 132507057873069) (lf 3195211)) (node (node (lf 846764701413179532) (lf 7305757404690416893960) (lf 846764701413179532) (lf 846764701413179532)) (lf 1794187) (lf 1153054011731607728) (lf 98966247473176)) (node (node (lf 101166412513416) (lf 5903624714399380570126) (lf 101166412513416) (lf 101166412513416)) (lf 12839492374438441861148) (lf 141304224522429) (lf 126457259802696))) (node (node (node (lf 11208351879) (lf 9150666010240467468316) (lf 11208351879) (lf 11208351879)) (node (lf 12953526441) (lf 1622086) (lf 12953526441) (lf 12953526441)) (lf 1892455) (lf 3293453)) (node (node (lf 7822230218758660702340) (lf 9298239982621621616704) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 141300197695665) (lf 120959567364166) (lf 141300197695665) (lf 141300197695665)) (lf 110620845065368920025317422) (lf 3342687)) (node (node (lf 999887088878010510) (lf 8781641045777941495816) (lf 999887088878010510) (lf 999887088878010510)) (lf 1513262256791076936) (lf 7852564533) (lf 102265185058846)) (node (node (lf 3288719375) (lf 7305757407988951777294) (lf 3288719375) (lf 3288719375)) (lf 1135028616763703452) (lf 141304358756543) (lf 138553901154406))) (node (node (node (lf 900812293645844612) (lf 8264979106917989695528) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 33539064504349) (lf 129757136912476) (lf 33539064504349) (lf 33539064504349)) (lf 8121016361) (lf 3326245)) (node (node (lf 84122774184073) (lf 9150666050922397696102) (lf 84122774184073) (lf 84122774184073)) (node (lf 15302459524) (lf 130857722298476) (lf 15302459524) (lf 15302459524)) (lf 1974385) (lf 3408249)) (node (node (lf 123705863938201) (lf 103363488743436) (lf 123705863938201) (lf 123705863938201)) (lf 14430134419) (lf 16712106168) (lf 131952670539816)) (node (node (lf 1450033) (lf 87970862596116) (lf 1450033) (lf 1450033)) (lf 122610245099679) (lf 70927023808577) (lf 8412471985918548705304)))) (node (node (node (node (lf 1335431) (lf 7379454319987958022172) (lf 1335431) (lf 1335431)) (node (lf 1080969475564863656) (lf 103364025614356) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 141302345490653) (lf 141304224751841)) (node (node (lf 9961593105864873598982) (lf 9150666016837537234984) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8523341883) (lf 8781713116566119088160) (lf 8523341883) (lf 8523341883)) (lf 16040943843) (lf 3350935)) (node (node (lf 51131384569877) (lf 120955406614536) (lf 51131384569877) (lf 51131384569877)) (lf 4899528713) (lf 132507192107217) (lf 98967590363188)) (node (node (lf 15503515783) (lf 7674737324360576057356) (lf 15503515783) (lf 15503515783)) (lf 1794139) (lf 68726792364093) (lf 131953475846196))) (node (node (node (lf 1105927) (lf 9298023790048298139676) (lf 1105927) (lf 1105927)) (node (lf 104465954029718) (lf 140748226822176) (lf 104465954029718) (lf 104465954029718)) (lf 15369789603) (lf 3293443)) (node (node (lf 99516071190675) (lf 8265006135112823734324) (lf 99516071190675) (lf 99516071190675)) (node (lf 96718788228421268288241712) (lf 8707854091473201627184) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 139104396091621) (lf 3178833)) (node (node (lf 990895282651824268) (lf 8117459179931387346952) (lf 990895282651824268) (lf 990895282651824268)) (lf 6376005711) (lf 2056437) (lf 138548666662936)) (node (node (lf 19999309882) (lf 103363622961166) (lf 19999309882) (lf 19999309882)) (lf 139103322218715) (lf 9445872513900345131228) (lf 138552827412566))) (node (node (node (lf 1122313) (lf 810742502201393192) (lf 1122313) (lf 1122313)) (node (lf 16711622825) (lf 140750776959046) (lf 16711622825) (lf 16711622825)) (lf 130857387704518) (lf 3244303)) (node (node (lf 10671562903) (lf 8486529204579442917448) (lf 10671562903) (lf 10671562903)) (node (lf 9445602264933595545776) (lf 140750776959046) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 132507192090799) (lf 3178861)) (node (node (lf 1318945) (lf 6493893502061884063756) (lf 1318945) (lf 1318945)) (lf 132506252353737) (lf 16712114389) (lf 138549069316126)) (node (node (lf 4228243471) (lf 8117459183229922230286) (lf 4228243471) (lf 4228243471)) (lf 53332690001951) (lf 1153061709118554334) (lf 139654083887216))) (node (node (node (lf 1155211) (lf 9150449844055423057960) (lf 1155211) (lf 1155211)) (node (lf 68723839311925) (lf 140753327095916) (lf 68723839311925) (lf 68723839311925)) (lf 7584129065) (lf 3309867)) (node (node (lf 101715094446217) (lf 9372081028500401651824) (lf 101715094446217) (lf 101715094446217)) (node (lf 56630687899719) (lf 8781713150650979549278) (lf 56630687899719) (lf 56630687899719)) (lf 62129856946225) (lf 3375485)) (node (node (lf 1008911880453079196) (lf 122055186694156) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1531287650685304852) (lf 8389615675) (lf 11678351406)) (node (node (lf 1369129474381430824) (lf 114359142055956) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 1008928926708973726) (lf 70926889590897) (lf 8855247886883911794712)))) (node (node (node (node (lf 872488965) (lf 8855193845887406506012) (lf 872488965) (lf 872488965)) (node (lf 103366442524820) (lf 9445624759837960749076) (lf 103366442524820) (lf 103366442524820)) (lf 141302345490593) (lf 141303956250849)) (node (node (lf 95667109314694) (lf 864790096044884020) (lf 95667109314694) (lf 95667109314694)) (node (lf 17114341567) (lf 108863462883376) (lf 17114341567) (lf 17114341567)) (lf 68727060930661) (lf 3522881)) (node (node (lf 121506840682645) (lf 87970057289736) (lf 121506840682645) (lf 121506840682645)) (lf 114912455614601) (lf 132507191877809) (lf 1116998270033264704)) (node (node (lf 401449) (lf 8707800028486463782924) (lf 401449) (lf 401449)) (lf 14832853203) (lf 141304224768189) (lf 138550948364346))) (node (node (node (lf 4764803079) (lf 9371909845535072895004) (lf 4764803079) (lf 4764803079)) (node (lf 3825639449) (lf 129754184122416) (lf 3825639449) (lf 3825639449)) (lf 1053968771944571042) (lf 3211529)) (node (node (lf 86321931657349) (lf 9150620987438333214772) (lf 86321931657349) (lf 86321931657349)) (node (lf 141300197744801) (lf 114361826410556) (lf 141300197744801) (lf 141300197744801)) (lf 1135039063399416036) (lf 3293521)) (node (node (lf 86441664369572614550765582) (lf 8781587002582412951560) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 7449731143) (lf 2056403) (lf 102265050841116)) (node (node (lf 130304812884109) (lf 129751902421006) (lf 130304812884109) (lf 130304812884109)) (lf 139103053766813) (lf 9445872510601273245884) (lf 136354475212896))) (node (node (node (lf 9740205152082650513412) (lf 1035922483570327592) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12752224443) (lf 130855843250256) (lf 12752224443) (lf 12752224443)) (lf 1071983720075411622) (lf 3195157)) (node (node (lf 14429642899) (lf 9150666034429723279432) (lf 14429642899) (lf 14429642899)) (node (lf 581699) (lf 140751448047696) (lf 581699) (lf 581699)) (lf 131407411994799) (lf 3162479)) (node (node (lf 10625756967207516225564) (lf 5903624713299868942348) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 16107962577) (lf 16980549813) (lf 102265856147496)) (node (node (lf 131404458762415) (lf 8781587005880947834894) (lf 131404458762415) (lf 131404458762415)) (lf 105784551419033653416149022) (lf 1148555359906676926) (lf 774704908015468568))) (node (node (node (lf 17985282052) (lf 8855337967672552390696) (lf 17985282052) (lf 17985282052)) (node (lf 139101174472877) (lf 8117360113933724549152) (lf 139101174472877) (lf 139101174472877)) (lf 8121098313) (lf 3244337)) (node (node (lf 828746454143238280) (lf 78074452492296) (lf 828746454143238280) (lf 828746454143238280)) (lf 127008023060679) (lf 70926084202577) (lf 3383707)) (node (node (lf 15167963299) (lf 6936696424625011425292) (lf 15167963299) (lf 15167963299)) (lf 16443482325) (lf 16980599003) (lf 14362706006)) (node (node (lf 1369155863667154984) (lf 130851816718356) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 1843297) (lf 70926889394241) (lf 8855464059666025971736))))) (node (node (node (node (node (lf 548871) (lf 6198817663272125448220) (lf 548871) (lf 548871)) (node (lf 132503030849705) (lf 8117288049742616723476) (lf 132503030849705) (lf 132503030849705)) (lf 53332689952801) (lf 116061638510497148122693696)) (node (node (lf 85771370446980) (lf 9298167911833444024360) (lf 85771370446980) (lf 85771370446980)) (node (lf 9298023808194401697964) (lf 114359947362336) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 13282196226605524254760) (lf 3506485)) (node (node (lf 33537319477269) (lf 7305577260705321746440) (lf 33537319477269) (lf 33537319477269)) (lf 117661167575174) (lf 70926084186193) (lf 11275427880)) (node (node (lf 1315106070263562244) (lf 8781370831999322030092) (lf 1315106070263562244) (lf 1315106070263562244)) (lf 1761367) (lf 16846119099) (lf 16644407416))) (node (node (node (lf 172037) (lf 900814493943660572) (lf 172037) (lf 172037)) (node (lf 1396149973103722518) (lf 130851816718356) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 1153045214564942032) (lf 9482770506747171569856)) (node (node (lf 14161191059) (lf 1135012670757371968) (lf 14161191059) (lf 14161191059)) (node (lf 17114325167) (lf 8781587024572645507120) (lf 17114325167) (lf 17114325167)) (lf 1639378441600868452) (lf 3293511)) (node (node (lf 121506572181645) (lf 8191147077034557440008) (lf 121506572181645) (lf 121506572181645)) (lf 876635) (lf 1153054011731837136) (lf 85772107743256)) (node (node (lf 101716705222793) (lf 130851279847436) (lf 101716705222793) (lf 101716705222793)) (lf 1810525) (lf 141304224719037) (lf 138551351017536))) (node (node (node (lf 11208302727) (lf 9150611967044938924060) (lf 11208302727) (lf 11208302727)) (node (lf 12416622761) (lf 122058407919676) (lf 12416622761) (lf 12416622761)) (lf 15906676963) (lf 3195149)) (node (node (lf 6641530511650192507012) (lf 9298167925027583557696) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 141300197728433) (lf 140750105870396) (lf 141300197728433) (lf 141300197728433)) (lf 1957999) (lf 3342685)) (node (node (lf 122606218043535) (lf 140746616209416) (lf 122606218043535) (lf 122606218043535)) (lf 1712209) (lf 8121131061) (lf 138548935098396)) (node (node (lf 129754989961356) (lf 7674638246268285353998) (lf 129754989961356) (lf 129754989961356)) (lf 1135030266232520916) (lf 141304358985967) (lf 138553766936676))) (node (node (node (lf 110512261243017) (lf 7084360464600666636328) (lf 110512261243017) (lf 110512261243017)) (node (lf 35738222026805) (lf 1949806) (lf 35738222026805) (lf 35738222026805)) (lf 8121098343) (lf 3195173)) (node (node (lf 1253401) (lf 8855473108646722584676) (lf 1253401) (lf 1253401)) (node (lf 15369674885) (lf 129757271130206) (lf 15369674885) (lf 15369674885)) (lf 1144046262788374702) (lf 3391859)) (node (node (lf 123705863954589) (lf 8191020978444014092300) (lf 123705863954589) (lf 123705863954589)) (lf 14698586323) (lf 17181909236) (lf 123156577386536)) (node (node (lf 1071961176731410598) (lf 140747018862606) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 123710025162911) (lf 70927023841345) (lf 774711505085333528)))) (node (node (node (node (lf 1204357) (lf 9371657643955939688476) (lf 1204357) (lf 1204357)) (node (lf 1080961229026328744) (lf 96766955749396) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 70925010313249) (lf 141304358969569)) (node (node (lf 1216014782356905990) (lf 9150611973642008690728) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 4362592315) (lf 130852622024736) (lf 4362592315) (lf 4362592315)) (lf 16040960235) (lf 3506487)) (node (node (lf 51131384602653) (lf 103363220307976) (lf 51131384602653) (lf 51131384602653)) (lf 1646665) (lf 8657969201) (lf 16107266160)) (node (node (lf 15503515811) (lf 8781442889593360089100) (lf 15503515811) (lf 15503515811)) (lf 122060220809366) (lf 70926889492573) (lf 102266661453876))) (node (node (node (lf 10000375941) (lf 7084387479601361141788) (lf 10000375941) (lf 10000375941)) (node (lf 1564839) (lf 1310752) (lf 1564839) (lf 1564839)) (lf 1153045214430625952) (lf 3195139)) (node (node (lf 46732801155093) (lf 8855473078959908634670) (lf 46732801155093) (lf 46732801155093)) (node (lf 70922862567473) (lf 130853695766576) (lf 70922862567473) (lf 70922862567473)) (lf 139104127639781) (lf 3260747)) (node (node (lf 990879889489035404) (lf 103363220307976) (lf 990879889489035404) (lf 990879889489035404)) (lf 1925259) (lf 1153054011597390000) (lf 105563317338136)) (node (node (lf 828759099802173576) (lf 6493920524759159963662) (lf 828759099802173576) (lf 828759099802173576)) (lf 12839492372788973043740) (lf 139104664527069) (lf 131954818023496))) (node (node (node (lf 13355835527) (lf 6862945487022662680606) (lf 13355835527) (lf 13355835527)) (node (lf 12953526425) (lf 120959567364166) (lf 12953526425) (lf 12953526425)) (lf 7449927751) (lf 3326221)) (node (node (lf 7822230220957885309060) (lf 9372026958916594040896) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 141300197695649) (lf 122059079008326) (lf 141300197695649) (lf 141300197695649)) (lf 110621361578709332567638062) (lf 3514795)) (node (node (lf 999903581619609750) (lf 9445723832432693313544) (lf 999903581619609750) (lf 999903581619609750)) (lf 1513271052884099144) (lf 7852433461) (lf 109961766567966)) (node (node (lf 7449485359) (lf 103363622961166) (lf 7449485359) (lf 7449485359)) (lf 1135030266232471708) (lf 140204578824415) (lf 139653412798566))) (node (node (node (lf 7379454317793297612932) (lf 8265006128515753967656) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 68723570860085) (lf 140752253354076) (lf 68723570860085) (lf 68723570860085)) (lf 6912811049) (lf 3162411)) (node (node (lf 88520954929289) (lf 9372026979807314968678) (lf 88520954929289) (lf 88520954929289)) (node (lf 125358554284164) (lf 140753327095916) (lf 125358554284164) (lf 125358554284164)) (lf 7584211053) (lf 3449251)) (node (node (lf 123708011454621) (lf 108861046964236) (lf 123708011454621) (lf 123708011454621)) (lf 14698569875) (lf 17181909176) (lf 136350717116456)) (node (node (lf 62125695688745) (lf 96766955749396) (lf 62125695688745) (lf 62125695688745)) (lf 140202699612319) (lf 70927023743073) (lf 8486258962213521129496)))) (node (node (node (node (lf 1204363) (lf 8264898035527627112476) (lf 1204363) (lf 1204363)) (node (lf 4094074901) (lf 8117414150532183326740) (lf 4094074901) (lf 4094074901)) (lf 123710025212065) (lf 141304224751809)) (node (node (lf 96217938911367) (lf 9298275998224501112872) (lf 96217938911367) (lf 96217938911367)) (node (lf 4228243487) (lf 9445804910420125663264) (lf 4228243487) (lf 4228243487)) (lf 16846282987) (lf 3375425)) (node (node (lf 51131384569869) (lf 129751499767816) (lf 51131384569869) (lf 51131384569869)) (lf 5436416009) (lf 132507192107185) (lf 123156846174304)) (node (node (lf 1384489) (lf 108861046964236) (lf 1384489) (lf 1384489)) (lf 6376104027) (lf 114852675792889672658419772) (lf 138550545711156))) (node (node (node (lf 1006706695) (lf 8412616103305648078876) (lf 1006706695) (lf 1006706695)) (node (lf 1515577) (lf 108863462883376) (lf 1515577) (lf 1515577)) (lf 15772475619) (lf 3318163)) (node (node (lf 99516339626131) (lf 8486403092794760036404) (lf 99516339626131) (lf 99516339626131)) (node (lf 96718788228421268288241696) (lf 8781650074967428808752) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 132507057823917) (lf 3211601)) (node (node (lf 1302559) (lf 8191246156226359771144) (lf 1302559) (lf 1302559)) (lf 7449747535) (lf 2007267) (lf 92369446043676)) (node (node (lf 103915728511117) (lf 108861181181966) (lf 103915728511117) (lf 103915728511117)) (lf 123709890977949) (lf 9445872513900345000124) (lf 125359358771296))) (node (node (node (lf 40134926082057) (lf 954857690277511208) (lf 40134926082057) (lf 40134926082057)) (node (lf 16711622809) (lf 1704016) (lf 16711622809) (lf 16711622809)) (lf 130857387704486) (lf 3260687)) (node (node (lf 10268893319) (lf 8855464086054305038408) (lf 10268893319) (lf 10268893319)) (node (lf 9445602264933595480224) (lf 120960238452816) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 140203907735783) (lf 3195245)) (node (node (lf 53328528777241) (lf 78074720927756) (lf 53328528777241) (lf 53328528777241)) (lf 131956429430984) (lf 16712114357) (lf 11544100904)) (node (node (lf 7449468943) (lf 8191246159524894654478) (lf 7449468943) (lf 7449468943)) (lf 69825498701855) (lf 1153061709118554302) (lf 138555109113976))) (node (node (node (lf 1171595) (lf 9371810772940340330536) (lf 1171595) (lf 1171595)) (node (lf 103916399599773) (lf 140753461313646) (lf 103916399599773) (lf 103916399599773)) (lf 8121000009) (lf 3326251)) (node (node (lf 101715631349897) (lf 6493884492663606050824) (lf 101715631349897) (lf 101715631349897)) (node (lf 98531217821735768226848834) (lf 9445804944504986124382) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 8657969263) (lf 3416479)) (node (node (lf 1008911880453079192) (lf 129751768203276) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 14832804051) (lf 8523833403) (lf 12081004596)) (node (node (lf 11216124835161333678120) (lf 1212436) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 1144037465621479582) (lf 70926889590881) (lf 8855274908481676066840)))) (node (node (node (node (lf 1409359877) (lf 9150341751067296202780) (lf 1409359877) (lf 1409359877)) (node (lf 134153036562613) (lf 8117504222524730900500) (lf 134153036562613) (lf 134153036562613)) (lf 141302345474257) (lf 141303956250817)) (node (node (lf 95668115988618) (lf 1080962878159061044) (lf 95668115988618) (lf 95668115988618)) (node (lf 12819325103) (lf 8117459201921619902512) (lf 12819325103) (lf 12819325103)) (lf 13429788193594314408036) (lf 3547567)) (node (node (lf 103914654638221) (lf 7305703361494888349704) (lf 103914654638221) (lf 103914654638221)) (lf 14027399305) (lf 141303419347153) (lf 1135012668542779456)) (node (node (lf 3825541129) (lf 9445669791436188024844) (lf 3825541129) (lf 3825541129)) (lf 16846135515) (lf 139105067180253) (lf 123158187999296))) (node (node (node (lf 1543626759) (lf 8412724189696705167388) (lf 1543626759) (lf 1543626759)) (node (lf 8120639541) (lf 130853695766576) (lf 8120639541) (lf 8120639541)) (lf 1876069) (lf 3227913)) (node (node (lf 99516339658901) (lf 8265006138411358617658) (lf 99516339658901) (lf 99516339658901)) (node (lf 106115557171377) (lf 120958896275516) (lf 106115557171377) (lf 106115557171377)) (lf 1080994218402152620) (lf 3342673)) (node (node (lf 88521357582479) (lf 120955406614536) (lf 88521357582479) (lf 88521357582479)) (lf 5302181903) (lf 1859795) (lf 105563585773596)) (node (node (lf 103365905588364) (lf 130851414065166) (lf 103365905588364) (lf 103365905588364)) (lf 139103322218709) (lf 2089087) (lf 138553498501216))) (node (node (node (lf 79791760605869319544422404) (lf 1080958479844114472) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 137451705696443) (lf 140751448047696) (lf 137451705696443) (lf 137451705696443)) (lf 7584145509) (lf 3490079)) (node (node (lf 10671546503) (lf 9150666047623862812768) (lf 10671546503) (lf 10671546503)) (node (lf 680003) (lf 122060555403356) (lf 680003) (lf 680003)) (lf 140203773485231) (lf 3211631)) (node (node (lf 10625756967207516225560) (lf 6493920523659648335884) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 131956429430984) (lf 16443547861) (lf 105564391079976)) (node (node (lf 131403519221903) (lf 120955809267726) (lf 131403519221903) (lf 131403519221903)) (lf 105785658228184424664121374) (lf 2105473) (lf 6641530511643681980440))) (node (node (node (lf 17985404941) (lf 9150485872852442087464) (lf 17985404941) (lf 17985404941)) (node (lf 103915996946589) (lf 8191147090228696973344) (lf 103915996946589) (lf 103915996946589)) (lf 8121098281) (lf 3309873)) (node (node (lf 828750302635278472) (lf 7305550239107557474312) (lf 828750302635278472) (lf 828750302635278472)) (lf 118210990497927) (lf 62129856716849) (lf 3441023)) (node (node (lf 160532187643908) (lf 7305631306099873546252) (lf 160532187643908) (lf 160532187643908)) (lf 14832803989) (lf 17114816747) (lf 15033794656)) (node (node (lf 97318524526761) (lf 140747421515796) (lf 97318524526761) (lf 97318524526761)) (lf 53332690051153) (lf 70926621089889) (lf 9150611964845915668504))))) (node (node (node (node (node (lf 1161964988953313284) (lf 6641539521041959993372) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 132503030833321) (lf 8191075026037589147668) (lf 132503030833321) (lf 132503030833321)) (lf 70925010329633) (lf 141304359002361)) (node (node (lf 94567463469188) (lf 9371954888128416448552) (lf 94567463469188) (lf 94567463469188)) (node (lf 9298023808194401697948) (lf 120957017227296) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 7449976939) (lf 3522869)) (node (node (lf 51129505521685) (lf 7674512142180183867400) (lf 51129505521685) (lf 51129505521685)) (lf 126457260597382) (lf 70926084186161) (lf 11274838056)) (node (node (lf 11745435815) (lf 9445453618654073847820) (lf 11745435815) (lf 11745435815)) (lf 122609976631495) (lf 9372081034554964132026) (lf 16912842876))) (node (node (node (lf 9463472261) (lf 6862999529118679597084) (lf 9463472261) (lf 9463472261)) (node (lf 1564857) (lf 140747421515796) (lf 1564857) (lf 1564857)) (lf 1013431976714698912) (lf 9482770506746634698944)) (node (node (lf 115458788458643) (lf 1035953270164340836) (lf 115458788458643) (lf 115458788458643)) (node (lf 17114325151) (lf 120958090969136) (lf 17114325151) (lf 17114325151)) (lf 132507057873125) (lf 3342663)) (node (node (lf 121508719730837) (lf 8707655911099364409352) (lf 121508719730837) (lf 121508719730837)) (lf 1486246157188972610) (lf 1153054011731837104) (lf 92369177608216)) (node (node (lf 101166882300070) (lf 140746884644876) (lf 101166882300070) (lf 101166882300070)) (lf 12839492374438441861204) (lf 141304224653533) (lf 139650862661696))) (node (node (node (lf 13355786375) (lf 8855473069064303984668) (lf 13355786375) (lf 13355786375)) (node (lf 12416622745) (lf 130854501072956) (lf 12416622745) (lf 12416622745)) (lf 16443613413) (lf 3244301)) (node (node (lf 7822122132367603810436) (lf 9371954901322555981888) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 141300197728417) (lf 114362497499206) (lf 141300197728417) (lf 141300197728417)) (lf 69826572574823) (lf 3162463)) (node (node (lf 122608365592719) (lf 8191345235418162102280) (lf 122608365592719) (lf 122608365592719)) (lf 62128917192783) (lf 8389566565) (lf 139648446742556)) (node (node (lf 1433647) (lf 96766553096206) (lf 1433647) (lf 1433647)) (lf 1008927827197329564) (lf 141304358985951) (lf 131956831289446))) (node (node (node (lf 756688309476966532) (lf 8264952085320225423400) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 35738222026781) (lf 2097280) (lf 35738222026781) (lf 35738222026781)) (lf 7584145449) (lf 3227941)) (node (node (lf 18143619751945) (lf 9150621013826612281444) (lf 18143619751945) (lf 18143619751945)) (node (lf 15302557896) (lf 130856782774366) (lf 15302557896) (lf 15302557896)) (lf 1144046262788341934) (lf 3539315)) (node (node (lf 106113677910169) (lf 87970325725196) (lf 106113677910169) (lf 106113677910169)) (lf 14295916691) (lf 140754200461496) (lf 125355600674856)) (node (node (lf 1071953480082833550) (lf 8707854072781503954958) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 140202833862815) (lf 70927023808625) (lf 6641584554839210524696)))) (node (node (node (node (lf 1138823) (lf 774711505353768988) (lf 1138823) (lf 1138823)) (node (lf 1080969475564880044) (lf 8191147083631627206676) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 70925010214945) (lf 141304358772929)) (node (node (lf 1216014783430647814) (lf 8855473075661373751336) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 4362592303) (lf 140748226822176) (lf 4362592303) (lf 4362592303)) (lf 15906726115) (lf 3391803)) (node (node (lf 33537050976269) (lf 108860778528776) (lf 33537050976269) (lf 33537050976269)) (lf 5436416071) (lf 7583965233) (lf 16644137080)) (node (node (lf 11745419399) (lf 103363488743436) (lf 11745419399) (lf 11745419399)) (lf 118211594469526) (lf 70926889492541) (lf 105565196386356))) (node (node (node (lf 1155205) (lf 9297996768450533867548) (lf 1155205) (lf 1155205)) (node (lf 1564823) (lf 120957017227296) (lf 1564823) (lf 1564823)) (lf 15504023779) (lf 3227907)) (node (node (lf 83418980840616371454885892) (lf 9298194936729743179822) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 70922862567457) (lf 140749300564016) (lf 70922862567457) (lf 70922862567457)) (lf 130307900350637) (lf 3293515)) (node (node (lf 990895282853224596) (lf 8117414143935113560072) (lf 990895282853224596) (lf 990895282853224596)) (lf 15705260170) (lf 1007733) (lf 123155503644696)) (node (node (lf 101166882300040) (lf 7305577264003856629774) (lf 101166882300040) (lf 101166882300040)) (lf 12839492374438441811996) (lf 139104664395965) (lf 136352864600136))) (node (node (node (lf 13355901063) (lf 9150341752166807830558) (lf 13355901063) (lf 13355901063)) (node (lf 16711688377) (lf 122059079008326) (lf 16711688377) (lf 16711688377)) (lf 131407143526599) (lf 3162383)) (node (node (lf 2080579607) (lf 9298276011418640646208) (lf 2080579607) (lf 2080579607)) (node (lf 141300197630113) (lf 129755660517446) (lf 141300197630113) (lf 141300197630113)) (lf 132507192090855) (lf 3228009)) (node (node (lf 999903581619609742) (lf 9445732839631948070920) (lf 999903581619609742) (lf 999903581619609742)) (lf 1513271053890756686) (lf 16980582645) (lf 126454441230366)) (node (node (lf 61026184060943) (lf 7674737325460087685134) (lf 61026184060943) (lf 61026184060943)) (lf 1826911) (lf 140204578824383) (lf 136355548954736))) (node (node (node (lf 900812294652502150) (lf 8486367057400671240232) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 68723570860061) (lf 129757271130206) (lf 68723570860061) (lf 68723570860061)) (lf 8121098341) (lf 3195179)) (node (node (lf 88520954912905) (lf 9298276037806919712880) (lf 88520954912905) (lf 88520954912905)) (node (lf 15302557828) (lf 140753461313646) (lf 15302557828) (lf 15302557828)) (lf 70926084202605) (lf 3187075)) (node (node (lf 864779649745649816) (lf 1146892) (lf 864779649745649816) (lf 864779649745649816)) (lf 981902380739747986) (lf 2056315) (lf 138549740404776)) (node (node (lf 62126769446959) (lf 103364025614356) (lf 62126769446959) (lf 62126769446959)) (lf 140202699579551) (lf 70927023743041) (lf 8855193843688383250456)))) (node (node (node (node (lf 1335435) (lf 8412471988117571960860) (lf 1335435) (lf 1335435)) (node (lf 11363716799950966136852) (lf 108861583835156) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 141302345490641) (lf 141304224686305)) (node (node (lf 783713206178758790) (lf 9372080988917983051816) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12953575599) (lf 103365904662576) (lf 12953575599) (lf 12953575599)) (lf 1126030764565946594) (lf 3408193)) (node (node (lf 88521223348365) (lf 130851011411976) (lf 88521223348365) (lf 88521223348365)) (lf 14027399367) (lf 141303419363537) (lf 136350985707640)) (node (node (lf 2751782921) (lf 8191246158425383026700) (lf 2751782921) (lf 2751782921)) (lf 6241869907) (lf 114852675792889672658288700) (lf 105565599039546))) (node (node (node (lf 1543577607) (lf 9150485866255372320796) (lf 1543577607) (lf 1543577607)) (node (lf 4362543157) (lf 1441840) (lf 4362543157) (lf 4362543157)) (lf 15504007331) (lf 3547567)) (node (node (lf 117108525670547) (lf 9298167918430513791028) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115691421857) (lf 8781713125362212110384) (lf 106115691421857) (lf 106115691421857)) (lf 139104396091565) (lf 3244369)) (node (node (lf 18144022421519) (lf 114358336749576) (lf 18144022421519) (lf 18144022421519)) (lf 5436465167) (lf 2007251) (lf 11544002588)) (node (node (lf 130304812916909) (lf 1163278) (lf 130304812916909) (lf 130304812916909)) (lf 139103053766869) (lf 9445872513899808129212) (lf 126458870415456))) (node (node (node (lf 9740061028098481635332) (lf 1008900885806055464) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 9150449853405299277976) (lf 122059750096976) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 127008761233574) (lf 3293455)) (node (node (lf 14429659287) (lf 9150611991234194735176) (lf 14429659287) (lf 14429659287)) (node (lf 9445602264933327044768) (lf 122059750096976) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 132507192058031) (lf 3309933)) (node (node (lf 53330676293657) (lf 8190993956846249820172) (lf 53330676293657) (lf 53330676293657)) (lf 15034097864) (lf 16980549861) (lf 95668786282536)) (node (node (lf 97318524477583) (lf 9445624756539425865742) (lf 97318524477583) (lf 97318524477583)) (lf 69825364451415) (lf 1153061709118423230) (lf 139654620758136))) (node (node (node (lf 1155085) (lf 8412616109902717845544) (lf 1155085) (lf 1155085)) (node (lf 106115557138589) (lf 7674638256163890004000) (lf 106115557138589) (lf 106115557138589)) (lf 8120999977) (lf 3178801)) (node (node (lf 720660063086346376) (lf 76974940848136) (lf 720660063086346376) (lf 720660063086346376)) (lf 98530627489893313900199942) (lf 7584211025) (lf 3539325)) (node (node (lf 1008911880453062808) (lf 140746884644876) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 121510330785941) (lf 17114833147) (lf 12483657786)) (node (node (lf 1369155862660497448) (lf 120956211920916) (lf 1369155862660497448) (lf 1369155862660497448)) (lf 1144037465621446814) (lf 70926889590849) (lf 8855301930079440338968)))) (node (node (node (node (lf 73733) (lf 810742501396086812) (lf 73733) (lf 73733)) (node (lf 1098981675520925844) (lf 120956211920916) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 123709890896033) (lf 141303956119745)) (node (node (lf 783713206178758790) (lf 1135006073687605300) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12819325087) (lf 8191246178216592326704) (lf 12819325087) (lf 12819325087)) (lf 1639371844329750628) (lf 3162439)) (node (node (lf 121506840682637) (lf 7674638242969750470664) (lf 121506840682637) (lf 121506840682637)) (lf 114362699792520) (lf 141303419347121) (lf 1117024658312331376)) (node (node (lf 335881) (lf 120955675049996) (lf 335881) (lf 335881)) (lf 14967070931) (lf 139105067180221) (lf 126456722931776))) (node (node (node (lf 4764852231) (lf 9298167905236374257692) (lf 4764852231) (lf 4764852231)) (node (lf 8120705081) (lf 108864268189756) (lf 8120705081) (lf 8120705081)) (lf 7315693667) (lf 3293449)) (node (node (lf 117108525703317) (lf 9298167921729048674362) (lf 117108525703317) (lf 117108525703317)) (node (lf 106115557171361) (lf 122058407919676) (lf 106115557171361) (lf 106115557171361)) (lf 1135039063399415980) (lf 3490133)) (node (node (lf 105014166282383) (lf 122054918258696) (lf 105014166282383) (lf 105014166282383)) (lf 7449862223) (lf 137455329886418) (lf 123155772080156)) (node (node (lf 129754989985965) (lf 7305631307199385174030) (lf 129754989985965) (lf 129754989985965)) (lf 123709890928797) (lf 70927023726687) (lf 139653010145376))) (node (node (node (lf 9740205152083657170950) (lf 1116987276863143976) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16778756283) (lf 1802332) (lf 16778756283) (lf 16778756283)) (lf 8121016421) (lf 3277089)) (node (node (lf 14429708439) (lf 9372026976508780085344) (lf 14429708439) (lf 14429708439)) (node (lf 15369674953) (lf 129757136912476) (lf 15369674953) (lf 15369674953)) (lf 140203773452463) (lf 3285391)) (node (node (lf 10625756967207516209176) (lf 6936642381429482881036) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 5839167571) (lf 16443547829) (lf 109962437656616)) (node (node (lf 131403384938639) (lf 122055320911886) (lf 131403384938639) (lf 131403384938639)) (lf 123710025195735) (lf 70927023841401) (lf 8486204919017992585240))) (node (node (node (lf 147336437276676) (lf 9298059825442386935848) (lf 147336437276676) (lf 147336437276676)) (node (lf 139100905971869) (lf 103364830920736) (lf 139100905971869) (lf 139100905971869)) (lf 7583899689) (lf 3375413)) (node (node (lf 828750302635262088) (lf 78074452492296) (lf 828750302635262088) (lf 828750302635262088)) (lf 127007083520135) (lf 8657969261) (lf 3309953)) (node (node (lf 160535408967720) (lf 87970325725196) (lf 160535408967720) (lf 160535408967720)) (lf 134705007206549) (lf 17114816731) (lf 15302230116)) (node (node (lf 106114751783085) (lf 6936696429023057936404) (lf 106114751783085) (lf 106114751783085)) (lf 70925010329693) (lf 70926621089857) (lf 8855473066865280729112))))))
set_option maxRecDepth 524288 in
private def p20893 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a3e37a868e8d8f1b2437f462f8dd218ba357c6e90d9d1a8e37486a28d171bbc34546ad8dde1b6a355c6ef0d8d14c63738530864f1ab419346a98d560c9a346c6af064d1a2e3548326844b1a3411246898d160892316c6890449001e31680068c6718cc003462f8c5e001a58ac33d162930b601582ea8c3b18745b0471b86d61c6a04fc075013d02260398088810701cc041409980ea0262042c07301092d8e0398b62982b0e7460a409781de30340d281a31736025c0b74c2b83ae08ca370c6c90dc130a618f82ea984f122439142b983ba138a04bcb9b00ea0ae410182330092025a611c0ef1845309615c81db0421308e61180c6978f01cc5e34c238022019a5f3c073023e2f9a320c6930c812da60398b6898431ad43228078983f0c3c1a6407186220d32037c06f001201c260ec41d06b5306e19085930755306601d8bbc813701d402581df0135305e1b283a2982b0e6c29f4a2b92d628ac0858a42982718ec322c6f10c892ffe00d8bfe98230ac45624c0f87320f1a4b9c973022a29a244bc57f0bad225644a88850bd2225a606c0410052019a605cc0b021204344b84c0b945e04544b347a38f4e1e742f487a2981306fc5a14c07881a0eaa602c4170bf1300e0cd81fa83eb066c0fa4c0186c614fa5ffc1a116891b9637285308cbb1b3432e44dd89ba0cba5fec0d317392fee1d486d58d821ad232dc6d50de21ad2030c6f10cb5017e030800100bd2fe611782d097eb2fd41e24bf786f60dd45f74bf586f60dd45f84bf3830e07925ecc07507e602641b18bd8972b0e645ca46618d2619825f8c32f17df1254249853e813b01d404e4bed883e0d5a5dcc41b17712fae20f831d06ad2fa62e484e497cf009c0424be596821b4a5f1c4230bf12f86211835a97bf03bc0344bdd81e208ca5edc04116a51b7e20b835a8c9b1a4c326465f8dbe197a336c66d0dde19da360c6f10d812f66024838e97af0fdc5eac39f071d2f4e1cc83f497a30cdc4e84bcb80e62f2a5e7c10d07552f3603a8bcb808202625e4c075178f047c0424bc5803601ea5e1c351178307ec5dfc67d0d752ece1918bb2977b006c02d4bbb8a3213925dcc5c907e92ede0238319060d2ed60cd8b4a97672eb403d4bb18b2604542508baf960a01f215dc2bb059a08ca5d6cb0509412eae56e840b15112ea619b89de974f0ccc5664b49803606845a4467d8d9219f25d2c6bd0d8a0d2c19083a897472bfc1834ba180620df41744b9f8042040c03c4b9d80d601a412880f8973704f409f82329733102c1a84723804201fc582849e8daf1b2436b471f86520fca268c4d1065d1c6e06d838c8bf3145c1ad45f38be61c6c39185f90e3d193e32786ef0c712e5e115822702a12e5620a83c88d631ac41934b9380f62e461a58b8f8c9a1a4c35e429f853e096a5c6c07b0c8e016c31ec6e90c792e2e37886d4970701d45c14b8996f6085a5c3c25516411bee0858a38829308ac11381488df31bec37c4b8586c60e3a5c1c2a303c608c40a44b818d461ba4329469b8d361a7437b46838dda1a0a5bfc0ad042d1c8615181e28e3b0a9427147198ab60882343c11312e118de31b86868e0701d40a5807312ce25cc4a881390e0517ce38e85f70be61c6238ec7210bfe1c72375c4b70b6d090e2ab85b4843f090c10f414f8d021baa0a5c14b045e053a2b3c5550492159a5bec42f08ad2dee34b86818dea1a024f5c19109ae1162434c10b13d521962af822081f7160407d45bb891212820f4c5770ba9079e0f3822d03d116de2dd85330b6d2046408886504d621a25bcc0d716ef0d8c1c64b758aa22d622dcc5570b722dce29c844896e315642dc42d9831a10dc22a40ff8a6614ec1c140f781fe08ac07b42d585b2089c16a487590ea21b42f4887296df094c5b6c5530ad5237e46388df0bfe23825b5c227045a06aa477c8c911de17944784b69823e00bc0424b6784a206b25b2c1170da301cc01680848c6b18d43684b63805a04940424b61849e15b25afc02f05d5021e039802f010d2d76129856c96b71344197836907d215fc1c6822f0bad06be0c48458835306a411481ae96b3094c2b5432b865600625abc2550ad92d5612a856a96a701d404d4b5183222d3e2178454969b15442b24b4b80462d2603d81f70c8a1bc433c4b4780ea026404d806b00d2037c151825115fd2d161898b24968701cc0434b418dde19b259fc0e7144d2cf632486c38dbe1b0a59dc03f067a023259cc48d02f606340c584e2966f007c0cf805a8ce718d43394b35891a0cba599c52106b519a6364866896630e7c29f4b2f8a26123425e4b2d961206c2337c6f10cdd2cae01f8b29839e023a593c08f16132c243374631804618c2592c03b00b52c8e24581cd03612c862a785688ccf09440d346318302199c318864700f51a7e377869e963f1994378863a963b13cc24f4b1b8912127a58cc0e702b12c5e33686ef0c852c5601f808e9627144c1ac40bb854e15dc05d4b11811e0c8c0d84b0f8c862c36377864e961703b41194b098de21942583c1d503612c1636b86c90c952c0e3238b018dd2199a305c441093d02ee1f3860b0bad02c605880bb00312bfe0c4823281f70a84130406584a2035c1c780fb008e019418348eb95fe23ac239889095ff1174231889295fb062422a4afb81ae0e3257cc04f06152bde11b82650565) (ReplayFast.packedGroup 6 0x21f423f8471111921f643d889308f223a243dc47b090211d4445487790ee21ec46a847711b521ee239847d11ad21de43d887d08de21da6c0c50f0d3935fe28b83549afb14241a74bbb8b922eea6bdc13507e535e60888c3b167b2cf41d44d77807e0be26bac2a303c9037606e80d300d135ce034806b030e199a6b8c02719b535be0948d6d836a0222128c251035535ae5d6807e85ef00fc17b4d6980560c643664d6786360d5a6b2cb8f069d358e24481b29ac3135c6afc19108a915ee00c818b046515e62bc857b065d35760f08d5b827e0272176cb7516de0bb26acc6290c4e153c5ac4d198046110468c4d57883e0d6a46cc04d16a5182630482a509b207a2469c8d310fa21e422f887691a7236423b846b11a5236646c846311ad355619b834d1a5a023a6a9c48d097d35461cc832e9a9f008c03d4d4d800201e26a5c51509c5352619a84f70699351e6968b149a8b0ff41a44d43889a350624186350d4934fe0858c211a5534f615385da99c32c3c6704d3b8b9218a269cc32909790c9e2448395064d328e00e8ca29a6f0e0461f4d359a662e3c6954d338036047e085807881db047c0764b2d965a18e2698c141013134be248848f06f60dd429f4d2d8cb21af268dc4411a3534ae205834a9a5314042448441093e0604693c66b0db1190632086bc9a4b17241fb4d23833e18c263ec01b18f934862d383c49a2f18ec31c86650d3e060422e82f89937192c32186690d3e0be4233845d03013066198801b1a2e326c60c4d1f8d461ada60cc03b0c761a8417c8467183134762448d1b893e196c34e4d19893e2c1403d4d1780361a7468acb8f00f5344e0a086f09a23008403d4d0f961a19da686c42f060d342e20983c89a132c3459d4d07891a1392682c55f043933fe0cf8cfe9a07332c0fe80d31819340618f8b5e99ff007c2208ca719fb2c7c0c04cfb887a2d7a67ccc2b028b051404c4cf7885e14fa67ac3a1073e3362346c489093e1b5c3464cf3886633c60c5817a99df122434546a989121aa2676cbcb05462f6a675c147179533a61ed83850609339e0e7809099cb12240d846cd808e0c1c366830496530d0c5944ce38b1a10341d74ce183aa2c5266fc23103c933761e483c70ab215e429f4b2783aa2c9c5834cdb83722d0a632c3630705024e0ea8092864f0c9c3618c6499b31114223853e99af00ec00e8313185e317c6514cd583aa2c1c5848b1499a71b8432b4bfd97fa01a2668c18d086e05ea667c3191741332e0208c2b0db6332a666c43d0c61332e0798c0c9993037c1c84b1d890e2c72663c645173d33162ab844899870cfc3454c2b813230ac5a94cc1828a051c1194c2b854630aa632c40118c932fe0e38b52997b0e641e24cbb8c8a2d1a348c0a5070e0dba298c2590d2214c265cc227029931f60818c7d194532de24581b0996b01240258232985f0cec6174cb399320cba658c5c9085932be58480908cab197c32a4cad80a208ca654c341195132ae07b8724995304e4046437f8b5a0dfc1e54c8b991614fa653c19f1689329601a80589947039c02c4ca185f22e040464b1183962c42317c027010902ae0be80ab0c5d03b60dc808880cb03b40324c9f82822f3264ec42107910bd619d844d05e9326e322807a99331244247853e992f157c1114c9585f2071c22584e2960f122c5834c93982a14fc248832e992312f426085a70a55323e29e838c991b31143278056991702941b740cd833231ec60c40c985f22e0458a400d819a00340644c89978a304c5de4c87888a111c16f8c1507963216256832e990712ec640c5ad182a0cba5c6c199171931fe63d8bfe98fb304c03c4c7b98262f1262dc02b18b531e626586dd18ef19bc5914c758082058409f813d17471b6c03340f58b4e12ea076c515091a011c015831918b60ba4035830501ea03b45bc8ba30ba2076c2724065808e00ac18c8c5b185a0ba403580ef088a068c22a806498e731bc328864500f931c60dc80868b03190c03f45778c5618a42bb85da85430a842c085da98df072c58a46ef868607543774c6d838e07da635cb17036131a604c80490465319e2468515097931161a18c4498cb0e541d44b0b81ea2c2a184c64d00f10196032830884bb0a7412e4c63888e13042ac82ee98c315642da4c5f8d3e18e262ec30d060d0d9e1b380a698b70c6462cc04700d1315e33981b098ab17241f84c5381b2037400c4b2d961a0232049cb2d012531461748c4f8aba1122057c025030a02bc21e837105dd31362c685070941312e24481cb036131260d88be5093d311e0178084988b00d45944c4386521382620c5db0c4530fe1bc853e987b0b3c28c821098770444010807e987300c41774c37885e112261ac5c90c4d30ce07686da8dfb00ac023831900d51a2634486fc98630e543454c2f889a0be260fc2f909962f7637086a4968f006c03c4af780620df417746ff83ba2d4a37ac0e917b91bc60ee809c8ddf00d404746ed809a027a374c58105420972373c1cf16291b9620a8bd28db7068c0d282328d9f013404c46cd80822d1a032c36300c91a761988c1e80e30cc403842f585b60bd217cc2db05f10bde16d82f68d270a3457b46918d3a1a42344c6ed0d1119d634986748cd71a4c33546598d261962354c6f10d51001e37880068ccb1bc433246bf8d9a1afa364c6f50dc9)) (q (ReplayFast.packedGroup 6 0x2364366c1d91cea332a031c8d903b21b3c02081a50d9a018c183830501be2bfa366c1a511b207640eb86cf0d3601043668e7906160b6443b4e87836e381a742c4bb06520f12741c33509ee0d22661c3950916330a67cc04119f13a0619a8a249cff004404c4dcd880a373273dc6451cf539f619484c09cf71ad46e74d659aca01e2634c14101392e6e5cd8c689cf3037c119420d841a083c12581aa9cef16c40908b9491db113427a85bf11d921de02080750db6018c43b42bd857a084a73ac0eb181939ce06980f88ae3178c2b84185804a06125ecc6cf17b108fe2fb823e91330d0444c4da3867e368a5dec50f1779374e2918c1c98330c4c60c4d8d8052374a6bbc33d1aed15d6149857484ef10846c6421f84ee087a738c02f05d139be24581b29cdb16fc3ecc7d70f4e17dc3ec4e6b8586084a657c1d5027232ba734c4191665399e18d83589ccb0ac40fc43db872a0f6a38ec71d09c1398e2178afc878f10541e34e61863230b272fc31d1859397620e835498670e7466c4043808601a4619806a808701140218b0b0db601ba72dc1bb168535e61ca8d789cb310441ad4bdf8a420d625c0c02917bd2cae01f833d17022caa72bc1cf169539562878d4681af009c023831b01ad394e35a8e518cde312a727cb010ce10ece1d9832e9c9b0ccc1fe834a9c5f0ccc7174e4b806a32a2724ccdf029934a600f8d289c8f0c5c1ac4e458aa61592721cc950c713906580867a9c7f0dd41d88bf09c7b0cd4278834c9c77146c1ac4e3985b60e5419c868a9c6f138c27382a7092a0f9c2eb4d29833e34a2614c031185136761d483330d86367271ac02b06320ba2719c19f062a007c6ed4e31833200d400f8b1100b538be202834a9bc304e41a08401072a3782716c3371a5538ae1a0808c9c5300b40414b118c722c3431d866f1621389e1b1838a9c4b01045e6802b063a0d5c711c16900d138861898c2e9c3f121c276849e9643140434e4a2b8a360c741ac469b80821bfa2cbc5730b2d152e2a582168c67302c51545958cd218ca15ac549042d08fe11f854304d215cc15a869b0b29185630a824f16411bde0908e1a8ac715142b146978a9e1592340c2870cff0a741304637853a13922b8c571052219fc34086370df21a5c37b85c3056a10042cb4caf868632bc5834b039606060a70ec10f13e9386e2d583c88aeb15d42e14e1982722982432c24510c9385e2aa82490ad5325619e8c949c2b146c6ab421f8ac2030c10f4e13833e2442708ca2d0216297a707c109145938364fa81031459382e28f85a9097d38260118b929c0f16c425f48db804601e20c3c24711b50376151806900d603745fe80f3030e08ca702c55316a92e065c08c2e9c0708bc1c64e0196ae2d740374de19bc20f6a365c6590d9537fe13c82d48c0b16443024dfd821601f26a3cd470d392ef619b803503420c545de45af8b5e14fa6fcc3991bf137ee02683069bf310441fa4df3988a073c6f94df7839637d66e88df39a1e07da6f8c1cb03ed37be205834e85af092c16b4ded820e2c626f5c64106a101c601d831100e1376620c835680e337640384de9848e086a6f3c48b099619d40d84b2d807e30ba0b0c0410c5e058404f43ab8daa0eaa09bc1dd11b100f601e8137011901665968058994f004c16c83068dc7007c65342f986760be233ac6750dc5379618d8047060d378e21784529bc31b2c32c808c9bbf192c3398b069bbb2c1c58b8c3a9bb70cdc01a834d1bb3190402d4bbd869a19045de4dd780122d0a62fc02716852d1601d8313168a317c61741a3808206940d18b9b013d375632886451875374e05180eb019537460e5808e9b47122c6d14dcf87fa3736199834e9b970b1c161852a9b93164c2438d6a913304e444c4dc7809a113c1834dc5866a13c41a74dc38a1e0d4217bc33d05ed370619a834c9b7f12346a88897065d325601f8b0d0d3e32540474dbd837602226ddc2ab03f536e60208bfd179936de2848489069e36d632d849e9af70c5c1734ce9872a1aac5868401195204e40198ce885ef1a7c586803f05ee02341c28d7a85f300ec17c4db388220d5a6d8c445088e36be60a83c4857702640ba804900960aea6d6c0df07192e7618b82e881af01a418280d717390c261d583090d8936ae07281769b5315641c14da782821b3a6d2c5a9098534861cc84131a4132b60858b3d967a01f22b1c23d0ac5013e0278cac9b4716fc2644da18a160d4263ec03518f9367e01782ee9b3b1ae41a54b91972201e23eec0e7042a1f726cdc04d06093666117822701f9365e19a84fd0699365601582ee9b270cf417b48a5866e0d2a450c1270019226e1de85590b65208e094808290430c1c1c7481f8f261e84132879884d72084135881f04ca208a135c82104ce09ac44d4899806a2cb402d48219042226413888a091470484144489f9b26229444f82651145364e6c988a104da226a6c9c26904e622620a8c0d302a1236e06088da81a3035406880189b230cdc0474d8f89ae0c1a6c6c1210b560f326c5c19b1115362632286b5069906160cd82150309361e2888d529b0b036c00c4d83889e0c2a46dc561044121de06c801888e311c443b48d78652144425d484788d6211a46ac3310699224e01a805a90fb21f44498313126d224e563887d861e0c54498487b83f2343c58a447190f6) (q (ReplayFast.packedGroup 6 0x10f457b406380c61a6c5324097891211042808db50691018e0b088a902c2025c07580631495025e0b3802900c6010409f8a95012e1b6c0d28c7501c503ae0b0816701e626840b0816701e62a240b0816701e605a41878d490d6a1acc322869f185e000403c810b021229a40758a4482d305840b38d1f14ae03ce079896e81d70df434480ea82cf051467c8227199503ce516844d1a3e05840b7840509ee0c3c74181670d762bdc0798635087a3a9a0b3c3cf02c2018c34d842702d206bc0b3416982c2018c020869b1cea05a41e78427029a059c116845882df347c52a41698d9a027a075c04106fa049c0758c2a81e701046068e7501e630aa0b3c44d02ce10143db416785b62b54011810b198616020b0c0410b5e04fc0b38027114e058403341678b5e38940b381691ad2285a0b4c16702d205bc6b4899482df01045a98025008216bc09f81d7161600ac0218ba300ce0c3409e820302de05d408083fb18423a0a0b4cd691491059e4fa80410b5e04fc0158c9f0d36059c4cc820b013e068c0338d0302d23bb417a89a11346147c0db85d9134e37a44c784030b7e085445c42f589ee121c68d420b89ee010409f8043061a113419d81c703ae2c2c2458ba300ce132c09e82030dc205d435d8ea882cf01042d7813f089a0bc434d8167013e075c585845900ce07f43c04167808216bc09f8043061a327c34d813d18ea1b6c5d18b0b1a06059c0b481d709d6082c52a82f514c2298c28f81b7096e17645338e1d080620fa17ac44d06760b6c2438441093e1b4c34f86ad1d760bd426483d714c116be68f8ad90b5e35c46248d69159d31266248bda9ce70b640bd8c8f06152b662d78d71067611347398bdb038e379c27b8ad89ce7113404381b5188e0bc40138d7100821a6c03a84ed088239cc5e58bdb025e3bfc1008399065e239477cc431092e14cc2244e7389da11341788087004e010434d8ef9013e3bfc7398067040e1f1a77cc69b03ae116477c4e739ce6034c65c45af9a3e16ba77dcb9f171e35222d7cf010b5e2f6c6b4869b03ae11644ca84f71df53c064cc85af8b5e2f6a77fc1af08b23bf603382291ce516be0e380230b5d3bee2268ef98f8e08043c045af8b5e01ea77bc47302f9347e015831d01b9235646a8d1f185d120e18784829893071c22084ed090e3122779c0231521058658581d702c1340e020813f1616075c7794b03842a060a15ec1b7057901fe0878215160601fa32dc65b1da522860da88a091532f6c5e68c5f03b2340a453c027034607f45a14859914e216423588a89deb042c5354ed98a163b62779c041013e059c10849f7859e10840bb49ef93de04544fb4e1d9c3a2902771c1b71dc53bc637084c89ddf034c0a64eed8082027c0b3820a9dc7147c7714b1787ca0e322d7cb17196d16862d085ae907f20c441f85e5108112b625683c4972f2e5c0b7437786ee02940634aff95fe2432651c035194539ae13e80ca8e33091438c4c8b808e0c6c182486582420b0c0db85b10516130c4328e6a970f15ec0c78232913b085444e494f808e0c6c5c04615970e18540bb494d929e251c201894c86ff0dfc1e5859d19153bae332817c878f0e6408d83c69dd310445994da5836e3692773c3290795308e0148c2280b30d0402c4c0f8822303a772c29b09c93b8e16282129dc304d459d4edf833e060276ec5bd0f4617ac2f887ba84df09bc5624d59892e0cba2bbc5771ab22d6429985da9db70e8c1974ecb9d9631a276cc40306913b5e1a0868a809f013c1c4830a9ad7107c1e44059806a01622c7c4ef090e163a611c11b1845163e2c7810f1ad53b562918ece9da7121c278849e9da30754635cc6b00f53b3e211835c98630d046184dc9822a3722766c41d1afd301e085858d180d03760208bdb01ba2f3265ec4111979363627883351521038e071838b0a6e0d8c0758d8d02320872746c44b066a3a32760ce951d813b2e0e38ce48147028c0a64407822216346b5415d880e0ac40ae4e658a0e3992421c47710853b260c884589d830cd47604ec79a2a2352579c33315e53b1646c81911ae93b0e0a0809e9d83121c2654483889a120a75fc40906a135161998d4485a70a5c1694ebd852e079275dc48706761a2a75cc29b0bb13ade2058aa69d6b0cbc759c58304bd3ac6228830a9d5f08540be4ead97322b7a685c3991a153aae24384a09d530fec1a44ea7832a120a66fc22f19bd2ac62058ab09d4b091413e821a9d4704a40df4ea1869a2efe5df81f69143048c04140eb805203ac05180c68d1303cc10c88a08b8308b40a645638d121702071c0eb0146038a0a7c14f0ac53a7e36b8b1a97cb2f946724e9d880a2eaa14ec29d03c93a362458e8c9d37051c0f086ec9d330a9414b862483db1b5c24481ed16353a5e38d801883db19cc334818103da06c274ac1c711b13a4e24481811d23349c2514e8f971619e2347c68f0c5935d63678d7511b131e624581cd18f13a360e684ca945f0a64168420f83b2027414c820e90d321a40818111145d21a643489f69d17042408189ee828b01240a24e8985860a2a25fc329097d39e60258c2a940b0134367813d185527fe5028115022227fa502ca81021e281257fc10f120504fe0ec813f013d253e1fe8409129d2a560778c0c898706dc2d884c2952334541a64877952a100c548406380c6) (ReplayFast.packedGroup 6 0x1f1629e853907451ef600f8ede8f4b148c36f47338c3e10a221cc17b0a7a14e421c8eda8d27119c44645518aa21a4c445845f111d1a4e23b846b11c9154623e846508de222205ec5510179152e11b869304ca2dec2a5455196c613ec0168cdb00e615e46c343018e36006418080e1072102f62a887d50e6602f43e887a50ede11bc23287c50f9610bc0c4831708ad1e9605e87d10aa211f43ea40bd8aa21f5427d8073017a31943cd47338aa21f5443183588aa300b466d85510ede2dbc5ba8d9e8aa315443e2847308c61f443e585230a3623422a8c551186e3c5c3e5852308ce1f4205ec02d168608243d28523010a13ec5b2886306a61ef43008ac5146609940ab8795017a1cca431c02d1686081c3b784810f61048e09188629e6b0604693cd27163532ce67a8cb29a7333d469c45ff99ea12bc19743f3883205040a2809d06b60fcc2ff838e9e671394270819108ad33a61a0810b19d13cc60188cd905d53bbe6cc8eee9e5f0c745894e298236156a6e2c215158929260888a4891e710f432dc65b1b8923be208835490c706ec71445ff8a760e7c47983f487e70fcc1fb83a111e50a3e1228232851b0a3c14688628bc303542f088ef0bfe233274ec229046203f26f0ce2f1a5a32a2592c01f03322c92036c02b0632011c0364a158216040c50a45e18b7a17826b0c5eb1ac136960a98e9c847f0a3411f4691873e1a4266ec51f1b491a961948cdc82eb082c22681750d4935362be832e99d333a46f086431a99032601f85c909ca13840e3844b01913cb620c835a8d170d04586868b000a32a2795c09b1aba2e6a794c19b19f13c9e00f819900b53c962278e82993b147c2d384bf193932961a6864119493c8e00f8cfd11253c865b2862f18be397c2ae831d005601a40b58f1f0706112629e844899f313e467c4f1f86ba12d45af4f1d8e3a078a78dc4e10e3a225a02ec05d163e3b7a78cc53d0a6a0e0a78bcb4d1c8a30e278ac31717d93c4e1be8f1180622e72673c34319cd388e26b8b50979b089c0f14783979a0104711449b8f061e1c24d877e85ef0bdc3214bdd965a2f74787c4ed089a121c19d84ca9d3f3a7c32548f389b20a942ea48cf9caa0792465c7d90bc3178447785ff119517862f385ef0bc2233a2ffc5ff0bd623ca465c5e70bbe232a479c5f711e535862ef85e9118930ce0e58c331ba1331e6638650991f366c026830706b21b3c5a980df191e358226dc4db032220fa786ce610632011c6868ec086ff30541bf4c9d8b4e3272785c43d1b3d3c260878722987b077461e4f07805630b4174855d1e0b10c422441f9839e07e2781c36306093c060dd88229dff011c1838e6300d53bee18e8dd8878f0df41e34ef3801201445a782ea9de30c746d946d182461b42776c51b1c8d3a3e5aa86249b0f16e45b882ee986b106c61a4cf7873e0e8419485c90a22361c25e84e10b4633da5fbcbf71aa131360dd85a91b0d301e6fe864b0c921b5c3618c4d064a301a6bfc4171afd39960e58c4d1d1e39926c7cd8f06b13b067308c4f1c693aee367835707ca366a75ac07517b6134c6a84ea98a260d6a632c25f0b0a3ad221bc18d086e115a611c37d18452b6e2a98c6491a315942b685350452115206ac0d511a2230c2f788e091a317b430188d081ab17fc2fe85e7118d034e06980d501310ffe1ff8ae307fa2b6a753cedd0f7d0ffe1ff840315a93a5e5748ad708122b72741c48f08750d9e06c80b706cd39d666c8e609cab2d4c15180989c570f841974e258b4e361a1b5c1170c5d036e1b580db014d388601a8e2a8ad3154c2b441ef8ed61d740f787569c3b14040118d1906462a426f7cc770d6937a608e8dbc9b6b12346a84da3834e019a6c6c035062a352e0cf8c889a3f066c0fb4d1b896a1daa687c19b0301342618a8b369a0716a40de4cf996460734336c66d03ed332e0e08782998701d46a84c87891a31d603a832e9893143c5da4c339a1e07ca615c0351ba130360138e5a9747072c6e88b91961233923cbc01d00e3143c0d080708f1f1e3c3cb826d0f492e261868b5e96ef072c72a4b0b80360c542808a90960700945814ad99a12190a54ac02d19b529a60ee848d1a9529260108b90906708dc1328b890d2520b6419826d1059229e39d873904ca1cf21d7c1bb0105068e4b788a7075e018c52286db03452916278833517422bdc186843d0cb60d324c7c04d00ea366c6538e96834717642788335034503ce08680f2875f1a6c03183af12621a6c1d788a7132a285c19a84f1173e191435a88a9862a0d321d7c8a700c6263c47b806312120134278849900c62e7c32586450dc21ad445483ae931f229c4c789610db7006c36d498f914e13c419a80e7062a0d3435b863d1173067c02f48a9861a0c1c2258ec0914f1e044cc48a196ee0f2a41fc43508a91e0624384ed1a311b6e18a8d8c8d9b0c5477d46ad8992127a34dc06302d22442344c0631229176635a86451a9d16be77886a4824f049c5d0855b990e2bda126c24d01f913ee01688a0899310f468043d7988e021c0da812e875f38f44a042f98b4e3a1217ac39b1865082e01d8e20835f305420983c50c4e0dd42e3853e834b13dc77941a39bde24f20bac6e11b4505be20784fb069d05a600f8167833e2d120b0c44d09da0c4c0cf84411a820be2079c593075d03ae2ad822281c7)))) (q (q (ReplayFast.packedGroup 6 0x27dc031837b172a05441538e8e90cb219453348a385862902432c1010152043c0818a2d1da2129415080630042298c4db850500f60cdc3228b950d6a343c1a742a1948216c473b8865058606dc76d828b1146147c1508e1714ce29847368a64894b28dc4f58ed1020628b4010810f020212942108d0d1496008403d86450d6a3602686cba7079216ac5204ba79c6a0dd41bd8e61008e0c641ce8d0d0a7d1296531850900f61294325832306660cc45d986d7093e162421e8b951cc2293a252c50900f62e9c548864b061a1b5c616843d094a16245ca8d0f94ce100c5304c35969a39141774ba780f62e3c6be4b8d858e30d24f5c10f148204040818a2d1da2008451b8e770b6201ec325866913d610f468749eb80f6191435a8c2d1cc20c344f583fb07920ca425d84eb069a3b1c5d349eb80f6191435a8dc29143044452f82a9020628b45f589108c1311644f5819316a50aa60818a2d0042043c0808ed1171a22845208d6b083e26dc5318d5706ae13ac3048a61055228dc70a8dd31e2a29945338a4b090e0cfe2df833f0b5f11342d7820a85530c3420f807b0c96191c33e863d034207ec02f82a91b5535ae20f80530b6239dc6b5839d1666298451b8d571d5214740d4819914ca174c53385bf0ee122864508a54971b228452a8ed1020628b40108edf006a1bbc5328e15171a28da76fc30d17d92d2e0e58b4a993b0bd473e4b0f8b6216ac29348e380f62c3c59448a19da2043c4508a4091c30c5470e48a1862a040c51680210202228470e8a629143238473b88a114c1238628785010a1628dc5318a67036e3272463c8e111c617dc4634edb8a2a354a768c11114bd3b06142889f152d39ae0cd81ee8f1316c43c440c79cd6031a716ccf5166936b618d8efe864b0c9424e48b9862a22e26cec331062234aa0d6c22d044e06b21f5c3eb1b5934b624685130a9d1bde1cc86f69a2b0cdc0468d2d1c592a06207840915012c9e1fe83951b392c7624381d518d600044698ce48dbb0754583866f0dba3c3a36cc343164d0dce18b83728d3b2c7436986d9161a1934594800100f517662ec869c91ab0c3c46a4c9b804600fc19b8d1500460c3c1a68c9b00f53ac60158efe9d471ad45c58e9788822c6a732c50f152138fe1f586ce9be703fc6cf4ddf83420c546ed4dbd873e0cba6d2c4f9034237ca6d0ce55029936460288451060d361628984e497f72fec1a44d4b889a31e26a4c5590cdb0d941c1464f8cda2c8a07cc0351126193c59440d181a203e26a0c5011c6532ce1df83b907862fd2652c48d0a2a3a1a647c37b1c7d2fa672f842f1d812f4e0a682a709ce10d6272843508ad02ee2908b3303ba236405d4b098076390c02d461f881236822b4c03105de1a443d945558a222fa21b9cebb191d093e127861f0ad10a6e14d889686bf0d7c056837284931554124822081c303846c24b05862a352253ec3711e1529ee0438ea3188d04a60948dbc82eb13d40ba4a77992a190a521c41706a927be244844b066a13c42654973806a352a4b8c44d1bcd25ae20a814117a5259e105844d06263502377cb0716121bba44ac0231bbe01ea43ac1e50139179643a88950bca17dc2fd88e091eb2f145828b1c91d7073c1a18df491d311043b348e7862e2d7a469cb091b21212618a8848915710f472f48a186662a42448c76d0ed2117c3b3488d823a311a444c4b5010d21a600f8f34906b311c41a80869093006c5484835823a06fa3cdc6b5171616ea3cac79504ca1e6a3e5c1cb172231ba3d9c44719650116022806a8f6329f441a8a7a894f129c78242f38f621f2c17987b2908f177c3b847899dce381a3bdc5df0f11165e434859712e11bce2448e648b2f259c08389588a873bd451844798ef61e1c3bb877d0b2e150c3c486f307a211e22f1c3371949165e2fa85e31155150e3c387770f0a150c2cb432d865a0062420c39b014d20ee1b488a08e8f067c47a45758e8a1d1c2ef874288f31be42ba44758e6a11d42408479108920d620083fd14ed11d623a8834907336945434837952e04544b4481992e62afa409cac5157e100c55d480d853205321ffc3ff1d2d202e0288eb09013148c1ad45518aa220244f78111148520262a8896a8d27121c76846878d0e1a4c40c846510351a4e23e88468d0f20744258467109115462a8868712b1154608789ee88eb204c23b883688c3234c2a8846108f211d444845518aa211a4236888c8aa3222424088e687b3154447588e90d26239a1eac80907aa20e41ec884087ab0f541e9883a9013202c40483d11019394e02580989c330bec1c74df99abe0c2a2cac5950301363e18b8b9d077e0d5a2dbc4b10b6d361e24a832e895b34bc2568d9e99cf01346c788d880b304e402c4c55961e32a25ecc33d1b2603241c2832918a918262088399028239646348df917b2182465e40bb891a026c0ee8a6916fa027427280bb0975153e2b28b4d0a9e12ea61bc3371ca635f25eec13919cd235627b88d496f715f42e94b759afe2aba5b9c51306a928ce18b89308b97172c15183f487231b3c04c8049072123965168e19136d234600f8eeb0cf1231600f8056916f066c0cf8922817b22dc05e88c50b262d8c52f48c5805a336c53140938916024a45bc4fb1481223e0ea8bdc91170e046cf48638a662dca219c43302f51f5645b82651189) (ReplayFast.packedGroup 6 0x36ec0bf848503f6151411e82170562053a316ca37010618b4287833116ca28b469586bb0cfa102c091819b1b7603944e6462d82462d94516862d066234ac35b863d0dc6242a316c50f066234ac35d867d03362f046dd890c8107020c192c5011d462c82041c325010629aa302c5010a1e2aca192c02d19b6020c1928d47039628e2192c50f154d0676287876a8107020c1988325033a2d943028a2c833b13ec01f88d5010601cc198834515822d946238a2d020234ac6f08d150d6629bc09a8a71161a1a7c58a8d93038e0e140ce8bbb065e18b4539432596ca28b41988d2b0d662c3419286058816025a2f1c5011a390dae35a86b7171618f437189270a022c6a041c083007e235409183311ae20dac516840b1a56378435d86b30d8e2c3434f8b151aee071c2258c6f152e28f42468aa90bc6325427482af155e13ac2de8604810700b466d834516ee00fc46a802d00e60cc41788d63069a38cc3598929161a30a42468b3b1c5a355449284b50272020c08b8a2c9ac700fc46a83311ae6358c4944d17833e345a6b9c50b155e13ac01f8331091a178c6aa8e4d124a358e0cf801f1a2e34226aacc950d650396317810101c918b61c9862c99f70e841974a7d9c62278a072c6bd0cc21aec33e80e4872f018c4ee432598de28ea079c32514fa03ca192c593064a0e5a676c0e712c126a62078405135133ae07389b0824b01cc0924c11891a03d25e7c49915eb07ac53d46a98ce62d0435d86d31c7a3b4c2c5c30d19f50abe6088aaf055e2a5a068c02700e633ac5b1804117b607945f9822903160344033453180e63542221c40f080a2bd221fc1c717b50396013804117b62f2c0e3813503ee03940ac415f855636ec072815e872f164c5e741c985b619bc5c58b1b0b7633943548d63087e110c2c581c9072e14c261fcd9f111630fa1fcc1b907f132c627e82ca98230aac6084c51804e01046b98bda96632cc41974bc19b3a190418848d38a2a2f0238fc03f11a50676194819d0e3d208e2448822978306dc2cf8d528e731d140758738960715e41d14a7799b203d250ac2a712e30fb459248d383aa122c50a48a5837a12f2411c5010c151b2677b8b028943122425046b183aa25c2335ce4f1605178e24685e28c5b164420483ab1149178e28880c88a8f321c1cd839d19b23402282cced0082009c5e5809b00e636d40a6822b01a6368a057c58504bd01860308665015d12867488b02893f19ac35843f99bae1bfa1b0c1b510450b7653b8bc4852b05a4546419d99620fe20cbccc1114104965d081250ab501c600f8070819f1904726408d8a0a3afa003c035066e007c6ed85e3069a35540cb819d0d6a1acc5c5866f161a023406782950c5a12246b184a1093e15cc2a3843f0d920b7400383610d51193e27b8e328c3f07544698b068b8f14dc1d142ad8a1e187c1568bc0859707340cc864e831306245be41af87f606bc2d384450a3e111c60a83c902020f14697807d0c9619a41ba8cd91d0e0b9416f837d087a29042e382cb059e15ac31542cb8c8a1ad411382cb0c4e17140218c5112122c145124c518c9619a458145c79606280a0d7c3fb0a3e169c2028c511a4215742228375035e14fc16585c70ad61882628c43d0b4e147c2228447182a0f141be8d2f14423a1c03f8abe984331446164c01891e0cba36ac55d18010e9e6458de51cbe12947318b7900d9064e36a83a682df30840b7418d831a064c00c4e1b854a2e1a592c8971a9a175a188c3111649382e18a8dc29b731f0423b87ce9b5705344504d899cbe2dc425246fb8df628b24f7c04d11b2071c4f7830a96130c5c1828ef306050ad62808315173108de11b82b49067006c58445498a9220ca5fcc22b17f1361e4a08d6b9516039c51146eb85021baa30cc6191ad536161228d04938b07340ea89c4856b09cc15a460f871e037c1fa407f804a01fa06ec60f01b91be63078db884e309c437c42a182420a825bfc1b71c151bde20986f6946708ec5bf4783863a28ca307c78306ad163e010858e894b0c74252429b8c1e0a6a1f5c36907d502ae58080aa81930cf406444078042101a027c22b009d1afe78f8086890713dc241416f866a05ba342c6bf0d0935f614b8ee49ad7082416a41e9854e07a2072c19501ca019a4bdc11d0109258e03a882f8742361a416c82d0df30994139882e821f043c46d46cb891a361234cc51d17c11a561998ed88d07142c557410992f61b2c084810d020a258a2e1c86516fa1382297ce2d05d50ace2f7823705661a6434a86830df2085c29785c29a1f17442724d0d850227aa5d1c341174531562798e56983f31545cf4a158676307a4ffced112d127ae1e18c60932315144f5497b93fe1b2c4ad811313011b2e4bd8a150d9626424bdc9ff12f51a26555868913c10a6614c829701392c5e06f8b16996b39c45b8cf19189d28be1e18b7084eb09d414f49f59b1201f24f5c14f042d257e01a83371bed228e4b7815113e9228665a809e85370f8414d4149829228ba432c4e103221392365c107021a257a21bc43700310f7636583dc894b00ac17443cd873a15e41e542a9828205c20a8c2a902a22442150c4211c3505464508a55020628b425281010152043c76882a1004205442c48a6300f6192c36b85010b750546080810f020628b476884a5114621942108173079a)) (q (ReplayFast.packedGroup 6 0x11141868c1517260fec1e284b90eea0854520436d8ece0db20d3cd9100db2de403681a704560e323b3ce611c6a0c640238305088a1b545c080fe86db0db4242c90b158d10de564850d16950db6485836d132a2a6c21b830d185a10f40cd8630886f2f4424243978632316c37e8d910ccd0db6485806514950abe246832f1c5a1d9a125c333066e2752033cc870082026404d807506da30e475b8367017e006421b806702f610e40d38253049614e41f683e3072e2abc4f582af118e35844614721891a144420d8720924f123467b832e81df03bc57b837d0236308c6c2800c8ecf0e7c3b382ee8d93085401286c88757088c2b084471b290d262c883ab0691249628885a917190d26204850b06910dfe1e3837e924700c446a491982561c02481c51503ba341c6438075091a240c19884bb164a0edc15382ef0012027a48bc51500ea0774534809b1aba341c5be83311b7d14165f38504922b06ec70340ab803e02aa486c139145901860308678871710f4198437f805603bc08d837706fa2bdc1c5837e862330e42bc8d36815706646e88b110156194a10bc82f166102ae055805683bf085c013831103be321a485c07114a9240e28a81dd1a0e12346438a6900ea38b42af818916fa225c1188229187a36aa31ac48d18c612f426085110c690db625a836c91ab34dc17741858cca06121b6c0410056321c03a844511aa2ce41b648d5891a321c2e1857f19ea0e8a467c1a90ea922de678832a914b0e8c21c836d86da006244ec5cd0b8a10a240ec0a50745206e3e2832e902f14346fa479788ce35da3c4cf1d09c51c8607985c910ca1c823b3cda90975171e2bc85c70b691c8639081e307ee08bc5c2471f8da200b4604471d888e12e4111862c8d8f2c7c46246c19b3e352425d46af9036205c237881c8d131dac3b3846f0ed918b6316876e8cf7067c0cd891e8c6b15e42da462d8eb209b43ad41df80ea01045ed8bcb004e18bc0ef812f193e04f4315c43900320db40534621805a2d0a302c1990e8d176678c8d9e8abf08b45be871c8aaf109c39f4555831a116a27dc8cf16a50e5e246851109c10cc62888c10834b14440d2430f892233ea0d2c5a7182210840d2414f8b4e30441678421088e11143158b59182a2d5403782df078901c60a7807112dd0696223844505be36ba0a7cc191936053c1cb830f0662008c69f8a2d034a157c5c983fd136e018c689893e829f326c198830f00460e5c69f8a2d090a008c49089c7193e053c5c9439789f6155464d839713b9155627d8331061e121455344fb89f60c3c19885550bb2326c28a802315222e4c2858557035e30422f1c51f16fe34bc3c445d99936176427b855f9286018c4f1455793ca018c4a2455586620c3c2428a36859b0dd466c85c50c42189c166856a8a8b13dc55644fb99360cc418784851c3a1a221bfc447088a0dfa242c0231cc9120e64e83ca875f0e74197439780c624f21b5c48d11490c962d184ba81e712342aa4071861e01c204bcc7113cd0166073801d00b1020e2878e3280e30c9404b80f300e2020c63889f9004a067c371863b1ade19947578ac081e7025c079836b1ae2018c4dd436b922a23ec1fc869b122d03ce04b80f31ae2298a079c071012e020c48a81b901e6245c27b836a81e7240c28a8c67091a3b6c71285571c0e2464111890d0a16227204bca37012e2f3c0384097812e014c1788397145a0d14680843d0f2e03ca0afcd1b010d025e531839705e2143c0178a2d03d601c404183311e020ebc04b89b7008218bc28280d102022984202815f1a96291a04bc397145a01c4039803f1656025c5308db514c90ebe28783451a02240c486843d033606147208dba82bf143c6e186bb0d7a19f4330815e872f2da4038436b889a1c7a038ca5f00e20c94531407198e201c451b41c98a0213dc55b407180e20e5c1d78d810d6a19940cd836b0a1e0cc441a8a2d08162ddc0e480e5137510fe2058a2c875f1e5c6c086b51716143c74b8914872f01c41cb8d810d662c3435d867d0d6a1994287808303360dac10b819b004e0c4463781f7087e26ca1cbcd810d6a19941a282f1004a066c264818086d700947574311823a0eba11ec55f1b3d01c611e8083141a01c46c086bb0cfa143c04189b1087e347a038c08313da01c4481423d81062ddc4f64217804e396c0bfc12f0109053e1fe8aa881072d8c04140f3862218ec31f86650cfa18d40a740979952101458686b31b85020e187808302fe025c1cb808302fe025c016834505e230a421e8cdb0bc608f204bc331042e35c403184fb16ca28b42058d2b0d6a03cc04b8ac081e72e2c36080f313c1085e5b28a2d152a13ec52083311a561adc31e86b517161b0407986e3122905fe1b5848302fe2a9c287819b042e10fc0fb448382fe120c302834505e230a421e8d1d047b08f44a44483868a0bc4614843d02fe22dc5b28a2d0246120c491823d807608f46844483887a01cc2418485125e00ec684801f19f912162878dba890710f433d867d0c7a1abc35d84831b861014242803b1a1112164a58e2d128d0dae0bf808313b908f631d86650f79085e33e86bb1b0103ce20580f282ff18b40bf86d1037e317a0bfc331068a0bc4614843d02fe2d94516836b1a5503ce28080f282ff2d945168d810d7618d433e86b50cca02a40a7c50f0336) (q (ReplayFast.packedGroup 6 0x367c16882af070603dc28885610aa60b5412b81970616013c1f480db170e13a20cbce9b08a2135c0cb42d1802a01cc1378e2d12c62cd40268c3f1c7e360a137c015005e01340398b3503b60c4413788891be509be00a8073166a013401781db0b0a15e42bf853300ca06940d4848d10ca139421c862b03c208ac62980e11e560b4409784270ad60dac313826f0bc20f54574426f833e21ac2f2826f11090dae5d583fd10710c4600a8b65005a01cc026809b0d9e105421c8c52848712f412184be83bf113c21d81790f1106966388014833b1dd43bb82650ef1053e18884ba819f0994134875901d61dba00ac01514a901fe0cc819c802f242c0328930802b077c00b81a5062a033c00a807f002e007c0cf814f12ee1a5435b863d0909053e1e78331088e111460a8b350016053c38140cf80ca01fc00b8015026e321c1ce839b0c0a3364198806d1312269c34a86bb0cfa173a00ac315019e005c03f8065002a06a430287051b6a262c7188956802b1454652819f12a20cdc01a801f112618ec31c8665161a023c0e38015157e05f47918215087a2bdc4b243258a1e377a067c01700fe01d46da89a0802f0c5400b807f1216033c199836b0666007c5e28b930c8e1014201863d145a245c0cf8631112610f419889d6819f005c03f80651216033c0d48325033e1c146da89d5177a2a7a192c90b00ea36d452740cf802e007c03f890b178a191c31e80cf033e224c4da40cf80ea36d4481401780fe005c067831506660daa067c31500fe005c03280cf0352067c3828db517520daa067c07500fe123400b80cf064a0c346e38dfb1b36321c1cd839d06da3364641436d89ae0fac376432586660c921b5c19f003e2a44318838b00d90c96643839b073a007c2468a9109d63364079c4bb0b620daa067c07f00ea36d45304017826e005c18a819f06da067c199801f152218c4285843d0662279200bc1370a2a033c00b843d1a45005600b8db5002a123468384e30b9a113c22380f2802f36d400b8015091a12ec2d6859d1e4a03ce1cc853f070e0dd41b740cf862a353c323863d003e067c44989b880ff019403f893d01e6363403f80cf064a2774079807f019e23640e38c49154d0c9609b89dc859b14444a2407f80fe077e032891080ff067c18a80f306da26dc07980cf00ca077c166813700fe2482166c1df07fa0ccc07980230ccd085e2bc84ba83bf03cc067806503be04dc46c81c7189224820efc0cf00ea03cc24681df081204dc46c81c718922abc2888aa90b9213842278e2d064a085a0efc31501e6033c46c81c700462f145c985050c9503ce4cf82cd01e6033c18a819f07da077c72686bb0cfa262428785cf98da23620efc0cf01e60b341f680750b9e102434189a1134e077c4934683881625fa2e7c0f3019e0b340cf83ed11b2071c4c4850f177e382a1f6c075091a14540ee85cf0dda139419783ed134114161918c5681e70b34282831512aa067c00f8337006a38cc449850b0c722c3404781c7134e03cc4d04505859a0c541668e4d0d6e18f400f819f090b224c4a842cd80ca23da067c0cf12162b2a0efc9250379033e06781a500ca121428281df12160c540cf82cd081610245168683189232240e380331d86293a341c075091a2a7c557832f124a06f467b42cd859a353c5c78e0a819f069403280ce8ccf0c545c9450583be0c540cf85051911173e033850580661bfa242c065121626540ef890b1b1a27421b6c0351911077e4858930819f21f41fe83331c11019e6848315019d01960328d69090a0194485836d00c614140ef8b65145a019c5ed81c700c6143c0cd8c5103ee0c3433e86bb173235a452640679ad2018c282862f18be06ec0ef8b65145a009c03344159b4202621b6c36d1ad201921b6c065121601045a981c700c625b46248a34834b242c4ca407f8a1e39ec6a7406580ca0694039802700fe0c64297407f891a01cc1978d71008e38d418c8365034e0c12032c36d00fe25bc2e781a500ca36d466784151d1624622e7c96f00fe01940d2836d0296333c20a8ba71d1604ac59a88e50e2101fe1b685cf034a01947308ccf082a10f4501807f14fd173e032897e86db10541b6458799a20c2a1b6c1a506da019401583190c6604c4380852e886f005c21c4415834a011c71a8e61063211141828d910daa234c62d86670df90db60d280471c6a0c641828b7918b50b364858a9a80cb01945f387670349076e45283a306d2202a0d2c90b149503be08a8d6480db143c341406586da03bc18c80471c6a2edc5d383051b220dd4032806d1cee39d42ce848d037a354c26a8587053e096c3728e0281df0db4015890b01de069454c89cf1326066c0a78436834b2654015814f03b639dc0d241db8056053c61a837f132a0eac011807b0c9619f40d28db5082a06f438a87130e2e173c2fe860118062a6a0d2c02304962b4c03d86450d6a142c1a784031599053e1988511034a10842d38447059a0ba2077c36d12162b1c28a848d1d0e03bc1d5802b132a076c6da84150e161c34384814f186a1c3c2fe85cf9b8a286a0edc24b0a2a123474380ef075600ac28a814f186a123474380ef0046285c461837503b630b425d830d0b3a27ac5c98a9102a21d0c2fe8ad283b7145401582df19b2010c11681db0b9e2df427348c3804600ac6ca82e9088e) (ReplayFast.packedGroup 6 0x308221dc53708910e5e16d8339072a1a32138ce351cc20e5c13844398882362a0c4c32f09b60c2a022cb7d031201121fcc3fb1af10fce5548ae515ae14241f983e887db01c449a831507d90fce56b80711e1a2b321f6c0711c3a265a1f4c1a903361daa1efc0ff0da90f5666f88a0873f1424665438b8a12109c1b587b886df13cc24381cf06861a7462a846309950db66d88e8486bf39841388e348663111c25d432b96f6174c2bf832e864b122c0ea8b070cea1332183c06d060d0c462e3832e81ab123c22d403781aa00dc18886010be223c2188c03701aa23342f488c8860f13d42868aa483c30784687417f860e05fc3e785e90fa50c1e3df87bb0bce1ee208bceb3022d0c0619d85ae85ff110c43b42fd9a5a0052121c24309490bee13d861885a7153451942d180e6134428b84d9142a0272159ceb51cb10a4614882b2859b01d465942af89f2352a156c32909590a4e00a8c90851b15341af427185be3ac2137cbe91bc9099e1188e7881270d0c049424b9b4e0fca121cbe71e4109066058131114d08fe30185ed0f4d08ee29a85390b6908963d687af08ca1eaa10fc0b5026507ee3c2877b0f0d077e4d4897e80a335f402841db8f463b7475386010fad06964bb815113f9065e3d88405156106163ce87b90bde1efa0bfc5fd0bda1f5a0b8c2270ad5057e1358a96829f1e843cc82690fa1050e39b877704ce1de2094c0db0031045e374863704b503b64168827105609a441440cf8ede211c3b64083854e2c9203fc04f158a019e76e87d880cb01943ea88be80cb0194139826d1179019645882691165016e3448db908fa11cc3e1405190ca078c272404f8f1e1e5413482730f1900e65628977022a29b201bc0d511be23742f588c0802f1abc00b847d1085005e42584731089005652a8015002e04a401b8015002e0194485803900a224ac48e819b0a1e013c47e8df11a02049433c843d030a2412028c0651216005400b8037007206a40cf8a350a1e057c680404f802a005c03280370a8d00e60398db501da0fe4516890f003e067c52789b5062a226201bc015002e04a40278015002e019401b81a9033600e2027c015002e019402780371241013e00a80170252019400a8017006e06a40cf8039802a01cc59a848d002e00dc057839b073a36d40178cd905de0cc41bd8cb3191e0edc60a81db0976113c74180131b062bec1f5838d16b605c411582d309d100de0398b351b6a123428a81b91db63894640844f1e35005e00a80170376021a00bc037002e00e401b801500e6242c246804f105e0cbc1cf805b00ce2a744e98cd900a22d7a033c015009e016c01b890b00ce0c5403f4067802a242c03280370072013c039882f00b600bc00f8067091a0cbc1cf89c319b2066418a82ad1852367c4eb872102fd01fe7188a3480cf272c1928a9680b71234039832f105e14540dc8196809f00e401b801500ca242c55c81a5009d01461868e30809f013c54e808313a5013e04381a9009e014402d803500cd016e25a807f1385014612589d5153e067c01a850f1bed013e00f8c291b3e2d7c1b8830d009e393459386b7033e044c31e8893135d013e4ea8e31153d00e600a802f007200dc0398065063e14ba01cc03700ca242c4878015006e01944858a4d190e28fc1fc8a35033202bc03981a9007228b45b28c47010e1d6c38e80cf1b3e1d741b2821f074615e4316403988160aac18a850f178500de00a8039006e0694032802f00e614bc1868913035224b4490819b0a1e1dac15682cc807301940d281a9006e24840cd850f0ed614444a684250ec900de08b801500e62cd40d2804f00a20e7c032848d005e38b4297817f0352367c31a82af07063c642a98039101605ec0cf880b0a2212dc0a9830d00e62cd4057839f003e123424c80370286078c02d83f709d2314c17f80a70655016e275815309aa0c2c019805b0c7e18f433e86b706a204ec0fd875b0ede08fc3b6413b955e1024553403985fa0bec1f480db116e13a201bc4eb079e007c0398b3509320fec1f183df06a21ad435b86650c7a016c02f8893006600dc01c817d0616053c11d84d717860a34112865d02762134428823f109d050e0a185d107ed045e00a8073166a06940278051073e20bc032848d0c4202bc66c8c3f111606a422781df1d0613ac28884b7002605e478b8d8307d20f7c27481c703c6089c14b821d033e076c2f28117158a2abc40881f704e223420edc2d50eb61dbc3ae87650bf609a45624197924e090a028c065034a00540288511032e067c0398b350b8e06a4057842507fe221443581db074637cc25a885683b714dc111886704da29020cbc0510a22005478b83ff084a01cc59a84eb00ca06940d4802f032e00cc18a8deb1a11065e2e384c503b615bc2bf8585032e0d441868d91060e0c1421c8300832f1adc31e819f1a1222e44358887110a220c01b803904820a4c2ef8562829f2a5c10a89ac80a3019400a81a5009e00bc0a7848d00e62cd43608447035209bc028878905fe19b4738414f891a01940d28015035201cc59a87c5009e053c223802f0f8a01cc13780510f120bfc7388d370afe15e40cb426f83b615fc2bc8865032f13940f18227052e15ac311842507fe1784557819900da2202027c065034a00540398b35009a06a4246802f04de369c74d8e2d073e))))) (q (q (q (ReplayFast.packedGroup 6 0x45405c41a38b0616120acc07505b104561a28349097e04540d184bf069210942058345069212fc1ff8159022a03dc26283a50811109608a8a2c8813013446c86cf03ae165c096873f0e4a10b41f28d6b084a33720acc345069212fc08a81a3069212fc1ff811500ea0564204840b15162a3c2ab832916fd05661a484bf07fe045403a8335074a115454589a30036150c0ac4455836e0c3c2b4855706e20de41c98cf51a7239f479884eb0b120c340c98dc08347068c36d897e848311540a6822d086e006438d8240884b2d3c18543ff869212fc08a83a5009a01d426286cf033b115420a40a3809a395436780750062028c00c841501be067208acda7140a08ac1d284c511b20cb41c6853d0a761b3c1f58075022a12646ac432d809a01d42644115898a369c502804d027e1b3c11583350e360e341f585370a7614f42ed852d14c60e946d38a05009a236408a822904560b0c03a8345065e357c7398dfb065a0c341718cdd07fe10942b28a4903b627f2296cda7098a0134502822b071a14f429b86cf07d61c6c1d288d9045201d41a289a3065e357c7398dfb065a0b8c66e83ff084a15943db87bb08be1ed208ac2290456013403a811509930c2c16ccd5f09b6206a0a1c26b096203b208ac0310a5902e605c834503461b3c09a81430229067616c830a8287013426283a5068a369c502813f0592096c2648abf1032050c099819c899313c46e786bb0d661b8435589ef070a058a0a1cda7157e20640a14115948216d44bf40b9822a02e43678b05026a0e9408486b50d7a19143308b47145a25642058b1888ab08c406f82418616115441f881a81730e9408a86330262131426486cf053e173c05c83e9145a0cd469a8974817301d4026803100320e9431981310ad202e452088d9048207fc39b45cf809a01d416c830b07d60f942ab873f081628c22abc30f0ad2300469b44c9874a18cc098834506d6155a10fc031187210cc6828e9d0195071611582291ce50456026813f04b6281416483a5022a15440998a41033b1cf439d826504d21ce208ac4c5033a290408a896e833b28141d283451482050e078804d027e096c16482290456369c01886cf009a01d40a1819d1ce600620cec21f06ce067402781c5097230e20a1c73b028605dc39e81c5084a09a43a284b10b32229419744bf8c9e26da21fc3790d210d2621f869b069110fe1a283490b9e05bc4ca84bf087e132432d44bf869205bc2e789950bc21b4c5a0802f010a040476584be8bc313c424383450d5912fe52784f1066a0ff447984be8b9f1a6c2e745c781ce171a15dc6f50575173e0b7899518e229422e6ccb516bd0d26038864f13a10ad6638899480cb173403282b50b9e34a41a48075151a178469986470c7a1934085840b15d62b9c18a8d35174a0dc445c80e70ad23a022f0cd330c8a1ad418a8e2e8b9f113c15ac5cd026e17340ee8345002a019403a83a5056a116c37883d701360c7c6148e7116fa313c24984e309d20cbc28c8a1487db039c50b42b58b9a01942e78a2d1a66191435a82b480cb019453243db91b2075c3678da7009a01d40178b65188e10dc00c80db06ce0c2c5a78d9e869326946388a7082c70ccc1fe83da80cb0fb46948345002a268c3788d13068a005403a83a5010e22345b28c4715820a7c2dc8a6f0de2058c0b28101062a0d1400a833307fa0e541a4806514e63a9461e45b98af228bc2dc8d9e87db344c09b85cf00ee2f1432286b5062a39341f645cf80e204dc1a285ce8b9b17842e685e51b1a26922f2c5df0b5e0d1400a85e11a82268a2e6c5e10b9a23844aa45e198e234a453145df868a174600a8a628b9f005456745cd93c60d1400a89e0837306e466d8089005a04ba2e3cb050a97190445c417d872a1a2a0b7c33502b713dc42441599a6a05bc69986490cbe192c33986690216006c24581b11cde071c376813502b637b40ac80550c62152c0be45b5890e13c45d843478b26306c1a38bb28b5f0cdc58545858b0a0cba2cece9f00f516063378b23134900960cd8441004a06c472781808adf33bc2c045638226351435a864511b6262225fc3fd072a12fa030c19b042a01840fb455382a231ca2a6c6591dc10a261448d108a8f0ccc573452d8e360e3400c853d02f51456144807a8a2314b400a852a85130a2432545099baa1b9a182c6d30b7509c652a827109e90afe03889d0856f0afc15b823282530c1465381288a0b01c456544f580e2292a227c07115a10c6618c8e351cc2111c227838288a7378c2298f1905dd10e60e7848b18ee31ac328843889b30884143407d95b201f2072c0e5146d13562028a7889a303dc39484cd94f224840738a0c89972c2c49044ad80e22a6a1b7c4ed1b910a26370836e81f7070407d828888730004594439f8a0610e2072c39f01ca29541f9c071159d0fa618a8940873f3c3452a850f07d10e2e1fe8ade81cb29541f984d1095a0e7c1c580e517ce28b40388405099503965f38a2d0a12373420280e487172954266838a89a309c425644cd906a0e7a265cc3713a112fe5af8d9f06e20c345fd44ad873e29ec52a83f3095a0ccc2208db6895b34a42284485833611040c0445b80e226521cfc39f14a911461fe893c872333241c8444f808e3c0a002c39509122e8c0028ed688931f043e7845f0f8d110e0158e711e32) (ReplayFast.packedGroup 6 0x35aa089c8e1014d03be1a28137063e1bfc004809b026e141417482eb06f60dd45be8bef01dd03ee0a88c2681e302340538345002a23844f08345002a0fa44b940a7814e0232077cd5d0de2077403a832f057213a428c8970814f0d1400a8d291345023604680a708b503a60388a16814f01c40b78ad0814b13dc074408d81f6001c0b18d2902fe046c08980a7014a05bc2a3808d01de0bfa046c34500ea023409a8dfb05ce0624057cb4f01471bb411885c0811b0dec1ba8d2f19260cbc22283b107720edc0468185014612ec11180af06563914104807e814f006c0268075068a281446c822b059203c40e280a7027e0624186816f178a192c3348547026a2a44077832b102608fc3648a28831337ec5a882e68227006c0c483e90225062619a8af28227044c548411b82fe268c08d807502fe064c05281891349064e1fd81df0b4e147c07a836c83130c544bf896109ee039c07441858b4e147c07a83cb079a3b9c1cd8a7681eb0dec1ba8d2f1926111407a40a5809a01d4018837d15ee049c22384451926029400c82d9043d046e08d89a4827f06dc2d881210905029e026807506ea029c1c6801905c2366a08dca050592013409f811b07f613dc4d08403033e269c28f85770ed5046e46c81c7062a13dc1a886b50cde32da078c03106fa2bdc08d80f106ee0f3466c417f82fe05ec0c24135861a04d20c2caeb030a06243668a22831301d41cc832f1df22bda0c2cda702de2a4a0bfc9a302f701d41cc832f1a5e123c1cc804d00ea236436784db06160e1c1f28c930b5a0f120bcc399070e0f9435283c50b42331457b812a82c7267c0b78ae0827731ec45c40fb800e04ec0b1817913ba278c18a801b066a27845488b9301de03ea0bccd8d0275058e09d81630b5e04ea0b1c6db13c504ee4aa864f134904d600d8b92822713dc57540fb89ee142c4f4408d8b6206dc2f1842b011903be1fd851f035e03d469782f881473264260408d993a0f22032c90d1c41001e032892100ca12b40328007011a0d1400a831501f6102c05184cd15561404074c54b06a1028e04683450146005438f40b5805e030c05a8d9f08660062072c17b08661762051c0fb0816023418a8345002a01341d288d90d9e026c09a80a3198203bc08980a9087e0864072898906960d4400d86fb064213ac184858902760c2c26f8163155e10b40744163887e0b0406d8626827713ac13183cf162e0fbc3c887bf052203a43ce82c1155d03961d286b50c8a25a437d8b4681470d1400a80a30d661aac09d83850616135c072413b82c62aa207dc08d068a005441a8da701f5044e18a8a97106e044c35a89890276140451d413b968e1924361801b069a0d1c55541138c8a20dc1fe40fb811a0d1400a80a30d6a19145e2898881d317740bf8b610309028e1ff8dcf1551023605181c9011a102c18a83510d6a2e2c4118a3a81b71b3c46c804d00ea0f8c58b81888147036c04680a3062a03a45568a2d0b8e27b2074c345081601d41d28123087e15a42ab8a970f660dc4194839301d20ea436186b9022603ec0d4842d06a213ac25d8613002d044e03a830f0ad234dc017804d016e00640bc8d7481f720f40d4835108e62052074c10d1459036e1a2808d0146102c02683a50d9e03bc21f80e9039214a43dc8b1701b503be096859701ee133439240e98d9e013403a855707d6036e762830a818300bc026807501b61154059832f045a03043e28df881b7013403a82410dd9030638d84370031028e04680a28167337c026807503ca08a40c8842481470d141d281970146109c07b84cd0e5d0236046802f1b4e04f2046c3a5018203bc18a80db022601347618345093214a428080b3155e16343cd808c81670464018807508360b1c15480f101d203ec2d2859b16aa19fc3148e1b0166070414140fb858e106c08c80fb0c4d036e54b898901b62ab2077c499068a14a407240db80360dba060ca3b074a036c18a80ef0182044e5568b050d6a19141fe89ff13d903060268075061e3b0c1d28345087e15a42ab87b306e20ca41c9867f018216242d4813b00da064c1a840c1823212ec2958dcb08360a1c06082a881df2a5c089883701b60c5403a843f0ad2155c3d9837106520e4c0de84bd098213ac2c483ad0d8a1b0c32686b9168e37044c640db81de01d41d28345062a128446c8cdf065a036c1c685370a7614f41b4867f1abe0cbc6fd81a909520adc08083fd0c8a1ad47268b05156912a62d484a9190a0b8e34b83d8856f337c15b8229045a2e1c26c856b05c6372c1ec42b799be079415b822709b103be54b83150942151407744a1806204f222ac031091e136c185871b19e2006209ec04d00ea23643678e55027a35d47628229084b0c2c38d8b868227044c50884f70849044e08983fd0c8a2ab435a8b04884b2574740884887fb2d1c4c440ef95520ccc1fe856312ba006c077400780ca10944e384550a02001c22ac345002a2aaa003c315000d102e2058a78884b01944e380650813193c51e43ff868a13ac07243498dde2ab2032c06512210b6602681c4853f164c22084a0833b19bc583414f927e243447d40b987fa24fa032c3a500ca0d2425f80750172021c0178c71036a23643678085040207fc14f85b9033a13c40a78a40833b2b0427b814e822b1b3c0268075033902e603284bf0692)) (q (ReplayFast.packedGroup 6 0x7454e417f954e2cac4ee40b398e22b2c0598ade82f3056c0bc80b9098a2d94094817b089a29320bdce5f063a378c3d54179933e02e605c8a2c82df0c4c48d41638ba601fa074c07311ce00bc5848317173a1574653837501c20e346a884a711dd02e65b480b901d2255426288f7131231142c0865081d32fac0ad40b982b63b7c78a8995083e02e429080e906b9056e0038ad5000e2a145b480e480e307dc0388678827f3bec1d3412980e6009c023831b025104f62918be08277239c584802f173a04d678c83de823700bc6c78c46822b18bc252831d077e1afa07cc00715a903c60038aa081df267c6388a3881d30c7447b89550416067435040e5800e2662059c0b3062624f206cc31d088502e64d1888f12a902ce4478161120101c63328484800f0d140388015000e3c3427a40a7808202640a38b5317e63bf40f24097836e16c4031837f027e0dec04b40a3992e088c1bd8d94813f3ca454d4097858604847448b95030e2e5c11040818cd62c1a038c071000e018c1a28271000d01c604b8081057e01c404f8081112a0d1400382b504e1027e040844f01020fcc0388081013e1aa458389b4813f01c404089d100e2020458e8994812f113c040c35f000f001c488406d83962f9458d40079a52001a02fc0ff0706125c1b2832e800f01c402f80071261017e00383f3000e02e40534007810201b402f8345002a250c00388ff09fa0cdc63c861f1bde112c0198c5d1b2d01b6036808180be2502036c06d068a005400381eb005e013403a8c4711b2395404380b30bfe02046cf406d80be250404b806d02f60d1400a804d000e07ac04f815b0b6201340908b53002a013466f811b061620ec1c6409f812e05ec1a28015009a001c0f5815b012e01b4026809f026a37ea04fc345002a0c3465f80ef013e0362036c17b00ea00c4078806c812f028c04b80ef11ee353c32286b5069e0ccc49f40a3868a005407788d9038e027c07480e5014503a61a2801511b2071c04f8075061e03bc21f8f3101cb0c34003819b1d41028e6fd8b510145036647b8aff13e9028e1738f191abd027e0778007066a2ed447c401d8342007202fc09f00be001c0cc850f12be278204fc315068a0054003805f0a1e001c1658a7c80bf027c051805f15ea001a02fc09f000e017c05181eb068a20d40cc81a901d2109c3b2405f8146369c04f800703d60fa40cc850f01b21adc31e805f0e3e35aa06ccead151503060f581c1033206a442e40af83d607040cc88ce8147027c00388d9038e143c5a489a2813f045407c800703d60d1400a813d009a01d406080af06161c6c0518d2f06ea0cbc1c683eb19be027a051c02f009a01d400c8d9f0276028c21940af824a04f4017804d00ea334400c80af1b3e34bc06c832e815f2d4405740c1800e07ac0d48199068a005409e842706d6030407280f70fd2036e06d8a2481cb0d1400a802f03d604f44c7830d009a01d46cb86bb0dc2058c185871b003203940e28231045a062c6d5416389fa3a32060c0c1027b00bc09e415b8132236472a8e4882770bbc6798018826b01d40788345000e07ac46c811b802a136c6af8b51032214d414981e5053a06f411382970b62048426c4115868a0054532800701f223640cc8075038e021c27e83350bfe2e247504113834233e207cc0b9068a001c46c81c7002a03bc5a489a481df143c00340e987162b9200ec01d01f1038e0f5819903521daa06dc0e7151902060268075010223643678d751caa05141b382290af502e66588006814f01c41a2801515a1025e05c8096814b337c20a408d83b2356a036c04d0d9e105406f858718a5001e0468921011a001c1a280151a522aaa003c0e901c60234003802f179203bc03681a915563c0409280a7099a03dc5568a97062a067c05287e709aa0854507406d81de00bc5e483450a622aac7808125055a2a5c05384cd01ee104c295806d05aa3acc06d40ef955a00bc1a28499039214a40d48bc9148a133407b819f0fdd03a6077808d01c6001c07484ac81eb01d41cc8c6909ba25aa074c345002a2aac4c48345002a2f1432586450dae1ad407483ff11520c8c30540e9802a070403a839911b203a426e896b09a10366420822b045e03641ea40ef811a03ba078ce29174103be556833502b62622074c04d00ea0e6419788d909b60c2c1be8af7078e10c40bc86ce81c702340718007068a03a400a8a7a81d310244e340e3811a038c0748953068a0c5400a8e1d139103a61a280151556262419b84ca81c702344e3808d0691001e0468007154d036e3f987f704ca1fd2046c08d1221025e2288946811b025c04640b59722023a04bcd290bbd02360468007012e021c0da850516d22d8c0538b6301d228b4073807101ee1cac10a8ab8814f088c1bd823c812f023404b800711b2021c63881fd014e2da45b180f71a5235ac0cf8726814f311c46c808704021b3c13a81ff036a31c40eb804d00e60f6c2dc811507ae02a421f80b501b62b7c28087b90f321f4440f87a10f262a042a44097811a001c053809701c60c545b1802f178e01cc4f089c119d626f4052840f080a27944ef851f01ea3482071c64f14c9025e071864f012d038e6388af0814f029c6a089e2814f0c5471e86b517161104769408d800e023405380f101de044c1a2801515be04ec0cf863101c6) (q (ReplayFast.packedGroup 6 0xccc515851b06060d6c592816d1196299a06cc21f0122126424480d91312072c62586731682195c33b800f11ee06647188c2b03ee0c341a084eb068e2682007cefb001d03660f583331dda2f8c17c89a1132a269c16d844102e1024610f896f0932045c0da80d90122007c1b081b501220a7c01a849919fe0dac1568a9b099a163418b8b75057d0a7e00f8aa70f960664565835505c9024649e891b124202443798369127d036638f80d8836b126451580bd0572021c0da8a41053e0cd467f8aca853f24f414f890886c30664718858b05c9045e24c8a7b005e022c28d80bd06c2311c72c835b022e290411188e502960f043a9874b04da1d221b5c441033e1b1c3de4369928a35fc18680c90f050d5621e88e680b328345548a7900b224821a8c2db067a15ba1a7c12f10090c1627f8cef0b1a0c121a6c33d007e3282085c10b14590d2e0cd874682e330c40b8434988020f720aecaab15162b940ae8aec85f3262470a899e82bb039c09c8e4b0caa057217bc2f7173d05c6369817081af0be406b434788320d521a2c4bb067706bc24685c30abe2c9217ec0151bd206bc6ab8be11e5a01cc2468310850f0bf42d181af091a181c2b5828710ca2f3219bce45169a367a0c7c18f1c8d0be6013862f05f205ac6b343358b260ab2199c51b1e59003e015831d17d636247838c211702003c40d43319c8a2d346bd432d8056253c09a8c8a86072dac612405d8882067c02e42e58302393c62541e3891a01cc197802f035e0c5c5ce83550a5e014418a40c98a2e172420b80c8831f239c18b8e710aba00bc0398383026a0d941728302831b192c3398c4a82e3163427f849c824b0c940984051802a1234039832f035e04943e280bd005a0144799889d103a30fc0c7818d16f901462468015035e049421480b900e60cbc05e83171e2236441bc83a3113a166468381e302e20144311418f89c2138c3c4889d031e062c40e8018865306bc24683e307ce0cbc5c18d06864b06bc246825f050212ea191c48d00e60cbc0d78399062a38b46cf431586ca0c52190c48d00e60cbc1da820881db03b4562431f96060cba0d3c4a5063a28ac0d38c8a862b36a419883828617397c252844707050bfe16a804e85f30c6c62c405f9e32017a0a4c2d517f2052428b85c9082e35fc1fb83f506d2386462142e5899e0cba048c1cb02720d040488e510ca10afe0398f13057d0b6601a819916222312165c4410f790afe01788e7173a10ec2ae8c4f0f8a2fc215cc02f11ce2dc45ce42b7892a124c46a42af817a0aba064c0c917b20ca4353854d07e90ad605e83d680d33be46cf40478c5e00b4039831b008e01a2070c02f00e6239c18b8b9d1612329c1bc80e10f660e3205ac523148500061a181d50d26000405a417985ca3c6456d8afd08e104d618b8b9d026a0baa037c17900de1da470284690ed9088e64b82230ac2367a157cd7101b1047608e8d6c855b110400f819f1d250aa603985b881c7014c071429d80a6133214bc34306490a4e1948f1a85233cbc00a42678452099a143c6cb002902ee05d801484bf2cbc00a423d96e60052104cea90029075e5898014835f144c00a407f8c4a01fa0b1c3430d61046e1868db2822b15e42d940e98a3a3b3a05cc447070230e2051c0b90a2a075a049c41f06b9000e00e80030125020615581f280e3007c01a81991919000e00189b680c30cec157400381021314017800300c201c40748f010146073c27c8da5125a24c4155887a814724840b48a9a80e306a4262800703ce08f43ab40618006131403080e9014601c40cd8941159e007c5a240a3955624840b08a9a80c306a426280070a521dac2768192800729ec08a802f14f63c041a1822f01e22d8c0e784f90336065c6fa810500060182040cc710102028c05888ff13c2046c0b089d0814713140b180b08103028c040811b14c606bc0b08a4a835f1b74498408183262d8c0178361045e2c1c3388b0108821ef404081ae8147087c013836114822d8c5a1862f063a129472f80a3047e0f0c431835d04be0824027416396c6009c5a183610c5e3bc418e84a51cbe028c11f83c310c60d7412f852304122d340b140938126267a13ac51d18390996465889f158909060e786e719a63c3a049c0e5003a024c4aa824111ee268401a819f003e392c44c8653061a18f45d08ced1189090e2918e5c8483090418b8db2848323dc0b489948127024c794898880e3066c27c8071000223aa038c19b039e13e4038409392aa039400e834303aa024c4ca8de51cce112c2758de6812700fc36e89a31dd2268409c8092847f39c41df8c46800f001c33d423d800e2712117c00715750886003899a843f001c52a41df800e26720ebc007127107260038aa2838b001c50e41af800e241a0cec0071275065e00389f28327001c52c4191800e296a0c4c00714ad06160038a5c82ff001c563415b800e2a62094c007159103be00389368173001c48f40b3800e276a058c00713b1007605c801d150d01a60348ca70161007605c80b313ba00746d28912803b007405c899f16ca0c3407785cc8167007405c815b133e2d9405989dd09f213145b28129004e12941218453006623ac0bcc30d032a1204236806f1c0a1f22059c0b902b603bc06c401d8172056c0bc899f16ca131409d8b65016605fc4998a1913a6) (ReplayFast.packedGroup 6 0x1ac01986d88003000401584c51cbe36b466a8a16806f00dc022829114c901be2e28f3280af2a2c0078a8c808b298c021c00f14c900de21c8a368043003c7978aaa801728940078a22800b22544888a65012201f424681af00de292c18982dc8003015c377800100ae00d4010813f0085000601b8001062e36cc010804300ae039c0548045000a03dc005807b833e06a4393400b800200840548037062e010c081800500ee02d45848331026a0e1c1c480091042002c03d808f1af63c6457e80d9825a11d2047c863085e2d3c662822d0baa04b42ba400b96120e1c18b813500120e24410800b0a421ecc0bc8d7a80f72bbc3c08aec80af00840228943006e000418b804300ae32bc49f4057804201144a180371b66377449e4021808a244401a8005006e0114000831700ae003c01080a9033e01ec6c38a8b15be2314609811e80f7000401b806f862e075a02bc00f1d9a36cc02b81d702ba2502022c001006e02a4645831b008a09bc71a8319047a0d8c20881a6808b011401b8001063636cc00083a7006d011644a8043000200dc6458385063602a45708ce915ce0e1c185826e8087001444a8a8c80030014000806f151a00140008a83008a0c4c0078a8b033e010a037c6ef008b0014000891b008a397c01b4045800200dc002808f0aa629e45158a8d063a12940158045089a05ec03782ed0f921e0423d8a8b0a4201ea047c001000a2a0a000c037000a02a4000808f01b200cc01f8783159a24c409c8e5f005601140358bfd05da1d343a784690ea1036636c81628003044401b811b18fa00dc088810f1de210441cc816301520004477830d01b1000601b852100022502088c037021e02a4088808f02e214846c4893c82e30d6418e893c811f058c1a1803502e2331c047417183aa058a088c163149600840884163821e292c01b8a65145624441898972827f307c573411199c2047a087ca371496040c639403780fa22540c84005806e0014074c19100fb003c2e8400581d2298c03e80051c760004532400581d20014555800f0f022ab2002c0e914c6003c0108005006a238c53240e980fa03a45ef8a3681d301f40748643161a001462281d714c903a60a88b470009028e55681af1555025e24384ed067d024e18b8a9a80fb0c344b98004808706bc2468832806f1bbc002c03712220c740028359006d001601b8911000a010c0748e010a423764797835f1cbe12946f184b31c4e3ca40ce8a9b155e16fc22682f30f9a1f242fb8eb90f3d01ee11287cf08d21f1a021c03712220014797831d01d22bbc1af8ad1007e0cf425283711df62b9c0218aad0a42024c1ae83f915c1010e0e5819b102d00de0778005002a06440028271006e00541af809702e100de00a835f02fe058c1178271042a02a41d5801506be05fc2268037061a2cb435086650d9100de0158043185a089c22380450ad622ec23d88b4800b0084002807b098a028c03e80ef006e0614088822f09da043c321869f090e1314784843d185a0d7c1868b2d02fd04462628171059e048421089f704ee1bdc15085ab02e638141ce80fb9a7a189201bc487098a1774277858f045e0b0c07d840701f2048408883bd0c2a05cc0f48525006d04462c7822f09de04845ca81890b7e0a5a07dc4ef090e365421e80fa80fb00140c9407b800a064c002800f032100160c1800f00f600144a1831d1df6129409f8ae706e2389c5688bed15c204441ca87a9167a0f4c03e418392820c740da407b94c6001403d82891242060c447878283072fb40c6407b863a06ca002c30d0306001403d8a630367121c0548d891cbe10f404984eb01f70544391407b80f628ac575407b9cbe10f403d809309d603ea03dc00f027e2b4477d8ae700422b84088839506a100160c1830d00422fb40d981b5001e2b84556807b1df6190c0028ae6836b2fb456f8efb094a0d5c572837107f106ce186818317da06cc56f8aab065a142456741b3804206cc553819d02220cb41ca8351153506ce455869c833b3bec5544183861a2fb4186818d030625041448920831b24f476a81831282121c4a284ef080d060e4a0800f128505c66ee80f8814709c4051819c822f04440cb4065838e33943388b010595015e08b800f0ba228ac02b8ca51482383c4888b470c862c340328a6080af003c5728941151600d400d8ca90ca618f40cf8b3700ae0c345d08d86822f0244638896e8123003c531403d868204e41a48e4a801f126401e8117012205c40078d4f0c9619a43398c4b030500f604880770932045c0e0803d1a9e192c0d486690eaa066c0c1c2cb124100f60488117093205c4244826f1cbe10f40118d4f0c62192c32186d70cd219cc0f68b0d0946060c0d881b314f22a6c2b9826d0472074c0e8833d04b200f4347417181e206346a74117855207dc1218091022e3bb41998be3053e06d208bc091055207dc1218d4f0c9619a41658489123605c408b42a983ee0aa2121c091053e07dc15480910912353c2208d190c8618c427f869f08fe119c4a28d770f06090a154c09101de0a7e5e2864b0cd20b2a0fbca2b043d06d649e8931127e251416d833d072a0c120bec37905d105c6244893d06d237f42c684ff1759045e49e893f1bfa05f432140d992120bdc49840918932024410f80d900e600bc4bd808517c62da441a82a9066e)))) (q (q (ReplayFast.packedGroup 6 0x186097816d009d01660178e5b14810146001851d0dbe09d45f0803d005e021c0428c7100e60144729809903ca3af400882271b320a9409780b9043a15ac065862306f212c418f405199be025420a403d805e000c5e58bdb05220c7401e4047854a2c92022c0a516a5010e73481b880830a9404e403f941628244768a00806b0874065400f89f601240a68874800b000c12583a280070014007800301520c8a002c041007e000c054800502a600d40218c9702a6052c0548045020a085440380470fba053a023c15301ed010e0028153006a010400780030152097c010804502a6052c082821511ca201a01ac041001e000c0548321025d0016007848d035e001425d82fd14590016002800f00e6123417a832e800b000c054803501fe001201ac00f00e612341978c17000b003c0028035005e2e7404f80708083003c00180a90646003c0d781bb1aa6167c246891500e60cbc60b800f0376097c6268005006a01cc0178b9d067500fe002829100d500860d7848d037603ac64b84ba800700fc0078073091a00846a88002807f0104010c03f0041010600781af000a00d47968073074a31c41918123017205240d7848d1b7a0c3c716853f097608ec14384171a7500fe002806b007e01b41e7815300a2082201fc1af000a00d405580811c8e027a01ac01500b1003e035800598e200d400784c503ce001201ac00f007e00d418b807c807f010401a803f098a079c6238b5f0d7e06a425a816d1cd5010601a84c5008e01f201fc1bb006a131401f8047001e010402182ab039a2c8c5a0867709f207d2020c035098a011c030804080fb018403e404380c2010a01fc00f007e2c8c5a08677039a06640f9807103760aac02240ab96ca01c2048c5791135023e72286971979022e2458e38800300044db4081800226aa03ec00113a101c600089c080db00044d8406b8002278a02cc0010165011600089cc808700044e54041800226fa01fc00111fd00f6020806305462fcc0354037860e005428684ff039100d600080b08053004400480c48047026c0a0841b1aba0aea010c00113bd003e00089c6800b07343b9400393ba00060028a5f000a000404580030086003a00ec0eb04d5003e00e800f000a022c000800314c900760078021006e0c84623400f8046008401b800f000a0004045893d1ae230347978aa703ce072c55e8ae1164600743398b4102a60aac32b86770f1607e45ee82d509d61b7c56e4023804200dc00780050116008c0a98029091a06bc0f18acb0dc60c4c72140298052008c0108037000a00d40e78071188a039c32b867d00da287c0918abc806b00dc0108c71000a2a9a014c00515c1008e002802300522b8401b800f16ca03a40104029800a2a1a011c08b000a000400e4021800a00040458adf0122000c575400f800a03e403e8191000a022c00080028017121c2768300800b02045328037000a087c03983a5012212340d78123001620bc00780231c5a0c346cf84bb01923182007c037043e02441d2802902a6022c0f18a4a801700dc039821f012212341978393035e022c0148153000a0e9402887c5047a0c5c79985bd001e00f40058acc801f02441488910801702440d7821f091a00a40a98037000a02f40458051047a0c34472834d0896138c0e38c950cee01cc19783a50f8a0c5c79985bd0726048c01e8abf00da2aa2002c0810052054c10f8037074a001407b8021001e00fc15c800b1282361c5678035003e0b6c19e80ab1556146c71d8731061a345c651403f806e0084017821f000a00a40a98073074a022c2468323035e31c419781a9062a39c45ce8d9f061a0cec02c8c4d11ca052c0cd803f069d008601480050102250c51280e700420b6455640218052054c01b808f043d001601b821f074a0abc01b8081043e317c02280d70052008405a8ad1000a2b0a05ac21f074a0a446c4404583760112010c0211559023e1d282b481033ca40148153006e087c1d282b5146d01b60cc808080af14ec1d080570c1e0fc202bc3a11a9900fe0868107142500a610f8037074a00a424c806d007e015c15a824114f100fe01b821f008600fc1868dd9090e00bc175843d1c3e1b4c71c8a60807f00dc01f8c2f0d422e2c0478593111a2902047c4ed1d5501b6014800f093200dc10f83a5011e015c54184ed11ce04ec21e806d0169023e01b800f043e0e945b2813b149500a601b821f074a023c01480e1159e015c5758b65031d0386014808f006e087c1d2808b01c22a340f18a8281c300dc10f83a516ca0384074c18f013d038609d8ad08053023c531803f05e200dc63880e1151a29e40d7848d0522246c0b7802881c300dc10f8a65013f2d9403982fd035e12341918be30689023e0478a63089a0bc41a1803718e2027c53c84f918e231e453c409f843e00dc638802f098a0e940458b6512f6114c04381e7146e13e40e78da5115a147425a84b71cbe22bc49685911289023e2628037043e0e940478c7101c22d9409d809e81c32a0c070813a808f011c06b40b596ca02f453c408f898a00dc10f83a5159e2a2c5b2813a806f00044b74029992a18e4793400583962c5432986a3007e0cf41558c3310f611fc3cb400180020012011c03102fa3cc2000c00101d200dc5158a648003087c00080291cbe10f418e8023160e19c45808181032a) (q (ReplayFast.packedGroup 6 0xd4c5b5808e80930184532804f00fa0122030ca630f020082024c0610a360122032c001009a1b3c46c841500ca037c57c402192de000c0108a6280cb01d45a7883f01620192010c001043e018c4888021000e01841b98097027a02944d0806b1349029610f8021134e025e000808d04ce02f408e813d188e021c19b8223014a08040fe81ff06b605ac04b40a58002018c488809d02ca0d6c27580a4812f095c5cd408d811a0002030c061000101f6000813700f9023e0478000804300844b740498002099c0ee86ff013a01245e9406980020dcc10f406582b20002011c7c518e90086000821f093200841ad82b500ca002404283b5077e31d4000802300d101960008063122201945a9408f96a6084404e80491019008610f80010a36018c488801f017a126424482b5145a0b2c3318b410362071c5a988d900660084073805d061a08fc1ab4089845632e2040c0750bb615f41d7407b85b62a1c5448339072a122424f82ca80f301ec03c87ed08e61fe203dc7ff0fde118c3fd407988ba119c3f5406b812e265202cc05910061fbc23587fe80b301643f684650fe10166233847d1001013e1b980008087117423788008083006c184403d841632ec35040278002065c0138961000a1044661803d12220104512804301ae3ba477c8a23033e23a2021c91102262832020c00100ea065c0138961000a39642088399000e145c1688bf5144e023c0ed82fb010d00f6000800700c602cc06840278002009c50680631222006c0038e0d032e01e432183730d3e01f450b820b1449009e0cb802701722442013c00100ea07ac0038077032e006c0d08027144600f4513850d0086285c5a28a25035e01046da81251c1a1d02021c00106e6065a013c00118fe140c5a48e95142d00160138c05000a038400380b9188e021c1eb891101ee04bc14081a900860664393876f00d616346b54027800e0ad40028007188e04bc0138911009e021c003802704f203dc48885270352010c06680e301b613cc6b540278002001c01380a6809f013c000800701020a54541404f882e014c0d48007010e03dc13c804303321d9439381570eb9010e02980f7099a01ea002c0750002001c01e805901aa098c097804305aa31940428089009e002400240e180020dcc56580b91222001c01d8a87143e2b7c073836a81af00041ad8205040e375c5a9402193f627e40b089f0800b0084002821a803b084c00e87190505007600e8a4081ab0004003805904c604bc0428089001212c425b809918ea0f8c1ad40cd8e621cb40f88726819301cc14240c5834225e205cc001063a00ac37c40b78002018c65540b5828a0e3a059c2b3000101d603a800081630ecc25d40ab80f62442052c4411a4e0b2a04fc7f908ca1ff204ac8cb0be62c92037c7c500de305a040c3171d7501f63d282670a3607741ad809d1c6e0f9c21a402386b60dcc1338dd300ea077437f809d0012008a039c1a304c101860ee809d026e146c03a800717c6020c03084e480e3099c2d481b716fe0b14771820f092206ac1298c4080db0b540988830808301d4003848d035e08241948e2b0d9e170a01bc48d01a9008e71b8c8f16fa0bba003c001043e092c0a0841b1b4e051463480070b960a945eb40078282394c634800703ca106c404821e800f344c0038015800620d2003c0f51a26001c00a824b008100566988049009a05045dc8bd500e5001e0388d31009a344c64f801501de01f40ad8313000e06a401181c1006e01b203ecc9f01de0054698804d00fa0884614843d0342140c434407d993e03bc698804d18fe05fa039c41b1a4901c6602824a808301c40c285d101e2141c2e880e501f21634020407181ca054408b81c4806f177401b851110b901b609481df019a2aba035cb3f151d0096244802480c3099c6ae851b03ba125424985d708ae139a028c48d017606bc03a8003067603ca009c0131a06097a022c231009213ea016c6d1005a02f46044041975e16ea01ec51d0dbd00d62ea81470081004e46b8c868023048420f8527161e0a8468582c7073a004407d81728023048430e817716ae381413b4005845213ea001c21f0022367c043802f010a016413180730006004c255851d065e0ee41b280ff000a04ba009c073005e021404380111b3e000c009805904c6088c632835b077e0182009c4b1096e0f0c18a832e800700446cf802f010a0164131807316c60de4001848d035e12ec2bc89eb0dbe0c7a001c02f000602140088d9f01860de405c8b6500b2098c0398c6506e631c401a80450026012c22c800f1d060a6429f8579009d00d60088d9f005e000c04280b7018602e45b28b5f06e6021c01e8c7100b2098c039803506b612dc28e82fe806b0c3c0d48353082e159468684bb091e15541ec40118006021c1b98c71007a06a402c826300e6111c25c84b500d62d9463280711bc628dc00886df05aa1594036401180e2000c0358b6500e6021c257832f096a0d641ad82df005e02141da8447007a31c402c8263085201140288011009602740078eef044e00d2038c05904c601cc0018c65010e12d4257832f06b612e41b98c71007a06a404d85c30abe2df41f0829b112e183451b806d833601b43ad82690edd01b6437887108ca21ca035c05904c6088c0398087095e0cbc25a835b005e02141da84b918ca) (ReplayFast.packedGroup 6 0x302010c12d002700340118423083a008461c80130382165c39b40218082008401882b68043000400680230846397c07b8041091a124c28b80171222008418b809b08ae00e45b78037053a35ac28184488073108c07b851712220f6403c8613007235aa010c00d0846397c07b841d122207040d48021021211c439982490c260a2a020c00118ea008c28b841d002e391c037401380020034009403f801a06a201cc00d0932070424d4037806e1ffc401845f0ff500de021809e806733b44bf40238002005c011835305d60b9c004803116a6134c63a83b101fe305a011c001001a01d400b8e5f006635ec61c82ef001206a404d8e55164a008c028841f03821cdc01b8535092615941d981fb1c1a269a01bcf3308ae0b8c7734023800201d40068e55164a008c799848d0382228c39b40238002124c01140338002005c0198539092a31d4149857f10ca0dcc22b4033802e00cc2148075191d00ce03a80010066009c01580171aba3914592800d03821cdc0fd81a4806701d400b8af706f20e041d18bf0805701d4048402780ea000400b8c87091a0d941d8831f0975005e0138411002e000c014c02d0009005e000800d004e105c0158e450822258c0038e5f1222005c018837907020bac18b8353005202fc0618125113606a40008145013600cc000825717de0784119403380ea001c2088131082e09e45f78e2b03f600fa014c353082e391402d800d0002051404d81ad16ce0a3c5f7802918ea0f8c04c4017801a105c0158e450822001c72f88a3025a06a423a8353002d00ae0068411000e397c4888d9f187204b42cb8032804f00340038e5f122200ac6cf8c39035203dc01b8007181e32f4095828104fe009c0cf87e510a602b442a402b80ea30145fb800100ea003401582e1000e397c7228039070201040018085010e0d6c3688115018637fc1688c6500fd010603a800d1cbe00ac18b80390702391400389110082015416a8061022a012401f81c1001a0d2c02c4049801a015400382d500c200ac18b8e5f1222012401f406184be06bc246827b0975012600681c100ea397c01c8381022a01047228371122201240cc805990ae21842fa885e80ab010472f802b062e0dc4003891100aa00fc4bf800d1cbe24444cf8989081a0ac402c4055922200fc0068007009201540858a2d081a0ac4603806d10620c945314055800e384402a4059834221b202acb470c8e18f45ff8aca8093003400386fb168e19243618aa7001a01d40038049081a338c6568393166a28ea024c00d14f101060068e5f035100fe006803d95a62abc63f89a68073001c0028037914604b40068911006706a40cf87348057003403a80071cbe2d7c17582e71afe06a40188e4517ee228c06c4021901e209402a87da803b000401580dc801b01a40198007004200740068c3b14c2190c000801d009202ec525808b14c900ce00e802100ee003405483a5025a00dc516401d800200340548049043e2ccc05d8063122200cc774841f003a00e401e80e701b62a240ba8a82807b01d4000821f04ce012405d80331dd22ccc20f801d08b2018c00680a901ee374c195802102a2148401e80370fbe1f843f184c7151900f60008039043e012459980330a42018c774841f003a099c05d8459001a02a407b8dd3004201dc1df83c1025601840db84c3041a2d3404a820300b100e60008049043e00cc7748b33083e00746e9800d0176018c4888a8f15a6335c5774033801a02a40108077006604b454380378002008400681510152018c48880e7016d00ce00080690092087c05d80631222001c09e8acb15ba2b8c0ba8ae0801b00cc006800714590036000800d003a00cc02480bb0042018c488803714822a0c5468e0f007900de000800d0092087c2908b330176018c01b8071085100de00080750092003400e821f04ce14847438037017606dc10780811ba600cc093803f140d0076000821f04ce01242908b3301760192006c001011a099c00682c917350036000808d04ce2e6c03a8001043e099c0248063011a01cc09e803904a22d74122800d036e0a0c14281010232162400e8a210002008410f804916660fec0318911072a010200ec21f009214846ab8a1e801b0124035848f0922007469b800c803b01d410f8049011a01cc09e85211aae008403b813300fa16dc00e406b800201d410f8049027a14846ab8c750f8a01ac006831100fb01d410f80490a42355c01080770aa204cc0468073027a0254076400d8002087c0248b330062003406581651cfd01ae0008075043e012463a852117be023c18a4039800201d40348049043e2f7c13380bb08b204f42908d57057a01ac63a854f0f8a01f401c808f85be085c69b407d8092087c290802100ee04cc2a886868073012410f8521057a084c09e8d57011a008403b8c390972025401c807d0002087c024813d017629d203ec0010042018c488803d14a501ae10f80490a42084c2478491095e248c03a8049043e0234039813d0a42355c010807702661544035856702862902035c21f0092148410984af002d00ce000802100c6244410f804f00d62d1c32586470ce618f40008049043e2f7c18680bb00c624443718b3715a200cc65f8cb680d701d40a98049043e2f7c01081011c1a156c70840498092087a030c0011caa00240ec806305d2))) (q (ReplayFast.packedGroup 6 0x384a006c00d053900060698000802b0034555400b801a06f2004c00d037d001e0068a9a800b001400a8001000a001c00c8911002e003c21e800906b22fb4275800b0036339c4ca89a113460e5c4cf401b801a002c002800906ae108c293835880170004004800f06b213ac00c8911002e10f41b981d7003626544b389a48013003400c8911002e262403a800f0032244400b801b000a001c18b830d087a002434c833b134e14344ca800b1349002600c8911002e00244d1401b801a0d2a004c00d0032244400b800903422622005cd430415002618b80191222005c4ca8019007e000400680050032244400b89890a06001c4d0831707221dac3b183530eca0f440058771134a2f8c0204005801a00740018009062e00644888a83151629ec016800500f5004e00080b50721002600680010032244400b800f06b2006c004802f00622d4c4bc80130352256c0e38e231bf625f41898879089a26140d780251305006e006801903520004011804d001e012c5be82e90aba0d5c1ac80191222005c0cf84a718ea0ec4013897d13020c4c43c844d130a06bc28b801b1306261c2c6887e804f00041ab800f0aba0d642538c7507620d94001886300520e8a011c001001e0ba42ae835706b202642538c7507c60ec400e80030f8a313a00ec0191222005c4bf401b80ea185c1de811480330c7400e4017802e31fc006801705e2006c53c801902ce2ab200cc075001a001c007843d17c60cec5578aab09fe167200bc01700320684010cccd001d00660068001155a024c6738a9a802f0034000801706e62a6a00bc001001a014c007843d034213e447a8373159e06a407184b50ea9004e00680c4802300344c4400f8002003400780230846105c00c8e5f0352004c1b9801107b2005c0108c3916da089c114808910e90086006891101ee0082011c001001a006400b8e5f0352004c1b98011001e24441ec83371c2e39145ab8f1716c2159434b82ef00f214cc004829d01322d4c0b2868104ba06f40af40198002003472f81a900260dcc008800f06a62d7c17582e700620064722846080332444211802a802f00040068e5f0352004c1b98011001e005c1a982e708c2186c72240178002003472f8911033206a400983730022003c1ec80171caa2d4c0f2822916da15b461c842301ee01e406d84f901c5005e000800d00260dcc00883d9001e002402582ef16da093c11381e503dd00460008ec908b2012c5a9400f80260d6c0078e5f06ae0c5c28e801700220004006851d0c1224440d481990eca1dc44488e171c8a2d5c5b0856d0aca1a5c3ac87610e4e1d7411a85410ede02b411b82730ae1005e03a80010656015c01a401186b6003c1ab800d0932397c48880a302d2024a007c001001a0d5c72f81a900260d6c29383170c1224440078009005e39540e080110c3a184400b8e170079005e12d80188023067c42c885f08be216a007c00d0026397c0d4835b0a4e0bbc00781bf010e0044113825b002e006600681bf1222385c30e8611015e3b02008cb6d002d003e03a8001001a004c1778e5f0352003c04c8b5309f6062c114801916da0d9c0428038801f0004006801306ae0c5c1ad85271cbe24440258023044e0b040138037001e070401e8561030e010c00880330e51010e03a805e801f00040068a7b106a0014007403d80ea0322013c001001a01d402580131cbe008c113835b0a4e0b0436882190382009c30880c8804f00340e081a9002d008e006802303520d6c2938b6d0466009c01b86d10073070400b402780020a640134037801a01d4587855900bd009e74c8625054e0272011c001001a0112009c00d1cbe06a400940178efe1d5423b87848027000400b802700260dcc5f180231cbe01d400083911aba2c944888037033e1d943b687710ec617a41e88ae8806f000403a800d041235744888e1716c21a5c03980af03823b02013c0010046004c00b8e5f0bf20dcc013803700ea01041048c390702045478b8911033e003401e8001001a019c01c80ce808301d40008083008e027201cc29905ad00de0008e5f1222008c1b9802b806603dc00680aa804f0004006801306e608240118e5f12222bdc07b8027038200aa019c033001a0a7463f803680571ca4006829d006e1df439b8c7f02aa25fa013c0750002003457b83a5002e004c1b98391041217e41ad80230256098c01382ef0012395404c8b5303822c94039808909a615b463a83bb08f1009e1668000804700046cf8c47059a00340008c47002617e404380151bfe04046cf8371002e239c1ad8e4505a2000c375806715d22bb45698ae3151e0b6c19c8326802b003400a4013801a004c00188350002003472f801300062d7c04388e71b3e311c04d81bf001a0efc1a989110da209e407b8f190352115c01180cd073e35aa011c00d00430a7403c40138002005c0108af7002610a401882eb18720c5c1a982b700de31d2009c00100ea0034010803105d60d4c0098c3901860e0457b8017023205b46ae8be304b62c9478b8027022a070c132402180ea00040068013002e397c010816d1aba2f8c0b28b250132002417582ef06a63914013802b11962abc05789108043000400680131cbe00841df83b505ce321c0e083530352008a01bc3ed1505008e07b89110046067c3f24023801a244414e8d6b0a06) (q (ReplayFast.packedGroup 3 0x2c00a8007005a00ec00f800d00b9002e004830d0035002600080170021000600c8911007e06640078761000200240058754801f002400c8911033200fc00b800f05be1d7c0278313132900061b880191222066401f875504c600644888199007e00140a98013000203dc12680fd01521d7411a8255048e0ac43b689910eb1004e0028019122200fc0cc87270e0e002400b800f087a33b4027801f0062031c4ca80a100761652004c0191222066401f800502a6003c0018087188e013c21d801b05be004c3b087630012098c368827d01ee1d6439382d30d0a0a32004c0870006002200dc02f004e0ba200bc0210032) (ReplayFast.packedGroup 0 0x43e0024001804f000200140a980191222))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20893 : (runProg 6 (evenMask 217) (s20893,get4 s20893 0) p20893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h13 h18 h21 h22 h38 h44 h72 h77 h82 h85 h98 h102 h103 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6265 u13 13) u44 44) u77 77) u108 108)
  have u89 := (R (R (R (R Z6266 u13 13) u44 44) u77 77) u108 108)
  have u59 := (R (R (R (R Z6267 u13 13) u44 44) u77 77) u108 108)
  have u123 := (R (R (R (R Z6268 u13 13) u44 44) u77 77) u108 108)
  have u52 := (R (R (R (R (R Z7379 u13 13) u44 44) u77 77) u108 108) u116 116)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s20893 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5048,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1231,Z7193,Z1231,Z1231⟩,Z2439,Z3283⟩,⟨⟨Z290,Z5399,Z290,Z290⟩,⟨Z1546,Z7438,Z1546,Z1546⟩,(R u52 Z2667 52),Z3564⟩,⟨⟨Z671,Z6742,Z671,Z671⟩,Z1811,(R u52 Z2871 52),(R (R Z3978 u8 8) u72 72)⟩,⟨⟨(R (R u18 (R Z906 u17 17) 18) u22 22),Z6940,(R (R u18 (R Z906 u17 17) 18) u22 22),(R (R u18 (R Z906 u17 17) 18) u22 22)⟩,(R u98 Z2163 98),(R u121 Z3144 121),(R (R (R Z4808 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5090 u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1357 u82 82) u89 89),(R (R Z7273 u44 44) u108 108),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,Z2477,Z3311⟩,⟨⟨Z406,(R Z5443 u22 22),Z406,Z406⟩,⟨(R u91 Z1592 91),(R (R Z7660 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R Z2777 u22 22) u38 38),Z3644⟩,⟨⟨Z713,(R (R Z6822 u44 44) u108 108),Z713,Z713⟩,(R u37 Z1879 37),Z2901,Z4714⟩,⟨⟨(R u52 Z1008 52),(R (R Z7017 u44 44) u108 108),(R u52 Z1008 52),(R u52 Z1008 52)⟩,(R u101 Z2316 101),Z3194,(R (R Z4855 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5177,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z1404 27),(R (R (R (R Z7346 u13 13) u44 44) u77 77) u108 108),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u52 (R u18 Z2554 18) 52),Z3359⟩,⟨⟨Z501,Z5734,Z501,Z501⟩,⟨Z1645,(R (R Z7715 u44 44) u108 108),Z1645,Z1645⟩,(R Z2804 u102 102),Z3743⟩,⟨⟨Z759,(R (R Z6866 u44 44) u108 108),Z759,Z759⟩,(R u37 Z1973 37),Z2946,(R (R Z4764 u8 8) u72 72)⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R (R Z7075 u44 44) u108 108),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,Z2371,(R Z3233 u59 59),(R (R Z4890 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z5325 u22 22),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R (R (R Z7378 u13 13) u44 44) u77 77) u108 108),(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R (R Z1499 u77 77) u85 85) u89 89)⟩,(R u52 Z2650 52),Z3475⟩,⟨⟨(R u91 Z558 91),Z5851,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u98 Z1753 98),(R (R Z7821 u44 44) u108 108),(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R Z2853 u103 103),Z3824⟩,⟨⟨Z804,(R (R Z6910 u44 44) u108 108),Z804,Z804⟩,(R u57 Z2083 57),(R u121 Z2982 121),(R (R Z4790 u8 8) u72 72)⟩,⟨⟨Z1194,(R (R Z7155 u44 44) u108 108),Z1194,Z1194⟩,Z2411,Z3266,Z4917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5065,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1242,Z7200,Z1242,Z1242⟩,Z2449,Z3292⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z5403,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1550,(R (R Z7469 u44 44) u108 108),Z1550,Z1550⟩,(R u37 (R u21 Z2710 21) 37),Z3574⟩,⟨⟨Z685,(R (R Z6757 u44 44) u108 108),Z685,Z685⟩,(R Z1815 u97 97),Z2875,(R (R Z3998 u8 8) u72 72)⟩,⟨⟨(R u91 Z971 91),(R (R Z6975 u44 44) u108 108),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2214,Z3158,(R (R (R Z4812 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5116,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z1380 91),Z7292,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2484 u108 108),Z3315⟩,⟨⟨Z459,(R Z5496 u22 22),Z459,Z459⟩,⟨Z1606,(R (R Z7668 u44 44) u108 108),Z1606,Z1606⟩,Z2781,Z3661⟩,⟨⟨Z717,Z6827,Z717,Z717⟩,(R u101 Z1901 101),(R Z2908 u116 116),(R (R (R Z4736 u8 8) u22 22) u72 72)⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z7030,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,(R Z2351 u38 38),Z3199,(R (R Z4860 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5184,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1424 91),(R (R Z7362 u13 13) u77 77),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R (R Z2589 u82 82) u116 116),Z3376⟩,⟨⟨Z508,Z5747,Z508,Z508⟩,⟨Z1649,Z7775,Z1649,Z1649⟩,Z2827,Z3756⟩,⟨⟨(R Z771 u77 77),Z6871,(R Z771 u77 77),(R Z771 u77 77)⟩,(R Z2032 u38 38),(R u57 Z2953 57),(R (R Z4771 u8 8) u72 72)⟩,⟨⟨(R u21 Z1150 21),Z7115,(R u21 Z1150 21),(R u21 Z1150 21)⟩,(R Z2379 u102 102),Z3245,(R (R Z4895 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5352,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1504,(R (R Z7383 u13 13) u77 77),Z1504,Z1504⟩,(R u52 Z2655 52),Z3495⟩,⟨⟨Z592,Z5857,Z592,Z592⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R Z7826 u44 44) u108 108),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,(R Z2858 u103 103),Z3854⟩,⟨⟨Z810,(R (R Z6920 u13 13) u77 77),Z810,Z810⟩,(R u121 Z2102 121),(R (R Z3101 u108 108) u123 123),(R (R Z4794 u8 8) u72 72)⟩,⟨⟨(R Z1198 u85 85),Z7172,(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2420,Z3270,Z4945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5077,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1252 u72 72),Z7236,(R Z1252 u72 72),(R Z1252 u72 72)⟩,Z2463,Z3301⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z5409,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1560 27),Z7481,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u101 Z2734 101),Z3596⟩,⟨⟨Z689,(R (R (R (R Z6772 u13 13) u44 44) u77 77) u108 108),Z689,Z689⟩,Z1825,Z2887,Z4122⟩,⟨⟨(R u91 Z980 91),Z6986,(R u91 Z980 91),(R u91 Z980 91)⟩,(R (R Z2221 u108 108) u123 123),Z3174,(R (R Z4831 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5141,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u91 Z1390 91),(R (R Z7304 u13 13) u77 77),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u121 Z2519 121),Z3322⟩,⟨⟨Z486,Z5591,Z486,Z486⟩,⟨Z1626,Z7673,Z1626,Z1626⟩,Z2788,Z3670⟩,⟨⟨(R Z721 u77 77),(R (R Z6849 u44 44) u108 108),(R Z721 u77 77),(R Z721 u77 77)⟩,(R u37 Z1959 37),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z4747 u8 8) u72 72)⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R Z7046 u44 44) u108 108),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,Z2356,Z3204,(R (R Z4866 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5206,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1428 91),(R (R Z7367 u13 13) u77 77),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2639,Z3384⟩,⟨⟨(R u91 Z541 91),Z5751,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1653,(R (R Z7780 u44 44) u108 108),Z1653,Z1653⟩,Z2834,Z3799⟩,⟨⟨(R Z776 u77 77),(R (R Z6885 u13 13) u77 77),(R Z776 u77 77),(R Z776 u77 77)⟩,(R (R Z2037 u8 8) u38 38),(R u121 Z2974 121),(R (R Z4781 u8 8) u72 72)⟩,⟨⟨(R u21 Z1160 21),(R (R Z7138 u44 44) u108 108),(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2388,Z3257,(R (R Z4899 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5369,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1512,(R (R Z7395 u13 13) u77 77),Z1512,Z1512⟩,(R u52 Z2659 52),Z3521⟩,⟨⟨Z603,Z5870,Z603,Z603⟩,⟨Z1765,Z7840,Z1765,Z1765⟩,Z2862,Z3868⟩,⟨⟨Z826,(R (R Z6926 u13 13) u77 77),Z826,Z826⟩,Z2117,(R u57 Z3106 57),(R (R Z4798 u8 8) u72 72)⟩,⟨⟨Z1219,(R (R Z7179 u13 13) u77 77),Z1219,Z1219⟩,(R Z2429 u103 103),Z3274,Z4949⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z5083,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1345,Z7259,Z1345,Z1345⟩,Z2470,Z3305⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z5431 u22 22),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u91 Z1585 91),Z7652,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2753,Z3616⟩,⟨⟨Z709,(R (R Z6778 u13 13) u77 77),Z709,Z709⟩,(R u98 Z1848 98),Z2894,Z4538⟩,⟨⟨(R u18 Z1001 18),(R (R Z7009 u44 44) u108 108),(R u18 Z1001 18),(R u18 Z1001 18)⟩,(R u101 Z2304 101),Z3186,(R (R Z4845 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5165,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u27 Z1396 27),(R (R Z7337 u13 13) u77 77),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u121 Z2532 121),Z3351⟩,⟨⟨Z495,Z5637,Z495,Z495⟩,⟨Z1640,(R (R Z7698 u44 44) u108 108),Z1640,Z1640⟩,Z2797,Z3692⟩,⟨⟨Z733,Z6860,Z733,Z733⟩,(R u37 Z1969 37),(R u121 Z2939 121),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨Z1137,(R (R Z7063 u13 13) u77 77),Z1137,Z1137⟩,Z2362,Z3209,(R (R Z4885 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5321 u22 22),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R Z1470 u13 13) u25 25),(R (R Z7374 u13 13) u77 77),(R (R Z1470 u13 13) u25 25),(R (R Z1470 u13 13) u25 25)⟩,(R (R Z2645 u116 116) u123 123),Z3390⟩,⟨⟨(R u91 Z550 91),Z5780,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1658,(R (R Z7800 u44 44) u108 108),Z1658,Z1658⟩,Z2841,Z3817⟩,⟨⟨(R Z799 u8 8),(R (R Z6901 u13 13) u77 77),(R Z799 u8 8),(R Z799 u8 8)⟩,(R (R (R Z2060 u72 72) u102 102) u103 103),(R u121 Z2978 121),(R (R Z4786 u8 8) u72 72)⟩,⟨⟨Z1182,(R (R Z7145 u44 44) u108 108),Z1182,Z1182⟩,Z2401,(R Z3262 u123 123),(R (R Z4903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z5377,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1540,(R (R Z7427 u44 44) u108 108),Z1540,Z1540⟩,(R u52 Z2663 52),Z3546⟩,⟨⟨(R Z614 u108 108),Z6729,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1788,(R u52 Z2866 52),Z3880⟩,⟨⟨(R u65 Z872 65),Z6934,(R u65 Z872 65),(R u65 Z872 65)⟩,(R u98 Z2152 98),(R u121 Z3136 121),(R (R (R Z4802 u8 8) u22 22) u72 72)⟩,⟨⟨(R (R Z1225 u8 8) u22 22),(R (R Z7185 u13 13) u77 77),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,(R Z2434 u103 103),Z3279,Z5042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5051,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1232,(R (R Z7195 u44 44) u108 108),Z1232,Z1232⟩,Z2443,Z3284⟩,⟨⟨(R Z294 u72 72),Z5400,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1547,(R (R Z7454 u44 44) u108 108),Z1547,Z1547⟩,(R u52 Z2670 52),Z3566⟩,⟨⟨Z682,(R (R Z6748 u13 13) u77 77),Z682,Z682⟩,(R (R Z1812 u97 97) u103 103),(R u52 Z2872 52),(R (R Z3982 u8 8) u72 72)⟩,⟨⟨(R (R u18 (R Z908 u17 17) 18) u22 22),Z6943,(R (R u18 (R Z908 u17 17) 18) u22 22),(R (R u18 (R Z908 u17 17) 18) u22 22)⟩,(R Z2166 u108 108),(R u121 Z3149 121),(R (R (R Z4809 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z5091 u22 22),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z1358 u82 82) u89 89),(R (R Z7275 u44 44) u108 108),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,Z2481,Z3312⟩,⟨⟨(R u65 Z434 65),(R Z5452 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1596 91),Z7664,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R (R Z2778 u22 22) u38 38),Z3645⟩,⟨⟨Z714,Z6823,Z714,Z714⟩,(R u37 Z1880 37),Z2905,Z4722⟩,⟨⟨Z1021,(R (R Z7019 u44 44) u108 108),Z1021,Z1021⟩,(R Z2325 u77 77),Z3195,(R (R Z4856 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5179,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1421 91),(R (R Z7347 u13 13) u77 77),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u18 Z2559 18),Z3372⟩,⟨⟨Z504,Z5735,Z504,Z504⟩,⟨Z1646,(R (R Z7716 u44 44) u108 108),Z1646,Z1646⟩,(R Z2805 u102 102),Z3746⟩,⟨⟨Z760,(R (R Z6867 u44 44) u108 108),Z760,Z760⟩,(R u37 Z1974 37),(R u57 Z2947 57),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨(R Z1145 u85 85),Z7109,(R Z1145 u85 85),(R Z1145 u85 85)⟩,Z2374,(R Z3234 u59 59),(R (R Z4891 u8 8) u72 72)⟩⟩,⟨⟨⟨Z183,Z5328,Z183,Z183⟩,⟨Z1500,(R (R (R (R Z7380 u13 13) u44 44) u77 77) u108 108),Z1500,Z1500⟩,(R u52 Z2651 52),Z3488⟩,⟨⟨Z560,Z5852,Z560,Z560⟩,⟨(R u98 Z1754 98),(R (R Z7822 u44 44) u108 108),(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R Z2855 u103 103),Z3825⟩,⟨⟨Z806,Z6911,Z806,Z806⟩,(R u121 Z2093 121),(R (R Z3075 u44 44) u59 59),(R (R Z4791 u8 8) u72 72)⟩,⟨⟨(R Z1195 u85 85),(R (R Z7156 u44 44) u108 108),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2412,Z3267,Z4920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5066,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1248 u72 72),Z7201,(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2450,Z3293⟩,⟨⟨Z300,Z5404,Z300,Z300⟩,⟨Z1552,(R (R Z7471 u44 44) u108 108),Z1552,Z1552⟩,(R u37 (R u21 Z2716 21) 37),Z3575⟩,⟨⟨Z686,(R (R Z6767 u13 13) u77 77),Z686,Z686⟩,(R (R Z1817 u97 97) u103 103),(R u52 Z2876 52),(R (R Z4022 u8 8) u72 72)⟩,⟨⟨(R u91 Z973 91),Z6977,(R u91 Z973 91),(R u91 Z973 91)⟩,(R (R Z2217 u108 108) u123 123),Z3166,(R (R Z4815 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5125,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u91 Z1381 91),(R (R Z7296 u13 13) u77 77),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2486 u108 108),Z3316⟩,⟨⟨Z462,(R Z5507 u22 22),Z462,Z462⟩,⟨Z1620,(R (R Z7670 u44 44) u108 108),Z1620,Z1620⟩,Z2783,Z3663⟩,⟨⟨(R Z718 u77 77),Z6830,(R Z718 u77 77),(R Z718 u77 77)⟩,(R u101 Z1902 101),(R Z2910 u116 116),(R (R Z4738 u8 8) u72 72)⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z7038,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,(R Z2353 u38 38),Z3200,(R (R Z4863 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5187,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1425 91),(R (R (R (R Z7363 u13 13) u44 44) u77 77) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2594,Z3378⟩,⟨⟨Z509,Z5748,Z509,Z509⟩,⟨Z1650,(R (R Z7776 u44 44) u108 108),Z1650,Z1650⟩,Z2829,Z3757⟩,⟨⟨(R Z772 u77 77),Z6872,(R Z772 u77 77),(R Z772 u77 77)⟩,(R (R Z2033 u8 8) u38 38),(R u57 Z2955 57),(R (R Z4772 u8 8) u72 72)⟩,⟨⟨(R u21 Z1151 21),Z7119,(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R Z2380 u102 102),Z3247,(R (R Z4896 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5356,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1506,(R (R Z7385 u13 13) u77 77),Z1506,Z1506⟩,(R u52 Z2656 52),Z3496⟩,⟨⟨Z593,Z5863,Z593,Z593⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R Z7830 u44 44) u108 108),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,Z2859,Z3859⟩,⟨⟨Z816,(R (R Z6921 u13 13) u77 77),Z816,Z816⟩,(R u121 Z2106 121),(R (R (R Z3102 u108 108) u116 116) u123 123),(R (R Z4795 u8 8) u72 72)⟩,⟨⟨Z1201,(R (R Z7173 u13 13) u77 77),Z1201,Z1201⟩,Z2421,Z3271,Z4946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5078,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1253 u72 72),(R (R Z7241 u44 44) u108 108),(R Z1253 u72 72),(R Z1253 u72 72)⟩,Z2464,Z3302⟩,⟨⟨(R Z326 u5 5),Z5412,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u27 Z1566 27),Z7486,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u101 Z2738 101),Z3613⟩,⟨⟨Z690,(R (R Z6773 u13 13) u77 77),Z690,Z690⟩,(R u52 Z1828 52),Z2888,(R Z4318 u22 22)⟩,⟨⟨(R u91 Z982 91),Z7001,(R u91 Z982 91),(R u91 Z982 91)⟩,Z2276,Z3178,(R (R Z4834 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z5146,Z88,Z88⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7306 u13 13) u77 77),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R u121 Z2523 121),Z3325⟩,⟨⟨Z488,Z5601,Z488,Z488⟩,⟨Z1628,Z7675,Z1628,Z1628⟩,Z2790,Z3689⟩,⟨⟨(R Z722 u77 77),Z6850,(R Z722 u77 77),(R Z722 u77 77)⟩,(R u37 Z1960 37),(R u121 Z2931 121),(R (R Z4749 u8 8) u72 72)⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R Z7057 u13 13) u77 77),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22)⟩,Z2358,Z3205,(R (R Z4881 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R Z5314 u22 22),Z141,Z141⟩,⟨(R u91 Z1429 91),(R (R Z7369 u13 13) u77 77),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R (R Z2641 u116 116) u123 123),Z3385⟩,⟨⟨(R u91 Z544 91),Z5774,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1654,(R (R Z7781 u44 44) u108 108),Z1654,Z1654⟩,Z2836,Z3810⟩,⟨⟨Z777,Z6889,Z777,Z777⟩,Z2054,(R u121 Z2975 121),(R (R Z4782 u8 8) u72 72)⟩,⟨⟨(R u21 Z1162 21),Z7139,(R u21 Z1162 21),(R u21 Z1162 21)⟩,Z2389,(R Z3258 u123 123),(R (R Z4900 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z5370,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1513,(R (R Z7396 u13 13) u77 77),Z1513,Z1513⟩,(R u52 Z2660 52),Z3524⟩,⟨⟨Z605,Z5871,Z605,Z605⟩,⟨Z1773,Z7846,Z1773,Z1773⟩,Z2863,Z3873⟩,⟨⟨(R Z827 u72 72),(R (R Z6927 u13 13) u77 77),(R Z827 u72 72),(R Z827 u72 72)⟩,(R (R Z2141 u34 34) u44 44),(R u57 Z3112 57),(R (R (R Z4799 u8 8) u22 22) u72 72)⟩,⟨⟨(R (R Z1222 u8 8) u22 22),(R (R Z7180 u13 13) u77 77),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,(R Z2430 u103 103),Z3275,Z4987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5084,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1354 u82 82) u89 89),Z7264,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,Z2471,Z3307⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5432 u22 22),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u91 Z1586 91),(R (R Z7653 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2764,Z3619⟩,⟨⟨Z710,(R (R Z6786 u44 44) u108 108),Z710,Z710⟩,Z1851,Z2895,Z4542⟩,⟨⟨(R u52 (R u18 Z1002 18) 52),Z7013,(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,(R u101 Z2307 101),Z3188,(R (R Z4847 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5171,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z1397 27),(R (R Z7340 u13 13) u77 77),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2537 u97 97),Z3352⟩,⟨⟨Z496,Z5644,Z496,Z496⟩,⟨Z1642,(R (R Z7705 u44 44) u108 108),Z1642,Z1642⟩,(R Z2800 u102 102),Z3694⟩,⟨⟨Z749,Z6861,Z749,Z749⟩,(R u37 Z1970 37),(R u121 Z2940 121),(R (R Z4756 u8 8) u72 72)⟩,⟨⟨Z1141,(R (R Z7065 u13 13) u77 77),Z1141,Z1141⟩,Z2365,Z3210,(R (R Z4886 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5322 u22 22),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R Z7375 u13 13) u77 77),(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R (R Z1494 u77 77) u85 85) u89 89)⟩,(R Z2646 u123 123),Z3413⟩,⟨⟨(R u91 Z554 91),Z5783,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7802 u44 44) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2845,Z3818⟩,⟨⟨(R Z801 u8 8),Z6902,(R Z801 u8 8),(R Z801 u8 8)⟩,(R (R (R Z2061 u72 72) u102 102) u103 103),(R u121 Z2979 121),(R (R Z4787 u8 8) u72 72)⟩,⟨⟨Z1183,Z7150,Z1183,Z1183⟩,Z2404,(R Z3263 u123 123),(R Z4906 u22 22)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z5378,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1541,Z7428,Z1541,Z1541⟩,(R u52 Z2664 52),Z3547⟩,⟨⟨(R Z615 u108 108),(R (R Z6732 u13 13) u77 77),(R Z615 u108 108),(R Z615 u108 108)⟩,Z1799,Z2867,Z3881⟩,⟨⟨(R (R (R Z878 u82 82) u85 85) u89 89),Z6935,(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,(R u98 Z2160 98),(R u121 Z3137 121),(R (R (R Z4805 u8 8) u22 22) u72 72)⟩,⟨⟨(R (R Z1227 u8 8) u22 22),(R (R Z7186 u13 13) u77 77),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,Z2435,Z3280,Z5043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5057,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1234,Z7196,Z1234,Z1234⟩,Z2444,Z3288⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z5401,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1548,(R (R Z7461 u44 44) u108 108),Z1548,Z1548⟩,(R u52 Z2673 52),Z3569⟩,⟨⟨Z683,Z6755,Z683,Z683⟩,(R (R Z1813 u97 97) u103 103),Z2873,(R (R Z3986 u8 8) u72 72)⟩,⟨⟨(R (R u18 Z909 18) u22 22),Z6944,(R (R u18 Z909 18) u22 22),(R (R u18 Z909 18) u22 22)⟩,Z2170,(R u121 Z3150 121),(R (R (R Z4810 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z5092 u22 22),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7276 u44 44) u108 108),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R Z2482 u108 108),Z3313⟩,⟨⟨(R u65 Z441 65),(R Z5462 u22 22),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1597 91),Z7665,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R (R Z2779 u22 22) u38 38),Z3649⟩,⟨⟨Z715,Z6824,Z715,Z715⟩,(R u37 Z1885 37),(R Z2906 u116 116),(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z1032,(R (R Z7020 u44 44) u108 108),Z1032,Z1032⟩,Z2329,Z3197,(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5180,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1422 91),(R (R Z7348 u13 13) u77 77),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u98 Z2573 98),Z3373⟩,⟨⟨Z506,Z5736,Z506,Z506⟩,⟨Z1647,(R (R Z7717 u44 44) u108 108),Z1647,Z1647⟩,Z2806,Z3749⟩,⟨⟨Z768,(R (R Z6868 u44 44) u108 108),Z768,Z768⟩,Z2011,(R u57 Z2950 57),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z7110,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,(R Z2376 u102 102),Z3239,(R (R Z4892 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,Z5341,Z187,Z187⟩,⟨Z1501,(R (R (R (R Z7381 u13 13) u44 44) u77 77) u108 108),Z1501,Z1501⟩,(R u52 Z2652 52),Z3489⟩,⟨⟨Z565,Z5853,Z565,Z565⟩,⟨(R u98 Z1758 98),(R (R Z7824 u44 44) u108 108),(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R Z2856 u103 103),Z3835⟩,⟨⟨Z807,Z6912,Z807,Z807⟩,(R u121 Z2096 121),(R (R (R Z3099 u108 108) u116 116) u123 123),(R (R Z4792 u8 8) u72 72)⟩,⟨⟨(R Z1196 u85 85),(R (R Z7157 u44 44) u108 108),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2415,Z3268,(R Z4937 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5072,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1250 u72 72),(R (R Z7231 u44 44) u108 108),(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2451,Z3296⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z5405,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z1554 27),(R (R Z7472 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u101 Z2729 101),Z3578⟩,⟨⟨Z687,(R (R Z6768 u13 13) u77 77),Z687,Z687⟩,Z1818,(R u52 Z2877 52),(R (R Z4034 u8 8) u72 72)⟩,⟨⟨(R u91 Z977 91),Z6980,(R u91 Z977 91),(R u91 Z977 91)⟩,(R (R Z2219 u108 108) u123 123),Z3172,(R (R Z4826 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5127,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z1387 91),(R (R (R (R Z7300 u13 13) u44 44) u77 77) u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R Z2487 u108 108),Z3319⟩,⟨⟨Z475,Z5577,Z475,Z475⟩,⟨Z1621,(R (R Z7671 u44 44) u108 108),Z1621,Z1621⟩,Z2784,Z3666⟩,⟨⟨(R Z719 u77 77),(R (R Z6832 u44 44) u108 108),(R Z719 u77 77),(R Z719 u77 77)⟩,(R u101 Z1903 101),(R Z2911 u116 116),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨(R Z1040 u116 116),Z7041,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R Z2354 u38 38),Z3201,(R (R Z4864 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5196,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1426 91),(R (R Z7364 u13 13) u77 77),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u52 Z2600 52),Z3380⟩,⟨⟨Z511,Z5749,Z511,Z511⟩,⟨Z1651,(R (R Z7777 u44 44) u108 108),Z1651,Z1651⟩,Z2830,Z3763⟩,⟨⟨(R Z773 u77 77),Z6873,(R Z773 u77 77),(R Z773 u77 77)⟩,(R (R Z2034 u8 8) u38 38),(R u57 Z2956 57),(R (R Z4774 u8 8) u72 72)⟩,⟨⟨(R u21 Z1152 21),(R (R Z7121 u44 44) u108 108),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R Z2381 u102 102),Z3251,(R (R Z4897 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,Z5366,Z191,Z191⟩,⟨Z1507,(R (R Z7387 u13 13) u77 77),Z1507,Z1507⟩,(R u52 Z2657 52),Z3517⟩,⟨⟨Z596,Z5865,Z596,Z596⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R Z7831 u44 44) u108 108),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R u52 Z2860 52),Z3861⟩,⟨⟨Z819,(R (R Z6923 u13 13) u77 77),Z819,Z819⟩,(R u121 Z2109 121),(R (R (R Z3103 u108 108) u116 116) u123 123),(R (R Z4796 u8 8) u72 72)⟩,⟨⟨Z1208,(R (R Z7176 u13 13) u77 77),Z1208,Z1208⟩,Z2424,Z3272,Z4947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5081,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u18 Z1324 18),Z7242,(R u18 Z1324 18),(R u18 Z1324 18)⟩,Z2465,Z3303⟩,⟨⟨Z343,Z5415,Z343,Z343⟩,⟨(R u27 Z1570 27),Z7488,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u101 Z2740 101),Z3614⟩,⟨⟨Z691,(R (R Z6776 u13 13) u77 77),Z691,Z691⟩,(R u52 Z1837 52),Z2889,(R Z4342 u22 22)⟩,⟨⟨Z989,(R (R Z7002 u44 44) u108 108),Z989,Z989⟩,(R u37 Z2278 37),Z3180,(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5151,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1394,(R (R Z7334 u13 13) u77 77),Z1394,Z1394⟩,(R u121 Z2525 121),Z3326⟩,⟨⟨Z491,Z5612,Z491,Z491⟩,⟨Z1629,Z7680,Z1629,Z1629⟩,Z2792,Z3690⟩,⟨⟨Z724,Z6851,Z724,Z724⟩,(R u37 Z1961 37),(R u121 Z2932 121),(R (R Z4752 u8 8) u72 72)⟩,⟨⟨Z1135,(R (R Z7059 u13 13) u77 77),Z1135,Z1135⟩,Z2359,Z3207,(R (R Z4883 u8 8) u72 72)⟩⟩,⟨⟨⟨Z161,(R Z5318 u22 22),Z161,Z161⟩,⟨(R u91 Z1430 91),(R (R (R (R Z7370 u13 13) u44 44) u77 77) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R (R Z2642 u116 116) u123 123),Z3386⟩,⟨⟨(R u91 Z546 91),Z5775,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1656,(R (R Z7797 u44 44) u108 108),Z1656,Z1656⟩,Z2837,Z3811⟩,⟨⟨Z790,(R (R Z6894 u44 44) u108 108),Z790,Z790⟩,(R (R Z2058 u102 102) u103 103),(R u121 Z2976 121),(R (R (R Z4784 u8 8) u22 22) u72 72)⟩,⟨⟨(R u21 Z1164 21),Z7140,(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2392,(R Z3259 u123 123),(R (R Z4901 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z5372,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1534,(R (R Z7397 u13 13) u77 77),Z1534,Z1534⟩,(R u52 Z2661 52),Z3525⟩,⟨⟨Z608,Z6719,Z608,Z608⟩,⟨Z1786,Z7848,Z1786,Z1786⟩,(R u52 Z2864 52),Z3875⟩,⟨⟨(R Z828 u72 72),(R (R Z6929 u13 13) u77 77),(R Z828 u72 72),(R Z828 u72 72)⟩,(R u98 Z2148 98),(R u57 Z3118 57),(R (R (R Z4800 u8 8) u22 22) u72 72)⟩,⟨⟨(R Z1223 u22 22),(R (R (R (R Z7181 u13 13) u44 44) u77 77) u108 108),(R Z1223 u22 22),(R Z1223 u22 22)⟩,(R Z2432 u103 103),Z3276,Z4998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5085,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1355 u82 82) u89 89),Z7266,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,Z2475,Z3308⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z5439 u22 22),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u91 Z1590 91),Z7654,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2774 u38 38),Z3620⟩,⟨⟨Z711,Z6820,Z711,Z711⟩,(R u98 Z1857 98),Z2899,Z4546⟩,⟨⟨(R u18 Z1003 18),Z7015,(R u18 Z1003 18),(R u18 Z1003 18)⟩,(R u101 Z2310 101),Z3192,(R (R Z4852 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5172,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z1398 27),(R (R Z7341 u13 13) u77 77),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2541,Z3353⟩,⟨⟨Z497,Z5656,Z497,Z497⟩,⟨Z1643,(R (R Z7712 u44 44) u108 108),Z1643,Z1643⟩,(R Z2802 u102 102),Z3696⟩,⟨⟨Z755,(R (R Z6863 u44 44) u108 108),Z755,Z755⟩,(R u37 Z1971 37),(R u121 Z2942 121),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R Z7066 u13 13) u77 77),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,Z2367,Z3211,(R (R Z4887 u8 8) u72 72)⟩⟩,⟨⟨⟨Z165,(R Z5323 u22 22),Z165,Z165⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7376 u13 13) u77 77),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R u52 Z2648 52),Z3465⟩,⟨⟨(R u91 Z555 91),Z5847,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7818 u44 44) u108 108),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2847,Z3820⟩,⟨⟨(R Z802 u8 8),Z6905,(R Z802 u8 8),(R Z802 u8 8)⟩,(R (R Z2063 u72 72) u102 102),(R u121 Z2980 121),(R (R Z4788 u8 8) u72 72)⟩,⟨⟨Z1184,(R (R Z7152 u44 44) u108 108),Z1184,Z1184⟩,Z2406,Z3264,Z4908⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z5379,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1543,Z7429,Z1543,Z1543⟩,(R u52 Z2665 52),Z3550⟩,⟨⟨(R Z616 u108 108),Z6739,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1800,Z2869,Z3883⟩,⟨⟨(R (R u18 (R Z904 u17 17) 18) u22 22),Z6937,(R (R u18 (R Z904 u17 17) 18) u22 22),(R (R u18 (R Z904 u17 17) 18) u22 22)⟩,(R u98 Z2161 98),(R u121 Z3142 121),(R (R (R Z4806 u8 8) u22 22) u72 72)⟩,⟨⟨Z1228,(R (R Z7187 u13 13) u77 77),Z1228,Z1228⟩,Z2437,Z3281,Z5044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z5060,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z1240,Z7197,Z1240,Z1240⟩,Z2445,Z3291⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z5402,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1549,(R (R Z7468 u44 44) u108 108),Z1549,Z1549⟩,(R u37 Z2703 37),Z3570⟩,⟨⟨Z684,Z6756,Z684,Z684⟩,(R (R Z1814 u97 97) u103 103),Z2874,(R (R Z3987 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),Z6945,(R u91 Z967 91),(R u91 Z967 91)⟩,Z2207,Z3155,(R (R (R Z4811 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5115,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z1379 91),(R (R Z7277 u44 44) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2483 u108 108),Z3314⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R Z5494 u22 22),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u91 Z1598 91),(R (R Z7667 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2780,Z3651⟩,⟨⟨Z716,Z6826,Z716,Z716⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z2907 u116 116),(R (R Z4735 u8 8) u72 72)⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R (R Z7021 u44 44) u108 108),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,(R Z2350 u38 38),Z3198,(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5183,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1423 91),(R (R Z7351 u13 13) u77 77),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u98 Z2584 98),Z3375⟩,⟨⟨Z507,Z5737,Z507,Z507⟩,⟨Z1648,(R (R Z7769 u44 44) u108 108),Z1648,Z1648⟩,Z2811,Z3750⟩,⟨⟨Z770,Z6869,Z770,Z770⟩,Z2019,(R u57 Z2951 57),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨Z1148,(R (R Z7111 u44 44) u108 108),Z1148,Z1148⟩,(R Z2377 u102 102),Z3240,(R (R Z4894 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5345,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1503,(R (R (R (R Z7382 u13 13) u44 44) u77 77) u108 108),Z1503,Z1503⟩,(R u52 Z2654 52),Z3491⟩,⟨⟨Z576,Z5854,Z576,Z576⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R Z7825 u44 44) u108 108),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,(R Z2857 u103 103),Z3841⟩,⟨⟨Z809,(R (R Z6917 u13 13) u77 77),Z809,Z809⟩,(R u121 Z2100 121),(R (R Z3100 u116 116) u123 123),(R (R Z4793 u8 8) u72 72)⟩,⟨⟨(R Z1197 u85 85),Z7160,(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2418,Z3269,Z4939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5073 u22 22),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1251 u72 72),Z7233,(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2455,Z3300⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z5408,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z1558 27),(R (R Z7473 u44 44) u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u101 Z2732 101),Z3591⟩,⟨⟨Z688,(R (R Z6770 u13 13) u77 77),Z688,Z688⟩,(R u52 Z1824 52),(R u52 Z2878 52),(R (R Z4038 u8 8) u72 72)⟩,⟨⟨(R u91 Z979 91),(R (R Z6985 u44 44) u108 108),(R u91 Z979 91),(R u91 Z979 91)⟩,(R (R Z2220 u108 108) u123 123),Z3173,(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z5136,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u91 Z1388 91),(R (R Z7301 u13 13) u77 77),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u121 Z2516 121),Z3321⟩,⟨⟨Z484,Z5579,Z484,Z484⟩,⟨Z1622,(R (R Z7672 u44 44) u108 108),Z1622,Z1622⟩,Z2786,Z3668⟩,⟨⟨(R Z720 u77 77),Z6833,(R Z720 u77 77),(R Z720 u77 77)⟩,(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),(R u57 Z2915 57),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z7044,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,(R Z2355 u38 38),Z3203,(R (R Z4865 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5205,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1427 91),(R (R Z7365 u13 13) u77 77),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2632,Z3382⟩,⟨⟨(R u27 Z518 27),Z5750,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1652,(R (R Z7779 u44 44) u108 108),Z1652,Z1652⟩,Z2833,Z3795⟩,⟨⟨(R Z774 u77 77),Z6877,(R Z774 u77 77),(R Z774 u77 77)⟩,(R (R Z2035 u8 8) u38 38),(R u121 Z2973 121),(R (R Z4779 u8 8) u72 72)⟩,⟨⟨Z1158,Z7137,Z1158,Z1158⟩,Z2382,Z3252,(R (R Z4898 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5368,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1510,(R (R Z7389 u13 13) u77 77),Z1510,Z1510⟩,(R u52 Z2658 52),Z3519⟩,⟨⟨Z602,Z5869,Z602,Z602⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R Z7832 u44 44) u108 108),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,Z2861,Z3866⟩,⟨⟨(R Z824 u72 72),(R (R (R (R Z6925 u13 13) u44 44) u77 77) u108 108),(R Z824 u72 72),(R Z824 u72 72)⟩,(R Z2112 u97 97),Z3105,(R (R Z4797 u8 8) u72 72)⟩,⟨⟨Z1210,(R (R Z7177 u13 13) u77 77),Z1210,Z1210⟩,Z2427,Z3273,Z4948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5082,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1330 u25 25),(R (R Z7258 u44 44) u108 108),(R Z1330 u25 25),(R Z1330 u25 25)⟩,Z2469,Z3304⟩,⟨⟨(R Z347 u72 72),Z5417,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u91 Z1584 91),(R (R Z7636 u44 44) u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2748 u85 85),Z3615⟩,⟨⟨Z708,(R (R Z6777 u13 13) u77 77),Z708,Z708⟩,(R u98 Z1845 98),Z2893,(R Z4358 u22 22)⟩,⟨⟨(R u18 Z992 18),Z7004,(R u18 Z992 18),(R u18 Z992 18)⟩,(R u37 Z2281 37),Z3181,(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5154,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u27 Z1395 27),(R (R (R (R Z7336 u13 13) u44 44) u77 77) u108 108),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u121 Z2529 121),Z3339⟩,⟨⟨Z492,Z5636,Z492,Z492⟩,⟨Z1635,Z7685,Z1635,Z1635⟩,Z2794,Z3691⟩,⟨⟨Z729,(R (R Z6856 u44 44) u108 108),Z729,Z729⟩,(R u37 Z1962 37),(R u121 Z2933 121),(R (R (R Z4753 u8 8) u22 22) u72 72)⟩,⟨⟨Z1136,(R (R (R (R Z7061 u13 13) u44 44) u77 77) u108 108),Z1136,Z1136⟩,Z2361,Z3208,(R (R Z4884 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5320 u22 22),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1446,(R (R Z7372 u13 13) u77 77),Z1446,Z1446⟩,(R (R Z2644 u116 116) u123 123),Z3388⟩,⟨⟨(R u91 Z548 91),Z5776,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1657,(R (R Z7798 u44 44) u108 108),Z1657,Z1657⟩,Z2839,Z3816⟩,⟨⟨Z796,Z6896,Z796,Z796⟩,(R (R (R Z2059 u72 72) u102 102) u103 103),(R u121 Z2977 121),(R (R Z4785 u8 8) u72 72)⟩,⟨⟨Z1180,Z7144,Z1180,Z1180⟩,Z2394,(R Z3260 u123 123),(R (R Z4902 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,Z5376,Z247,Z247⟩,⟨Z1538,Z7426,Z1538,Z1538⟩,(R u52 Z2662 52),Z3545⟩,⟨⟨(R Z613 u108 108),(R (R Z6724 u44 44) u108 108),(R Z613 u108 108),(R Z613 u108 108)⟩,Z1787,(R u52 Z2865 52),Z3879⟩,⟨⟨(R Z829 u72 72),(R (R Z6931 u13 13) u77 77),(R Z829 u72 72),(R Z829 u72 72)⟩,Z2150,(R u121 Z3132 121),(R (R (R Z4801 u8 8) u22 22) u72 72)⟩,⟨⟨(R (R Z1224 u8 8) u22 22),(R (R Z7182 u13 13) u77 77),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,(R Z2433 u103 103),Z3277,Z5008⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z5089 u22 22),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1356 u89 89),(R (R Z7272 u44 44) u108 108),(R Z1356 u89 89),(R Z1356 u89 89)⟩,Z2476,Z3309⟩,⟨⟨(R Z352 u103 103),(R Z5441 u22 22),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1591 91),Z7655,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R Z2776 u22 22) u38 38),Z3642⟩,⟨⟨Z712,Z6821,Z712,Z712⟩,(R (R Z1869 u108 108) u116 116),Z2900,Z4710⟩,⟨⟨(R u52 (R u18 Z1005 18) 52),(R (R Z7016 u44 44) u108 108),(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,(R u101 Z2313 101),Z3193,(R (R Z4854 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5176,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1401 27),(R (R Z7344 u13 13) u77 77),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u18 Z2548 18),Z3357⟩,⟨⟨Z498,Z5691,Z498,Z498⟩,⟨Z1644,(R (R Z7713 u44 44) u108 108),Z1644,Z1644⟩,(R Z2803 u102 102),Z3713⟩,⟨⟨Z758,(R (R Z6864 u44 44) u108 108),Z758,Z758⟩,(R u37 Z1972 37),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z7073,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,Z2368,Z3219,(R (R Z4888 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z5324 u22 22),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R (R (R Z7377 u13 13) u44 44) u77 77) u108 108),(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R (R Z1498 u77 77) u85 85) u89 89)⟩,(R u52 Z2649 52),Z3472⟩,⟨⟨(R u91 Z557 91),Z5849,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u98 Z1752 98),(R (R Z7820 u44 44) u108 108),(R u98 Z1752 98),(R u98 Z1752 98)⟩,Z2850,Z3823⟩,⟨⟨(R Z803 u8 8),Z6906,(R Z803 u8 8),(R Z803 u8 8)⟩,(R u57 Z2067 57),(R u121 Z2981 121),(R (R Z4789 u8 8) u72 72)⟩,⟨⟨Z1193,(R (R Z7153 u44 44) u108 108),Z1193,Z1193⟩,Z2409,Z3265,Z4916⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z5380,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1545,(R (R Z7437 u44 44) u108 108),Z1545,Z1545⟩,(R u52 Z2666 52),Z3563⟩,⟨⟨(R Z617 u108 108),(R (R Z6741 u44 44) u108 108),(R Z617 u108 108),(R Z617 u108 108)⟩,Z1801,(R u52 Z2870 52),Z3891⟩,⟨⟨(R (R u18 (R Z905 u17 17) 18) u22 22),(R (R Z6939 u44 44) u108 108),(R (R u18 (R Z905 u17 17) 18) u22 22),(R (R u18 (R Z905 u17 17) 18) u22 22)⟩,Z2162,(R u121 Z3143 121),(R (R (R Z4807 u8 8) u22 22) u72 72)⟩,⟨⟨Z1229,Z7191,Z1229,Z1229⟩,Z2438,Z3282,Z5047⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20893 ok20893)
