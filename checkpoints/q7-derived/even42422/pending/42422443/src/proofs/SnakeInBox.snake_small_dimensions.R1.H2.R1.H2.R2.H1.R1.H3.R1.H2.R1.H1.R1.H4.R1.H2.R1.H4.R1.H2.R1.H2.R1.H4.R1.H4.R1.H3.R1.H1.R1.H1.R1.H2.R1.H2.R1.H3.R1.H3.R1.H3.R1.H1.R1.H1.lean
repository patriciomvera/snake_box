import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s36172 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 103365099356196) (lf 57349)) (node (lf 12416589993) (lf 878307491996762156) (lf 12416589993) (lf 12416589993)) (node (lf 8486430125394151096454) (lf 8412490003615593103390) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117024664420122824) (lf 1071964475467087940) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 9740205152083657170948) (lf 3178845) (lf 7305793443383040573466) (lf 9740205152083657170948)) (node (lf 132503030849705) (lf 900825487919087680) (lf 132503030849705) (lf 132503030849705)) (node (lf 62128917192777) (lf 9372026978707803340900) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762097385646) (lf 639585922467348488) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 32437673631771) (lf 10603749406) (lf 108863463358534) (lf 32437673631771)) (node (lf 8120639529) (lf 1080987063388209219) (lf 8120639529) (lf 8120639529)) (node (lf 16711753881) (lf 999876089398845452) (lf 16711753881) (lf 16711753881)) (node (lf 2040055) (lf 6051171644292049518604) (lf 2040055) (lf 2040055))) (node (node (lf 1008911880251736216) (lf 878296495806578716) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 9298023808194401697964) (lf 138550008840236) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1843409) (lf 16577839214) (lf 1843409) (lf 1843409)) (node (lf 70927023743073) (lf 8781650055176219508748) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1138823) (lf 3473717) (lf 107764756545596) (lf 1138823)) (node (lf 7315234853) (lf 1135014320024813612) (lf 7315234853) (lf 7315234853)) (node (lf 13490512009) (lf 9297996777246626889772) (lf 13490512009) (lf 13490512009)) (node (lf 15906726115) (lf 1071965570952183878) (lf 15906726115) (lf 15906726115))) (node (node (lf 918820095354028164) (lf 3359079) (lf 8781650062872800903194) (lf 918820095354028164)) (node (lf 417811) (lf 1135012668542779456) (lf 417811) (lf 417811)) (node (lf 6107619411) (lf 16577003528) (lf 6107619411) (lf 6107619411)) (node (lf 16174948529) (lf 7305604282303086018568) (lf 16174948529) (lf 16174948529))) (node (node (lf 8043492070650799079562) (lf 12885450816) (lf 8191246189211708604484) (lf 8043492070650799079562)) (node (lf 105016045559963) (lf 1135032463510175844) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967070875) (lf 12013649934) (lf 14967070875) (lf 14967070875)) (node (lf 17114833147) (lf 122055186694156) (lf 17114833147) (lf 17114833147))) (node (node (lf 55528894341157) (lf 1135014318951071772) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575599) (lf 123158187999296) (lf 12953575599) (lf 12953575599)) (node (lf 64328208785445) (lf 96768030072868) (lf 64328208785445) (lf 64328208785445)) (node (lf 3195139) (lf 792718206342217742) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 130855172161606) (lf 4630618117)) (node (lf 130303739076749) (lf 1135002772938129454) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679555) (lf 9372062976718496792620) (lf 1679555) (lf 1679555)) (node (lf 132507057823949) (lf 114357800198224) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5570256915) (lf 3342703) (lf 7674728330355460833316) (lf 5570256915)) (node (lf 1098981675319574692) (lf 1144024269602144328) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1761367) (lf 1112519958971924488) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 936845488643768328) (lf 2056419) (lf 2056419))) (node (node (lf 34636696870927) (lf 16107044931) (lf 8781587036667273412678) (lf 34636696870927)) (node (lf 68723570860077) (lf 1144050657881211000) (lf 68723570860077) (lf 68723570860077)) (node (lf 1567320846086340636) (lf 10335739930) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 8658067517) (lf 7674584201973245181964) (lf 8658067517) (lf 8658067517))) (node (node (lf 8412526037914533249156) (lf 1035914785042776094) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953559225) (lf 139653010145376) (lf 12953559225) (lf 12953559225)) (node (lf 130307497435301) (lf 90168543830052) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195149) (lf 7231970431693979353102) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134560903) (lf 3293515) (lf 7674584209669826576410) (lf 10134560903)) (node (lf 131403519221927) (lf 1135014320561684532) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027432077) (lf 9298239982621621616704) (lf 14027432077) (lf 14027432077)) (node (lf 62129856897071) (lf 7674476113383164837896) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10671546503) (lf 3473785) (lf 999889285820432420) (lf 10671546503)) (node (lf 1466535) (lf 1008923973604081750) (lf 1466535) (lf 1466535)) (node (lf 16711868629) (lf 96766419460108) (lf 16711868629) (lf 16711868629)) (node (lf 7852433461) (lf 8191246156226359771144) (lf 7852433461) (lf 7852433461))) (node (node (lf 122606218076303) (lf 954846693215076376) (lf 1071978765695696990) (lf 122606218076303)) (node (lf 106115557187741) (lf 138548935098396) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202699612319) (lf 16577495108) (lf 140202699612319) (lf 140202699612319)) (node (lf 115457138711704186634616894) (lf 7305793435686459179020) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1333096278779019300) (lf 1008913530189774888) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 11953868501719538221060) (lf 7379535384781250838556) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15504023721) (lf 891816085010481203) (lf 15504023721) (lf 15504023721)) (node (lf 3408153) (lf 8707863079980758712334) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 155655) (lf 3506473) (lf 122056797306916) (lf 155655)) (node (lf 3959808045) (lf 963877534184423468) (lf 3959808045) (lf 3959808045)) (node (lf 44535120453701) (lf 9371954888128416448552) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117024664419893416) (lf 936857579513495603) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 7379454317793297612932) (lf 3342685) (lf 8781532969282489057306) (lf 7379454317793297612932)) (node (lf 132504104607917) (lf 954870336271843392) (lf 132504104607917) (lf 132504104607917)) (node (lf 184725470445649) (lf 9372081032898448162936) (lf 184725470445649) (lf 184725470445649)) (node (lf 62129856946257) (lf 103363220307976) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 32437673615379) (lf 11543863340) (lf 1062971569662165086) (lf 32437673615379)) (node (lf 16711622837) (lf 1135030260728823904) (lf 16711622837) (lf 16711622837)) (node (lf 1117010369560772760) (lf 1062926485121556492) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2039929) (lf 7674485122781442850828) (lf 2039929) (lf 2039929))) (node (node (lf 1335331) (lf 900827138327379996) (lf 1335331) (lf 1335331)) (node (lf 1564735) (lf 105565196386356) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 806234503587856410) (lf 7181492323) (lf 7181492323)) (node (lf 70926889590881) (lf 1071933685718958092) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1204363) (lf 3424567) (lf 129754989428796) (lf 1204363)) (node (lf 33538124849165) (lf 810743599766863918) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912455598217) (lf 9371810775139363586092) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 108860242059334) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3539303) (lf 846773497975242788) (lf 1171471)) (node (lf 1466515) (lf 954873085252239432) (lf 1466515) (lf 1466515)) (node (lf 14698586323) (lf 846775145363636232) (lf 14698586323) (lf 14698586323)) (node (lf 974947) (lf 8781343808202534502408) (lf 974947) (lf 974947))) (node (node (lf 1286173) (lf 14228217940) (lf 8191291225207982391364) (lf 1286173)) (node (lf 1126004373065261234) (lf 1135033563021803622) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6510305365) (lf 96766553120782) (lf 6510305365) (lf 6510305365)) (node (lf 17114816747) (lf 6051225687487578062860) (lf 17114816747) (lf 17114816747))) (node (node (lf 88255274414894044026257412) (lf 774706006654812190) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819325087) (lf 139650862661696) (lf 12819325087) (lf 12819325087)) (node (lf 15369789637) (lf 882803944261713956) (lf 15369789637) (lf 15369789637)) (node (lf 3326211) (lf 6936714440123032567822) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 130855843250256) (lf 13221568645)) (node (lf 1062946280693858444) (lf 878307492533633076) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695939) (lf 9298023799943902789678) (lf 1695939) (lf 1695939)) (node (lf 139104127393965) (lf 1112519965682810988) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161240211) (lf 3539313) (lf 882795695508586532) (lf 14161240211)) (node (lf 516147) (lf 1026937272601968724) (lf 516147) (lf 516147)) (node (lf 12618104419007622332438) (lf 806222408020246540) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1859763) (lf 96766151098376) (lf 1859763) (lf 1859763))) (node (node (lf 10551960982613777399830) (lf 16912572540) (lf 999907977518104646) (lf 10551960982613777399830)) (node (lf 68723839311925) (lf 123155503644696) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825498701915) (lf 11006828580) (lf 69825498701915) (lf 69825498701915)) (node (lf 139104664527037) (lf 738667313292935180) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3154452519) (lf 1144001176099864606) (lf 3154452519) (lf 3154452519)) (node (lf 1597507) (lf 138554572243056) (lf 1597507) (lf 1597507)) (node (lf 13208400238163494748198) (lf 107764153450564) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3326221) (lf 8191237152325639897102) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208351879) (lf 3244369) (lf 882802294323183642) (lf 11208351879)) (node (lf 131403384938639) (lf 900827140340645946) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448519) (lf 9372081002112122585152) (lf 14027448519) (lf 14027448519)) (node (lf 13503584177088541573222) (lf 630578723212591112) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 153933305790472) (lf 3219847) (lf 882808892869345340) (lf 153933305790472)) (node (lf 2023615) (lf 1080981567642140758) (lf 2023615) (lf 2023615)) (node (lf 15101255833) (lf 846753703746043916) (lf 15101255833) (lf 15101255833)) (node (lf 16712114357) (lf 8191291192222633558024) (lf 16712114357) (lf 16712114357))) (node (node (lf 10671595673) (lf 1026927927625547800) (lf 10671595673) (lf 10671595673)) (node (lf 139100906021021) (lf 94569274638376) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371954918371161194654) (lf 16577511494) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1148555360443678942) (lf 8781532961585907662860) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 92919941079177) (lf 1080956278874701864) (lf 92919941079177) (lf 92919941079177)) (node (lf 7822338331541218279556) (lf 9150449837458353291292) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16711999689) (lf 1071960072789655603) (lf 16711999689) (lf 16711999689)) (node (lf 3522841) (lf 1071934785230585870) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 548883) (lf 3244331) (lf 12617908284) (lf 548883)) (node (lf 1342104577880981538) (lf 1026927928967725100) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 114912455614661) (lf 9371729710346070769708) (lf 114912455614661) (lf 114912455614661)) (node (lf 8255283307) (lf 999907980940656710) (lf 8255283307) (lf 8255283307))) (node (node (lf 1171595) (lf 3318163) (lf 8707755000186771390490) (lf 1171595)) (node (lf 1080961229026328744) (lf 1008913531800387648) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1080978823360118984) (lf 135800692301860) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16175194349) (lf 122054918258696) (lf 16175194349) (lf 16175194349))) (node (node (lf 10404224882845128286226) (lf 11677491246) (lf 129754184286316) (lf 10404224882845128286226)) (node (lf 12416524441) (lf 1144037459110920259) (lf 12416524441) (lf 12416524441)) (node (lf 778331) (lf 1071955127001006092) (lf 778331) (lf 778331)) (node (lf 2039993) (lf 639588121490604044) (lf 2039993) (lf 2039993))) (node (node (lf 11208532131) (lf 1008892087766876188) (lf 11208532131) (lf 11208532131)) (node (lf 8523358271) (lf 138550545711156) (lf 8523358271) (lf 8523358271)) (node (lf 8634112179769926238370) (lf 882803943590625306) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889394241) (lf 103363622961166) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1597587) (lf 3359035) (lf 114362363281476) (lf 1597587)) (node (lf 103915728511141) (lf 1008901983371526190) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712329) (lf 9150593961442522431532) (lf 1712329) (lf 1712329)) (node (lf 62129722662957) (lf 1112511167710609488) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1215997190170861574) (lf 3260781) (lf 999895885306118180) (lf 1215997190170861574)) (node (lf 11363716797751741530148) (lf 1026930679290298440) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8043744303020015894674) (lf 891811141637423112) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 111830139851395718072385586) (lf 7305649318299359805448) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4093878285) (lf 15033524320) (lf 8707863109667572662340) (lf 4093878285)) (node (lf 35738222026805) (lf 1135039056821846128) (lf 35738222026805) (lf 35738222026805)) (node (lf 6107602973) (lf 1112496869630050318) (lf 6107602973) (lf 6107602973)) (node (lf 16846119099) (lf 7305604284502109274124) (lf 16846119099) (lf 16846119099))) (node (node (lf 125906229469349) (lf 837756401438113822) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325151) (lf 131954818023496) (lf 17114325151) (lf 17114325151)) (node (lf 16443613413) (lf 936838887815667748) (lf 16443613413) (lf 16443613413)) (node (lf 3514795) (lf 8707601871202370748430) (lf 3514795) (lf 3514795)))) (node (node (node (lf 882795696314450053) (lf 3162439) (lf 14899216478) (lf 882795696314450053)) (node (lf 3154436111) (lf 1008913530995081268) (lf 3154436111) (lf 3154436111)) (node (lf 1794243) (lf 9372026952319524274228) (lf 1794243) (lf 1794243)) (node (lf 9298240007368015970476) (lf 5239505895649074839560) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 2080579607) (lf 3473779) (lf 8781541981979301953572) (lf 2080579607)) (node (lf 974871) (lf 1080980468130512980) (lf 974871) (lf 974871)) (node (lf 14430134423) (lf 806229005090111500) (lf 14430134423) (lf 14430134423)) (node (lf 8121131109) (lf 8781496930589865377800) (lf 8121131109) (lf 8121131109))) (node (node (lf 14966579355) (lf 17046683715) (lf 8707863116264642429008) (lf 14966579355)) (node (lf 68723570810925) (lf 102265050841116) (lf 68723570810925) (lf 68723570810925)) (node (lf 52232909938719) (lf 1441911) (lf 52232909938719) (lf 52232909938719)) (node (lf 139105000063164) (lf 999895883695505420) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 11745419427) (lf 783718703467708456) (lf 11745419427) (lf 11745419427)) (node (lf 811075) (lf 6346391613663047041048) (lf 811075) (lf 811075)) (node (lf 16040911015) (lf 114361223217232) (lf 16040911015) (lf 16040911015)) (node (lf 3260687) (lf 7674737325460087685134) (lf 3260687) (lf 3260687)))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 1062946279418331162) (lf 7305658333200028598407)) (node (lf 1071953480082833550) (lf 1026927929907249210) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14966972615) (lf 9372026963314640552008) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735783) (lf 792711608869699592) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 153935386189832) (lf 3441023) (lf 936856486444400708) (lf 153935386189832)) (node (lf 4362543157) (lf 1135024766928781398) (lf 4362543157) (lf 4362543157)) (node (lf 15101239497) (lf 882782500765073420) (lf 15101239497) (lf 15101239497)) (node (lf 16443547861) (lf 8707863076682223829000) (lf 16443547861) (lf 16443547861))) (node (node (lf 15100797081) (lf 1116976279800709144) (lf 15100797081) (lf 15100797081)) (node (lf 106115557073053) (lf 98967589650476) (lf 106115557073053) (lf 106115557073053)) (node (lf 1843297) (lf 16577593424) (lf 1843297) (lf 1843297)) (node (lf 9408965512754617893054) (lf 8707754992490189996044) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11342766217) (lf 1144006673658003496) (lf 11342766217) (lf 11342766217)) (node (lf 1630279) (lf 9150593952646429409308) (lf 1630279) (lf 1630279)) (node (lf 16175112393) (lf 891820486345408580) (lf 16175112393) (lf 16175112393)) (node (lf 3293467) (lf 107762474844186) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1138821) (lf 3440943) (lf 14899609694) (lf 1138821)) (node (lf 1342130966965370914) (lf 1080971124496269356) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14027399367) (lf 9150395803058917769260) (lf 14027399367) (lf 14027399367)) (node (lf 909419) (lf 1062958371697426502) (lf 909419) (lf 909419))) (node (node (lf 147337511018500) (lf 3391845) (lf 8707800036183045177370) (lf 147337511018500)) (node (lf 1466419) (lf 1080969473014235200) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 806221308240166920) (lf 1728595) (lf 1728595)) (node (lf 16175194289) (lf 6051225685288554807304) (lf 16175194289) (lf 16175194289))) (node (node (lf 10404369013426501148690) (lf 13087703092) (lf 8781532987974186729532) (lf 10404369013426501148690)) (node (lf 4094124059) (lf 1080989264223535204) (lf 4094124059) (lf 4094124059)) (node (lf 8255168603) (lf 98415686975500) (lf 8255168603) (lf 8255168603)) (node (lf 8389615675) (lf 103363488743436) (lf 8389615675) (lf 8389615675))) (node (node (lf 55528088969251) (lf 1080949681804935196) (lf 55528088969251) (lf 55528088969251)) (node (lf 4228243487) (lf 125356808634426) (lf 4228243487) (lf 4228243487)) (node (lf 55531981545509) (lf 1071955127940530202) (lf 55531981545509) (lf 55531981545509)) (node (lf 70926084087873) (lf 122055320911886) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 872488965) (lf 3309885) (lf 13154385988) (lf 872488965)) (node (lf 130304812916909) (lf 1080959577409585198) (lf 130304812916909) (lf 130304812916909)) (node (lf 876611) (lf 9150666019036560490540) (lf 876611) (lf 876611)) (node (lf 13429788191944845590572) (lf 1071971068510322768) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 927837190347636870) (lf 3211631) (lf 7305757420083579682852) (lf 927837190347636870)) (node (lf 846777897163571364) (lf 1117002671837872200) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1531287650685304900) (lf 999897532694511624) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2007251) (lf 8781388844198808289288) (lf 2007251) (lf 2007251))) (node (node (lf 12684861581) (lf 15302418532) (lf 1062957272789778500) (lf 12684861581)) (node (lf 33539064504365) (lf 1144046259834699888) (lf 33539064504365) (lf 33539064504365)) (node (lf 8389304349) (lf 1112518859862933518) (lf 8389304349) (lf 8389304349)) (node (lf 68727732019261) (lf 792723703766220812) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 125906229436549) (lf 963857191004717086) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441222253865320504) (lf 123159530176596) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16443547813) (lf 1062939679261089828) (lf 16443547813) (lf 16443547813)) (node (lf 3211529) (lf 936845489046421518) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764852231) (lf 3162443) (lf 792723704705744922) (lf 4764852231)) (node (lf 61026049777679) (lf 1080971125033140276) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925259) (lf 8855446067257749012544) (lf 1925259) (lf 1925259)) (node (lf 62129856929895) (lf 792710509358055432) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5838659603) (lf 3375481) (lf 8781587017975575740452) (lf 5838659603)) (node (lf 1515687) (lf 1135023663659057236) (lf 1515687) (lf 1515687)) (node (lf 122609976631447) (lf 738667312688955404) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566549) (lf 8707745983091911983112) (lf 8389566549) (lf 8389566549))) (node (node (lf 14966579343) (lf 783709907374686232) (lf 1062963869859545168) (lf 14966579343)) (node (lf 95509714816837451367415836) (lf 123155772080156) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 12913288357932669026334) (lf 16577429564) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 70927023726687) (lf 7231970430594467725324) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 8486285992611741450374) (lf 900827139132686376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1859779) (lf 6641602571436743295004) (lf 1859779) (lf 1859779)) (node (lf 9076870067985174806694) (lf 129754184212588) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391763) (lf 891790800135438350) (lf 3391763) (lf 3391763)))) (node (node (node (lf 9740205143286557491204) (lf 3424599) (lf 7305757414586021543962) (lf 9740205143286557491204)) (node (lf 97318524526761) (lf 1135009370007896122) (lf 97318524526761) (lf 97318524526761)) (node (lf 14966972559) (lf 9298240000213807661152) (lf 14966972559) (lf 14966972559)) (node (lf 9372026984762366017742) (lf 7674485120582419595272) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1253513) (lf 13087473688) (lf 936857585956028486) (lf 1253513)) (node (lf 4362543145) (lf 1026943873429831776) (lf 4362543145) (lf 4362543145)) (node (lf 16711852185) (lf 891789700019830796) (lf 16711852185) (lf 16711852185)) (node (lf 991351) (lf 1062924287440945160) (lf 991351) (lf 991351))) (node (node (lf 15101075613) (lf 1143997877564981272) (lf 15101075613) (lf 15101075613)) (node (lf 139100905971885) (lf 123156845821996) (lf 139100905971885) (lf 139100905971885)) (node (lf 8657838161) (lf 15838666860) (lf 8657838161) (lf 8657838161)) (node (lf 70927023841345) (lf 8707800028486463782924) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 101716168319113) (lf 878300894926897196) (lf 101716168319113) (lf 101716168319113)) (node (lf 12027736542807803314182) (lf 9372026939125384740892) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16712081609) (lf 1112511166905303108) (lf 16712081609) (lf 16712081609)) (node (lf 3178789) (lf 129752707727386) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155653) (lf 3375401) (lf 107763145932836) (lf 155653)) (node (lf 11879653513) (lf 900827139401121836) (lf 11879653513) (lf 11879653513)) (node (lf 8486466154191170060422) (lf 8486276979910565527582) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117024664420122792) (lf 1071964471440556100) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 756688309476966532) (lf 3195229) (lf 7674728324857902694426) (lf 756688309476966532)) (node (lf 132504104607919) (lf 900825483422752832) (lf 132504104607919) (lf 132504104607919)) (node (lf 1513271053890756680) (lf 9298276037806919712880) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 9372022478413690945710) (lf 84671522357256) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 50029859676187) (lf 13087522846) (lf 999913478297469008) (lf 50029859676187)) (node (lf 8120639513) (lf 1080987068958376032) (lf 8120639513) (lf 8120639513)) (node (lf 1117015867253227720) (lf 999897532962947084) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2089207) (lf 792711609138135052) (lf 2089207) (lf 2089207))) (node (node (lf 123158188507292) (lf 783712106397941788) (lf 123158188507292) (lf 123158188507292)) (node (lf 9298023808194401697948) (lf 139649520484396) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1859683) (lf 1466496) (lf 1859683) (lf 1859683)) (node (lf 70927023743041) (lf 999876091680899084) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1204359) (lf 3506485) (lf 108864268189756) (lf 1204359)) (node (lf 4094009357) (lf 1144008872681259052) (lf 4094009357) (lf 4094009357)) (node (lf 13490512009) (lf 8855301941074556616748) (lf 13490512009) (lf 13490512009)) (node (lf 16846266603) (lf 1112519963132674118) (lf 16846266603) (lf 16846266603))) (node (node (lf 918828891447050372) (lf 3408231) (lf 999883788262293530) (lf 918828891447050372)) (node (lf 1482931) (lf 1135014321366990912) (lf 1482931) (lf 1482931)) (node (lf 5839151123) (lf 806229004821676040) (lf 5839151123) (lf 5839151123)) (node (lf 1085498367919390896) (lf 7674539163777948139528) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 8043618172539944263818) (lf 13087801408) (lf 8707755023276515573828) (lf 8043618172539944263818)) (node (lf 138001394393243) (lf 1144039659006836836) (lf 138001394393243) (lf 138001394393243)) (node (lf 14698569883) (lf 9530433550) (lf 14698569883) (lf 14698569883)) (node (lf 16980599019) (lf 129751768203276) (lf 16980599019) (lf 16980599019))) (node (node (lf 88253503491431971867082756) (lf 1144000076588236828) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575583) (lf 131954281152576) (lf 12953575583) (lf 12953575583)) (node (lf 13134604257418382426180) (lf 135801498533924) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3227907) (lf 7231817309306648477710) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 13288603718) (lf 4630814725)) (node (lf 130304812884109) (lf 1144009972192886830) (lf 130304812884109) (lf 130304812884109)) (node (lf 1794253) (lf 9372080991117006307372) (lf 1794253) (lf 1794253)) (node (lf 132507057823917) (lf 135803645722704) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10109185075051814371347) (lf 3441009) (lf 8191237164420267802660) (lf 10109185075051814371347)) (node (lf 466995) (lf 963886877818667092) (lf 466995) (lf 466995)) (node (lf 52232641470535) (lf 98415418540040) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056403) (lf 999895883427069960) (lf 2056403) (lf 2056403))) (node (node (lf 52228882915343) (lf 16107724912) (lf 936857582734803014) (lf 52228882915343)) (node (lf 68723570860061) (lf 1144052853146370172) (lf 68723570860061) (lf 68723570860061)) (node (lf 1567320846488993820) (lf 16577151002) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 8389566573) (lf 8191093036038052151308) (lf 8389566573) (lf 8389566573))) (node (node (lf 8412526040113556504708) (lf 1080950781316562974) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559217) (lf 131956697071716) (lf 12953559217) (lf 12953559217)) (node (lf 9003074083391570215076) (lf 98417297588260) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244301) (lf 7305757407988951777294) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208302727) (lf 3342667) (lf 8191093043734633545754) (lf 11208302727)) (node (lf 105015240155279) (lf 1144013270727770164) (lf 105015240155279) (lf 105015240155279)) (node (lf 15906480325) (lf 9372026958916594040896) (lf 15906480325) (lf 15906480325)) (node (lf 69826572574767) (lf 8190984947447971807240) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14429708439) (lf 3506553) (lf 8781713118765142343716) (lf 14429708439)) (node (lf 1466519) (lf 1008923977362178134) (lf 1466519) (lf 1466519)) (node (lf 14430150809) (lf 135801498337292) (lf 14430150809) (lf 14430150809)) (node (lf 16980582645) (lf 8707754990291166740488) (lf 16980582645) (lf 16980582645))) (node (node (lf 122608365592731) (lf 954870333587488792) (lf 1071986462277091436) (lf 122608365592731)) (node (lf 139101174472891) (lf 139648446742556) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202699579551) (lf 13288128563) (lf 140202699579551) (lf 140202699579551)) (node (lf 140204578824415) (lf 7674728317161321299980) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10920724715757726105608) (lf 1026913083346157608) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 11953940559313576148996) (lf 7379562406379015110684) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712081639) (lf 891816092325429308) (lf 16712081639) (lf 16712081639)) (node (lf 3424537) (lf 999877191192526862) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 286727) (lf 3522857) (lf 129753378816036) (lf 286727)) (node (lf 7181033517) (lf 1008900883859898412) (lf 7181033517) (lf 7181033517)) (node (lf 40136939708425) (lf 6641611587432091074604) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664285675688) (lf 936857586157355078) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 900812294652502150) (lf 3162463) (lf 882790197950447642) (lf 900812294652502150)) (node (lf 132504104607913) (lf 963875882702389312) (lf 132504104607913) (lf 132504104607913)) (node (lf 1513271053890756680) (lf 98415686901772) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 70926084202577) (lf 107761266884616) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 50029859659795) (lf 11543273516) (lf 1071978768916922462) (lf 50029859659795)) (node (lf 12953526441) (lf 1135030259721961539) (lf 12953526441) (lf 12953526441)) (node (lf 1117015867253129368) (lf 1062926485860220940) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 1693423836756623476) (lf 8190993956846249820172) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 303139) (lf 954870333855924252) (lf 303139) (lf 303139)) (node (lf 4362592315) (lf 109963242962996) (lf 4362592315) (lf 4362592315)) (node (lf 15504023779) (lf 98418103107610) (lf 15504023779) (lf 15504023779)) (node (lf 70926889590849) (lf 84671925010446) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1335435) (lf 3473719) (lf 130854501072956) (lf 1335435)) (node (lf 59927477723173) (lf 864786795295408174) (lf 59927477723173) (lf 59927477723173)) (node (lf 1646789) (lf 8265042159511796252716) (lf 1646789) (lf 1646789)) (node (lf 62129722712165) (lf 135802974634054) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 148436083138566) (lf 3178861) (lf 882802294994272292) (lf 148436083138566)) (node (lf 1482805) (lf 963880284506996808) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 882803942382665736) (lf 14295916691) (lf 14295916691)) (node (lf 811091) (lf 693629117995892744) (lf 811091) (lf 811091))) (node (node (lf 33537051025421) (lf 14228676692) (lf 8707800059272789360708) (lf 33537051025421)) (node (lf 1126003273486450842) (lf 1144040758518464614) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8389402715) (lf 846754799298174990) (lf 8389402715) (lf 8389402715)) (node (lf 17114816731) (lf 792718206208000012) (lf 17114816731) (lf 17114816731))) (node (node (lf 125905424130211) (lf 878296495940796446) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114325179) (lf 117661166649416) (lf 17114325179) (lf 17114325179)) (node (lf 15369789605) (lf 1112496871106445348) (lf 15369789605) (lf 15369789605)) (node (lf 3416479) (lf 7231862345302922264590) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074117765) (lf 3260741) (lf 13959692368) (lf 11074117765)) (node (lf 1062952877965025420) (lf 900827139937992756) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1794255) (lf 9298059828740921819182) (lf 1794255) (lf 1794255)) (node (lf 9298240007368016167116) (lf 135805524770924) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 945853788618670227) (lf 3359091) (lf 7674737337554715590692) (lf 945853788618670227)) (node (lf 417831) (lf 1026937276360065108) (lf 417831) (lf 417831)) (node (lf 12618104422856248573974) (lf 639588120886624268) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9224480056518695862450) (lf 7231970428395444469768) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10671579287) (lf 16912449603) (lf 8781713137456840015942) (lf 10671579287)) (node (lf 35738221912093) (lf 94568469331996) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825498701911) (lf 16577232932) (lf 69825498701911) (lf 69825498701911)) (node (lf 139105000128748) (lf 882802293383659532) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 6912548903) (lf 1144021518340046878) (lf 6912548903) (lf 6912548903)) (node (lf 565315) (lf 139654083887216) (lf 565315) (lf 565315)) (node (lf 16040911075) (lf 135802840809540) (lf 16040911075) (lf 16040911075)) (node (lf 3162383) (lf 8707745986390446866446) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355835527) (lf 3260753) (lf 891809493577941018) (lf 13355835527)) (node (lf 131404458745999) (lf 954870335869190202) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966989007) (lf 8855446071655795523656) (lf 14966989007) (lf 14966989007)) (node (lf 13503521126143666995246) (lf 78074452492296) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 153935386189846) (lf 3416479) (lf 1062952877964492860) (lf 153935386189846)) (node (lf 1368215) (lf 1080981571400237142) (lf 1368215) (lf 1368215)) (node (lf 16711868617) (lf 1112492471449255948) (lf 16711868617) (lf 16711868617)) (node (lf 16980549861) (lf 8707800026287440527368) (lf 16980549861) (lf 16980549861))) (node (node (lf 12953313437) (lf 1035911486507892760) (lf 12953313437) (lf 12953313437)) (node (lf 106115557138605) (lf 102265856147496) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371954918371161129118) (lf 13959299123) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 1148555360443678910) (lf 882782501369053196) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 11342766245) (lf 1080971124227833896) (lf 11342766245) (lf 11342766245)) (node (lf 8412634141899923931268) (lf 8855337961075482624028) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16711999657) (lf 1071960077420576828) (lf 16711999657) (lf 16711999657)) (node (lf 3162395) (lf 90170288537626) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548899) (lf 3260715) (lf 13154779204) (lf 548899)) (node (lf 1342130966160048162) (lf 1035935128222482476) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 13490512069) (lf 6862999537914772619308) (lf 13490512069) (lf 13490512069)) (node (lf 893035) (lf 999907976914124870) (lf 893035) (lf 893035))) (node (node (lf 1269899) (lf 3342687) (lf 8781541976481743814682) (lf 1269899)) (node (lf 1080969475564880044) (lf 1026926277485690944) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1080987069898670284) (lf 108863664611398) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192107217) (lf 129751499767816) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10404368998033204142098) (lf 13087653934) (lf 130853695914094) (lf 10404368998033204142098)) (node (lf 16711622825) (lf 1144037463741677664) (lf 16711622825) (lf 16711622825)) (node (lf 745555) (lf 1071933685114978316) (lf 745555) (lf 745555)) (node (lf 2056315) (lf 84671790792716) (lf 2056315) (lf 2056315))) (node (node (lf 15235063971) (lf 1008913529384468508) (lf 15235063971) (lf 15235063971)) (node (lf 4228341807) (lf 105565599039546) (lf 4228341807) (lf 4228341807)) (node (lf 1876069) (lf 891811142845382682) (lf 1876069) (lf 1876069)) (node (lf 70926621089889) (lf 107761669537806) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1597603) (lf 3440955) (lf 122058944790596) (lf 1597603)) (node (lf 97318390243469) (lf 1008913530592428078) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399305) (lf 9298167914032467279916) (lf 14027399305) (lf 14027399305)) (node (lf 13429788193594314408036) (lf 1062963873282097232) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 113811198828687) (lf 3309933) (lf 1062946280089419812) (lf 113811198828687)) (node (lf 103916265447589) (lf 1035937878545055816) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 1112497968739041288) (lf 1744981) (lf 1744981)) (node (lf 2023669) (lf 7674584199774221926408) (lf 2023669) (lf 2023669))) (node (node (lf 10537361549) (lf 15033172035) (lf 8781650085962545086532) (lf 10537361549)) (node (lf 35738222026797) (lf 1135039060579942512) (lf 35738222026797) (lf 35738222026797)) (node (lf 8389402709) (lf 891811142040076302) (lf 8389402709) (lf 8389402709)) (node (lf 9372081034554964132026) (lf 7674539165976971395084) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 125905424130181) (lf 864777999202385950) (lf 125905424130181) (lf 125905424130181)) (node (lf 9371810785588751483038) (lf 136352864600136) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15906676933) (lf 936847139790258212) (lf 15906676933) (lf 15906676933)) (node (lf 3383707) (lf 738668412804562958) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 3211591) (lf 130857722298476) (lf 1105927)) (node (lf 7449468967) (lf 1026919680415924276) (lf 7449468967) (lf 7449468967)) (node (lf 1925315) (lf 9371954898024021098554) (lf 1925315) (lf 1925315)) (node (lf 9298226494919463764140) (lf 76974940848136) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1677910023) (lf 3506547) (lf 891802894763343908) (lf 1677910023)) (node (lf 93696104730989123072213014) (lf 1080980471888609364) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967038151) (lf 1112473779751305228) (lf 14967038151) (lf 14967038151)) (node (lf 8121131093) (lf 7305793433487435923464) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671546511) (lf 17047249022) (lf 8781650092559614853200) (lf 10671546511)) (node (lf 68723570810909) (lf 105563585773596) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825364418591) (lf 2023600) (lf 69825364418591) (lf 69825364418591)) (node (lf 1139548161054703804) (lf 1062946278478807052) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15503515811) (lf 810740301231980584) (lf 15503515811) (lf 15503515811)) (node (lf 1614019) (lf 6641602569237720039448) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 135804585640030) (lf 15503777959) (lf 15503777959)) (node (lf 3293455) (lf 8191246159524894654478) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122313) (lf 3490133) (lf 1071953478673088538) (lf 1122313)) (node (lf 1071961176731410574) (lf 1080966174479351866) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16040714439) (lf 9372026971011221946454) (lf 16040714439) (lf 16040714439)) (node (lf 132507192058031) (lf 6936615357632695353352) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10268893321) (lf 3211649) (lf 999906881227702340) (lf 10268893321)) (node (lf 3825639465) (lf 1144031962425442390) (lf 3825639465) (lf 3825639465)) (node (lf 16711950549) (lf 1112496869495832588) (lf 16711950549) (lf 16711950549)) (node (lf 16443547829) (lf 8781650052977196253192) (lf 16443547829) (lf 16443547829))) (node (node (lf 15101075615) (lf 1116999920173121560) (lf 15101075615) (lf 15101075615)) (node (lf 139101174472877) (lf 102266124582956) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510338129) (lf 14899634270) (lf 6510338129) (lf 6510338129)) (node (lf 70927023841401) (lf 8781541968785162420236) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 101716705222821) (lf 1144021519011135528) (lf 101716705222821) (lf 101716705222821)) (node (lf 56630687899719) (lf 9371954881531346681884) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175112361) (lf 1112497972765573188) (lf 16175112361) (lf 16175112361)) (node (lf 3326235) (lf 108861986488346) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1204357) (lf 3522863) (lf 15839133804) (lf 1204357)) (node (lf 1417261) (lf 1116987274916986924) (lf 1417261) (lf 1417261)) (node (lf 14027399367) (lf 9297969755648862617644) (lf 14027399367) (lf 14027399367)) (node (lf 876643) (lf 1112518863621029958) (lf 876643) (lf 876643))) (node (node (lf 147337511141389) (lf 3457381) (lf 8781587012478017601562) (lf 147337511141389)) (node (lf 434227) (lf 1080971125838446656) (lf 434227) (lf 434227)) (node (lf 5839167571) (lf 9127223304) (lf 5839167571) (lf 5839167571)) (node (lf 16175177937) (lf 792718205939564552) (lf 16175177937) (lf 16175177937))) (node (node (lf 87421711769747) (lf 12483387450) (lf 882808889648119868) (lf 87421711769747)) (node (lf 4228341787) (lf 1080989267981631588) (lf 4228341787) (lf 4228341787)) (node (lf 6376087579) (lf 76974404853772) (lf 6376087579) (lf 6376087579)) (node (lf 8523833451) (lf 107761535320076) (lf 8523833451) (lf 8523833451))) (node (node (lf 29140078370853) (lf 1080971123422527516) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341871) (lf 131953878499386) (lf 8523341871) (lf 8523341871)) (node (lf 64328745918533) (lf 1112519960179884058) (lf 64328745918533) (lf 64328745918533)) (node (lf 116061638510497148659695712) (lf 129751902421006) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 114362497499206) (lf 2483101701)) (node (lf 130304007577741) (lf 1080959575597277230) (lf 130304007577741) (lf 130304007577741)) (node (lf 876635) (lf 9298239971626505338924) (lf 876635) (lf 876635)) (node (lf 13429788193594314358828) (lf 1112519963803762768) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 927837191354310794) (lf 3260783) (lf 8707709969688055742500) (lf 927837191354310794)) (node (lf 9002857885867424759972) (lf 1135017066589290568) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916741) (lf 1112511162878771208) (lf 14295916741) (lf 14295916741)) (node (lf 2007219) (lf 738665114269679624) (lf 2007219) (lf 2007219))) (node (node (lf 103364630364300) (lf 15436177510) (lf 1071964472044535876) (lf 103364630364300)) (node (lf 33539064504349) (lf 1135043454868357240) (lf 33539064504349) (lf 33539064504349)) (node (lf 1567320846489043028) (lf 98415821193230) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 8658067573) (lf 6936714439023520940044) (lf 8658067573) (lf 8658067573))) (node (node (lf 6641602578041397330052) (lf 1008913529518686238) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575613) (lf 131956428636256) (lf 12953575613) (lf 12953575613)) (node (lf 15369543845) (lf 1062939679999754276) (lf 15369543845) (lf 15369543845)) (node (lf 3227913) (lf 999895883829723150) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4765048839) (lf 3195211) (lf 6936714446720102334490) (lf 4765048839)) (node (lf 61027123585039) (lf 1116991672963498036) (lf 61027123585039) (lf 61027123585039)) (node (lf 8634058124478226382986) (lf 9150593972437638709312) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 69826572574827) (lf 6936606350433440595976) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5838725143) (lf 3408249) (lf 936838891037130788) (lf 5838725143)) (node (lf 1515671) (lf 1135023667417153620) (lf 1515671) (lf 1515671)) (node (lf 122609976533143) (lf 1112479277309526028) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566517) (lf 8781532959386884407304) (lf 8389566517) (lf 8389566517))) (node (node (lf 14966841503) (lf 864774700667502616) (lf 1071971069114302544) (lf 14966841503)) (node (lf 95509714830349899516968988) (lf 125354795368476) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140202833862871) (lf 13153894451) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023726655) (lf 7305757406889440149516) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 1384489) (lf 954855489308098600) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 6862963500321660567580) (lf 1613893) (lf 1613893)) (node (lf 16175128805) (lf 135805525164140) (lf 16175128805) (lf 16175128805)) (node (lf 3424531) (lf 8191291195521168441358) (lf 3424531) (lf 3424531)))) (node (node (node (lf 9740205152082650513412) (lf 3473751) (lf 8191201130125690634266) (lf 9740205152082650513412)) (node (lf 106114751783085) (lf 1135014320964337722) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714383) (lf 9372026976508780085344) (lf 16040714383) (lf 16040714383)) (node (lf 9372026984762366017710) (lf 8190993954647226564616) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1515673) (lf 10470121500) (lf 999907980739330118) (lf 1515673)) (node (lf 4362543129) (lf 1035951068926492768) (lf 4362543129) (lf 4362543129)) (node (lf 16711950537) (lf 1112497969007476748) (lf 16711950537) (lf 16711950537)) (node (lf 1040503) (lf 1071931486695702536) (lf 1040503) (lf 1040503))) (node (node (lf 15101075609) (lf 756690508633669660) (lf 15101075609) (lf 15101075609)) (node (lf 139100905971869) (lf 125355869110316) (lf 139100905971869) (lf 139100905971869)) (node (lf 15101321425) (lf 16577822828) (lf 15101321425) (lf 15101321425)) (node (lf 70927023808625) (lf 8781587004781436207116) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 12416524453) (lf 878304193461829676) (lf 12416524453) (lf 12416524453)) (node (lf 12027736550504384708614) (lf 6420241643651337650206) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712081577) (lf 1062957271447273523) (lf 16712081577) (lf 16712081577)) (node (lf 3195173) (lf 130852219371546) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 286725) (lf 3408169) (lf 108862657576996) (lf 286725)) (node (lf 12416524425) (lf 954857688331354156) (lf 12416524425) (lf 12416524425)) (node (lf 8486466157489704943750) (lf 9371720695450234617886) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1080990369708572840) (lf 1112519962998456388) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 900803497552822404) (lf 3277149) (lf 8191237158922709663770) (lf 900803497552822404)) (node (lf 106114751766697) (lf 900827140743299136) (lf 106114751766697) (lf 106114751766697)) (node (lf 184724396580936) (lf 9372063014101892137072) (lf 184724396580936) (lf 184724396580936)) (node (lf 1974385) (lf 90169080578056) (lf 1974385) (lf 1974385))) (node (node (lf 32437539397651) (lf 11275427880) (lf 1062963873080770640) (lf 32437539397651)) (node (lf 12953526453) (lf 1117015862219309152) (lf 12953526453) (lf 12953526453)) (node (lf 1008923978503880856) (lf 999876091076919308) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2023655) (lf 7231763265011608305676) (lf 2023655) (lf 2023655))) (node (node (lf 123158188507288) (lf 878304192388087836) (lf 123158188507288) (lf 123158188507288)) (node (lf 9298023808194401632412) (lf 138550143057966) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6913040483) (lf 1048695) (lf 6913040483) (lf 6913040483)) (node (lf 70927023611969) (lf 8781713105571002810380) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1335431) (lf 3359031) (lf 114361826410556) (lf 1335431)) (node (lf 7315365933) (lf 1144008871808360492) (lf 7315365933) (lf 7315365933)) (node (lf 14027399365) (lf 9150449846254446313516) (lf 14027399365) (lf 14027399365)) (node (lf 16040943843) (lf 108860241657907) (lf 16040943843) (lf 16040943843))) (node (node (lf 918828892453707914) (lf 3424615) (lf 8781713113267584204826) (lf 918828892453707914)) (node (lf 1532083) (lf 1144019867797536832) (lf 1532083) (lf 1532083)) (node (lf 6107586579) (lf 806234502379896840) (lf 6107586579) (lf 6107586579)) (node (lf 958547) (lf 8191047997842755108872) (lf 958547) (lf 958547))) (node (node (lf 8043618171440365453450) (lf 13422911560) (lf 8781541999571487998020) (lf 8043618171440365453450)) (node (lf 138001528610971) (lf 1144039662764933220) (lf 138001528610971) (lf 138001528610971)) (node (lf 16846119067) (lf 806229005224329230) (lf 16846119067) (lf 16846119067)) (node (lf 16980599003) (lf 130851279847436) (lf 16980599003) (lf 16980599003))) (node (node (lf 88255274378863047984037892) (lf 1144021518205829148) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114341567) (lf 136352327729216) (lf 17114341567) (lf 17114341567)) (node (lf 13134604257418382426148) (lf 846766893926080548) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3252619) (lf 7305604285601620901902) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 122059750096976) (lf 9463472261)) (node (lf 846773498580074636) (lf 837768496066019380) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1925325) (lf 9297969756748374245422) (lf 1925325) (lf 1925325)) (node (lf 139104396091565) (lf 122057804218462) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10403111059) (lf 3457393) (lf 8707745998485074772004) (lf 10403111059)) (node (lf 466967) (lf 963886881576763476) (lf 466967) (lf 466967)) (node (lf 52232641372183) (lf 135798813884424) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056371) (lf 1062946278210371592) (lf 2056371) (lf 2056371))) (node (node (lf 52228882882575) (lf 16644137080) (lf 8707863110767084290118) (lf 52228882882575)) (node (lf 35738221977645) (lf 1144052856904466556) (lf 35738221977645) (lf 35738221977645)) (node (lf 1826911) (lf 11006271524) (lf 1826911) (lf 1826911)) (node (lf 8389500989) (lf 8707601870102859120652) (lf 8389500989) (lf 8389500989))) (node (node (lf 8412526040113757855876) (lf 1080971123556745246) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953526449) (lf 139653278580836) (lf 12953526449) (lf 12953526449)) (node (lf 1892455) (lf 90168544387108) (lf 1892455) (lf 1892455)) (node (lf 3260685) (lf 7305793436785970806798) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13355786375) (lf 3178833) (lf 8707601877799440515098) (lf 13355786375)) (node (lf 131404458762415) (lf 1144021519816441908) (lf 131404458762415) (lf 131404458762415)) (node (lf 13758931085) (lf 9298276011418640646208) (lf 13758931085) (lf 13758931085)) (node (lf 61030076833839) (lf 8707493781512778776584) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7895918115861830975622) (lf 3539321) (lf 1062939680603734052) (lf 7895918115861830975622)) (node (lf 1564839) (lf 1026938372113596502) (lf 1564839) (lf 1564839)) (node (lf 15101255881) (lf 846753699786547212) (lf 15101255881) (lf 15101255881)) (node (lf 16712114405) (lf 8781541966586139164680) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606218043535) (lf 1008913529116033048) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100906021045) (lf 109961766567966) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918371161194702) (lf 13289021510) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 140204578824383) (lf 8191237151226128269324) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1333096278779019272) (lf 1026927928699289640) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 11953940565910645915652) (lf 8265006121918684200988) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175128777) (lf 891816088298897468) (lf 16175128777) (lf 16175128777)) (node (lf 3473689) (lf 8781713106670514438158) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 548871) (lf 3162411) (lf 130852890460196) (lf 548871)) (node (lf 7181017123) (lf 1008913530458210348) (lf 7181017123) (lf 7181017123)) (node (lf 44535120453641) (lf 8412499018511429255212) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925227) (lf 936857582130823238) (lf 1925227) (lf 1925227))) (node (node (lf 900812294652502148) (lf 3211615) (lf 7674737332057157451802) (lf 900812294652502148)) (node (lf 864788446912544936) (lf 1008911878976176192) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8855446076609906966728) (lf 1466487) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 70926084186193) (lf 108860778528776) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 50031738740763) (lf 13087637548) (lf 122057602891870) (lf 50031738740763)) (node (lf 12953526425) (lf 1135030264486920288) (lf 12953526425) (lf 12953526425)) (node (lf 1117015867118911640) (lf 1112518859728715788) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 1693419988264583224) (lf 8707502790911056789516) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 319523) (lf 963856091493089308) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 123157382692916) (lf 4362592303) (lf 4362592303)) (node (lf 15504007331) (lf 846761396367941658) (lf 15504007331) (lf 15504007331)) (node (lf 70926889525345) (lf 90169483231246) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1597579) (lf 3506487) (lf 12617515068) (lf 1597579)) (node (lf 59926403915789) (lf 900827139535339566) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490495625) (lf 8855337969871575646252) (lf 13490495625) (lf 13490495625)) (node (lf 59930565189677) (lf 999913478498795600) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 148437156880390) (lf 3195245) (lf 891809494249029668) (lf 148437156880390)) (node (lf 93091568025198314593337380) (lf 1008916277022687304) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698602707) (lf 1112496869227397128) (lf 14698602707) (lf 14698602707)) (node (lf 811059) (lf 6936714436824497684488) (lf 811059) (lf 811059))) (node (node (lf 1946378253) (lf 14362435670) (lf 8781587035567761784900) (lf 1946378253)) (node (lf 1126004372998078618) (lf 1117024658312331376) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510305309) (lf 846775145766289422) (lf 6510305309) (lf 6510305309)) (node (lf 17114816699) (lf 6936669403027247153164) (lf 17114816699) (lf 17114816699))) (node (node (lf 99517413499043) (lf 783713205909569566) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819226783) (lf 123158724870216) (lf 12819226783) (lf 12819226783)) (node (lf 130307497681093) (lf 891811143516471332) (lf 130307497681093) (lf 130307497681093)) (node (lf 3449251) (lf 7305649321597894688782) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 129757271130206) (lf 13221601413)) (node (lf 1062952877763625100) (lf 954870335466537012) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1925327) (lf 8855274923874838855732) (lf 1925327) (lf 1925327)) (node (lf 9298240007368016167084) (lf 130853897240686) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1237015) (lf 3391859) (lf 8191246171619522560036) (lf 1237015)) (node (lf 417815) (lf 1035944471856726100) (lf 417815) (lf 417815)) (node (lf 14967038163) (lf 1112467182681440268) (lf 14967038163) (lf 14967038163)) (node (lf 2007157) (lf 7305757404690416893960) (lf 2007157) (lf 2007157))) (node (node (lf 10671579279) (lf 16913031292) (lf 1062958372301406278) (lf 10671579279)) (node (lf 68723839311917) (lf 95667980976156) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332690001951) (lf 1441843) (lf 53332690001951) (lf 53332690001951)) (node (lf 1139548161054703804) (lf 891809492638416908) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 6912598055) (lf 774711504212951080) (lf 6912598055) (lf 6912598055)) (node (lf 581699) (lf 138555109113976) (lf 581699) (lf 581699)) (node (lf 15504007367) (lf 108863462883379) (lf 15504007367) (lf 15504007367)) (node (lf 3211535) (lf 8781532962685419290638) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355901063) (lf 3293521) (lf 936845489851727898) (lf 13355901063)) (node (lf 855780697969049742) (lf 1008908580441292858) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16040730831) (lf 9298167929425630068808) (lf 16040730831) (lf 16040730831)) (node (lf 13503584177088541573166) (lf 5682236760618164142088) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1261038683667218440) (lf 3383707) (lf 103365905219644) (lf 1261038683667218440)) (node (lf 2023591) (lf 1117010364661170262) (lf 2023591) (lf 2023591)) (node (lf 14430052505) (lf 882782497342382092) (lf 14430052505) (lf 14430052505)) (node (lf 16980549845) (lf 8781587002582412951560) (lf 16980549845) (lf 16980549845))) (node (node (lf 15100797085) (lf 1080947482781679640) (lf 15100797085) (lf 15100797085)) (node (lf 106115557138589) (lf 138549740404776) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918370892693662) (lf 13960110160) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 1148555360443547838) (lf 7674737324360576057356) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 97318121824393) (lf 1134999474403246120) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670170696942895236) (lf 9371846795140289593372) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503794345) (lf 103362683437107) (lf 15503794345) (lf 15503794345)) (node (lf 3195163) (lf 11812421658) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 9518817198302440767492) (lf 3309867) (lf 13288996934) (lf 9518817198302440767492)) (node (lf 1342130966965370924) (lf 1080958477897957420) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 13490512069) (lf 7084360466799689891884) (lf 13490512069) (lf 13490512069)) (node (lf 7449960547) (lf 1112511167039520838) (lf 7449960547) (lf 7449960547))) (node (node (lf 1155085) (lf 3514795) (lf 891797397205205018) (lf 1155085)) (node (lf 1080969475564880040) (lf 1026927930309902400) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1080987069898670280) (lf 135805658841139) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192107185) (lf 130851011411976) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10404369013426501156891) (lf 12080734260) (lf 7305793462074738245692) (lf 10404369013426501156891)) (node (lf 9150449853405299277976) (lf 1035953267949748324) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1007707) (lf 1112519959240359948) (lf 1007707) (lf 1007707)) (node (lf 8523849851) (lf 90169349013516) (lf 8523849851) (lf 8523849851))) (node (node (lf 1017911383462019235) (lf 1026906486276390940) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4228341791) (lf 109963645616186) (lf 4228341791) (lf 4228341791)) (node (lf 59930162520133) (lf 999897533902471194) (lf 59930162520133) (lf 59930162520133)) (node (lf 70926621089857) (lf 108861181181966) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 129755526299716) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 1026927929101942830) (lf 130304007577765) (lf 130304007577765)) (node (lf 1646729) (lf 9371954890327439704108) (lf 1646729) (lf 1646729)) (node (lf 13429734148749317144620) (lf 1112518864292118608) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 783713206178758790) (lf 3342701) (lf 1071953479344177188) (lf 783713206178758790)) (node (lf 134702591025317) (lf 1080973874818842696) (lf 134702591025317) (lf 134702591025317)) (node (lf 5704933445) (lf 936847137911209992) (lf 5704933445) (lf 5704933445)) (node (lf 2056437) (lf 8191093033839028895752) (lf 2056437) (lf 2056437))) (node (node (lf 12684861595) (lf 15033983072) (lf 999906878006476868) (lf 12684861595)) (node (lf 35738222026781) (lf 1144046256076603504) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510256157) (lf 936826793187762190) (lf 6510256157) (lf 6510256157)) (node (lf 2072701) (lf 8191048000041778364428) (lf 2072701) (lf 2072701))) (node (node (lf 99517413499013) (lf 900806796221415454) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 138551887888456) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 1112503468176310308) (lf 15906676901) (lf 15906676901)) (node (lf 3490055) (lf 882802293517877262) (lf 3490055) (lf 3490055)))) (node (node (node (lf 1006706695) (lf 3227975) (lf 15838740588) (lf 1006706695)) (node (lf 4228243471) (lf 1026927929504596020) (lf 4228243471) (lf 4228243471)) (node (lf 1925339) (lf 9372026955618059157562) (lf 1925339) (lf 1925339)) (node (lf 9298240007367613317292) (lf 5682227753418909384712) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5838675991) (lf 3539315) (lf 8191291207615796346916) (lf 5838675991)) (node (lf 1515699) (lf 1117009265149542484) (lf 1515699) (lf 1515699)) (node (lf 14967038103) (lf 738667308125552652) (lf 14967038103) (lf 14967038103)) (node (lf 8121131061) (lf 7674728314962298044424) (lf 8121131061) (lf 8121131061))) (node (node (lf 14966579351) (lf 756688309610414104) (lf 999913475076243536) (lf 14966579351)) (node (lf 68723570745373) (lf 109961632350236) (lf 68723570745373) (lf 68723570745373)) (node (lf 12913288357932669026390) (lf 12617932860) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 139104597409980) (lf 1071953477733564428) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 11745419399) (lf 837761898996252712) (lf 11745419399) (lf 11745419399)) (node (lf 1630403) (lf 8855211858086892765208) (lf 1630403) (lf 1630403)) (node (lf 131407143526599) (lf 129754184122419) (lf 131407143526599) (lf 131407143526599)) (node (lf 3326223) (lf 8707754993589701623822) (lf 3326223) (lf 3326223)))) (node (node (node (lf 40134926082057) (lf 3359063) (lf 96767359057946) (lf 40134926082057)) (node (lf 8781505959783715618958) (lf 1080971125435793466) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13893165199) (lf 9371972933313251541088) (lf 13893165199) (lf 13893165199)) (node (lf 140203907735727) (lf 7231763262812585050120) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1253527) (lf 3309953) (lf 1062957276011003972) (lf 1253527)) (node (lf 3825639449) (lf 1144031966183538774) (lf 3825639449) (lf 3825639449)) (node (lf 15101239449) (lf 891789696731340812) (lf 15101239449) (lf 15101239449)) (node (lf 16443416757) (lf 999873892657643528) (lf 16443416757) (lf 16443416757))) (node (node (lf 12953297049) (lf 1134990678310223896) (lf 12953297049) (lf 12953297049)) (node (lf 139101174472861) (lf 105564659515436) (lf 139101174472861) (lf 139101174472861)) (node (lf 8657838175) (lf 15838576691) (lf 8657838175) (lf 8657838175)) (node (lf 70927023841393) (lf 891789700623810572) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 97318121808009) (lf 878297596391964716) (lf 97318121808009) (lf 97318121808009)) (node (lf 12027736550504451858498) (lf 9150666010240467468316) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16711983305) (lf 936856486645727300) (lf 16711983305) (lf 16711983305)) (node (lf 3440927) (lf 114359544709146) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 15973351534) (lf 1335429)) (node (lf 4094009381) (lf 1116999921515298860) (lf 4094009381) (lf 4094009381)) (node (lf 114912455614601) (lf 7084387488397454164012) (lf 114912455614601) (lf 114912455614601)) (node (lf 1007723) (lf 1071965570347876403) (lf 1007723) (lf 1007723))) (node (node (lf 1206988891270258692) (lf 3506533) (lf 936833393478991898) (lf 1206988891270258692)) (node (lf 483379) (lf 1116998270033264704) (lf 483379) (lf 483379)) (node (lf 6107603027) (lf 12013600776) (lf 6107603027) (lf 6107603027)) (node (lf 16175177905) (lf 6936669400828223897608) (lf 16175177905) (lf 16175177905))) (node (node (lf 102815008792731) (lf 13087752250) (lf 8781541995173441486908) (lf 102815008792731)) (node (lf 8254873627) (lf 1117018061242564708) (lf 8254873627) (lf 8254873627)) (node (lf 14967070931) (lf 135799082319884) (lf 14967070931) (lf 14967070931)) (node (lf 8523833403) (lf 108861046964236) (lf 8523833403) (lf 8523833403))) (node (node (lf 55528357437477) (lf 1116978478823964700) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341855) (lf 138550948364346) (lf 8523341855) (lf 8523341855)) (node (lf 64328745918501) (lf 98416626499610) (lf 64328745918501) (lf 64328745918501)) (node (lf 116061638510497148122693696) (lf 130851414065166) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 122059079008326) (lf 4630585349)) (node (lf 103915460010125) (lf 1080971124630487086) (lf 103915460010125) (lf 103915460010125)) (node (lf 181426532859970) (lf 9372026947921477763116) (lf 181426532859970) (lf 181426532859970)) (node (lf 132507057873125) (lf 114357799878707) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 7600842271574514024582) (lf 3285391) (lf 8781496945983028166692) (lf 7600842271574514024582)) (node (lf 1098981675520925874) (lf 1135017070347386952) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16443416773) (lf 1071931485487259656) (lf 16443416773) (lf 16443416773)) (node (lf 2056439) (lf 882802293115224072) (lf 2056439) (lf 2056439))) (node (node (lf 1302559) (lf 15436636262) (lf 8191291226307494019142) (lf 1302559)) (node (lf 68723570860085) (lf 1135043458626453624) (lf 68723570860085) (lf 68723570860085)) (node (lf 1567305452923551772) (lf 10335182874) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 8658067565) (lf 7231862344203410636812) (lf 8658067565) (lf 8658067565))) (node (node (lf 8412526040113757855906) (lf 1026907585788018718) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575601) (lf 136354475212896) (lf 12953575601) (lf 12953575601)) (node (lf 134706081079493) (lf 1071955128611618852) (lf 134706081079493) (lf 134706081079493)) (node (lf 3326217) (lf 1062946278613024782) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79187223900077411688054791) (lf 3244363) (lf 7231862351899992031258) (lf 79187223900077411688054791)) (node (lf 11142328850567594819598) (lf 1116999922052169780) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14027432133) (lf 9371954901322555981888) (lf 14027432133) (lf 14027432133)) (node (lf 62129856929839) (lf 7231754255613330292744) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10671546515) (lf 3424633) (lf 8707863092075386617892) (lf 10671546515)) (node (lf 2023609) (lf 1144030862913814612) (lf 2023609) (lf 2023609)) (node (lf 9076798001593970114710) (lf 96766418903052) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564565) (lf 882780302345797640) (lf 7852564565) (lf 7852564565))) (node (node (lf 87421577519247) (lf 900803497686532120) (lf 8781713150650979549278) (lf 87421577519247)) (node (lf 106115557187765) (lf 131951865233436) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202833862815) (lf 13154803780) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023595583) (lf 8781496932788888633356) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 22542605918217) (lf 954870334661230632) (lf 22542605918217) (lf 22542605918217)) (node (lf 55531042054213) (lf 9297933718055750565916) (lf 55531042054213) (lf 55531042054213)) (node (lf 16711999717) (lf 12013928576) (lf 16711999717) (lf 16711999717)) (node (lf 3522835) (lf 8781587005880947834894) (lf 3522835) (lf 3522835)))) (node (node (node (lf 79791760605869319544422404) (lf 3490135) (lf 8707709964190497603610) (lf 79791760605869319544422404)) (node (lf 132503030849709) (lf 1144016569262653498) (lf 132503030849709) (lf 132503030849709)) (node (lf 8781650092566125265038) (lf 9372063005305799114848) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8855513644349823500462) (lf 8707502788712033533960) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1269787) (lf 13087506460) (lf 1062958375522631750) (lf 1269787)) (node (lf 8120705081) (lf 1035951072684589152) (lf 8120705081) (lf 8120705081)) (node (lf 15101141145) (lf 936847138179645452) (lf 15101141145) (lf 15101141145)) (node (lf 974951) (lf 78074720927756) (lf 974951) (lf 974951))) (node (node (lf 105563720745112) (lf 774704907143184412) (lf 105563720745112) (lf 105563720745112)) (node (lf 139100905906333) (lf 126455380754476) (lf 139100905906333) (lf 139100905906333)) (node (lf 1843423) (lf 15972810803) (lf 1843423) (lf 1843423)) (node (lf 70927023808609) (lf 936825696897597452) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 11342749833) (lf 864785695783780396) (lf 11342749833) (lf 11342749833)) (node (lf 8486466157489772093634) (lf 6641602572536254922782) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16174882985) (lf 1062957272185798724) (lf 16174882985) (lf 16174882985)) (node (lf 3227941) (lf 10335813658) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 548869) (lf 3457321) (lf 114360215797796) (lf 548869)) (node (lf 6789194545579406164104) (lf 954870334929666092) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1646665) (lf 9372026940224896368670) (lf 1646665) (lf 1646665)) (node (lf 1117019166727536808) (lf 107764153057348) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 900812293645844612) (lf 3293533) (lf 8707745992987516633114) (lf 900812293645844612)) (node (lf 132503030833321) (lf 954868683447631936) (lf 132503030833321) (lf 132503030833321)) (node (lf 184725470322760) (lf 9372081028500401651824) (lf 184725470322760) (lf 184725470322760)) (node (lf 70926084202605) (lf 11812274184) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 50031738724379) (lf 13087604776) (lf 1071971072335528016) (lf 50031738724379)) (node (lf 12416622761) (lf 1117015865977405536) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867253227672) (lf 1112511163147206668) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2023639) (lf 7305550241306580729868) (lf 2023639) (lf 2023639))) (node (node (lf 123158188490904) (lf 900805696709787676) (lf 123158188490904) (lf 123158188490904)) (node (lf 9298023808193998979228) (lf 102266661453876) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7181475939) (lf 2023552) (lf 7181475939) (lf 7181475939)) (node (lf 70926889590897) (lf 1062926486464200716) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1597575) (lf 3408183) (lf 122058407919676) (lf 1597575)) (node (lf 7315234829) (lf 1144021519279570988) (lf 7315234829) (lf 7315234829)) (node (lf 14027399365) (lf 9298023798844391161900) (lf 14027399365) (lf 14027399365)) (node (lf 16846282987) (lf 108863664685126) (lf 16846282987) (lf 16846282987))) (node (node (lf 7527046286980775231620) (lf 3457383) (lf 1071941382300352538) (lf 7527046286980775231620)) (node (lf 1466531) (lf 1144021520621748288) (lf 1466531) (lf 1466531)) (node (lf 14430150867) (lf 1112479277041090568) (lf 14430150867) (lf 14430150867)) (node (lf 958515) (lf 8707556831907562078216) (lf 958515) (lf 958515))) (node (node (lf 8043618172539877081226) (lf 13423370312) (lf 891820486949388356) (lf 8043618172539877081226)) (node (lf 855787295844221082) (lf 1080990367493259366) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1126021967331868826) (lf 738668407637180430) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16980598971) (lf 9396289548) (lf 16980598971) (lf 16980598971))) (node (node (lf 88255274414891845003001860) (lf 756691608145297438) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819325103) (lf 138551351017536) (lf 12819325103) (lf 12819325103)) (node (lf 15906676963) (lf 846775147242684452) (lf 15906676963) (lf 15906676963)) (node (lf 3318163) (lf 792723703900438542) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 129756331606096) (lf 11074084997)) (node (lf 1062952877965025444) (lf 864790093830291508) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1679499) (lf 9297996778346138517550) (lf 1679499) (lf 1679499)) (node (lf 139104127590573) (lf 1071986461673111660) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161207443) (lf 3482023) (lf 8781532974780047196196) (lf 14161207443)) (node (lf 974905) (lf 1008922877850550356) (lf 974905) (lf 974905)) (node (lf 12618104422856248672278) (lf 639588116323221516) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1859795) (lf 1071953477465128968) (lf 1859795) (lf 1859795))) (node (node (lf 52231030431759) (lf 16644595832) (lf 8781650087062056714310) (lf 52231030431759)) (node (lf 35738221977629) (lf 94568200896536) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332690034775) (lf 12013830180) (lf 53332690034775) (lf 53332690034775)) (node (lf 139105067180221) (lf 8781388846397831544844) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1368103) (lf 1116979578335592478) (lf 1368103) (lf 1368103)) (node (lf 869299194305118384) (lf 136355548954736) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13208400242012121219110) (lf 135800692932644) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3293453) (lf 7674728318260832927758) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10134610055) (lf 3211601) (lf 8781388854094412939290) (lf 10134610055)) (node (lf 131403519221903) (lf 864793392365174842) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906480269) (lf 9372062987713613070400) (lf 15906480269) (lf 15906480269)) (node (lf 69826438291503) (lf 8781280757807751200776) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1253401) (lf 3187075) (lf 1071946879858491428) (lf 1253401)) (node (lf 1564823) (lf 1026938375871692886) (lf 1564823) (lf 1564823)) (node (lf 16711950551) (lf 846775145632071692) (lf 16711950551) (lf 16711950551)) (node (lf 16712114389) (lf 891787501600555016) (lf 16712114389) (lf 16712114389))) (node (node (lf 8191210140077751713934) (lf 1026904287253135384) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100906021037) (lf 123155906297886) (lf 139100906021037) (lf 139100906021037)) (node (lf 8265145767599913156766) (lf 13288529990) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 140203773386943) (lf 8707745985290935238668) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 97318121824421) (lf 1035920282600914984) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670172896167502018) (lf 8855301932278463594524) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175128745) (lf 999902483382517820) (lf 16175128745) (lf 16175128745)) (node (lf 3490073) (lf 1062927585975828494) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 286739) (lf 3195179) (lf 11006902308) (lf 286739)) (node (lf 7181131821) (lf 1026915282369413164) (lf 7181131821) (lf 7181131821)) (node (lf 44535120437257) (lf 9150368781461153497132) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 1112503470458011718) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155211) (lf 3277151) (lf 8191246166121964421146) (lf 1155211)) (node (lf 8855301943827497320616) (lf 1008911876090257472) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1008921229322191048) (lf 135800021213210) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1657395039200723052) (lf 114358336749576) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 50031738707987) (lf 11678081070) (lf 1071986465498316908) (lf 50031738707987)) (node (lf 16711688377) (lf 1144037459983581280) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 1071933684510515212) (lf 1794139) (lf 1794139)) (node (lf 2040053) (lf 8781289767206029213708) (lf 2040053) (lf 2040053))) (node (node (lf 811043) (lf 963877533110681628) (lf 811043) (lf 811043)) (node (lf 4362592287) (lf 131953475846196) (lf 4362592287) (lf 4362592287)) (node (lf 15772442787) (lf 846775146571595802) (lf 15772442787) (lf 15772442787)) (node (lf 70926889525313) (lf 11812323342) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1335443) (lf 3522871) (lf 108864805060676) (lf 1335443)) (node (lf 59927477723149) (lf 954870335063883822) (lf 59927477723149) (lf 59927477723149)) (node (lf 13490495625) (lf 8855446056262632734764) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930661) (lf 999913474472263760) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 148437157003279) (lf 3244397) (lf 936845490522816548) (lf 148437157003279)) (node (lf 11363716799950966136882) (lf 1008916280780783688) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14430134419) (lf 891787497708085256) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 7231862342004387381256) (lf 679987) (lf 679987))) (node (node (lf 4093878299) (lf 14362894422) (lf 936856483223175236) (lf 4093878299)) (node (lf 1548349) (lf 1117024662070427760) (lf 1548349) (lf 1548349)) (node (lf 8389353557) (lf 882803942785318926) (lf 8389353557) (lf 8389353557)) (node (lf 16846250171) (lf 7231817308207136849932) (lf 16846250171) (lf 16846250171))) (node (node (lf 125906229436579) (lf 810734803673841694) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325167) (lf 126457259802696) (lf 17114325167) (lf 17114325167)) (node (lf 130307497681061) (lf 1112497970618089508) (lf 130307497681061) (lf 130307497681061)) (node (lf 3482023) (lf 7674584203072756809742) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221798021) (lf 3342661) (lf 130856782774366) (lf 13221798021)) (node (lf 1433647) (lf 1008905281906409524) (lf 1433647) (lf 1433647)) (node (lf 1695883) (lf 9371954894725486215220) (lf 1695883) (lf 1695883)) (node (lf 8855504637150434525356) (lf 135805658988654) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1677910035) (lf 3424627) (lf 8707755005684329529380) (lf 1677910035)) (node (lf 974887) (lf 1035944475614822484) (lf 974887) (lf 974887)) (node (lf 14430134471) (lf 12013633548) (lf 14430134471) (lf 14430134471)) (node (lf 8389599349) (lf 7674692286165279014920) (lf 8389599349) (lf 8389599349))) (node (node (lf 12819095707) (lf 17046790270) (lf 1071965571556163654) (lf 12819095707)) (node (lf 68723839311901) (lf 98966515908636) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825498701855) (lf 1466544) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105000128700) (lf 936845488912203788) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 11745435815) (lf 878296496611885096) (lf 11745435815) (lf 11745435815)) (node (lf 680003) (lf 139654620758136) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 108863463284806) (lf 16040911047) (lf 16040911047)) (node (lf 3244303) (lf 882783600880680974) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13356032135) (lf 3342673) (lf 999895884635029530) (lf 13356032135)) (node (lf 1071961176731410598) (lf 1008913531397734458) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027448463) (lf 9371954905720602493000) (lf 14027448463) (lf 14027448463)) (node (lf 13503584177088541540398) (lf 6051171642093026263048) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1261038683667218440) (lf 3408255) (lf 891820490170613828) (lf 1261038683667218440)) (node (lf 9076653869361316282518) (lf 1117010368419266646) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711868569) (lf 882803942651101196) (lf 16711868569) (lf 16711868569)) (node (lf 16980549813) (lf 936823497874341896) (lf 16980549813) (lf 16980549813))) (node (node (lf 12953313433) (lf 1080971123154092056) (lf 12953313433) (lf 12953313433)) (node (lf 139101174472885) (lf 95669054717996) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371950412022486253726) (lf 13959618640) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 1148553160883421374) (lf 8191246158425383026700) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 11879653543) (lf 1135014319756378152) (lf 11879653543) (lf 11879653543)) (node (lf 8412670172895966150788) (lf 8855446047466539712540) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712081637) (lf 891820490371940420) (lf 16712081637) (lf 16712081637)) (node (lf 3277083) (lf 103364428267546) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1106053) (lf 3326251) (lf 13960085584) (lf 1106053)) (node (lf 1342130966965354530) (lf 1080958476085649452) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 110514274869385) (lf 8855247897879028072492) (lf 110514274869385) (lf 110514274869385)) (node (lf 8255299691) (lf 1062958370958917683) (lf 8255299691) (lf 8255299691))) (node (node (lf 147336437276676) (lf 3375461) (lf 8191291202118238208026) (lf 147336437276676)) (node (lf 1080969475564863656) (lf 1035933476740448320) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1080987069898653896) (lf 12013535351) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175194321) (lf 9127854088) (lf 16175194321) (lf 16175194321))) (node (node (lf 10404369013426366930962) (lf 12080144436) (lf 8707746011679214305340) (lf 10404369013426366930962)) (node (lf 1531963) (lf 1035953271707844708) (lf 1531963) (lf 1531963)) (node (lf 745499) (lf 76974404296716) (lf 745499) (lf 745499)) (node (lf 8389615707) (lf 11812306956) (lf 8389615707) (lf 8389615707))) (node (node (lf 1351717) (lf 1026927927893983260) (lf 1351717) (lf 1351717)) (node (lf 8523341883) (lf 123157785346106) (lf 8523341883) (lf 8523341883)) (node (lf 59930162520101) (lf 1071941381091909658) (lf 59930162520101) (lf 59930162520101)) (node (lf 70926620958785) (lf 114358739402766) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1089541) (lf 3522875) (lf 130855037943876) (lf 1089541)) (node (lf 103915728511117) (lf 1035923581135798318) (lf 103915728511117) (lf 103915728511117)) (node (lf 745539) (lf 9150620983040286703660) (lf 745539) (lf 745539)) (node (lf 13429788193594314407980) (lf 1071971072536854608) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 927828394254614662) (lf 3162479) (lf 7231970443788607258660) (lf 927828394254614662)) (node (lf 134702859460773) (lf 1117002668079775816) (lf 134702859460773) (lf 134702859460773)) (node (lf 7852433477) (lf 1112503466297262088) (lf 7852433477) (lf 7852433477)) (node (lf 2007267) (lf 8707601867903835865096) (lf 2007267) (lf 2007267))) (node (node (lf 103914386186381) (lf 15301959780) (lf 8781713136357328388164) (lf 103914386186381)) (node (lf 68723839311931) (lf 1144046255204073539) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389402653) (lf 936847138313863182) (lf 8389402653) (lf 8389402653)) (node (lf 8389615725) (lf 693631317019148300) (lf 8389615725) (lf 8389615725))) (node (node (lf 125906229502117) (lf 954870333990141982) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 139651399532616) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547845) (lf 999897534573559844) (lf 16443547845) (lf 16443547845)) (node (lf 3178761) (lf 891809492772634638) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764803079) (lf 3342663) (lf 15972958318) (lf 4764803079)) (node (lf 7449468943) (lf 1080962875944468532) (lf 7449468943) (lf 7449468943)) (node (lf 1794187) (lf 8265042170506912530496) (lf 1794187) (lf 1794187)) (node (lf 1957999) (lf 6051162634893771505672) (lf 1957999) (lf 1957999))) (node (node (lf 2080563219) (lf 3252619) (lf 8707800041680603316260) (lf 2080563219)) (node (lf 1564857) (lf 1117009268907638868) (lf 1564857) (lf 1564857)) (node (lf 14430036119) (lf 806234502648332300) (lf 14430036119) (lf 14430036119)) (node (lf 8389566565) (lf 8191237149027105013768) (lf 8389566565) (lf 8389566565))) (node (node (lf 12819095695) (lf 878296495538143256) (lf 8781713142954398154832) (lf 12819095695)) (node (lf 95509714830349899919687724) (lf 116558702215196) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 12913153249393756520478) (lf 12617441340) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 2089087) (lf 96766419533836) (lf 2089087) (lf 2089087))) (node (node (lf 15503581351) (lf 864783496760524840) (lf 15503581351) (lf 15503581351)) (node (lf 1728707) (lf 9372026936926361485336) (lf 1728707) (lf 1728707)) (node (lf 131407143297191) (lf 129754386006124) (lf 131407143297191) (lf 131407143297191)) (node (lf 3358995) (lf 8781541969884674048014) (lf 3358995) (lf 3358995)))) (node (node (node (lf 9740061028098481635332) (lf 3408215) (lf 7231970438291049119770) (lf 9740061028098481635332)) (node (lf 1071961176664227982) (lf 1116994971498381370) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040845519) (lf 9150666047623862812768) (lf 16040845519) (lf 16040845519)) (node (lf 140203773452463) (lf 7305550239107557474312) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12416393353) (lf 10201686040) (lf 1071964475265761348) (lf 12416393353)) (node (lf 8120639541) (lf 1026943869671735392) (lf 8120639541) (lf 8120639541)) (node (lf 16711852233) (lf 891811141905858572) (lf 16711852233) (lf 16711852233)) (node (lf 9298276040562678857908) (lf 8781713103371979554824) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 15100780697) (lf 1135014318682636312) (lf 15100780697) (lf 15100780697)) (node (lf 103915996946589) (lf 109962706092076) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010329681) (lf 15839158380) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023841377) (lf 8191291194421656813580) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 11879653541) (lf 810742500255236140) (lf 11879653541) (lf 11879653541)) (node (lf 12027664485213765386246) (lf 9298239962830412316700) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16711983273) (lf 1112503470323793988) (lf 16711983273) (lf 16711983273)) (node (lf 3490079) (lf 122056126218266) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 1441920) (lf 1597573)) (node (lf 3020201997) (lf 1135001673426501676) (lf 3020201997) (lf 3020201997)) (node (lf 1646791) (lf 8855274919476792344620) (lf 1646791) (lf 1646791)) (node (lf 16040960235) (lf 1071965574978715718) (lf 16040960235) (lf 16040960235))) (node (node (lf 774704907278172292) (lf 3539301) (lf 8707863086577828479002) (lf 774704907278172292)) (node (lf 417827) (lf 1116999922857476160) (lf 417827) (lf 417827)) (node (lf 5704933395) (lf 9127780360) (lf 5704933395) (lf 5704933395)) (node (lf 132507057660081) (lf 7231817306008113594376) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6862900449933387776138) (lf 12886040640) (lf 7674737355146901635140) (lf 6862900449933387776138)) (node (lf 94905178124558541550665754) (lf 1117018065000661092) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846151899) (lf 9529876494) (lf 16846151899) (lf 16846151899)) (node (lf 8255135803) (lf 114358605185036) (lf 8255135803) (lf 8255135803))) (node (node (lf 55528894308389) (lf 1134992877333479452) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575611) (lf 109964048269376) (lf 12953575611) (lf 12953575611)) (node (lf 59930162274341) (lf 98418103189540) (lf 59930162274341) (lf 59930162274341)) (node (lf 3162371) (lf 9530507278) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 129755660517446) (lf 2483134469)) (node (lf 130304812884133) (lf 1116988374428614702) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695949) (lf 9298276000423524368428) (lf 1695949) (lf 1695949)) (node (lf 139104396091621) (lf 114361222824016) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1204243) (lf 3309935) (lf 7305793448880598712356) (lf 1204243)) (node (lf 1098979476296319140) (lf 1144024265844047944) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 134154714497220) (lf 1071955126732570632) (lf 134154714497220) (lf 134154714497220)) (node (lf 2023635) (lf 891809492369981448) (lf 2023635) (lf 2023635))) (node (node (lf 17044242358287) (lf 16107266160) (lf 8707800060372300988486) (lf 17044242358287)) (node (lf 33539064438813) (lf 1144050654123114616) (lf 33539064438813) (lf 33539064438813)) (node (lf 1567320846489042972) (lf 12013748250) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 70926889492541) (lf 7305649320498383061004) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8412490009117514285188) (lf 1026927928028200990) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557171377) (lf 138553498501216) (lf 106115557171377) (lf 106115557171377)) (node (lf 134706081079461) (lf 1071946879254511652) (lf 134706081079461) (lf 134706081079461)) (node (lf 3178765) (lf 1071953477867782158) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9597689991) (lf 3260747) (lf 7305649328194964455450) (lf 9597689991)) (node (lf 97318524477583) (lf 1135006071473012788) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906513101) (lf 9150666030031676768320) (lf 15906513101) (lf 15906513101)) (node (lf 69826572574823) (lf 7305541231908302716936) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14429642899) (lf 3449251) (lf 8781650068370359042084) (lf 14429642899)) (node (lf 1564851) (lf 1144030866671910996) (lf 1564851) (lf 1564851)) (node (lf 15101255893) (lf 98418102992908) (lf 15101255893) (lf 15101255893)) (node (lf 7852564533) (lf 7674737322161552801800) (lf 7852564533) (lf 7852564533))) (node (node (lf 122606218076311) (lf 900827138058944536) (lf 1062971566440939614) (lf 122606218076311)) (node (lf 106115557187757) (lf 136349911810076) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202699612375) (lf 13154312260) (lf 140202699612375) (lf 140202699612375)) (node (lf 115457138711704186634747966) (lf 846753704350023692) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 31338833158153) (lf 1008898684836642856) (lf 31338833158153) (lf 31338833158153)) (node (lf 11953940565910847266882) (lf 7379508363183486566428) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15504023753) (lf 882808893070671932) (lf 15504023753) (lf 15504023753)) (node (lf 3375385) (lf 936826796409225230) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9740205152083657170950) (lf 3539287) (lf 8781496940485470027802) (lf 9740205152083657170950)) (node (lf 106114751783081) (lf 1144021520219095098) (lf 106114751783081) (lf 106114751783081)) (node (lf 1712209) (lf 9372081019704308629600) (lf 1712209) (lf 1712209)) (node (lf 9372026984762365821102) (lf 8781289765007005958152) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 17044376608787) (lf 10604339230) (lf 1071965574777389126) (lf 17044376608787)) (node (lf 3825541145) (lf 1080987065200279648) (lf 3825541145) (lf 3825541145)) (node (lf 16711950489) (lf 1112503466565697548) (lf 16711950489) (lf 16711950489)) (node (lf 974935) (lf 5682236762817187397644) (lf 974935) (lf 974935))) (node (node (lf 123155906789528) (lf 774704902311346204) (lf 123155906789528) (lf 123155906789528)) (node (lf 7084401006900703232156) (lf 131952938975276) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101321425) (lf 15973376110) (lf 15101321425) (lf 15101321425)) (node (lf 70927023808577) (lf 8707863078881247084556) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 101716705222793) (lf 864785690951942188) (lf 101716705222793) (lf 101716705222793)) (node (lf 7896134315035445444742) (lf 6862963501421172195358) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16711753897) (lf 1071964470836232243) (lf 16711753897) (lf 16711753897)) (node (lf 3309861) (lf 11812503588) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p36172 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbba8e9c021003247a451f857d02e6251427d88f7124a23fc03a9212947f1c0c139868508b2115c227802d005248242be921123a613ec27284f1153a25c457684b10f1e0be437f80d516761c843b6876905be0e241d783ab0cfa172c51f8a770d96072414e86ef05a6296c41283310f6620f641e83b6a3a709cc9019209242215f434292010e1e13cc27391f123a64834540878f23f22aea8e9d1ed0e061a144ad91d30f1e0a3c9038974a41b1c0c342920d0f1e256c5438a8b05fe1bfc06a849b01de1f7c3f287b30f5e21d440384c903ca0fcc0e48a97145619dc1d7876ea41b483414b5213812602447358e9102863a0a900c7030d0a2a74305878f16761c84375876d0e960ebc900521189fe2512904d20904e5483e2048cb0a41b481c4a451f9a40e0a5a8f8c44f088e00b4010801909fe13cc27391f909f60fa41ff892523e23b0475f920b88123af2904c91f0f3224c2903c7210e9608e43a75205953a1e64582520384e61a14227844708624772900c647075647ae51f91eb1435474e4ad878f0f0625d44bc8721075e1db28e8c1d905dd25761f9904084e7113c22391d104e610c4350849084e74744139890f23a625728fec7b10fcd25764ae8944a3c7158c0b351c7854a1c0c39686ca92bb2574482512b811e3d8c113912a941f023c207840d1ec2089c891495d927e257400c80210bf2283c04491fd088e00b42f783eb23c6113c2f18401240210248e35201812239dc12b8ee4a3c7024473a82571db5283e4ae85f90bc617bc27784f9238e00842278401088e006401683eb010e478a4aec021089e17e42f18401005a17bc223801907d647b44ae84ef09f2283c8e34a5385be1b2a507c091125a24a449d893707e60f7489282571f8927de4fb819d0336294a4fbca0f033e27da8ffca93033a27f24aed1f112b90aee15182ba857f0a8c15f51fd81223bb412b8e78a3f7079440387af0fca03ba8e8d1d1127d47e6010801923c947de390874aa3eb160424751f3924a47c603a88f695cb1cf487a4ac395ca0f7456151ef843e08847a951eb841229da8f3d0b3044e3ce28ecc24906d607028e8d1d123b1479621a8086a3b347648f2844f088e00b401080190106251449d85ef0bf20fac49b8401124a3afc1f9892d09c224a41ee8ebca3cb113c223802d004200644a285ef0bf213bc27c83eb080247928ecc44f088e00b40108019128a24142f785e30bf20fac49b893b0802249403a88f709de13e4496892907e60f74877427384e6195c8ec893f0d2219cc33a91e7120a47ac4a288f70bf247b603a8924a3d724ec4a78457089e111c0168021003247ac20089450bde13bc27c84ff07d615944928937125a24a4498854b07e60f7489051eb8bf225128f3d1e7128947a621a8088a3cf17bc2fc91e7120a24dc49d86fd0396459445087b3100647a417f88f6a3d3023c0f18197033a092448451e78042113c2008447003200b41f584ef09f24796043892523c724dc49d892d12520f748f0c3f31da5477e07c8088a3bb160424651db914223b43ef51d9a3a609ca8ebc19d03c1475645088ed1005474e34c893ea39f1e1454c51cb844e2b46309863684e7115c2278447012200b40108019239e101c139870503ae09dc1d083af075a47444f48b2d15322cd44e185dd23960fac58c8aff09fe13cc273808912da2b44574856f00ea0f742a98ed6a3a3178c4a251cf927e25148e3c5f9124909ce048827104e6471c49f51cd91da21d28e5c7910f0a2cc459a83af23931c843b551c78bde2512139c4070c0a181c13e82831276006401581bf080e008404382731209470e04791c5043e470a8e2ce611cba102472f51c3811e395c1138eb684e7072c37e8447080e006401683eb126e247c48482f9033a078440182730b0a1ecc49688a107e61722139c4e109de24a447b83dd00ea3aba138c27105ca09ca8e0c19103b146fe0a7814b024a0a9419486bd05dd0ae615182b88eab1d5435a8750a37b0a94393832aa3770a9419343b9871a0ee4169918b1079461621e809d230a21628dccc5d18f61e5463e4c8398be320c3bc8c84a36f0e943b651b589a60ffa8d9c08f0482119c02580a2a36322bc424c8d7109146be17283c689971bfc265516f809a45ba40cc25d05a6206446f882888030f5420051ad811e013423280a2a3572cfc582878515390c461858311030946a611980a2a34f024405c51a591ce20323d2c0990f861e9442483e2a3471f148d0c8bd1109467e1e5859f07c520561e5859f00860f8a3d3c7a71029467630f845aa337010c1e583e30352466642687ff91221ffa8cbc51d0d95203e474880ea32b02b48bcd179101d464e290845aa2eb00fc8ba8098a32311b434b8490a31f080c0434877898e1ac443b918d91d62332428c8e710a1462e4768824a313093c3428290a30f20348c2c8e70f7d460e02c80ac8d27117c349846d092146061d88721036545fe3df87cb91ce1f2a8bec0f305dd1fae47387eaa2f71fb48bcc8e90f9945de45988910f8d45d60d287c30ffb235c3fe517388de02e224bc445089a123a24ac495087e125a8b8c49b098d06ce381855d0ed906ae0d581b3006945be23283eaa2db1c0c33b916b83ae17628b4c5850b49459e178829b03420d1415641ef840207bc17751658b0a171a385c6f90e1530de37c86fd186d) (ReplayFast.packedGroup 6 0xc0437c898303922092514c6f9145229140e48393053a20924bdc8ed11b1190e321897a93db082450a497b84e6246e4a4878b123d243e46388068c8725ec48482730c86246c91b890e92370e944e6820912352736049897d854a1cb4196497b91ee25f41b5835f065e160c1398303139a489414e89ed0daa0abc40f87ab11b624fc4bd890493db297c3c38a56939b2734482482585a620943d988d90e19273600c8029074a1c0c01083c10afa05cc3b6876f01061b1492482ef11fe039490984e523d925f613983a512fa0c141e382890c8525f63218245811e0a24122824a92f70c0437c878714be1b54386464392921e1c49f4245811e00ac00c82890c86070412245839262160c13987930f121df44bd89cd12fa49045208a2306e648b24e6c9ed139a27a41b9905b8c8a1d524bec2730f1225244bd82730f26160c049808f00560064390897d142a0dcc90487550e9e04ec53986470dde26640e08b1914ae0cec0cf905aa4431bb4502c6910e9525f64bd83a50e061c843b5858304e625f4376874f06e624224bec97d0d221d524bed22706e6281429a897c92f709cc3cb877d0f26160c3848aa113fa2a6455286450e421d443a5837d0dda141c8f181808b0709cc4bd92390b0647fe5528797161d160e139897b15421c842c189df151a1e5457f83010df228c452786ef0e9e1d2c19783650c7e29b457b838b0da248fa584c8df11b928c61a2921c8b0709cc550821b01261e4c3cb8a9913ae160c523921d065e0ce48de8a668b070c0439087030df2115c22782a30dde1d2c314863f23fe2a4c368870d11b61eac44c85a50b0616143658a970ce21dac3b489d3876213342b3497b84e6274c911897b065e488453c835d146129e65208b0f0ee62c22520c7890efa2d0a518cb3114621e2453c92370412290291bc091050648da518c09114da0f0c10492371461492601580210ce219d40ec4b31a4922bfc3c48b30a4931e1c3c98b08a44b29e43c38a7293a709cc4bd832f043600ac00c837506de0d8c0dd89d32492489490e8a44a49348d4925877d2492293a925ca632493066c4ea523593221df44d152258e060e94390876b243a293c3c9922514ad2756049808f1fd604b478a49d384e625ec1b189df0f261df44f883a50e4248d24bdc21b0126023c0158019241224c43c987890efa492492589ed13aa27c43aa87210c7e1d3c09d81bf13c61bbc4bd89d3067e068482d524b843624c43c987890efa4924904924b14f229f41d29230a497086c49887930f121df4924924b249a0e949188948a0b7024c047905aa4631c0c3aa87212461493610d8093011e00ac00c89a316860cfc3aa863f037e2c8c0ce905ba0b604b479d524b811e024c09d524988b2111c59a8b310eaa1c84923c64f248b1bac3a7524395fe1dec58752418f261df459a82891445489e1ba837d244d48fe1db88410f5a2374386523d81de47f447142c185460b0291dc91512360ce490e52398efa1dfc54652378cea09c291ac9d513d227c4381876b0cea08244e8520981260a9490452338126297c5a18339074a46ec53c52318d221daa917c807118e2382916c08f166a48a4511522b85460c1415e52298c8a092a913c9fd0f2e282a912c675041228a2911c9df0f1227b2910d21d243f293c3c48a5ea43b0c0437c829b0daa066c90dc70d055a48668fd88da95432a84584878b15192a863c487971541287e5058789143d1bc638186f0a42f1b043a551e38762478a90ac12d1fdd4846377874ea41b1c843a747e391be1f8a904c39f064d478e049809101c6478a43dc87b114f231c4535207a40203aa465c7b311961ac2901d1cd0fbd48063f091fb91d6207a8fcc72d0ed947ce3d9882505a547a647688a0a3a300ac010876b0eda19d433884d523a13b3e07582d323161f7a51fc3b70fc6237c420427384e62412462c8c711891bc61d2872123f21db2139c2730de2251451f8ecea3a71e643c08aa49d9f247c3c1894e947f28fc27f894f0f0224c251fd1e9147d2cee5188a0b041229b251fc94f11ee1e0449884fb124a01d42be8173242623fa378c2730d0a11642238a3f074a474c3788b3b128a24c4388870f0bea1e341e3894906e61c84327874a96771bc490091d3147e09cc4a286850e2217a42fa89310f1a0e9422c844707862cec13d864f0eaa252259dc70308b2113c01580210cfa07643b7876b16762bee36282ee95770bfc8fd46f1a402474c51f920304e61bc4498871123d20e94049878d23e61cb4390897515762bec53c807524123a8c18c83c31d9d47ce3c6871123d20e94381876d0ed6481c9068459089e1a1433e91f32412098459d82eea41300ac00c83c711ee2524492836f06e601d448a81bb1212066c7594b3b8052008426a8b3aa3e747cc65a52078042113c0168703074a1db48da876b0e1e1c448f48447003217742e585d107d6481c904920d1c1637d42058924a41b12044925209888e006401683eb195632c465a84091249481e01480210d960bbc2668b3b82aa0392378d1e90e061a14582850b12e21434304860b156e1e3437884a70b16120403a8b3b196a1c8436551e9804200648f45201947e474c1d2870304e6251427791f90eda1c84498878d12912bee3c6848115752b865708afb07e62ab28fcc457089e05bc2b351d3947e05ec8e951f18ba2)) (q (ReplayFast.packedGroup 6 0x123400c802b0386245449b8909124a068431889310902435a4cec0f90109266659f87811609264626985668b071bac2c147af839e09b2122c16f0bf6071c19787af0d9a1bb4377824506e60dd44c885f3122a24dc484829b130706844c1424582de17ec1224991960a2b5429a899c93071be417b921a8f5f05bc2fd89830e061eba4c1c16f0bf6260c3d7c7af1289260e0168459005605bc2f985e70b22260c4aac7210ed6255452949838e4228124aac72108ae113c3a889d30ed524161d78675039e09da0e3c1c702de0a8c1838954900f1b0c3a741c782de116422b844f088e0244016802b0052201c0e385fb120a1b8c38085eb0bf61c843a6896d096213344bdc76d0ea208261d7867c838f25144c1816f038e0b94185802b003225d44bd83a5078e0a140e18208930705bc0e382e5061600ac00c8b2d12ea0e941e382850412260c0e142e585ca2bfc596879715310b9690282e50f262a32104c1c7012646f40b78209130625144bdc16f08b2113c4ba82e50f261c0c390897b1519260e0b78459089e2bfc596879712ea2a64381872112f70c2c1d2876b078e09fc46ec5e10cf908264bd88dd0f261e5c1048a9906160f1c1d2897491bb111c22c864f14ee296c58e8a1b11ba2cb2104c97b05ca1e4c5398a99142a09fc1048a3892f7111c22c864f14da293c57f8af7141623760d083390c6242ea172c7950f2e2bfa0e3c093237a05bc0e386f105ca0a0414391eb11ba1e5c59d42e582de201c0e386f112f600ac00c898305ca264416b82070be6070a4c8c08f2451260e91881c6848b2514122893092f703e428391e303091bc618583a50a9f0a2c1e341c7900e05bc0e3854f02ea17f4286454f838e024c8de854f0de21d520e3c1c72355201e049808f0276201a4bad2430f261df459a494f929e2a344bd8b0e929f474c8e78b34920b24c44a78781127d201e3768093237a201c906890492db1c0c2fd85eb0bee164432786cb05be0b843b5867d04f209b2482c16f08ae113c4ba91ab09ee13842b285fb0bd625b44828a8d12f71e0c57f497582de115c227802d0042153c27b84e107fe15942fd85eb12da24145368a4f13222b8419d902292db113c010802d07fe29f453189a315e62afc595833b07e6408a482c78115d2295c4cc8a730a960cec813454f8616115c2278093160a29dc52d899d167e0cec3c08b2d05160f1c1d189c70ad6153c080907a900f1bb4482816f0e9e1d5439086f1a46a1bc4527877d14c51bc604991bd0056006440387930efa2cd453e828b0c7e191419d922d03861bc45914807812646f4015801914da2c3c19d877b100d25ae33e85e10c9d241690681c6900f2bfc31f864503862bdc50586f183424002367c6f90da645c4386897b10e9160e31f874a84e70784169918b100505be0b78905126105be139816f048b1e5c48f41c7a47247fa0b7c583038e2414139895902ea05bc197837311f61bc427186cf12d624520b7c58302de05d407d81c7120a09cc1228991246a1e4c1d28721133225b43a742458b06071c4828273048a1bc637887af92621df44a742458b06071c4ac890504e6138c3aa86cf048a24c43c9893e8d9f277c29a89da848b00ac00c863f0c8a07044fb89d4838f24142c182730df22a849118b3114f20c3418087030eae0e944ba898301ea071c17782a3243e1b5438688db0f56207c4d38245143e25ac1aa9232838f24141398b3114f2160c550830d074a05bc4b692370e06488c18086f908ae113c0158021038e0764924876f0ace138c36785db0e1a236c47087ab0f5e207c403899f243e269c12289f703c1269e14d832f055d267e015801924560afc1b581be930726443c4899e92eb09cc4828aa102ea160a4b6c70308ae113c35a86bb0eda47442b346cf8d9e1b4c56c496ba43a24224a4c3ab1399246e14d82ae920b160c27484fd09ea09cc2be817102f6246c4a486f9120a23fc496891f1252249418080db09361dfc369894f0e1a1d4446c86710f6624ec43a83f30991252648f8795127d1d4638187210ed1190e56e877f150d160e13985830c861d444b58773129125ae4b583030df227c45a1878b0d9e2a944b684f109be2afc579807501aa48f4386496d82f22b745a18539134525ae4ba877312f11d4647b85830ea209cc37c830312b205cc48a86d511fe259e06887ad8f5a03aa4b0c6d30e192566151836f060a255637782bc904b1dec4a747ad8fce1ec4471870c8ea3247c32182730efe253a321c2730b06190c3a8857d0e421c0c8db876d07120eac1d883af0f5a2554412895b0f2a25b24aac9d70f2a27a2412c0d106062094375874b0c8e23743ca8a7313da28e246eca67145608244fe48258df223743ca8a671456209454948dd8df229cc51c8b19104b0a740e486d110491eb64d9879513851d463908703005600642be91b70eda1da41c483ab07620ebc32b867124421eb450287510dde1bac4d389b3136226bc4de81c1066228c40cf89a920020df40be47ad8df225544ad895912c225ac18081c90da61c3446c88dd0f661eb4450884122ca0edc4b3832f0c7e1d523a8c6570df20c0c0688a050dd61d444e889e713c607342c280eb23b6171a3a8c02b0dde006437581c10d9a0c0c51489830ea205f41be923b1211260e14d86eb0dde1b34049808f0c8a1d244fb813b13aa) (q (ReplayFast.packedGroup 6 0x1eb646b87ba8f571f34368c8e91159198e2fd850a863f0a74080831e8c870a7418f45a38a36050c08944e985ca026224cc8e9108d116634b848c88af1fac3df444f812e0f84172c7c91076213a157c12d012d0a1e42a88d70f9d091644588e710c9071e8bf80aa82df23b4418402d805a24940b785fd048900b60b782450bf600b44a24171825a3fc2016c1c7005a0c0c17e891f02f623da016c6f9055e071c172802d02e624a447f86d312cd00b61728171055e101c12281c702de113c010857d005a2a1c36886d30e0e1be42f98a9307ba1c3446d88e30f561ec443887e701d612e4066849909b900b60e385810afa05c41578019088e00b420383e9048a05bc3bf84570c86198c46d87ab10e2226427487ad050e17cc59142878da6101c2fd8459089e02441ee85e7165616142d18629050e1a8c3d786828f5b101c22780210da113a63bf8407089e008427486d18bce1002274c2e70da61c1c26e84990be62c8c1ee84b888af15f43838407089e0084390876d0ea20b9c338840109ba1ae450242e5838e05c427488f682e305bc15782450bf6101c28481c702f6101c157816f048a17ec28486f9038e0b945458a870da6179c54b870d07e6238c3d8887d129205c44d942e5880e0abc0b782450bf614240e3877f0da223643d988a108ae0b940b889c885cb1be40488721120a46042f389ad13720b944e0874b07e6073437585c90b0a26f2368c6f90cc61c8438686cd0da21b4c3a5863f1591198e37c896115b9115e43a86f90bce24a4496893b07e62522172c6910afa1d42157c16f048a17ec0e384f509be17cc4a2892d11ee24dc37c830301aa1b443d6428785160a1c0fb8203055e0b9446e8a810efe2ada172c9fd0efe286a157c2e5157d091649f81c702de116422784470122091415784f30dda198c22b481f87422422331c7030e420e943a7874b121247241b9896a855f09140e382af0e061c842be91b6855f05bc15785f708af20944a242e591ba288a157c16f048a071c0bc82e50ef605ec56e86d313461be4049897912b20c0c531870d0536236c3d5881f055e0cbc19d91bd14f90b9622c8457089e024448a813d12b619e417286630bfe139c2b7895d089e116433c8179132a261c4d1894f131925760498581130625747fa868b1ff525760a1895c9307413c345904492bb0244047812d1df9198e0498091167e15f43318ffb1f3a050c827495b805a111c00c83ef012602442f585ed15aa2c7455b83dd0afa40cc7f881431f25245648a85eb13052456016844700320fbc22c844f012219e4172895d14862b745918b2b0cc224544ad495d889e0084331895b080e100430084e71332253c4ae8b1493330064016844707de2b0c81b46638cc6197c51b495b92b613ec4c1c173138d256e0b989b4929f113c016802109821014223801907de253c1f9865f2081253e51b8acd0cc624561ee903685cb09fc1384245848a071c0b78459089e111c016802100320b944d99181154a1dec54e85ff0bd613cc27385f715020ffc1f48a970cf22a1c5458a9307e6197c1ee912485cb09140e3816f08b2115c2278447012200b401580290042006409e8915153a17fc2f584f309ce17dc54083ff07d22a5c5438a8b05ca2a4c1f98aa50ade0f742a99120922b09140e3816f08b2111c37c877b154a1c8448a86ed09ea1d3c3a5895b065e0c0c2be894f0bc22a4c32786d106f21c34523897b91b625d63d5881f12352456390870308b2115c223802d00522a1c4ba8a8b0962036c48a85450d9e0bdc52386ef0e9e1d2c1bc864f054625b62d386ca922b2a1c4ba8a8b093600b4014845709621b4c37c894f122a17842f686ef15262a0452383dd05ee1c344b688da92eb1b4c39087030df21394274855b1502256c3b68751129e0c0c17385cf0bc21c3426e8a9311b612641ee896d8f5621c425c494981b6126c2644245838e05bc3ca8245129217844b64949929217b44b6c57d129f1c843818459089e25ea4a4c45908ae113c2238091005a00ac01482e50bd62adc4a48a7707160a742238019005a0fac4a786cd0dde296c198896c92e31c0c2ad876d05ce13724b6c2f112da20fe40f87ab107e0eda4b6c2f1055d253e58e872108b2111c4a784f509be25c43a7874b15da0bec06a832f0c9e0de452d86df12ab481c48d494f963a1c8456a83dd08b2111c3a7874b0c9e08e480949158e421c0c3b6875105be172c36542e58e42180437184f309ce12c44b6874a848b1e0c3ca81c702de11642278447005a008400c8b3f0bfe17ac27f84f309ce17dc1f58abf080219e4595897915ba2bcc59186fd0b0a1b7424d83f301aa0f74264912510ea1a1c3d988970b45071e12281c7129e0084227816f048a071c17287010dc617fc2f58401005a116401585f70b22111c00c83eb134e02444aa867d075e073c13681f7040609e4327893f122a2374505879913f924565408799155923768e18a0f2256267c20582212195071e122816f038e17dc48a8b2d11ba25d248ac16f038e17dc12288dd12ea266246ec459089e024438183a523922374484c1cf04fe09b20e3c245127e071c1b9836f06c60cbc4848915128a1e4c5368a4f15ee0a7436a8982934f113c22384310919267e0478f79043e435a48aca1b0f26282a484c16f038e0914223845906e6193c1b7844f0bfe) (ReplayFast.packedGroup 6 0x18d258ac817108d2c3e232804d01412a5e0c98a96960b22644514aff8afa159a57bc25704252bce34185690b8a13041fd48ed8a2223b2576c511108d2ba628b811481e703cc0f64ae1917e19aa566c7eb0a2e2b340894add8a22209a56cc4b30a792b563f58517022e2b360088826959310bc0454ac38b8a1d5c3344abf862e085a55bc039012d2ab613391a6954b184c4134aa188e62a762e7867c953301540554a4f949e020a54bc5ab1527172c2c84a8d84ce11ec05d4a4580aa28ae12b80ac93a7015405649c988ea01ac05e49a38e5a0eac194499f8286168c00480aa9293107c20049098b9e10020ffc06b108507b60f681ff05dd23fe23a806b016d23d602a87bf0f9602b2476c3cd104d23ae056800b042523a601c8a2a91cf024c8df48df88f627223d2c0410f49235e1e58a4491ab11dc4d148d38dfe2522468c6fd11fd233e23891b4919b023c8d448c78dfa45922e4c6fd0b91171e37e85c687c30f2c1f043e587960f921efc3cb07bd0f8e1e583e2898f1bfc26348b78dfe45c2386c6f90e19132637f84c88ec31bec3b0475f8df61d7a1fdc3cd07f50fd61e683f487f30f341fc42ad85360ab2158c29b05610fde1e683f6912b0a944cf485b88f2274a421c47312111ed642187b4906f210c41b481b9086206a405c84310151fa642187e89077237c42d47db91be1f6a3ecc8df0fb11ea641d87a8902f20ec40b4801907620023f9c83b0fe51f5641d87d4905723a4415401591d200523fdc8e90ff5017644a805c90fb225443e4873912a21ca44dc8c71135226647588cc8f4323ac3d0489191d62262061c8ed0185222e44888f49073224441c47a391ae1e8a42ac8d710a9209e47388268f3f239c3cf486191ce22da42fc8e711151ac646a86b090bb234c358485b919e1ac242cc8d10d6110f642f843c905b217421e482b90b610f2414c8610879209e42c843c85a720b416947dd90560b4a3edc82905a51f5e41382d281871f5c06147d98fb6030a3dac7dd01851e863ec80c280bb1ed402e40158f4200523d4c7a900291e8e3d180148f3f1e7c00a4a8b826602842218120950f01241f5487187a621c246ec08f11b92a0638191c88adb0f4c2b64a7d8e0646da091c0930245047e049811e824b024c09241278126049a202c3d508090ff61ea83fc816b024405a40bd812202f23b4c7030ed10cb6152832c86570a9419547718e061dc23b5c7030ed50486049812089630f5c25840a5811e0292053c08f014d027e047809e87d30f4c1f4476f8e061dba065c2a901950af615182bc94f31c148b545d98e0a176253bc6df22cd100e1ea840287ff0f541ff459187b216421f3c3d307cd0fbe1e983ee87db0f4c1f643eb87a60faa0cac2a7032902ee04880ba816f024405b4a73812245ca051c08f0145028604780a089bb1c1c26e40b988f602e2536c46f12f122f61e9916e917719b42ac88bb111f22f44474a6789321ee2531c47308b52646238899094bf097c8e04a5b84be0bba45fc891117d295e2d485b70d95294e3ac866c8f8323a43e04a4f878a28c2046c4350119291e02c83cd0f721f34429807900f602ac05683f701aa0e640e48a2a948b0104116859f0f491f063e08a4094871ee43e680790156039c09e817e946301845184a41844e026251cc3bd04ca0a5251bc5c50c0928c603182ee9457253c03c827385fe09ca514c5930c75288e8ea81e0943f0f8c50dd1b10c69283e2048041141e121a50ac03914291ef641d87bc942b282c507c86713ae025a505c40d090d023607c82030117022c00b808c940b1d1429f49fd80ae253a4fbc4310a1509a616986b1231a209a0e2c1fb05dd06f60e2801d037902e6048806904d202e24f8c00f022d27b610282ee905f0b4c421882e8fdb23a43f649e98c1618242c585d893cf1b8c3a649e3808e07f40e249df87a611741f449d3812214840b089d293b71ee44ebc8e90f8127561e9804f07d5221639e911a9097221445e884a93a7048401180b693a304c40978f3493631cac3b6480d936220324e6cba917421df45d249c9817619d42b549c78b7607024e1c0f9030927063a28636914b237c45248cd919a1ac24dec117001e085a4dcc025037d1fde44a87f6936b164c31a49b38a7a22b64418866810322b4474886680ff0204000807e9363239c422487991be21e2194c2a5065126be22d89ad8c4e189436549a987a6012421683ea934f00c422d49a38ece15aa4cfc727065126661ec86ca932b15d429f498da34a22aa3e4c83b0f91220e4748882930f0c6484a498387a6119402685bb07d525e6048805f016d25ae01c809892cf1c1c381856e92c3110c21f895d8e0e1c0c2b2495b888a10fc2e786990cf9253e01c807a8fdf22f43f7494580ca105c200493f922a026249dc231051924b63a2822f026218dc8bb809a925318dc492c8b3110d247e15482a7006924568bb86369213173c20a8400889f010422740298052006c23380a6920b054c0ab82ee91ff072c8b248f7a2ee18d2459c8911165237623280a68adb013c1f645698ada112c2b448a1889a11542b348758e060eac8fc476d8e061db2438c049085a0fb2193c2a5064d218e0c59174908f218c21e48318932219a412c0410fcf026424287bb8f9220ec437432787520c9a3d9c30f074a0f1a3d8c431091d1ebe04c87c300f6)))) (q (q (ReplayFast.packedGroup 6 0x219c03c807b07f20fdc24280d505fe03ac0e585730fbe1f948e6890f116e131c0f084a30316481a106c057007a0f2c511831b13ae126404b809907c60f8410f86dd025a14d425a8531090a20ac432861b041a21442d2801507ee225c15080d901850c6e02b803d07961ee4429886700f201ec1fc83f7090a035417f80eb0dfa15cc3ef831b239a1abc2634f5f890a15e47af4a2380ae00f411380990f7e1f0c4eb88510f5a219c1fc807900f6282c17f86891445224622a864e8637015c3dc885310ce01e403d83f907ee282c06a82ff01d6072c3ef87e5121e078410f818b01321efc18d879f0946030a402c8911009288e0e583cb044e235c51187a4a66304a429f532fa61a12123eec2d30fba1fdc45381490b8e145c30d8826a65b03ec07a82eea65705440bf4d599aaa35647c892612055464e8c987b6957f203c4eb8613044e20ac04c850f000a2afc0925329901e275c30982271056026c04c8107000a085a993c43d234214ea18dc03900ae1f1c3df87c30f4e21443d683f707f227f418d8078a64b1c04301532383120052941c6550c9e1c8c941431b81aa072c17f80eb0fbe1f948f491f3121e0c6c0f0821f0316084410b86610c36171a940c52125014c860fb8235052d48f610f818b24794c7e3d187c2a63b16cc902531b88f2056405b53198856408298bc15903054c5612780baa627464c43253118faa21ba987c82710c9200640088b4a61b1ef443747a1802a1e843eb4863843e218a985c895024d06960c581a4a613215443453078c6a4c168bb8098a6071eec04c53018a2e20aa97fc47715fd4bf60ac8a8ca3ff05648ff52fba556131a4d7c3d5135d2036021880d233d4be60118088a5ef187c33f52f58faa211a979c5b3048d2b865708828a5e31cd43295199a332069240cc39310314bbe0ed829082cb059405b52dba5b6044a2d6c51f0a3a16b2976cb350c694bae28f845a91df010c2cf83e48ebf2264477875ea5d3016405552e789ae0ffa972c5150a2600f420583f700f203541f083e307ee0fe425b858510ed4b8e21a808aa47f10bc91f52e189820ffa4d7c473135d4b7e3098212a53f049494f8120a5bb01941ea8421119d4b2e03292caa5b7003c10952d984ae460a96bc80d07c54b5620f8908a5a701ac913c3d5244d0eae39683ab0ed54b4612b919515ed16f611d80a28b5b16b42de86caa59f468421e52cd95ee45e48c152cb88462422964c7c9013927b60f889ec94b702dc52d91a6a58f12c43654a5b875a296a962c7b913ae2ada961c7c901314b061f483eb0b5247aa95fc2ab03514af617787110c154aee0d78034a57316ec2b652b78c32084a95ac06700d20bba904c46324114ace0e58a2394462342958c6e90e220aea957c02503814ab68f9880303c94aae417887ea51f0f5494752a980de0bba953c69d0c9d4a9626684b0a54702ac8bf8096a543187c8b2c09322c94a7e1d48894a4131704904529d80aa01e2172c2e5012d4a6e0208a40921311cc48452998aea14ea94bc5b311794a5602280a0a527173c302529188ce090402580a6a51f187c531528d88ce08ec052523f88c648fa8dbc047236d02be0a180aea5170e841e3528982b211e44bc528788f602e44828978a50b15c40bf4aad88f62ab2172c2e507c54a0e31086caa5030544090527f87f2093c2e2867ca4fb1cd429d527b843e2bda93cc80f15ef18640c58af6a4ef1f2442352758b260f8a939c3d308c6116a938c619105549be0ed807a94571f2c515526988c649a254ec61f08e61a4454e526d832617342c8526b805e06fa934c5c113a9499e1fc9265850e460a931c96b13b6253a291c5230d95498654682670172055c0a9890503de0f1414a525f8b0a072c2e386dd114622442d2525da4b21efa92dc3a71129496630c8826a413187c11a9208a4af12643d691d1a3a225aa92ac1430155494e10f925192d6493e3df924d8f962912254c4a90a3e1b2a8d5c0492355492e2168084a493017c217899ca48707b404148eb8f8e1efc3d387cb11d5490602480f9235548fe2d98a86949f08d4527523d8f3e48ca91dc5b3247310ac45e5237847646b291ac7350c9548ce3df809ca46310541f5522d809e17041f7496d87561cb43b845b18b6225b2914c3af0ed5489e20f88cea44b169444d8858a447093c4e95221887e1134327521f914e1f7290ec0b700ce0bba90dc7fd0f860272909c42b07d5483630f92098d2a193a903c3cb00ae102c3d4884f07c1481630f86910c9d47fe23c856aa3f347048f6c6230c4247ae25d84bd0d95478e28b8116949f011c34a81f5052228e414b8261149e45f607b917ca3ab1f2404b51d3880e26728e8c041081627f48e7c19d07c5472634e85b50c9d470e376874ea383118c34e85b30c9d46fe0258233013d46de0fe8082931b167c0c58639131a084a8dac57d0ad512ae25580caa357105c0328084a35303740708034a3271f2c055518d8fde1f44055518b83b60a528b9c0b122f2084a8b8c18b042545be2e783fca2d7164c8b3c4151179459623b9192a257019401a49b5936a0faa88dc4d307f941ee3aa894aa067004c1094b438c26062c3d48846967f184c4154a6794ce0f8a59dc0f901152cd641388aa943f0f2c2cf840b143d2cc62888b2d962a084a595ca3101052c8e12b8b1d8316167c1098b19931a) (ReplayFast.packedGroup 6 0x1f4c0564a2b80aa28ac432542780ca021aa12c319042d2b5618c861915a9508e2bc874106365086456853ea77f274c0e48055015600e403c80d107324efaa0fc26726894c3e9878482a22f3d9c1119116a83b12fc28649b9802e26e23e9c7d3117e19b2a0dc66b1183205c460441d88d21074a0cc065080110662348418a82f055c0f7541580aa121ca09d30d00f5504601f940f843e02623f8c579227110e621b80110872502418c87f1281b1e9c10b540b827208dc04f5409863204bc08b5407818a052c0905405860e0ae2a01c139013d50060358908822704b408953ffa346026a9fec1f5052d4f1630c93c48b7f16fc2d786ca917702dc8d3813d049e22ea9fdc47510da219445f885f0ab2155409e84c1017a101412785c50cdd4fe60b688fea7ef15cc2444891888622421f6c04907d94fd63a2860f12294fce14e8395105d4fc60e593ef8b0a17229f6c6890911269e04985250646269a4e1c5811385185e307861724494fae2da84670482481293fc0590f96214493f80aca7d3184c1128319087a20a43f787a7022e003c9ae53e788ce090c05253ab8af64eaa98ac7eb234a0454108813d26294f960408634a7c700f420783e0a7c301041f046118b0a184458288c6a7bf21443e5805926d202ac2609382a7bb01549b1819d129d106620c848ea7b7015c1fc53d9a65a06123d8c57b0f614f5e2da864ca7ab053447f51d58a7e475444453d38e224cb428548cf87aa104c46753d187aa233a9e7c3bf03e60a5a9bfd37f0135206640c821693ab10544ea42c585ea03aa078c0db116d03a607882c501d14aa603692a8a79b11941f453cb8762049a9e4c99f0f7d4f1e234846b09b94f163ac8668a787239438653c1881e01543df87c30f961eb405680ab00f64e64068839903924efe17f8ecea77b04ac4cf53bb809a0fba9dcd32f00f14ede02b840b00f14ed60fb81bca45f48bc3864a6387aa298a9d9c58504d14ec6035847507fd45be239916e934f269c09253af881e12129d6c017255d4eae235848ea75300bc0e053a786662e229d2c14315314e8e114809ca74315748c9c3b10edd43b637c830301a21f6a610c68d21d92de65bc848116ed306e5c78ba306622e6a5edc055232601ea5ecc2a317b6308460d834317b14e7e9ce80ab199130865ed833d06762f725edc2a505463084609835317b54e766688d030286332260ecc15183a088c10e8f44983b089460acc15184e306c1988c20982b4e7460e833d18294e7619b834918254e6e01e8a672733103c01e8078a72f010404c4d3380aa015c6995395807a00ec6d4499f8fd61f2c4cf42e580820b92854c22f045a42a2875d0eb045242ca1dcc1c907714e4e89481431f8d4e46418848689d3010427483e0a71f1154225938d8e0a1c0c33c538b80b2015475f538980aa01ea8bdc06d08011e961e587a48b4745ec2d15387946202229c2c60f104d071e02a81c6a70704f42b35381808a02129bfd1a30a794df628b853ea6f71444415537989c20ffa9bbc05907f14dd61d6826ea6e711840505371808a16f29b7c7590ab14db600d80a0922b245404e536b87860a4a9b4c05907ed4d9e29081510acd4d960ad81848f771eec2445363807201544e980ab129e01e49b0c39901a20724474535f90ca12129aec613042d4d6e02b83f6a6b320c41f05357825a1f8602080968b7b119c2de46558bde06fa326c64d088a19522adc7210ab629f2352c0d505ea03ac3ef87e1239a47ec26386a512354d56290812283a300d448f81d105dd4d4e391872508b54d4600b8025038509ae135815701754d3e2888828a69b1024242534b8796103c3d253498daa1c329a3c71d0c854d160358475234d4d0e1d7867515014d06338876ea67f1174543533d81a203aa99dc483048b09142aa5339890e4c4405653378c3e194299ac7210ed9123634d845f091926562888994a40f050c28d92f50155467e3e189d71092467c90383e2a66700fc1168098a6571a5423d867ca64715cc2888554a63315cc24147e3a612282a106d02526320834744431b8af21a2c241420d841a0c6c81147dd8c1a1cd4328431b8fba101c3f1849906351f8e02b803d07960f8c1f086dd096a0c6c3f187b70f5a214443483f907ee121450586fd0b0a15cc2bc8529104e49c430e868f118621e441d82cd116d1f8e36e805700f201ec17f932310a21f8a991c2ff07f20fdc06a80eb0fbe47a48e688d1116e14449384ded8ae615e495947e390ca121450585790a5220ac938861b0c3a1a3c46188c50fc603ac16882cd10b11f763ee90109ab304cc99547dd80ae00f420388cd26462114427884910a21ef443483f907ee01e403d84851416035417f81cb0d0a1a34344840710a20fdc1fc83cb1ab21bf43e5918301560e642a68ded0fb94c8e8cf9000a5cb209c4558636919b012c46652b38d1e230c452c8a510f2063e2e386ab098d06360c5818f031a288a930d323037d481e02b87b910a601e403d83f905fe4aca7afcb0511a133a602b851125c93396487882094470784402c8050b4908361069022919714a41f046af82b20612106c4070419128e34c9260841b015c01e83cb041a3394674831b09320f8c1f086dd096a3d7c432886910a21eb41fc83f700f201ec2c280d505fe03ac3ef91e91196234428a92708637015c01e87b910a6)) (q (ReplayFast.packedGroup 6 0xcb25ccc905243929ce38380e305dd201638293248433086416182cb0d4e1ab414e8629100a086414c80e128c60a8414e829f00820f2c6d2822301322dcc3e387bf0f4e1e7c0298b99268a0a4c8d38a73197a0e7c6268db09733010411180990f8e1e9c14e829f16d7093c1084805832e16d40fb864d0522098c44a8b7316d62e6440291d68433323c9b58de905320384a31829d053e0a6c02083db012a093c12f826307860a5c0ed9321192a324430c8219043e521c0d1532187860a5c6f4809103de019c05b843f08921134328864f0e921d1c2d386cb032a031c0288034991f4dac14c82630786054c0a6829703de115c6474de98b6a4c840fb864d06de06f2070c26708f6187c9c68aad0cfe0a4405d80e1076207ba6d2c29d053e01046f48da50c32087ca5a4e1d8b9e4caa65ece1d00ae32f26d8cdb1043e52fa1dfc3bf052d313614e829b087e113432891c9112a51446268c130d16088c81654c58eb22f2aa31c69d298a069ca3194c71a55518ea6294c928c61134328829d0536080c8e48291052e098ca288895170d532e476886490630f8c4189478a993069c21f94c528c634ac34e94c7808204c404b87c71072069ca638d27053a0a6c2da864d0e6a088c1ac54c78082025c3e38839053a0a6c11491dd06b2164c39a864ca8c7115c14e829f0082017ca3180b7234e186412782190f4e1f1c04c8223029a3632a62c69d040652eaa31d4631af94666021919895ab04bc56a53f5845e4fd21dcc2f9077148f601f923ca58310ac960498d8442263246fc09111bd517e3a8945e822704b4089539b881e4e6a99ec2f52679502628b94088873004c21c53218d3a4c82995c2672655472611a91c88fb30a843ec40c38542030a3dac2a10f6952662339498882311742084761872e1d829a4c2f726914d1e1cb934684d711ec13552a58a3a4a9250dca1b07c551461b79450a79b01349e653bb88ca4eea54bc625152d530e2268650a98322e433654bf853a0a7ca5ec619042d52cea598486a9770f0c14b54b9857a06f2a5bc619295952d604c9187042d52ce41883e2a81b1f1c30c940ca3bb010411491dd013152b614e829f0446085aa53c7a726b947763e387ff294d35ae0fe808a9ac722ac31c4c9b8a22155a0d3c1a7011a3532236c65d0159082e10f8b2c834f069c6be804107960a8414f8c9b00aa1e8c3e78a44834f069c6b18d6b00820f2c150829f00b21e7c3d1931f0f7e1f3c04c91830416101c34b9464834f01041e582a1053e069c02c879f0f464c7c3df87cf0132460c105840b1935082e14f83cb05421e7c42287a907c214c41058846834f35ac236804107960a8414f8431034e32bc02a879f0f7e02642c0848d044e385a0d3cd6b08622424a56846d00820f2c1508299053e014c3cf87f9034e4aa434b85cf041211148ee41a7853e0a6c34b85cf0e221804304859303b607ec0d38d44a95b1c1c8b74d6b9ad652cca568d63a596358aa59c04107960a8414f805908121e7c98f8845296321941f094af8a6a1212a56cd6b193601041e582a1053e01543cf931f108a21949f18535275d115e096935708ae478e150829d23c54c7e150829f00824c7c3f04209841219e290dc2292436529aa55c68d295315e424454a7853e0a6c01f81a8889f0f2c2274d97822e365aa52c3cb05420a7c02a840f007a121c3d4886ea947119446648dd809a2372543c417150d516e3d3945aa67f10a499f54a180ae4e62a4fc40d27b55276418848283db04d4190814f023d03ce0f6808501e6021a0f6c06300c245f40f6808aa937054429081350241526612180a2a92f187c33e499d80be2672a4ac15713d9463e024842f231d524e4338482a92318ac413548f848e46b2a46c061278e142aa45c40910295226090844b016d521e3fe8810a90b2cfc4334a4380aa290aa41c1ef052d497692e87e0a90300f49e08098a8ff12cc27453e589a6107c8b752f180d64b524ccc3d7133111662368458a23714fc30692f0892310ac4c14469a7ca282a208c46908221242561c47109a6446c5618568a8fb01ac467547b8d12121aa3cc57309094bbe12792eea8ef137c1fe54758cfa19ec1d88627036551ce8e183e6a8e3118c209946f8b660f9a916c463245951b6024841707d146668cc83e2a8d7102c9b4546989a61412a33c46b092551962c08494a8c7017c556468186ce496a33dc681089a19eaa30c4d50acd517e3b78875074a0e12a2ec6df123503c62a680f0a8b71f1c04c5459843e08847c3545780ea0792a2ac1c903c1514e36d891aa8a30c14a27c6ef057551361d7876ea8970de43aa5449874e19faa23c1c7156d27c68d287eb042a084421d89f0815f4c44057544590da1222089c5170226115c04d47618e3a1d82962c03900aa4b1403d4abb80ea2aeaa21c41b1211510618482bc81a7034c06880aa947f493c55b40e9947e03a2a1fc03f287b087c3f3543b801a02b2a1cc227013924c649a893100692a2e0a6813315160284011843f016d224e3ea8892a86f02142fe8082a86b01ac01a543390ca4fda3d8c46b0f6150be025942ea62b145c18c9409001e4c52a18c4530d0550be11e80a6a827015c2069412a85b11d403588ff07fe04f42608556a827504c50549758fae1b7c4ba542b811a3b629fdc06b10da4fec45f843b0cd150a6238911a8fa7) (q (ReplayFast.packedGroup 6 0x3fb283ad0732216145c0ac92d30afa4c6c64a90ff00d209bc59f83af10a654142b44ddd887e241405b4d8b89de06123afc3970ebd20b609e88fe8ebf443c1e586190ebe4424888882c9843130409e8c9a905b0f2c61083df10593086545882da0e20b2443293188ebf443c30c815925a615f498d8c9521fa005c0348a8b04de41c41d785170ad220b4260885526b50f7e00b801b029a04cca444397807a11ec80d83df002e012c98d80b7234e04f4127875f1842195c1cb4c21901a42c23afc03d2a4e42c42cf82210c26286a1efd01b07be549c38ec68d203d0f7e1ef9549151641bc28b83cb167e219c241857922190f7e54580b904d60f2c0ac857d2a8a0f7c3468ddd0d1a4cb40bf9075025204e428b93e918410f7e0ac857d2a8a11ec13580b915160f7c64a824f00d6009401e83cb0c261d7c38e932d02fe04e412380a30886159c2608d8b10a6219c9ad84830af244026c5c80f167e518c28b90588ebf0f2c6c58517167e219c24185791bb91c762be8159017209ac23d932d173206141889543038252d40dd43df88f6195c01e931b016e469c09e824f2032549c1cbc68d0a2215cc1e5861307be2cfc9a78827096e12d444687a7108a15641f186fb0b2a18c45968215053e0e5c38e875eaa931a3488654d58d1253521efc3cb0c262cfc413932710ce2114241862f07bd524e59f9492aa7f3a1ca9f8f16a9c701aca719344aa8f0b0c4325403847a500aaa2c7070e0615a2aa1c0b904d611ec1518305173155064339478aa7f011421a899caa7b27b48be808aaa7720ac45c55278a220f2ca93448b8af2122aa9cc745266154de3a2812f0a7d476e8ed80eaaa6b4b4c7c0487f90fe54ce3f480eaa9ef015ca7b55318af23e1aa97c9ad041153de01e94f700f554b628d8b3e929311d44a4552b8e220bbaa7bd35b07f2528406a94f68c2f185430b55298a22549ea429318aa4b1444a42947883f30f2c59f40f7808e03dc0fc55238a2e4fa2a90c7010a15547e02f951d81f246daa8dc3a104dd54661f191b10c71545e1e5885119d2209aa8ac4c10ae2159aa89c60f105521de25b84b510ed544620f942caa1f0e943b7550d8e22180aa85c6890c1e167c1108a1aa7234e4440a55098ae64c0c2415507a0320b247f6550589824d6aa81c24f0cf554060979314a9ff1334365432b8e5e0caa764c68d1d9144463459110a9fb4c349d7525f80ae00f4433886510d2126442887ad27c60f8c9ed925f00f553ee433886510d2126442887ad19d22cfaa7cc511167d53de45b887b11a153d60c98590a9e718749124b0589422c12a76d4ed0ad553c63ac879ca9df183c31b54ed8eae093c33654eb905614bc31b54e991361692a73c5b91359539645388e0a9c711d499081d71291538624c93e2a9bf1b748b4d169118e47a444b54dd8f4e518aa6dc18b29a1203640694628d071d5c34154d986ee0702a6bc517270953569ba8482a9a72134459863aa9a3167c8cc498d8c262632a67c59f282d533615182a70381532612491ef086a2ddaa63c4350c1552b62e294aca98712cc094853ca96f093ca3154b58b26086c50d54ad8d461812a31c613044245c2a0bc60f1435363628b812f27d132ce2078409196534a623a8d2882c311e40b08d8d024d503630988ec9003184c0d288010c714dd69c28864838b07ac0e2532b818a049a992c2b320494c8647f937526894c0e9bd88669c3b187c70e52bb84c602ec1d18292a56f06e495d526f837a256414b526b803649aa91ac2a3054e070a90ec05324de26e290dc041025a42f48eed1a3013905960338164a17b145c096853e8adf1c0c38381590add36961118ed0870f0f0c1c34d97888611543284d3580d2296a695c06b11fe054c52d4d298e0a1c1c03584049a4f04c4096907e8d5b08d434e85b503ee20140de82a30d59347e020812b0632503404e4c8f843e088c85e4b6b84c6055c05a48c98a2e1444752489d8ae615e477a481b878640b2356d2210d5a097c1318b9910130f1410082968d5b469c05d829100ce505a070c267192a09ac30f847b0d2a19fc07086a78d8a1db222bc04107cb4c0c24343598e0a10121abc18b256d0b3621f94c28597087c80342c98a36209a161c51124b1097634e93d6843307cc64742118a2e144484b41a78a860f74242405d88ae08640d38d29047234ac0988457034e34a402e8d350d3e117c10c82351a4e08e4695821b053a0a7c14d8041013a347c3e385930f4e20e410b83590c1a48d202ec1a708ae086469482351a4e08e4695821b0c520b3416182a105960b2435386ad053a0a7c14d8041079602648ee87c70f7e275c3d388390f3e219c10894bf00ba09741ee8485090e206c464868f0f1a1e641ab41e58812121a02ec04101321f0c42487c70ffe13a49f183e508120174404889d03ca068c2d24457a436353402083cb053e0a8410c821b01321efc3cf80530fd61f1c3d3829d046a2ab46d28b6b08ae52b4a5b843b1b2d2dae02083cb053e0a8404c87bf0f3e014c3e387a7053a05345b580b4a437086411c8d4c9bd311e40b080b69b1b008c05b41f983f2020a22bc45702623632291c5250a4536c643393f6843308646a64d1f8082486a10cc1a70432347a65ec7bb012d325623c81590175324600f80330375086634e8218991f0acc0de42bb8de60aea626c381026a) (ReplayFast.packedGroup 6 0x2c647ef800b03ee1e9411889b9244e4d2c7ed4b19844e1e94020840f1632023477d930581321a344eb886729512c663d2840f044e0104aaa8b19260a554258cc08d0e7a3a02005c2272992002c30990d90b3e456caac80b18e7a18e2005d4c9044e01041e595752af2002c046860f1dde39e43438b1924f5002e3078faf21b61a1c12b8635115622d43e591a510c2209c3e492df042a294c04e800b062e041c86a812901624184abdc13d26a955e611394c92aea167c0468eb2aaeb183c02095750b3e556431a868724a23f7aabbc8f512d555d6aa68faea993089c3d28041081e5324ab2859f011a3bec47bc61301321a3447b54c9844e0104a6487a5044e0104aaa919eaacb023475c54c98b3e53228bbd17712d55246012801d0109100e0328402a6eb053c1d9534b8e7a183c1e585750a222b7499388ab07ba18ca8cfcfaf081e023473744dba552136c20246338c1e1a1c3194e3d8e0619ea29dc5110a7538262bc90bc9b8b4dd4a3d4dc186ca04925b6c49910ca21a41f187cb0f5a4f7246bc7b90f9a4d8a245c68d09151e96113956d0f4a4d2c5b68041011a559404c88d71d7637146e093c096db1e94020957111ae401a3d2d56d0f4923a639f8bc88f4b07dc0cb934b00821e94342869907ca02344748b6d078608c4146824f00820f94824860f1d1e015471e8b750ef21f4a5b6c6290eaa2db23d2c1f7032e4d2c31480412a4e02343d2875516da52444744b6d83ee065c0209571204a1cfc8cf896b13b638f45da8b6d0d0e107ca838e08a33f3bb434393f48f4b01041e5919f0f4a412a8cfc1f72a4e18a43aa8657011a0104ab890250e7e467c20f8bb4a33f010481d8e8f233e25aaab9c9f1213955c634683e4aadf15fc24a534ba69655b63509563886251929a5c2272696010404a956d1fbe3ebc2cf8815282e21347ee87ff0f4e1a64ab1556d811a4d2cab48e40a9a7167ca698814a697089c9a5556ba44e3e529a5d34b0d0a115c7cb534b811a3e5c0fb956900823a04ab5934b0cae02642c9950725263f62ab5d2851fd14a4e20f9292aad31a3422b4167875a059aa77c68729dd559e2cf9416aacb235c86d55639f5e4d84ab154178d0e505aab1cfaf0c5252dc14a829107860932720ce811f66167c9a549db92d6276c94e4e3d92d61f1c45991ca91d33bbc71e8e4122b623a44b555618e7e04ac48a55278786549aaafc4072abb07d459d52c9909e04a4964555ba8c64352474c0550f7e1f0c3e587ad015602b44748078aab301049825557959a1efaaaac2572631554ea0381eeaaa3183c3448636aa9f183c3448634aa9b095c475c8eb0131552e2c98638aa93148c093531981321f1c3df87a70f964c629acd359090d0cb6a03832ca6334c6405654278846509a8c2c12d0a2e4612a48c04107961e9604c87a509d220941f287bf0a525242aa1c12d259154fe3099518aa53023473c552784620a5a9fac13127e94d860ed81a49c4316e437781bc8b17182c304858b0b85383609e81809c1301544eb88670f861eb43df87cb1c1251ec05589d31afa38849b04e0980aa1f0c3d687bf0f96382470691410156274c474c0d10732096447455078082467aa76c59f0c7127c618c812b13e248caa6dc06b07fd533e37d86fd0cd15326344860f260d4a1634483e4a4bf0b2491951138b8a181a07bc05f01ee4a1a880c131204901f603e901686c70e7c1b18894a0eb11e40ac857d29da3252764c71106293b1e20589fc92f30dcc0c048a387b2064c01a454986061c3224ec70f0d9501f603e804107961274203840f0812228c75f8ec500d611d420093d125e217147618ec7044e183c34480990f8e1efc4eb88bf270a219c33485490911228e24e840700be228c23a8d2907fe135c07c89790116055c83a48a3893a1afe20490148a330acc18a449d80fa1afc80d925f0d121a347649113044e010404c868d0d12467c978910080b71a2402083cb0f4a026427488250b36165431587bf104e214424e85190a8e22641fb83f51146016c2e3525f80fa52d480d525790ce21a492b925ea0eb353c4f646bfa99201f4a8f94cf044e41d407c8435011608140f883db250a055c0a98d4f13da29cc35986bf0e0212fc284528580823ffc40a884f10921f24434809d090604a494254cfaa3e532407c807d044e10d404581db040a536c6d18d9f250d532603e951f21660254a6454b5808252b624387c18f82219aa44c51b15c1500e0259402951701ac23a8401268a075c990499d808e26721efc3df15154c6600592de80fb01f480b4e9b88f2056405e49498e22182233bc6750cee180a03ec3cb1e2e01f4203840f0812522400b804507be4c6c75f8ec51d363b0c4a492f1268a146c98c54899516267475f8ec500d611d497892d3268a100446493199d8e093c2e286890c1e2b82888c5c515c14436307866a924b249431d475fa5e23b8203ecf1700fa54fa1cbc689299d01f61e583970ebe01f400b804b07be4c6c8868573203a1a2430784832a0e2192886c3cb2162442c837881529ae211203ec75f072e01f41e5952920eb1a34344911280fb2a2c3af8397079641d4344910d090615c480c8613007a11e40ac931b192a014c034824f04de0ebc1d085690ad60614221850f01ce13b4051821b1436164c0fc87b9117201f433581db295944361e5886529ae))))) (q (q (q (ReplayFast.packedGroup 6 0x460c33093769b3707bc1484cb783de4af264bc4312add245642887be82cb1a34740405b8eae27343bf87851779002e046956d001624549a2805b02ca2c7658e914308163bba58ec409081e3b9a48ac08d2ada2c740fb800b04ce093c02d81650082089c30989150d0a549c8168c971dde55cc205814d11fe450a64bc40f0d123bea48ac267049e101c1e58c971dde456c20589152286455423a88ff00d610040a685c52912427264bc407079610242078ee71df611d496988ff00d6100477a814d0b8a522475541a58b3e518ca4381a4963b089c127805b02ca2c74ab18041192e516ca314b1d8d0a1a843098b1d192f3aec20790da80b7023402d475f829a049a353c13502f9016e005875f1dbe002c3af847b0d32089c1338c95268a09ac0b286a70c4e1db433d870509460a647138e3f1c8a325c02d475f8ebe089c0b28cb70015016e02d8456996f01041e58efb0c260264a8387bf229e4b4c47f9161029a0b248534cb38a4e116a3afd56d0ebd2c6628781268ebf089c3af4861858604c4919475f82ca412c34484568d5f1cfca774165aada023400580411632101c35781651966102c430847525e234a447f934529b638dc0a6815702a6093c12f8a73044e426c0f7932d078a1c443af89f1264a0c52659ceed196a32dc2514861a282383c70584a28ebf11d49788d2911fe4d14a6d8e3721b2055c0a9824f04be29cca31818b0b3e07bc99683c50e22204418a87fd257d05963578b19080e023400580410812103c34681650ebe32cc23a92f11a5223fc9a294db10c232fc0a6815704be29cc0fb82270c263aa499683c50e22558418a82b31da132ce20784091dca32cc65884a290c3002c113808d07964bc447f93452aca0534127861303163aa428d8b2c82cb15f40b2475f8ebe3bca357cb1926962c6435781f710c2002c48a82270d0e183c04680411c5a38c4774840b227a11d447f8d2b029a0f1438880fb212e0c54ab0932490c34d2c430421984620862430c00b081e089c343860f011a0f2c39e94ef115621849c2850f20ea3a42357c6870c1e2c64046800b044e1abc48a934b21aa3ba42cf840b0c6a44f44559345234a093caad4915811a4b4c4578e0b11df102c65a48af992a098c2be81592a8a4c6c03484791b351abe9a5840f0d0e183c046800b00820f2c39e94ef122a22ac4578861270a2124287853120ea23bc75a4165881e1024046931b25a611e464a816500d232cc658826305de4cb43574b198016089c8c8873d163215d490d956920922a340a68ff49633002c58c81f7044e46c48c8929b1c82454a94dc68d296946c602081590afa32548d8929b04f6164c0c192c907c546461139190a5374c6c0ac857d192a46c400b80692a8a098c13d94cd27b146c698d81590afa11e464a8017004a01a4aa2826303760a8c6cdd32d17321abe1e286ae9633010439e82271632167ca9f4b198016089c58c8041236255a46cd51b1aae243628cfc88113293b7e350846f1dbd464639e80410796183c34394ef122a22ac4578827109214c41f05177a36218ca7efc59f2a312c6639e80410796183ca0b868729de167c48a88ab116604a40968add10da2c6418d885b20c124ee1e1893a9dbf099c54686a7088a4644249817328ea17b414a46a784ce3254135938d0d4e19fa720c267192a38c471684a28d4f1a9c2514d9b9b6a36cc2514b1988ae435247bc5770905002eab6800a8f4b05444c8463b9b32366c17740b18e7a53ba005c7a5080e002c058863b11ee38fc721955d1dde102c8a1869903ee331247bc7a5080e02c4aae863b0016089c02083cb0d3207dc47b93070c2632dc65a8b19204a1cfc6628edf01321f1c3df88b30f962144413954b00b21a6430285c507f64ba4260850f027a154497f8ee896330f0c118828f049e23aa47bc63b044e23dc812873f1632184c8bb8638998b173c96a847322de4a4c30484cf0b721c444d68fde963318ec3d2840b0162002c0fb86990b264a4c81d48f7816207dc00586992a4d18ee00580b1044e1e9420380410812103c31d955d1d02330c6628ee70d3207dc98c85cf08e645bc949824f0cfa133ca73463b8f4a101c058955d081e1024005822700821a640fb863b2526164c47b463b8d1a39dc04c93190f8e093c45991cb0e7e3b34312c3c304620a3a058c63b0016089c3d2862900820f6c0468b191c8202c4777840b12d6450c3e387ff0c4902c63d28227001618ec0468b1925361f1c45986130161189634c840726c245bc383847325aa173c94986090e221c3c2e186c90c4a3f7e10492a89c83023431d800b044e1e941e58eb3081625ac86587bf27ca43543098adc96331a6420385930b3e3acc6da8db30816432c2e7847322de4a4c8bd8601099e07bc387952e8c771e9420784090016089c2038041011a2c6404c87c70f7e22cc3ff87cb1c823b9c758868d0b3e1cf431d4e418d32173c9f292d508e645bc0298707099e02b4127867d0cf61834313876d05be26b438786010c12164c0ed86350d1a069475d4b19811a1e9420784090016089c1e5919f1cee39042cf93e50d1a39ec309863511664d3a005cb192092002c02087a5044e3f7c58c9555260f557c73c4fdf844e4944a64860f1632089c0208fdf0d0e4c1aa64c2270b2649443d2840b163201047ef8fd10d0e53249fa9024a993) (ReplayFast.packedGroup 6 0x4402895c04522555606119804b2b01569643293ecab47088c77355a1846a44024e3c2a70546271aacfc21f12d5567620782c6ab371f1c3d3927aa20307d488051d193ae12643de91d0ab3312cca3755978d1a3462907d20f195610346f7520f881e483aacac21f0446369aac9c40f2b23087c412512b854e0aa41ea912a82c314840b0554b80be552aac7cb97171a0cc45d04d1f8082088c04e8d1f0f7e003c3f5940890c3088c430558d847207dc2da825d06f606f2ac5c00d2709562611094f28f831f049f647af8072103402b83cd0f5e02641f287bf0f86275c42887ad10ce527c9ad8079090a196406a82ff104e03ac25085470fbe4734263558780724a12ac2d4d710c91ed604086ae81b303643da44698c1e11a2ac1c22d250911a63448468ab0307dc76f557f92b20a3aa7dd4fb28f555f64348a0aaaf316ec215860aaaeb015c204886710ca21a424c88510f5a0f8ca4f807b0b2617140ed8602a3f347e4a37557386360204058557188561812ab7c66106ad15ee23185b30d3a51bc25d857aa8df118c215946eaad30874ab4487781b221daab4c31929e5558618081e0aabb1bbc160524980924922aadc8ab2a9d5566203942caa9b219c4eb940eaa970f4c024891eaa7f112c093551785861efaa85c12b27452b365669232a74700fc9d1420b8c32062c105541b8c32506c1ab55078442089c79e550393f2067c50854f7849e0d5aa79c18b29795326117822d216d52be111821f216d0efe11c83bea7b33c6c01f9002a6970204aa752ff9af635dc17752d78d1a3e220d2c043044206921cbc043072d4b26021950aa54b1a2c3448f86a4df164c91052158c320b22669ccd319a20bba880c0471dbd42ee10e8f5aa0fb08746734e0d80864b5c1ab4b318316186459846a7829a1a9a403c6b9100d3706098921485770aeca27864c8167112c05981269b0b049c090813506512de65bc8b7e9adf1d2c1c04d57844e4d2a57dc6bd15f51eee3dd809898df089c6374d2396ba2d4c3c18b628223044408a800f0876085a64fc131025a41f2637c223217531b60de926b1b81315e0f981e705dd1aa611a86a891af067c5b842c7811a0b1a168c0c9024907460e881d505dd0b1eab682d11d1e315c1688041058e02643e187ad0f7e1f2c46b805d13b64e246b780d298af3e5c168c2c711ae01740058c57008202644eb886705a2121262bc2c711ae01740058c5685a30b445114c57808202644eb88671cd63e7c69194790af20c6c7cc94ef18d63e725b6c22325911aa634e81f70b6a49bc12e42cb85b25322163cc5711ae01741638e8f1ade1aa48808d6f04361a7402e86a9025204b47fa82cb03ee4f62354c04125fd0b1e1638c6d00ba0104354848518de088c5b64c6f80822adc17287c5278246846ab81a71b092db609485790a6a206c63746a98082219c5b689d71aae04c404b42c780160b1c3548867090a288e2bc8e968d53327c02e80410796275c24c809707c60f8429886dd096a20ac2c3821f29e50b1e1e1821b0d3a0174005804129ee04a470683e307c21b7416394ae859f4a9436542c7808221a45b687ad0d520b1c167821f14464e22a7bd2c5156e076c3df828f0f96488a9ecc5b504ba4cbe0de926b11223702637ce0d07c12db60208b6d10cd31b61118e8898af39ac7cb822318ae3e42635d3e51f29315e46b8d230436017400594e729de3e5462b81f7265d315e34e83c329ce0a3c6358c571f3d31ae02083cb0afa3e64a3c886709324dec1f18593252618647ce4c57883e1a746358c5727b21a2c3c18c6d1f3a31bc13293e5266953be92b93aea9cf15e47cf52578082219c432886913ae12643d691d124ae0f8c1f0951727bb1b7425a8616a65f087c7c653198446409246bc08d2ada235ca73800b208e002c7498041013235d46bc93c091af539c0058e93208e0154005804107964c641728097258a4c7c4eb819d1af2235a98cc00b26320f0c0989028a63304a40208e0d07c60f840208d751af24c6429a932f27b9383602a8845109e21243e587bd10d23832a73c00b1f35536e11c864ea9930b5c13b40d385fe034c07587df00aa274c05581c9073247caa40c6e30e9d239e20f9468918b239c09042d189d2010404c87c30f5a1efc3e5882507ca0f2c4ed93892902274c17f82d101d61f9446285790a521a3c32e8826a333164c8cc54bb84061a7411c94baa84b062ca1252838316347a2bdc2390c9a1d24941448d886211ac2bd848ca96b010409891dd290d52c62bc8e80834f15e43a081a6a91313a429a8824a90f1d044ca54698afa51a2a3ac487293e53dc32c9516946f164c51b545b808202643e1884907c6275c43387bf10a21f2c27483e5264a1212a0bc7cb10a24c92773c6191dcd4f66635878f18ad4dbe1279170a6c31d042a1534b843e433a992ce2d01e14c663e687cb093252c2983d49d07c54bfe1728097258a275c0ce88d6a5df14b441352c9843e3ab285dc21f2175383694e84850156039c2b88e0ca57f4e2497789d2a31301549c48487015a076c8c452bd8af21f148d090bca5371a7491051b18af212128c8c51b02864dba86dc4350c09058e0b188d490f71714a8140f1a6ee4da49749183039a231c43d80f0a0eb0e9433f4e4184c23902777c7050e021822773c0412a993b7e15182a70375390613282ee9c5b)) (q (ReplayFast.packedGroup 6 0x27dc5364c658ef61e0c3ba8c6498c31e3c64449f78f2a1dfc4fb4a6d8ef61dcc63049f78f16321a4e1c22d215509d607c84330116160424a8281039e270c2fd86970bce27dc2868275083a129c9448a6d02a613724e1c3a1075a270a95ec4672b8547d621291f4a55f0f040c352258b0e489293ec59327754966259927ca447224c2aa5179a64a0f8a874c0410796145c874507d8f9a214c433907ca1d3209c3df82aea0fb38b42434f5f8fe6211a722c01707d1379e0968ab69b3300e404e4d9181a24fcc9e14ce5855a33940f142b185ea0ac26bfc6fd0b0a3d7a63ed0e9045242aa62dcd7f1b22316c3c18c7c9b231e043cc8c669aff1e543c9877b18b935de02d8bc0895718842c8431386264aa208dc4f726f1037606e811b095534be346902c9a571cf449f4cc3a34e0eb405b4bdb808e4abc04444af88ea34aa06fc4af01be032a4dec46f09251fce3f9881713791f8e3f1949e89534cb40ad84a9132127f63b88051001627f44e3955f195600e45ed87cd13ae026455b822f02524dac6ef4bdb938e0144005955f241e32ac36282df13a6093c5228e010d32173c9f2876d0cf527f6028800b138e34ba3b8c77100a2002c1548cc3090e219c5ed8abf13fa276c6c44bdb890e219c02882a917b627f44ed8d8e998701443468dc3138e381a5edc0510c2624b255fc0510c521b1435d82a505460f0c1188d6e8207276c3e68613044e290404d80050002001c055810102062c549ae49c7809e07dc4e349fd93ae089c520809b000e04a455f49db93ae290400393288ee301443b8868d1b051dc6028822d007e0f920d3c06b08ea1002028c9db1aee01440d38dc9011a37244fe8cef054632ac90780392ba236a410f80990f8e1efc3d387cb0ee2380452283571a5e093c9a24bd9a2f20d5a0d3c0511aee276c0d38cef1b9227f64fe82a5251a08ec09c813316e656d46ef49fd9b924a348d981391b5208746ef41a780a235dc4ed82a50546069c10d8223043e37246ef8da92b420f0c5ed8cab070204a409a80390e6a381c04b92bd1b21069e4ed8d7700a2069cae98dc88ee3187c34e8e1d1542488c69741a79b5200fc04c89d710ce12142bc8e0680a335dc4ed8d4f0ee22f644fe82c713b635dc6a78bd913fa1dc402881a7046a03846aa8d7f0446330a0d3cd4f13b635dc5ec89fd0ee20144020907d2b2a026466189d710ce51e40d38de725fa37aa0d3c0410132275c43387c523421efc09881a71c8a1fac46b847925fa4c546cc4cc380820f2c04c84e9104a1efc294925893fb1dc4028840f257e0104098809713ae219c3e291a113fa069c0468cc293fb57545ad40518ee201045ed8129012e1f148d087c30f5a04d411c82a505460f0c1c08735012a1a74ae894bb00a2382420782c7286a0a5c0ed89fd1ac938266518e0919852f666bb8d4f17b21dc42c995d5825257541724bd98b2635dc6a78bdb17b208d483e95d5881e023464e4bd99aee353c5ed85930ee21b1435d85b520fa103c95f808d16da1d3c5ec52bf811a32a283ecd771a9e1dc402083e3109e1f24aca809897b70a94151907c8ee32f6c3b8507d878608e41bf4c8d881e32625edc5930d3a333c11d93712baa57342de840f002e0f8c422884f10921f2c3de886917b64c6c95f8d2097b751e46b94b6982664a323b8c7710476333a46bc521054a0aa46464771aba61dc45b48cd70d3a0a8c46b8297078641f25b4d28d0272351c15188d7043a355246bcb6911ae2dea3b8c77117b6119c9068d7e97b71dc40ed95d3054a0aa466b8d110086187c34a80e11122488466482031932103c02a938917b61edc09e87cb24fe049c67b93e5273d1dc63b895d504063262aead37119391dc60ed86c50d761a743268771251a04e43a74771807a103cae98cd70ee21a2c68c4771a826505467b8cc900d61dc45bf55d38546574611a81f70b6a06f2ae7c41f0b9e18229f3c13927cd573601e8c9ca86b024415382a907aa50d2ae5c5791a315726046807ca6d70a9415183c304620dfa97fc2a5054608dc9b549db93b60b8416f82d505c64bfaae3cb97171a0cf45df55c588ca570e0999294a4271efca074baf854a0aa45d749db88c6276c909523188c648c2ae0c42b24d1484e2d99212a46316cc918536b87860dfa5bcc23926d5276e0268ccf009e351c5bc89db1a4132360a8812693b7570401b821f01321efc3e587c30f5a1f1c3d380170532323493d8d7f10863594206938901a6276a5bccb792b83012464e531d88c64c72668c2a5055205345d7c135023d2de6027804d199e35dc6a3821f1a9e2ebc203840d16f235923b8c6c505be0a94151821b20fa337c55683c31a224c6c1bf83810c32340c3b88129026a1cd46688d19132a1d64440895105912de69a293b10d3a16cca3784e109be182c13c8b78975f005c98d8aad175e4d142098b77276209e413e85b328de13843054baf8d8a0b7c3b880370d920b842ec83e52b822ebc70f55c1806e0f9434280990d920b842ec87c30f5a27f4adfc1db2b7b16ccab84baf88562ebc32f8bb6ab77229c410554b8122552aadcc23f070155d601e9574ab6f118c2d9864a93c708fc2da89e2ab6b0c646c855b3a2f2518aad8c3cd167d56be15282a317132e245c9833d174d56b619e935ca257023c89555ab811e0f4c026891eab53102416355a78466) (q (ReplayFast.packedGroup 6 0x32346774469972209a459d80511a9e1a14561859f08d233ba561c051197e002c64c8cc90e2f0154aed426997222cec028860f1a9e1a1413489c71b86329438b8d2b19ad1c5e02887170b2615e49a5471785c20b8cad5916700e109a659d826908d3014495f87c70f4e22cc57b80b11a7509a65c880511676353c342826908d24bfc587813322ce164caa788ab0e2e34b456a8d248e2f2cec0288415117a164caa788ab234a2bda234c68516762e4413480510c1e32646648055082a346493c87cd10ce22e405593ed027a15c42bb8ac31a0509a602882e105320b8c03895ab193233246458cf708d200ec6998a0b0fc60f34a09840d0b3a165c43381cb03be066499c930d0da2544c00a825b019e554438b84a504d132fe67789fd1b512e460468d4e9677353c5688b91197e080c59d4b9195a2595c71b8685172234444b589d710ce12242bc8e4c973b50d49a2804f049e518c6de4b9195a2353cb2b8e3725fe37ac02886290d8a1aec15282a31c9a1d3439f8b8117222e7414483312b5d2cee56896571c6e01443148d4f0d0a3724b2c8dbd1676344489592ff1c3e37ac3a28ac91c021024a694b3b96761dc2b2cc9fd2b4e3442b2bc6a11a9d59561378c94aca710c45db49b58c1a26d291ac4e307d108f6025823d246959462079414a99b011ca66564f92a6552e3bf89469b930234ae4954b1b91548e21c9522ac9b04e45874d2b807234aa6e8c03907c92b4634b86910d321a14719901f1ba21cf42bc848910ce1b44568564b97220cc45ce56498af2407a3b6c5630762038c3b686c309b959164218017082a45bc222862707d20fac2538a56a357103c01e80550c62121c99c930d282a21940e482ff0f9659148d55647a6724c34a09886503920bfc3e581e12c8b02ac4019643873203448f953bf80aa02649df9262ac83203c0c58b3f002a58fe087935cac7b103c986539b80aa4e6ab1dc55f136158e61138f4aac6f0f5c1e984beac6b1ccc4cc56338d3a170ab18c3010e191c2e369870aac5f1cac8cb4f579eae1cf47a941e9808e07a2b16c04b013d58ae022809eac5301f487a56278c16181c2e586a283d307a40c84d3585da34d2b12c12d1e4d194e22084530ca50fbe23183ee932f01a405b4457881e115a18fc395063d24de4cb8937006950c62249430ac474094765840d22295886233864aaac340940978ff49e3310fc221856a93a32744813458d8b1a107c2ec4f13844627c20c8c191037d37066e08f131e3148be0e4956106021b4c917561f8e021c14303561d83de182a697d0291a5e4092b0dc5b50c15586639e9028ac2f1d044429028ac2b08947ac4f139b8204bc78956138a7214dc563561180d2097c05a46cf86021b3a8b4c66122d14efe3e187ad0f7e1f2c9df5417825a505a564c0f915914b8e07c92e2aa9b5534244555b811e492aa6bd4d72ab5108607c806508424e02b07d02d2c1b1cf44ca560b8eb240b29c1c7cb104e02ac2879382a77319649ed487f807a102c02b934d2772219c4328869093221443d683e126b601ec25a80d505fe21fc263560984124cd2933c05924cd581e42288490f9621444349605a5d24da42a684848e531ca43b45445a88a18dab01c3cb0585580614f82a10f514676048847b23393f7e01d80769967095c0a191728d8f42dc18c905c8b1f010c7ef41958066065436386c10b1e32caaffc3f31dc91ec623087b0abf71fcc45a541780820abc507c44f05ca283c4eb94172bf557f69749311269957ee433934cab4b1a5cab152738c3e11dc93953858252237299fd3852b491a4e218869293bf10a44ef933e8f4b15f429087a4abf3117421293aaa49701348f7846508ee492aafbc59326974d2c9f655f580ae4ee2af9d3df2bb3115493f548d84422bda20cc5810831513e34d9562a82f505c3df52eb8886492e1e992eb258147be22295d893bf01244ef84bb0b0203e422c808b249617dca4651e7855e04b49e451d78ace15a428f9216a35707248eb4307860e513a641d1ef23cd27de52f8c8313ee318a637d02918de088479d4a6d80ca105c02491ab010e138c2f0840294bf1d5c53641e783ce297aaf8c3cd05914f3e11893ce895f34a42575271879a49c297fc13925fd0ac637082b08adf11e42b7425d846a0972719c0511c652bce23b8af28c23166c30855ef81f2107404585e709294dce0999372abdb0ef40c25559aab251e2af5c3cb2bd3551ca3c40f18f962144078531380aa4c4c9d755e78a9a409a933c67f0cf2093c2e2926684d7110c2b340b988f602e41358b98a21b1a2488655e5879a4e121d9c767077a0ecaaf1c68b2059516e204945a9ad703e421a8d6aabc346ccae44b3b880e2cea425c3e3109614faaefc04d246157763fa8148abb7103c12b9338a61b121c986929cabb3189c96055d7955a019c13386992576366aaeac8670a564fb2ae9c61921d1473e01e87ad1092473c9c455b582662c3aa22c8b3288956562bc8bbaaabf210c00b9230a77310349dc54d9841209b29f9c5cf251e4f0e33c820913614de6226864aa3eb102c93f445988ba47d2213c42708b1492e024924aa6d71cf4994c74520592dee5bf8b810c5e2dea98ac13127454afe01f8098a45353640df52178cea48a2875c6eb242e170a854d0a921d532264e1903498cb27dc6418c6193ee3182536cc651906) (ReplayFast.packedGroup 6 0x1cf42088771081a389c2088771054a0a8c1e187350702086c028873d13ae219c3df87cb0f8e22cc203823d15a212042958469121234ec00b89d3049e2a844ad89b488d31efc028823d05c20b7c3098277104e28ec2348e4c95a310443b887cb080e01449f68d9d1a76145c4e9937f049e12cc726890912b6391231dc41113fa254402880970f8a46843df885f0f961f1c4598771080e08f417082df05aa0b8c568840d1646364c6c48d25045a274caa8824f0c7645bc2e793e5098219ec6ca875726452c8e20890bd090210448e5805095a3254404b87c523423822117c41113fa2544208809500a227f411786c50d7618a43a9877115a2363c3a2824d02762f72568c5170d8a1aec02886290ea608f49b591d509022f224a8c039007e32923afc21f2aed10a615282a90ebd10464a8841119fa10944a8841119fa08f4a32441188ca56ac2088d6d0b0208f417082e3092a124c214846f00e12b262c084250929104611e84111ad925464a88ac9235a013423292ff0142086c094813315a2459c2c98415279a12cc6aa80510e8a184c31c88b12342150428b8d3e95a301446f195231b252b264a8805119ee2b24a1a806b155a4d140278d11049e335c344841504422b440d34ac992a233dc9208c99199201545648b230f9a219c9cf95cb12a233dc02893ed27ca344259dc01725a92c8eae582d505be0b8c1708cc91592334c28b8b23273a254467b8051047a15f49f28d110d12183c580882a9647015402880ab0f962194acb84889593015402888d71a0615cc5648883101e2cec09e80ab0f962194a3c93ed1646344259dc8d71a0614442b98051054a0aa45d7811f2a72339a591c8d71a0614442b9895119ee014411e82a50552101c48489c7002e335ca31824f1542256c22a83e929860492564c8d71a0615cc02a895119ee014411e82a505521f3443380ad01564fb4127813d1a22049c22a8aa092a325440268cce957f08840c58b432c821e8c3e68811015604349ae495192a2333c23283df25fe02840948d3f0a2e0f3402893e91aa925461f882e105c62544ad5807104062b224a8c3f105c20b8c4a8808d00e125466648059138e335c1e6805107a60b8416f82d505c6247c0498cd30442463c64c895100761034243964110cd2546acb805091df07d456447b594be319463442a7847a558a134c173016d08f61538b6f1bae09a410d87b51b3e089c1128cdf2022012c11e85f31dbd1ed61538b6f1bae088413442a78d421a741534397844e335a153ce33054e09a410d83970d5f35541158d46845f1abc116822f1b4d1abe66b822b19cd0e5e1e18b22854f09a410d82a70546440434c869d2b02271c0fb8e33037606f401b8593072e32640058caa872f0e5c55f86af1a2233bc68c8ce7081e0f8c39f91768d5f002c1138cee872f089c67e42699a9e1a846a782690d3a38ca134cd4f04d2023459d86850c1e1abc1cb87b5181a23bc60a8951188a30746588c4719ed30766a786290d761b144a8832f0e9a09a435783970f6a303447782a505464d14141827d1839311e01d93f4988b32946e18cd70e7e00e449f4951982a1abc6a782690c5225446d68da7268a0f0c13e8b2292a3305459d87b5080e09a434289511bc64d140d3824f15a31714a0d4951982a353c59d8269072e1ed460688ef05be1b14568876b0c1e18a41e18cd1164609f49a28c951c4e33dc6c98e110eb2146c999895124ed30566a787b5181a023460a48ef811a23bc60ac40d193930366a786a11ad91ed66a78b3b0d421ed46b64b238d8a1aec15282a31add23be02694351ac91ed6ab98d82872f1abc6a786a1011a2cec3da8b23072e37d4703920f2ae50e5e0468397081223ba1cbc08d072e32d471f8db3272a559a1cbc3972ae6370a591ce0b1bde36b490783968f6b1abc6a782690d4218a404686c50d760a941519345049e0a0c13e8d6f0c521b1435d82a505461d3460a90251952369c6ef840f10191b2623a806b2762179420246af9a9e2cec13486a1011a0a8cac089c703ee1b24357934504fa06f42ed85f1034d1abe357800b19ed1b266a786a12b02271c59d826903ee183c046868505460fc4357800b19fa3264907803d1436164c0de8d1904fa24ec64a8d0319ce1ed447b46af9bea483c6779587195509a66a786a104d111a612b8d3a84d311a41348b3b1a9e1b1435d82a5054634dc5918cfd26e238cc364827d051208dc81282571c7e1d3439f86ae8d93353c2348269164633f49b88e332b4e36cc69b8b3b15a21b2435d82e105be46b4b198df50b3e09dc12b8c0c964709a469b84691676353c3428257164636cc93d87a70f8e2dbc9998e3296df1a746a74b238c3256840fa91011c6653341188593204a18d445591a5042600149fa446984d22cec23496571a6e32d467e8b2324a636ca591cd4f167609a4b2b8d3708d233f465a803916462b4417082df04ee095c5b74b23846a555471946af989231141988c4688d3353c3508d4f2b0209a46d982691a6e11a459d95ab00a64b42234c2691676353c342869d0d42560469b8df51c6636cc3078b2284d32cec6a78685172209a4234958125fe3574028860f1916167c6d38ca51b861abc20788b310da0c6a645d5cd00a2286c561c40f193911a63428d4f172209a40288b3b158611a4aa788b511661f2443692bf090e)))) (q (q (ReplayFast.packedGroup 6 0x103476e4bd1803e009c8e94b7da2fe25aa5a3d56d203d20061108800836b3e1c89c915908ae3be20d6c1ad036a00d2584c24f2b6602b2561c68d0d16443a518c135144705449aa49e78af24d824efc03d081e20c24aac7dd10cd1d963b292f685530aa406485be924b3a2ca238f9291cb052c99546db8a221b6a423d04b0aea411236dc57523a91b3636686db186a1dec61847e99e223dd4734926528d51b6e3c0879318811b3661c8c3d0efa30ba35ccc1508c60faa34dd3cd117a12cc2c989250a81198e20a916e8b830f2c42345918e42279a1b7c36f060a0a0c945454f8da61c3226ac0d1071e47ca265c2f50db60d4c4aa44a7839a45a224bc36d245509fe13f8ac2858b0354162449586160a141e344339446122220ec6ff05a621f4265439d96124d221cdc1010c8502f695a80bc86d71b7c0cf8ce486c30c141b583c6862319e40eb867e84eb118c2e0864e81df0e340e482f92559038e30f86910cf1033628685050e1e53fa045c8270a2e41ba042c43301f21604646808b092a08f4071818506220a2c0778c93146202149c080470d361a5c64180cc81df160421995ee819b1604219849501f2022c071818505163234188823d192628c49c08085008e092424b8c8b04ea179c07780cd0cc613544f640ef886603e42c0849501c6061404583110a9d033607c808b030a05fc11e9491191a01cc1b0836d06ea198c3b787330be617ec4f68591186e033426886cb0d9a0e6c5be839d01de302c6098c1917a607341818d90873b0e741cc8c1081df2d1c14d82f501de1f7c3f491f311ca07343868c0e87372fec5ff8c01180a300c5e88bfd0736199c14e81cd05ea487a071c5810866125407c808b0cc6160421980f9191a022c24a823d094e1ae407189ed01c6056c26e85e70839129e2c08433092a03e404589df0bf6143425384be983b309460e4c938b02322c24a82e7030a0e943318c93094e17ec2864c9389ba4f1c2b54c8d8e0e5482645c44b0886123a057c0af27ed31a628b812f0456249429f4c65858e1a7c203946498931a2c80f4c47a5c6054ca4a4c458d224cda621cb99265a4aba61fc7070e0a0ff2614c00b2051309e34a9336984b30a46138773184930a63bf8779187d30766218c290f16310260ac5ad24e53036182830b03812fde425865097bb212c11f865290971d1c3a48998906b144439e92988fef1bbc15e466f8ca2193c39a85931095199e0e68667118d190e1ca864302921fdc41a44038eb2294c337843b0b8a1554260840297b314449934baf909221a442787bd108a1f2c8c447dd910620ac3ee853e895312a42854b9d8a4204825c8d1a110d651e25b7c25704424b325a1c477108a576453340618d32080c51c80609647183c113825711d60014000919525bd108e03284230111157e12b80ad14362f62293c40f28f22144a3a44ad895a157c2934ad190ca51e2561c30b039e081a2b6c5bb085615b2533c409108a21249ef88690ae24d3251dc99f1101109621292689437103c02a91cf0f9e02b24fec03d14ce4e222ebc06f0bae10024e3c9b3090527063098225138126d623d95d692a3164c70649218e8e1b2a48bc2fd0da64cf4900891a91af1b4c24d889890370c2437494b9256112e624d84b88ee30ac490082c48d8b147c2b246bb86f64842357c6e9288119ae3748309057d18ee1b783c681db035424d84c9240603b22c7c7290ea219422a3c7452aa111a634594a888530874a7941f1896649f2030c1f100c60184a9e41f1810a021c0f8917c872f041c1538d5c8727102c16342c98c32211a153c2a7059201446b642c9854e0b2218ec60f108d0b261648d6c854b089415242c98592353c0058cce8593353cac08d471a9e560497f86af0c262e44ae6823d0b3e062c1648ca9081e286c40694d10d1a093c0ed881b05290b266a7958125fe1abc5c88ac3054b062c2cf8613102a163c8cd884d067a529a14cc21f1dcd08be3098227025a497a083cd4f011a041c11e8ac8838f15fca3341079a9e35b40288411012a271c083822d072d041e6a78411138e25440e38d6d00a2041c65280990f8e22fc14c8dad081a08bc9428d891b7a05345464299938e01440358475268a10545568401049e043c6de422f80a202643df86132be210346db928525fa36f2083cd4f0822071c6b689c712a20144152822f01321f1c3d388bf020e0a640358475268a10545568401049e2e74087c6130b8a1a24335410780a210443e387a7020e52dc64a41078f8e1e9c3df83cd00a2062c309935d0592209c65c810f020e015c91e42999a9e014411e82990546324c0c58a410c261f1c3df87a728c64d74127839306320c7464a8de31c220f0c164829512420f441e7891703b60bc41db91751082167441d42a5854a0aa4214814d0896047c05d8129049e0274a6e87c6845f014465180990f8e1efc3d388510c26518c1278c95268a36546c983cd081a209c9ad85470fcd071e6a7822f1ada10444fe877112a2071c02880970f8e22cc15282a3055211a4092850f0c760f0c1c1873523aa12048e5463b80a218a411e86c50d761d4c9b58bf709024752234c05111ae04d49b58d73070314442b991d4838f0a941548129023e04f464e80511a42351c0e39332845f353c2088d6d045e04b469f422f9a9e08bc20889fd12a2025c31d8c9d00a2) (ReplayFast.packedGroup 6 0x2cf46068c8b18830f0c486c90d07a63102645cb3d181a06d41e98c8a981b110400f80a2967b06d464c875516791dc60688770967b0a2464c81b50882007c64e8b3d02f202841254b3d8512054c2208033003e112459e83a5078e123c2f88c0d048d327664c8289043606d40a983d30066007c1eb8c9d167a0e9437883c706c20c3412381c10be216e4a0e4c9d87a640d43428441003e009c1ea817b02f20284a1b894d0e7e3d648128ecb2c46374264cc1b507a640d40a983730e7a25322aec55d10e932266448f4a99273d9c10f90c49917243463ed117044e5852620d639206930de0b88f1a967b2cf461b8b130ee62c3261bc77d0f122d1259ecb3d16821ddc5834269804e11241344a7987a60f5485f90c1081a3aba339c3d907aa19cc53c4bd1aa06066c0ce8a5486eb0dd45e885f515690dd62f885ef06e930c601f87ba97a72f4c55e4c25984a2d143c28b0c984b1e443bc8b12981f303c59e8797161930665a087791679304e87b82571f6906d60da83d3202530462be9334981f1e2c3c88b069817009c22491a6980b0b648d74c0193de1de44f94bfd8e061c844cc4a5b98fa3d2a492c94d128e1e2c49145018a02020a214c5f703750dd65428ab90f162af20dac15308a611048e4869d08520dd41cb81b486eb114c22082390ca20f4c38087031b562ff41ba8bf716722cbc3bf8a9a86eb08e422083d3003e0dd4053821f19e510a634e815308a611441e984492ada10a438087031bee4e34702868b16722cbc3ac877d0efe37e45818a9b02e6259a214c3d32ada007c21489250b7a3d8a492c42902a6249411d83d31e3526563908bf6924b0e5c34e8453088247241eb864f0ca216c43938925132a286453a833306722a6ca288a58932b114c220869d0ca20f5c32785b10e4247241e9801f08921a2c4ca80e30bba302c051821d1e79265622984410d3a194432791c907a60f547b490c7224a4dc410e8edb181610342fa8a02924b0f4c00f85bd1eb110a61e9956d072e1a7422984412392054c1eb844908524094492864f0ca216c460787211432302c34585dd0cf24462492d02507a60f5488a84530882472485b803f08a2009c018821b0316249439a8a5b013a15e43e387c50f4e46844ca853f217a409c21d9077042e37a418b8fc1024e016409e92a2924b0f4c10d902507aa114c22091c9216e00fc34e808d2c4608344928c0088530f4cab68453088247240a984292182114c22091c907a60f5485f8579181e023475780391809303e1e994ae9817114c22083d70c9e2ff439085b0980b10343f34bd197a22ccc597878b1535300e6018b07161a1e1c581442982a610a43a0894c9807300c59987931679300e3c68789165d30065578abd0f1a2ad2492c5710fcd10a6114803f07a655b42248a5b013a1f1c3d3869d124a0c5c4d1889508520e9c97b9036924b08a401f83d314b602743e291a10e6a02541cb8153124a04ec4c28319210626542bc90850afa264a5ffc72117ee2ce43bf8b2e924b296c22883d3003e009c018929f024e239409e814f029a05a4921892497fb289c50c877b14392fde5fb87830f2a2d025fdcbfb0f061e3c5a24bfb96721de45994bf7954e1dec54f4bd380ea25da5e8cbd115461e1c54f4bd18f2a1e3c59e4a67a3ba14fa52dc45107a600c40948131253e04b483b4a0f8dea12fa088c319022127c63e588511c59235e49e865f12a5203629c8a888fd3110400f80a306e20282385d643100607821abc5732bf90c562048a0f0fc10a062da8bdc82a70f4c0a99038836b114c220823917ed054e5e98153203e2f44163801f036a16f479341b5a03e007c0da940b0eaa25349b59054836b407c5e98bd102a60b1c1cb8f87011a0f5480f82c71eea3c4402c8d1d0066007c734803d124e0c541f0948b07c60a047a485930e2607dc0e08999036a241a18ac3d51eea1144224960714ce3e0a140d01f0b3e3d240fb89070b36165468b83d50502251c27585e90bf224bc49e894309361a246bf42819a2e346c385922f11b6235c3f441b58dde1bd4374894d1256251c317922f2671054e5e98bd1203e2d1c22083d30066007c0138449234e0234127835702a61a1413e8281014606d40df85f1124d06d618a81b528b2439218ac00b101a3d220a9c357004e11248d3824f203e02dc0a98bd317a20e5c18a89f114b6392c4068dc694b7009c22491a704be0f641ea8aad0bb2330c52d81ef2a1927c60138449234e097c1ec83d5155a1764019801f03ee20140e086030612296a18ac357072e407c22083d907a60c542e188cd13e234740058e4a93e3009c22480b703ee469c12f81531986296c1e28809036e0f269968ec8862b009c22491a704be02dc0a98cc30d661bcc3728a5b03de0f14996831486af407c34e84530882472400f85bd004e2ab422480b702a602345e9839707aa0d5c86990e71e923aec6e387af14b6086c4044357a03e1a7400f85bd004e11248d3824f016e0534556815319860e5c02183571f12429c727821f13e2296c0f783bf20590d5e80f869d003e16f40138449234e093c98d80b7029a054c5e98bd1072e0f241ab8f371a3a3e0c0c5861914b6146c404821b16590d5e80f821f079218641ab8bfb0f4e4d3c8514bfb88a611049418e0d205a164ca6d4bd3968e412a5e8cb4707a60f545e88b1d224e)) (q (ReplayFast.packedGroup 6 0x5172079c37f01e606d40a983d306be2a8a1c1cc25154e2a8c3bb8a9086ff1b7c371837902de04a407981b508a611041e984490eaa1d2c4d3872706fe195461b437982de04a40da845108820f4c00f8031070617d409283790ea90e0e2c8815303360e0c36f8bfb0bf630042f185f907a6007c01383d5168a2af45948785161a13fc273808917a647845784591836a0f4c0cd8383206a114c22886df0e020a8c37489990e6605bc1a788850646208a1c1c6df0e020a8c374899902de04a407981b502a6114c22083d308922a8c4119035134e1cfc442419b8dbe05bc094845107b20f5c018819b0dd2471c0928822833703cc2c8819b15461b7c0b78129036a054c1ec83d307ae585c1c191c70dce20322c8c6df036a16423a6c53915a5066e0cd816f0252245c01880f307a629841a39021070621d4a4d874c922f1b7c0b7812908a20f641e983d700621ba48e38125186e05bc0948441003e0282486c90d16661e64586490d8f1e1e4458148f383922aea439c66b285e1aba411c6df02de04a4220866b0d5e50bc501481d8a7224aa36fc15306ce03cc49244b998321e2c3bf8b4486cf12e41b3816f025206d4220801f0dbe512c05346df806205bc0948451036a17d40928a028dab1c0c390823d13310d9e07981b506ce292417b86d50eaa0cbc4bd934886cf054c3bf81b50eaa05bc094844107a6007c36f81b507a640d43aa816f02521144220801f006204941908367014e3c6ca4d8227266a289a3a6c3d30252110400f86df986e029c32ac237202517d6377872706ca1d322c1c6ed097d12e60da875502a605bc0798a9f097204a4228844107a6007c0188583165e2fdc8c081210bea30dc1b380a68b0705bc2c187270be90de61bc80a7186d160e0da875502de0f4c019801f0e96160c3778b1f14ba17d41b381c3143a068480145f587a604a42288441003e00c409280a1186d12e625c8b070e061c842fa823d13321bb429a8ad6885300cc00f8429038517d63cc8797165d12e625c8b130efe2c1a25cc7970f0a2d020b7c8fd01e606d40a98033003e05bc0cd8aa30eaa0dec1be84b90376070c37585f30bee1d2c4ca8a9a897303cc0cd8aa3036a1d541be89f314010dde019801f0bde17ec914416f833605ba156c1530f16251a125c3f309ce2b9a0cdc3d302a606d41af416f91fa03cc0da81530066007c0b7894d0eaa0dec1be819b0496070c37585f317fe1d2a125c1b50eaa0df41bd832f02a60f4c12586a1143a27e43cb877f141a289c8c091f713561bb4503891702ee255a125c1b502721d520cdc94d11fa06d43aa837d00660dec197816f02a60f4c00f81bb21d6066c019801f037627ca0cdca1d13f2273c17e877f0f2a1b545e88a2714320ab49a1882113ea243ca2a416f91fa05bc0cd84b904960ddc958424b8972054c1e983d5049617ec2f585ff16662ca455e8799161a139c57883f3205d092e53081b504962c844f7819f07a6400a125c3d907a6092a25cc15307b20f4c00f83d7004e12e40db85f70dca29844f785ef0bea2fec59991c70f3229ec586833109fe2f4c0448ecb04623af225cc1970066007c590865514c2070436f881d161a13cc56d84ff12ee0ac4411887309ce12e4578481d82a61e642fd8b328cab0ddc357419b82de06d41e98033003e28840cd8655164206fc2fd81f7166618c487a4655832e054c1ec83d70bee177437285ef13de2ca45fd8b3305f2072c37e91c70f32078453d8b0d10060a741c584ff09ce47cc4bb80d515e1066e0da83d907a619ac0cd824b8dca170a0cdc16f1642288447e81b507a629841a281a113e642da0b7c8fd036a054c1e98033003e1d54371874b0e4e0dec1be890d11e6070c125878302de2c6c52a8a110bf627940cd900282df0dec1be8033003e1b8c47981c307a605bc4d089f882df1e0c1bd837d0066007c37188f303860cbc17886df0caa27cc50c89fb0bf6273c5e882ad0c26207431b816f11624d1c8d0937c93e70f4c4d0c1390d4119561e99034849723f40da875506f60df4019801f0dc623cc0e1874b0e420f4c5138a650caa2c94318824a91e70f641e985c30bee324232ac6e3036a1d2c39088fd0eaa0dec532837d144e00cc384815307a6007c3cd8b3911e640d42fd88830caa27cca83819b026e4df482e490d8dc606d43a580330eaa0df4390815307a6007c3cc8785144e2ce481a85fb0caa04e4a8345918dc647da1afc73d206903ce1af81b50eaa03cc0bc803108a205cc0908441003e02841af81b502a60f4cb0b8dc1134103ce486859106be03cc0da815307a61d54b0b8b33161a1e045a2490d81e60d7c0da81530eaa300a2c8c35f036a16440a983d32c2e25321afc1b502a6114401883c3121a0dc41af8373024a1fa453c4ae58dce58da53cc3d3186e2b944d0490d981a0f0c0da890c94070f4c61b46a1aa0e324a247c45308920e861d090748497068486240f3836a110400f8449167a0c3c2fc85e301e60a2412587e901421ecc94581792862123c351424b81e606d459e8289049600cc2f7801f0bf64762079cb3d0bf617bc2fc8701047a06d41e98033003e19546068c411036302c35083bd01e631f44e78a0317a229e2605c1b5167a17ec6208c0d0066007c32a85e3061e0f4c64487b32516302c4fa9431182531066068c40991704b47414b3d836a) (q (ReplayFast.packedGroup 6 0x6ce0da819b061e0f1c0e481d906e2066c57281b30a6e14cc4c541d9833606d460685ef0ca607641b68429190628345728533140d07660cd81b50bde194c6068033003e17ec0df8c83141a14dc4c041c9836a066c18783c703b230340a9824b08a611043288c8308520db40e4424b941a1e3450c41d9836a066c18783c706e2072657281530392584c4cd41c98f1a584c4c941b582a603b40da828101e60a9c1e183bd03360c3c380824b0ed61dbc14d81ef15f6072422984410066009c328864b04f617740ec429b88a21124144c15528c1092e0da819b08a61104224824b04f619f42ee864b07860722125c1b50786092a140cb390f1a2c4a125c453088219440e4c15303831d04b0c41b58786066c07684510066007c01885ef05120a2c32981bf181a206c0da816b0382268c093813a8383289c532835118dd06d60da89a3144e26941aa8c6e836b11440188125036a31bc6e08980836b06d44c0834313f506d61aa83411309066e077892302a6251c3c480ed0066007c01380311262054c3c481b502521144018817302f60484481895311f207040cd891c838303441d281530f0e250c14e871906860e5418f839b10661514876950f268219d449e81cd122506d60d9817911f906ce019801f004e00c4498419b874a25f2076c15301da25343b9894682df114c22882e9073e58d2076c75702a605bc0cd81c109e607240d981b514c203cc27384fb09fe2bc455e897707ba0bd459085f70bba27bc0768b2883670a8c0d941b582a61dd40cd81c109e607240798a5909ce13ec27f8aeb156a25bc0da82f50bee17744f58b2701db01d41f980ec83932b6c3ba8ad2838307043ba87771605070659987811619066e2fc85ef03362c843ab80f308a2007c013844907aa2af41ee8adb0382178c2fd84f909c22c3459489ef01122f4c57885650a960fcc770419b8bde054c3bb819b15f213fc2f784fb1562007c01383d512d2178c2fd8b170112279403a824b1d19066e2fc81530eee1d5c37d8451003e009c22483d5033607240e08ac709f213844b285fb15c615942f189e10112035457e807505fe0fcc0e593f1195e3b84454875d105d070611e816f0eae06cc27f84f3149a07040cf8280838313cc2738ac50bde0704140c5fb13b907064b18033003e009c1ea81db00ea07040448eb107e6178c56741c9955e13cc554419b82a61ddc11e816f061e1d5c07983dd155e178c2fd8ab313b206cc525819b09ce2aaa0cdc19f05e6072c07983dd0dae1c5424d819b101607820d9c70108a6114437489990e660d74357419b8b0a1bec45486b10cce0a6c14e8a2d149629a4141835d251505be3ab80ef01e6054c55183830eea13cc54d8a890bde13ec54a83dd150903be0798153076a03bc3ab8779070612e45fd84fb09e617bc55e8adb07ba2c82077c94d02a60f641ea879102de0ab4077819b13263094486916d242e17bc57e86b50e5a2be42fd8a6f13c20cdc17c81cb0bf22abc1af84f912ca01d41b58a5106120af41bb82be833703bc15680f309e6066c0d984fb0ce60de427383af0cea485c9d0876f0e261cb42a284ff0bf60724178838f05a627745678963158a0a0453542d387ba279458b896915ce29c4140c2f9039603541f9829d083907264ec8aa91562257c5558a6915660be40e586d901aa1bfc24d829d07164eca0d9c19b02a61e3c07981b5069d066e0a9878f076a0f641eb85f70dca177427f85ef17f62b4c4f5896f164e139c8e382f90dfa072c5758a750936035414e838b05a621f426483f306e903be15681530f1e03cc0d981c909e60a040778bfb09f617bc1bc40ef82a61e3c07984530892139c2ae93a103361c4c27f84fb01de17742f7867c81df195c0778ab513b22aa45588aab14d219c436c849b053a35fc55940ef836a19c41c883dd146a279458b896915ce03bc5384391945e27745678963158a29ac077c6fd00ea0354077428189f617ec1408ab486f32b0459283dd15bd07260a9879107aa30944868a330eda2b8c2fd8153121a278417c81c90bc617bc2fc8afd15f22abc1af83f309f24fbc4b288a91016515a0d9c2ad02a61e440d9890d146626ec2fd89e102a6243461283d907ae178c2fc8afd155e1bf41af84f90dce25948e380d100ea29bc077c29d01dd06ce0d982ad02a61e3c1ec83d717f628f44e284f309ce0e345698aeb0dfe0de458d85f70dca27ac27f91c705f207244b78a75053a0cdc1bfc4d510790de60a9878f01e60f741a7c4fb156906ce0b782ad01e600cc00f8027006213ec0d989890bde24dc1ee84f313150bc64df83dd136d06ce4898903055a13ec0bb892711f203442fd88f3120d066e1d881b282df066c1788153181e1e2c0b784df14ba13d4577897301aa132a178c1530f1614e456b419b83362b941a781530f1e1d342f185fb0bde1cf439d8539149a2b3c4ee8acb05e2514c2c2819f29d220821afc0f302a6243456385ef07ba2be2140c0f30bee17ec0dacb1b07ba2b4a0cdc12915ca1c040a9878f08a6110422482a30dd219ac3578999134e066c380873d0a7204b45698ff90bde2f720cdc441025221cc3578701054619ac0a9873d05023c8a0b7c3d307ae283a079c15307a606d40cd837f206a03cc39e8b4481e71b7c0a9819b06fe03cc5fd85ef02de0de43bc839114c22c841788347107e) (ReplayFast.packedGroup 6 0x132e01d840d079a219c43287cb10a227c48c192e9293e4d6ca0982590cca096c06d81df10562b7426544f5879a219c432886909321f2c42887ad2306527c6748665104d136e01d8057081a0f34433886510d21f2c42887ad23064ba4a4f935b00f607341cc80db03be1f6c41787f51152171c2c4882b26f6145c0a444d584764c72265c7db0a2e577225cc3a52669129602b87cb10a202b443d949e891f1f8c0e6840d28264c3417f870a88a708d4ae8825d0d3a07dc133957e88a3052428987f510f2131a224d4790ae62552220c03d081a4b6413987cd06f24eba214c03b081a107610f83e487e7015c20683cd1416504ca59886703b6164c93043d9a966537c9ac43d783160884309881928c50f5620683cd29f50f4e0ef91da873f5924242439b8076015c20683cd10ce219443495750932005442887ad0e1e0f8c1f0849f293e01ec3a785a10e2635fa1cac3e313e221121c8c21b25a10de624c88cb24e10dde01e8375881a0794a0994b326b21f8c43288690dba161442887ad0b4a4d6c1b6889f01aa0bfca9943738a8a0dbeb24887e804f10340f294b326b21f8c43288690dba161442887ad0b4a4d6c1b6889701aa009a1b5c13114090d9e309818b0da21fec40786392b5a06a21a3c055007650549868487267207740ef886710ca1b4440787cb015603441cc87d703160884309935d0c6e18d438c86d70b2e22641e78015094a2cfa139c05510ca21a43e587ad015a02ac9c4929d04aa094406882728687121c19dc8670da22702181d53b14a50c0614f82a10f3d0b7e0a1812d25450b16309818b102a213442287a7104e58fc3cf42b18e8a31a2145c37721f2103c75f426997362d7419d8b8e83cf20d480f410f80d64d1423a824f021e10120f1d49f122a25aa0a9c40d238903ce9a6930907f103be01e963c81db3fb4097901080eb21b4445879c806300c4204840f1dc100c6018913c806700cc20584091dd500ce771840f227d007e00f803301de01d4495801f047a03b43768bfd03c6593c0a940ef89e60d9a03ac4b301e6079c019826909fe01d4077426983ce00cc13484e7051601d425981e301e6054c49c837907ba1dfc55c428b806603b41eb83d50e4225c203ac1e302a6552c00f80ed0dd601d2134c1e70966007c01983670a11079e0f1803309f6139427e81e705f60bf44b941e781da079c13486eb127109a60f1801f02a609a43bf85f1163d09a600f823d01da2ff42f88b2483cf007c11e80ed04d2251c14581e717f90a2e0a981e30efe254a134c9470dba078c00f80ed0e1a236c47191fb23fa29dca2e832f068e09a44c78343141109a600f80ed058a416c4ab401f82a600cc00f80ed1246250c1348795128e1b8c5fe82df182109a60a9801f1246250c3c18952810f1c84a40403382a6007c0438923006624d2043c0ed0dc6021c49a41e78dde24620f1c01f1245021e00f892301da1e643c2894300eb1b544a940338f2e251a00fc01f125603b41e983d70b0500c62058ee8804f473445b401f84d203b41ec8033003e0f5c013803102a601d4381872105f2078c49881e71286021c3c986cb0dc6251a0f3c65701da1c8438183d907ae08f433886cb127a1bac37186ef1272251c48c88d129ca4d220f1c0ed00ea4604481855b125e036c1d293350a8a1c84381826907b20f5c04386cb0dc61b3c4a34087854e03ca03ac0f302a609a40ed84b308a611241ea8953051624d40f189430ef6251c27f808709f6139c47c80ef124e24bc03a85dd0cf224f446b95fe83c712cc145893504d203b41ec83d306ce251c18082b10dd618fc2e185f10bb6065c493893d03ce072c470890f03c601d41b542b189660a2c49a80f3127203bc15889130606199c2f2893c860712cc1b3894723d22364181836b82f623e2158c4b306ce251c13486d303b603b41b7817b12320dd447c82b1243215221b3c0f30bde13ec077428b81e6054c3be8781128e250c2f785f901dd09a625980ed120e09a417c89530516250c0a980f30ef6251c2ff85f701dd0a2e2f980f30bfa03ba134c90701da0d9c11e85e70bf6054c4a3826905162ff2134c95328621df440f826912690d9e48384b301da114c224836b0cf217ac2f085ed01de0d9a1b5c48f01da114c0138449266a03cc98d881f0cfa17842f680ee85ef323c10e8f46851703b437786eb0d660a2c2f3823d0066007c17c86f12686195c19787e906e6212c0e18c83142627e44fa8a1105ee07341b595bb118d0dde2058376871714ac41343838d123d521bbc4091d810dd64838919033e24e21b8d0f10b3e4412043c01f004e1404043428185c60a021b6c03d276d0dae370891a86bf0e9431d42c9879a0b221aec7032c5d07263c181c886a301041f1434f8b5649b21a1c37d20b50c0e181854e863f16ec4ea41e78da658c20e9c1d30b1901a603481e6861311cc2eb42f9874a2a02179c40b24ad0bc620494ee85a700e452342bf807a4f0215eceef19890ab63f595008537183c308428185b6136a125c3cb263d076677789e883931a1463041b58256347a0d9c03f2b05066e1e6951282df568452740ed81da2532077c939124e0f7449540ed81de248c0cd80ed02f213cc40e88fc81db066c076845107ae11241ea81b305ce0b7c1d283a3073e05bc1dd8b1314fe272c2b586e909ba299457a833d2bcd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f8ca0983f32966219c37e81cb0542030414d930086af1a1434682911f3e099c82b40f1807a0f342cd8357175e21fc9f183e301e2208c43293010c5607921b7c62908fe01f47c7835706dd03b617c83cd031e012c23f80ed0466502c8df8599092e57846c68f90892f07d402c91e5004a26e40dd86f3092e0a5c2f7828c8feb07d4342868d27fa20241de81751b0e2caa2cccd8d1d1103b617c83cd0a2e063ca0180ed27d240420c7c599054e063c7f58d432592522c7f68ffb108a212425187cb10a221a47c594790291063e01e8057079a145c2cd95b10f72214c433939900f64d6ca4f947905fe072c06a80eb0fbe47a48e6818e82934ba48c1937726d20e640e680db029222943fa45998b3220bc0468e82907b02347424833811a39aa417c3cd0a2e208474280451b1a502c8004821879a522c55288448b331e442cc8fec8f2318a423f85c380fa3e3a2ccc3cd0b360d5c224cfff203a170c80c42f985f216648df81292366012ca0590291ff2145c2cb905487372114428949f007a015c42787bd00f6072c9cc935b01aa27c495942f98f22208402883cd07363fe47f5846704760be47c58533115e3fecaf48ff685f300f45d783e30d3a164c90682f91ff50e6e28b8051073635ec2248f9b115e4134a3c886724e2128c829444986ae0dcc43f439b80a2119c11d928d025220bc224883327ce14cc457904f204e0e6c80444498476119c1e6869d089120ce1e6869d0892539c43f44498a2e1122417c03d06ae2ebc43f93e307c6164c1e688232602183495348238f9a214c433932503c920863c8901b00e60f6c01445a380b2168a3c8c5990f223a0c9b88ff88f23145c0468e93251a4f9c0948e890b2e3a5a2cccfed0a2e406c9f3901101da16621b9c57920a900a6014901327ce0f7c74383730f22404240dd36f19291e467ff8fed073708742ae4373a7ce00f47ff901d1a9a187c3488373073651e480c402980523e3a1bcc133250100a61e683791d7a206c96c82570c321f349bd9301101e42ac879906922e204cc0a8821b00522e721bcc3cd1d0e00f43c892d90c321f349bd837910fd1e4631484a70f21207637e84ca894f00f443388650a9612643e5885106ee4f8c1f1918326ee12dc253481b873e152c85547f18fe2121240cc54b21652036313874e901715c401e93e307c6290c294862b10551fee30987e9a99651e2313c4770c4d1f5e28f845a8f47023476d448f807a015c2068487267252cc9ac848f10ca03c4afe455d825e15723c8d64926991e36206920a8eeb10242068ed88c4f147c313845a83d31dd4786419383d2064c2ec90da8f131d5c33d47398e723aba3bcc2a5204d009e01e80268e1b183c344840928f621b445f94cf259200f4a52870c8eef1a348734395808610241ca8409008652ca319c73d033a18ca3bad2d90f9621942348f868ee70204788476d8d1a3c423b5cf4705863d0a3a6c86710ca203c3e5935d25d20c5cabd473f8d1a432239dc68d1f9d1ce604690aa8e67023c6ed924a826f08dc09b962a8e5b10249c8471986020f5a2a3c22b0a8d0fd637e86ff07e91c5614e82168e2711dc9c7895c8c3b1874415470d80b251ec34496468e17006c97c46f188d23daa374c4691db90fe64338865093221441f18a3707f11b9e23b865f0dc914ce11d85328957172c25546e588ee4e348cb845a8dc30f8c1f086dd096a48921cdc18b0812219c1cd849924ea588236fc47701321f9c3df85712be51b4e34686d28db32d84aae8b4e8c87035c32146d5844e0202369c57919791b3e3e5886508d119e609e824f15e506b699989d710ce592438e8488803f007c0d64675803e46a20e8c01f03a119ce00f919c8ce3007c950466b803e4ada333c01f123d197e00f93528cab007c8b241ab803e06aa22dc01f08b500d600f80348ca7183c344803f045a4ccc49f87bf13ae5754af2408181620204234442d885a49a231dc23f27ad184606385be8bfb093c78945f9843a2bda2fac57910ca4d32162c043058917c628889c68b831fcc2e045a38b4649522f7c24f0d0a4ce22cdd58528f5165620485e50c26089402c83cd03ca4ce4433886504a21b4459f88510c6a18dc9bb93690b2a166c46387391609179696c931128f5178e30983cd090a219c432880f167e4dec3e58851042e1454974936901b6190a2ebc48b203d170e204948b0b3e010c5a18685296516ae234901e8b434c44a3c459d933e21922ccd01f0b2f1d042bc942109090d5e0a183568b2311a43a08579284116368c68ae88b1314442b9853e8b0b10e46c640d9807a184c02b83cd0e8a0894a8c85930b3616544dc81bf234e062412792df165a204428a85130a2e21543d186b101b24d6a2c1d60901c5157630c851706321fcc164455b831600ec02b83cd10ce219424c9271002a21441f183e10a2a4d6c2cc88768a9f1034346848b0e7a504c3f1886703b617143688a292ae1152e01d8057079a2194180886509b6214437e949e8a931c1471e4533955a005c23d8699136a028c222938c86cf088401d8057081a0f34433886510d22cfc1b388510f5a144c28a859d293e35fc03d452b90a6474442b42f98076015c206864d0a5627c43db807b03b60a4414b824f05f202b43e78855293e197c5c1819d178914ae01d941316fe06745e14501843a4b4227ec54d26b5) (ReplayFast.packedGroup 6 0x49247de462b80a210ac33c862b0c3e1a44a3784630b6656dc25e83eb0032007425586e71f76374c23d865f23d518ae02886790c5600fc0148ec5081a320cb2487e68c5710ac8598fa71b4618ac8584679885615cc2888fff007e406c30f8691263a0f9c10d92c3111118ae0489273182a1ae430f869128de118c28f801d097a12ac37245ef80723a121c5c6130716472a124c1ad005209247a54205a50e08149714249805210ac6a78f0319c6024423d82491ea6187c348946f08c616ccadb865f07d617bc8f542498052492472c840d085618a43158f510afa320c1249649185518ae20687fa8bdf0074255448f80523d1430f923f0d2214442b98e5707ce10345c8436d8dbe3b5a0d6c48f06da17bc85581ad01e243d22f7d23f2036178e0d68ffe8baf0c5c05f8b188b3b047c090887508964bda2ccc131290d123e1b680291e9616647a88477005248fc7a9842f0092338c6a7847f01f247bc2be8f57203e1a342bc848910da219444587cb09ea4ba43ab87670ec604f43cd848f06ce1c24a3085a913da589a2ccc029247e3d4c1e68511203e1a34a4293f68b2b444c1fd450b89820d762b3850b0e1e0d7224bc853111a125a27ac0590f962144056867925d1125e1fd85550b8a1e22247c4430a3a295c4d4436d86da3a1a1f9c61f08c616cc1f383eb0a1e00649398e9087cf118c2d995b724b20f9a1cfc6910c3e118c2d995b707ce0fac376801d09561b9c44e4373a3d651ba1b6c36d0cae10341cf8039081a01641e6886510d2152c3e583010f5a36849b1436d881a195c0148f3919ba338426d839e86cf47ac066434380523d2a123c0291cb103f60148f16818315dc8794073826646fa014c0291ad601cc07e8247005246cc8df81330eea0302123c0fd00e600a4025847f079a0fc4a0591bf02660304206840906da588a07ec0730f1a00a406081332522406c07e80730f1903f6039802901820f7c7c78367032e195c7438d511a9a091c80940738052260c20380fc805300a4204840d00e60d0c0468e8a86db363474f4343a46e04dcb2695b5011a0f342cc8e8280e701cc014840920250be6288857328424fda039c029080e22f4b2692f3235900a617c802901fa01cc04680c102664a341ef8f9b018204cc1ef834329161cb442788490d1a1ef4434934d28f215c41b980e706da3a021b9c17f02a23f8a1a1c0c107be3e4a17cc07301820f7c7c6402981fa01cc06083df05f200a495e8f9b01820f7c1a1402985f203041ef80fd00e60d0c0148fbc86873ed438e872c85f303041ef80731f4d03f6ada80c081db414c9b88e9480e701cc07680fd018204cc587928d026e0be48298d751af213d418d905485f337f486291371bf6132c18d913881fb03b4060813300e64a3458780fd026f023474940fd8cae03f42538373090903f632b90c50a961fc2076c0ed018201cc07e813705f20fcc964834287e717940608133161e1e8a17cc07301da04dc2f29564826f03040998b0f01fa04dc17c870d06850be60608133161e17942a5848b227504de09b870d201904de2f290c681db03040998073161e03b417c8657018203f41a186130fd204dc1ab8864826f03040998b0f0916121c3428edd2b8604dc21f8443088a499c4d1812302a244d21a1d48b108a581c1ab42f98076195c1e6854b141612142b88a430932202c17c40ed818204cc0398b0f107a195c6a28d492006123c346900e80e701cc1a180ed092e0fcc2ca44978cae125c7ff40ed868601cc0768059079a165401d849728f61a2443287e3060220722cac5e5216903b61a1865707b603b224bc54b0bad11261399478868703041a195c51d0d0d0e039834306cd0fce809901d0b3e0e521b3c5e520390d0e0398fff0cae030407e901304420a940c584490ae6178a039c343018204cc02c807311ba086c91d90b325a2443a1abc7cb10a205220cec07b033a4b421a1c0730686195c028923b103251e4399910880e7406c1a1807300510d0e06083432b8a48ec76243438686119c80d43438182570c0148ec4854341fc1529088848f1c74247418fac523ef2060c247011a0304123809508220134a0594a30542063c7fc808f1d0634f46a18fef1fd60d0c34483671ff651e49258ff6831f02340c783cd0a2e46b410d94a3009a502c232847f07e236343098b3f1d12400410688270f72214c43380570076062c45e87f900f24d6ca3c85930d4a06a20c7c04d281640a48d6821b0aba2c3c09480950822023c6bd905309463e6c0f2818e818303041ab8ff086df22bc8424357848e0a8406083cd06de500c1ab903486df0f3480190350b360be4745804528160d5e6c6902085f340dc6b0839709463e4c2a5848b20710a8612380c1054248dc7f842a1848e48dc8d982470476119c06093e72006408410e83190aba2dcc81b91bd1889091e12380c10922404a123c0c1202659348d6923b048d0a6eb26948e83cb1674a3c418fa4964132078d23f202503b604790131a9e3ffc6a9901d0a9651e4925901881b301641e68abe81830be40c7804b032e030469e8d411fda08cca0588cd1fde10fc0768e8303ee03c406c8f8a81e3350469e870d091e1a347fe40ed831e3fb4025940b1fde46fc119847f2bc23e2c6a08d3d1a7e1fd42ca40c185f2063c02583cd0b3603b401e836f046603c40fb835703ca)) (q (ReplayFast.packedGroup 6 0x103406b81ad00520e7c1fb84291eca0fcc34e842b1f061a2c5d84429881a00a4384842908c616cc34e83d70aee51bc2158bb107d62eb400b84f316d62ab45d9876f092f1dec5db4429872e125a1fbc69d00520f347828f0b28f215cc288886710ca220c413842b0c1a0f9a1cfc287081a06b406b839700520e7c7868d0d1efe128c3158f84873f0a1c20681ad01ae0e5c014839f07ee10a41eb868d176210ac24bccf309463da21f9c39707e510a62068029079a549478543f780521a6479243f39a0e128c7c043d7872e3e2468e84a2873f0a1c06b840d28f6219c368803b0d12504c01483d7073e3e0a1ebc60f0fd10e7e31980b085e7023472b42d3872e22ba153c0291ca50a1e06b81ad036700a40468e52821b1a3439e944481af043406b81ad001606cc20482c7050e017402b82a728f215cc17986fd01e50a9e15388af20110a1e0d680d708120b1c08681b3001602a415382871b7636e41799478836704340d680d70812023465382a7058e128c75c80a90c5606ca086c0d7021a0594295840900ae0fdc37f8041079a1efc3e189d706021eb4424886727c2149c1a8410d835a035c20482c7011a059415389d710ce04349a64165843e4e5a086c8af1139035e06b810d05a605921b6ce85247e402a169c1ad072e20f40f181ad05a6086c1b6900a85a700e42068059079a25ac1f287bf13ae1a1418087191b760b4a101c52d0909078e1138039081a01641e6896b03c61efc4eb86fd06020b4a0b2c10d035a0e5c06b8165040602340d9840d050e1a7438c896b04360db66a591f8850f3ec445790dc840702340d98227007210341f2868d1f6622bc87041b39d6a22bc7374165872e0f340b281b30436080c20687e90c1a47048054203872e089c0d9c3cd02ca00e420685730fcd05960468ca71cde128c2b985111d724cfc75b85ef0af62184756410da006035e0b281b3043e035a066d32d0199035e0b2803f01321f148d080d7035a041c02c808d021a1a7410192d11d29080e21585b308c60fac00c861f026e0e7c1f941378ae614441f3410d835a04dc01f80990f7e1f2c97487c70f4e01641e6865304060cbca06818b0c264d743cf88270e3e04343214203a60a02643e388b3005209341018699050e1b7c2be8755205a1d144e0848118650a1e143808d204e04c43698ef4850f275c43387c5234211fc2b9851127ee0dac6974203811a3b4409886d31df5035e0b280d70367103410f8202821310341e6907d13ae025c296882b0cba19648c1828727b5035e0d68165021206cc10f83d70c3e00fc04c87bf0f964ba409e9183049e1f148d0885113ae1a741cb8059079a02341b68cad080e062c3cf80d71dae15f423b84f50cfa1d9c2e285cb0ba20fec996850a81af1f2c97480d7017e195c09e9183049e219c02c854505be15cc28893f71d3e125c26187d911861a3c2cc8ecb026a16721ebc03f01321f1c3d3808d24f63b6a0d9d42b02134ccc3df87cb25d204f43e387a7045a016401f83cd011a062c309935d0f3e209c18b80bf0212143c0938e9e82cb06b40d98165081a0f5c399810708521a1437284290d0a041c457854f2b3e10344eb8867090a51e42bc915e8a9f103401f822d0ca6153c3f3857322c10f5e3ba84290d4a567c32b8057081a00fc1e687c70f7e1f0c4eb87a710a20c043d6886727b64d6c4a78079090a51e437e81cb01aa077c2bc83d68eeb1034399c69d2b3e1c6602b87bf0f8621443d693db129e1714adf46a58d4a4ccc7cd46a5881a275c43384850af23f9c3298fe882cb06cc0d6842b020e00fc1e6808d02ca16cc23183eb002e20cc4578aad043e02643df89d710ce3a5416184691de90596046810702ca22bc3528e950e1b1a6437246a5807e087c04c87bf079a194c1618ef082cb023473e933313ae219c04694b102ca12220d9c1ad0366087c1e686a500ae1034314803f01321f9c93183e50f8e1efc3e181dd0f4e21443d693db26b601e406a956f1bd91a960468397007e39d465688af09463b5c76d821f2a2e02620d9c0290d4202343528057081a0e5c01f83cd01321f1c3df87c313ae1e9c42887ad10ce498c9ed935b00f2077c0ee86fd01aa06cc7e588af28f244c20d9c03f03661c62352c3971cea3b6465686530d490f5e1eb92b286db02343f380990f7e1f2c974885126d215341f289f106da3b6a101c059007e0f3404c87bf10a20c049bb86fd277d018634c83970406012477780608dcb099c2a484a28d4b128c76d41ad835a03f233cc3cd0cf116aea829366835b06b47ff441d844e516a0d6c1ad0812407c2bc9590835b00a40d685ab083a3ce43528e5900523d543728f53189200a4a3787091ea215f4231842b0b660fac00b803b19c2337450587e32826132c2e281db1e0656f43038e9b08f2056427091d68e13103431546e5807610340148f55070651eca0988670da2407c31995728d4b00a47aa923f1ea63ce49248b6f1e0510760d6901d1ffe1a943728c49007e1072372c40d1d0d1a962d586a5247e42cc9248b231f4d1ae656e94328d4b16ac91f8653203519e64138851277118ae30c87e88b5742ac0d685ab21ed178e1e682c28b5700a47a5941113ae219c2d5424988d243220d6c5e3049206b43158d4f1b9608147da462b9d7a42ac2068039203e15e4a1e45e3849206b42f1862b247e) (q (ReplayFast.packedGroup 6 0x1a4085934c83d303f41cb8027005210a47864153a41208d40708f0481b74c0477f407b8ae614ea034c03d00ae103406b8197079a219c4348499033a096c3d693e307c603cc03d84b7096a35fa013c02900d2009c7c292d700d200a41e680271f0a07a40468e67081a054c787805714164ce443388650f96214497480db26b5054e68888af02a655047c042478a2e54da0f4c02900d23d5206dc39901b6184c59f93010d7211420a9cd11115e53e47c04069804e091c1cb806903d200a4046844102a600a42f28efc8883023406b81f7005211042068e511cd21b3c96c444181ae16ec027842b07d610fc2b6860f0d1200a41e6947b10ca214422080570fc64d6c2e284c10c0e13cc2f184a127063bf2250c0290bca3c2a220c0290bca39420f4c02903d101a622086890c1e1284a3d886d117e533c4328069011a00a41e688af094e130c7b28d0107a9130e30786890d71129e72e96031cc512860468029079a103445786b91cc501a6307868928f6219c06b85bb009e02340fb8029079a10ac2b688af07d6587c21f84a10fc61714034860709e61c4427c8b99120a57b2250d37b1cc51106014808d1cca0e0e20686190fd222bc7bf4247804e091a0a9c47f07e2054a123c029070610247a58383081a110406b85bb048e07f407c91b71372086c040901e87070e0c01484410bca3c0a1c1c0d700520e0c203840d133a39621c1c02908fe01f47a580d70736035c2dd804f088251ec43288510c1e00a41c183cd1cb24d6c260859b1e56053421583eb0d7210fc1358f50893f04d41918122888300a47a9439b885e2672135c42b0afa09ac1f540278882009c0148f0f1a26343c31480d7032e0f3424f808d1cce1034ae08f69007a129c1bb934d28f215e412d839b0f9a214c8bc93e2893f11040148f548883035c2da8629032e0f3426181b3081a015c22082350d3a4a6c44884c50942132c01e94a106ea01ec17f89f1108a21949f183e3090a1b74411818d002a127c06780eb0fbe1f94061889b0b4a185498044cb881a00a41e692d90c321f343e787cb0fd24c0442a88651eca3cbc9ad848502a25452262c0d7004e06cc2618629032e00a478283770d163c42220c027036600a426180d7032e131466e8ce108823d2a0d9c1b301f913160148f028987570406b448f8b6a26e21fcc7f70713006c9d440278052009c06b86ad1ea9096e01e8499033a4f8c37085291055009e12d8389004d0fde31187d686871884a7a402781ae1ab4314819706863124013439f90a64f6a1a1c0d72b821ab41a143898e12096e12d8287aa3e035a12dc0d700521ab472c41ad915e3e020cec5150c3905263e6885310ce581206cc4630ca9035e14380d7005203640ce8545029221fc2bc8f48829306b401480d701b2096c7a3869902923cf40ce8287081a0e5c2be801907a63d247a288650915096e14380d7005203640a48f3d19aa3364206842b0bca3d142d9846307d600dc139831b1e9105260a4819d8052035c06c8cd519b20a1c2068f43033a00f412d84491e01096e01480d901ae3d0c143819d19b606b41cb84a307f23d1a0cec02901b2035c7a18287081a3cf40ce8f470fd210ac309848e833b195c01480d901ae3d0c143840d079a51e43b5886481b30a1c06b81ad0712096c06c819d073e1a74206857d072a132c1e985f4872b00a4793419d873e015c1ca840d007606721cfc545072e00a4457810b10fd03662a28029073e0fdc06c953110fd0fde1cb8029115e0fdc786439f80521034964803b00ae0e5c4578f0d072a0676250819c84b70e2414380d7035a0e7c12d84c3098a1a741cb84cb003316cc231842b07d6007400c946f097a187c25586e72b6d132e20680291a1e344c2658f88898b10340148cf119da136c24285791ed5130e12d839f050e035c01484c5081a130c6848d0b1f0e132e26d91b0898700a43468f2687a711dcaf94347a5ae0d1a12dc39f07120a1c0d680d704b60f4c215857d0076015c2068397094201e40738c8d07210f4e0148cf119da132c378425b8a8a00ec02b840d00520f34250807900f6077c0ee92a514161f8c43388650dfa1f2c428830123064ba49ad825b0cca03441e9882a894310343db87ad13e255f21e9c4a125f50e7e1c48149835a035c0148397115e3bf2085c5791e2103661cf803b081a205442287cb10a24ba40a48821021603621cfc03b00ae10341e6960707c60e7c3e5885106020f4c8c192e927b64d6c9a68147028a1bf40e6855110ce21a441587ad0cca01ec46381df243d0e7e2068ad087130e24143840d01ae00a41cf84c30a9612142bc8f82898700a46828d010996130a1cfc287073e10342a59478898b152c5054391872247e21cfc40d073e27c456843d38f96214427e92e8873f10341e687e3141621943e5885123064ba49ad86650a9a15449874389850e00ec02b840d01ae06b4014839f071213d41f994790ae6219c432886901e657d424c88510f5a0f8c9ad807b11a213141e944f5881a00a41fc8d011a0a156c261c4691f050fe620695ea871300ec02b840d0052331c6658f0b28f215cc433886510d203ccafa849910a21eb42e2881507c64d6c03d8f0d0b2613140ed81df03ba1a7430180eb07f213ec78887df23d247cc46383890eba195c345876f18f510a668684a287ef1db4396439f850e) (ReplayFast.packedGroup 6 0x420a0a9c3190213050c2c6410393464bda07ec139251903860138f1e81af3a8c9ab8ed4810f1d9c390963b0ac2035c04391c30a0d035e1be897880c7536433e40298d164152013c02701fa00e42068103005203842438485021215e482b402981fa10340138039079a05bc0138189026204b4094810307e203f4206802900c6035c23f81530326414c7cd8ff90c32216c3f4904c832707dc2dd926908c608d435691c104ba08347c5845518d906260e580fc82070f3401380fd081a00e4081816f8396089c3098a410fce4bbc3df410381fa103408180e1090a15e401480d7203e482482a41038206054e06b80292b82406a081c0fd004e00a406b920903963e6c0968a8d029a3fe207ec1530326018c07e89d710ce10ca07ec0fd00c6054c01383cd14823a5c1138613020600142bc809b0d723a0c0c4848881fb018c07e815302de009a07ec06301fa00a40838e6b1942128a0c9c68d00c63a5a0c4c1290e9a3a420b8c23f240905be74a86d51d2d054e07e806302a63a4a08bc7ed13ae04b428b9301055e026c1078003022d054e35480d681e304c474440e1804e00e402b840d01ae065c1e6886510d21f2c42883010f5a0fd49b14079849e07dc34c862480530384013802902de01e406b819703c640d2070c027005205bc0e58079081a00e406b81971abe356c070903720fa09cc101927081c3009c014816f039601e40b880d701c208d4094840d02a62194242857920710386014816f202601e62068027007201641e68315282e522403c885106020fd407883d5235603841ab40f181e203ca0b7c02900c63a2c05480272b5203f20a9c85126ee17143e592e9027a460c127861f0d2a49fc33d844b24420b3438187210552048207ec0631d0d01e620480fd004d00a60c98f93004e054c0b781cb0312103401c8057032600a40e6886903661eb43d7807901ce31f41e186a702e107360968129090a51e42b880ff07864c5c0c1814d210906ce0a9816f081a009c0c480570326035c014886710d2275c3d6896b129e076c0d98267127631f20e5c0270072015c20680d7032e2adc50a87bf0f86275c42887ad10ce4d6c9ed894f00f251e40e582ff01aa078440191e9239a131c35585130cf2171a0c4c19303123e4a0d9c193206d05be0c98153072e018c1e68e75195a05bc76c88af09463b5c2618eda82df064c0a9806302de39d20c9c153004e002c02083cd0326015c078934d01e6580443740f1804e03c406b819706ee102429685350af215cc9f08845109e214433c87bd26b64f6c76394a101aa072c9594193804e054c005806303260624749419380c639aa0c4c15302df1ab406b4153a0261e440a99012817b074405e415388fe054c03e8f9a82a7009c0318e8700ba5924079c057004e102407986fd05e103c620480270fc21efc42883f513ae219c3e188490f5a0b9422780570496149a031c08d01ae07f40a9842f0b76587c6a780f1004e04b40988fed202207f407c80630e1607b2078c18900b2054c06b85bb135210fc21783ed03fa03c4023802701f246dc4dc821b01361efc3e287cb10a24684974816f027a09ac80f960d203106260a980d707363e3a0b7c4c109c216520a9d01302a603c420e802682a703c4314847f0b86404a078c08d01e2406a07bc131202103c61f880d701e2195c07b80d7085a035c2da901301ae07f401382871f1e516c10d89b92a3903de11a81f5008e16d434e8193037d03c604680f1203610b406b406383fa011c21a80f9236e4e1c03183c105660f22078c0f721ea03dc07840ff82624082044c1fd0d22586c54b85b52c3e011c11f89e30c7626e49358891056e1d1c04486cb09de13e425840f7a036009c020840901ae07f40238197079a16d407b8059062a516c094821b24d606fc0c481530f9621443cf918325d24ddc12781cd027a03fc2e283d90d0a22449108121292e41ca0a9c027062a102407ec84510ca4f8429a934c81ef407402880d703fa16d4348880501ee3e3a070d60706a101a614f8714804f03840d9840d00d203f41cb802701ae00a41e6815302de282c24286850d1a15c47c1847707a607dc42281e90f9a214c8c192e926d24ddc127813d09821714450867c83d32a5c23b8d1d0ae2184c59f93010a1e14a479b93e302a24d9c7b5856b099a55e43b1849c82df054c07081b3081a01a401386570c260f34433886526020d5a0a9c0e10366103403480fd004e00a41e6861302a63c2c23b857d1e221a342bc848b261e219428b88510b563bfa0a9c65725fa0fca0a4c68d07ad03860d9840d01c1042e8f587630d8903863fd806880c310ac03040698292042c0138657005203846848d0b00d254c49a640e181ae03f411a80270c3e05240858197007a0dd434280e1072a16d491091f50be905260148f2301fa009c06b82a7046a1a5430f816f03ea1acc35e938d2a4e1d3c166410b8052035c01380fd02921034085414981c206cc0a480291e45052607e802701ae00a4904861f0d2a08d40a48f651ed611dc2bc927f26bd05260148cf30c3e016406b83cd029215cc288947910ca1f2c252927f25d2495421f844b059a488409e8f2f0fba1c8415481290241042e0a9920919e6042a0a9cf6711de3992085d20902de3972070c02901ae009c07e81e902a608d40708ccd02de39446638ccb0cae)))) (q (q (ReplayFast.packedGroup 6 0x93c809839513a6286c5be4395a7ca3eea1c3c05325a90df618982e5019a0df42bc959d2abe4f9489a437d819a11cc30f8695271a0b943148051153a173c132943f080e24248bd92a903de25221bbcbbb0f0e2ef2122c5110ae601ac23985cf2802038c20284070eae1304122848486eb04b4837435789821552172c2e506274bc406642e5819a11cc31480510c3e0afc1ba83770d22557c2e7835704120b942e78ccd13be164c96a841f25260c4c300437786ee4f947a84377aabe0ddc348835686ef0c046708cdd03310dd60fa80cd08e6394454e85cf049e038c3ab93e525aa107c731805322de15cc288836d815a130491142bf857e0332172d3e51e150afe239861f0d2a4e3431480511542173c96a841f05c901b696a806d057d0d5e782835727ca3d921abc05508e6187c2b985111542173c12780e3015a0c563ab87d10f96223c432855528f21304203916e85cb09948bd82bfa55207bc38895ce819b03340ee80bf2029078e81694252129077e098902283bb187c34a862900a20b9206cc883026d00663148051003103360fa80bf1e3a0364066805d02823afc7db8dcf20d60afc6f34141862a0b1a066c1f5017e3c7406c83570c5201440a081dd017e18a4028861f0d2a077c1ba8de7025a145c3e291a103c6033400c8fc4819b11dc6f387c523421efc3e58517025a1a54203862900a202fc30f89d3049e152433e867f0ece1d8c1b691270ba2172c2bc8ad901990db630f869508ee19fc3b18463238256dc2d9823928e5078e89081e32b6d077e31480511dc2006476941418c5201441b6814103bb43bc87d86910031050631480510d2a05047e280191fa5050634a803f0c52014432b805506ee379c09687bf13ae4b1495187eb10ce077c0ee813f0282478c24284870af21a3c46187db1be2006470943778d2a18a40288375a1020064847436d8c5201447708ed31d7e1a5400c4357817e0d5c01f857306ba103c9d782c70fce21a48e78fb686af02fc01f8357080e0d741b68fb720d64e2c16f436d8a2215cc30f86951fe6379c09687bf0f8a267c8d083e71f890d7675091e71ced0d5e2b994790fce219c10d89d7055e4c7484040d9817e036480a82c7017e0c562078e8c81b302fc30f831506ae43bc06c90fa86af02fc1ab902e819b15f406643578c52014423186711c2a007218ac0bf007e187c1ab90ef0ae61444348831486af02fc81785110ae61a5401f861f062b0c543f38099080e1f148d083e6862b086c98e4301828615cc9894199881e0f2c01d80550ae651e4989886710d205140a384990f5a4f8c1f19389096a077c0ee81990f41065634293f680130024951402b80560652178c2f11e7e088c85c42f1843e42ea0fad2cb03e90ade80f94b522050a9e09693c926ad0a7e4eb8db121e5096e0988cbc83eb02fc046901483c315cc28889b327ed045e08b886683a304ec6e088fa836709941de82928327219c441807a81971b0c0654189989a0e1a0b7c67505dd052e1538f088207468c2c440d78c9a224498540bf804e02fc0d984d526e2035c81881b3017e16f401b928d026604a4233823b184e023c34a920d0dd60e5c30f85a70dce009c205861f0422211c33740d7804e3a3a044c435011102fe06b80be81c3040c09340d78d5206ca02cc059004e035c8418ed5031244a206bc0590152009c1f8804104b60b1c16f8030817f03840d9814b01ae187c34a8239263a0e5c01394bb05ca0a9c0b780bf007e0bc4909416fa1820e4c75940bf80b204d40d98695297608e498e8027079a00fc0c98ed5043e062c04c87bf11ea1f2c3cf824f25d202fc09e816e832700fc02c81b30d2a04d41e6821f03164e5c3df87cb0f3e4ba48c180bf027a093c0b7c1ed0242112c4d892f681af06cc30f8695029608e498e8397004e52ec17282a702de0bc43df80d700720abc14f416f804e06cc30f869504724c74a5d839705ca01640c994110f7e1f2c974816f00b2009c1f8825b058e4954018414b83a2038200ec61f0d2a56dc2d9842b003a052c0a781ef2c3a0734ade41d183ea0744013902503660e5c34a861f05ca3ebc09893a30f8a46840f082a79f8e0b1c205952883eb0744013902503ea4c64098809b0c3e06cc34a95b7072e1efc3e592e9230604f41278549003b16cc231946f08560fac00d801d09560a1e37691eb0e4e55220fac027204a04c40fa82f10f7e0aa404b41f5804e06cc81281312632009c15b87c5234207d404680a907e20b1c01894b5163907460139025050e3ccc830813128221f148d081b3072e1a54013861f05ca096c84195b70e6a006410881d0850f37041438027036618a497e8f1f26320a9c3df8f9705e321443e581b30d2a187c23b938d072e016493f92e92306101c09e824f0cfa4bdc2e285d10b961d9c1fd84c10afa4cb41ae428783660e5c34a861f050e0b9623d938d09450ade9cb809d007e4302154c03f200d0a9e9cb809d1b324f6401f836c850f009c7cb80271e3e009c812812b26320a1c822429f84b6420a143c5a3133e000c919425b858e102c0468ea2849704bc799420f8c4e16c4902420d8f262fa2101cd711ada1b2a0fad129290e44ba0f4c15b11a9078e39a81d083c3118cadb86710e6a3f6c28881d1ab3215020e6c5d12a5506ce013901683273acc83090d5031300e416f416fa726) (ReplayFast.packedGroup 6 0x7dc40282352536075431480bf069210a414782610e220bbc9f5932d137249ac448825d152e56340dc8c6d09a212c407284b309e605541228141076640ba0a0c01927d60d2405f835d028211467b682c7223d050600c825d0e6a064c0a0435d817e0d2481d801904ba1cd405f834927d605042288c371e3a103c1ae414180324fac1a480bf224205047b744518ae60e0417c8bf317ca1e0c7ba444f825e3cc2220c511008215cc219c13123a910be35b86c10e9d0e9e43a83a70cf510b65f58be30f062fb2214c0511c1510767ad812d20f10fee0ac8afe87eb011c4dc91de87e715e47b643ed8afa47fa0d7c1af20590f9e45192c687b3134407241e59ede3db478381e51e6103de07b8f4c87af04c47b043d5808232f21e9d01104463d321dfcf6f0aee3db21a4c34927ca1a44239861f0b9e160a1a4c6910c3e00642da825d08e6173c978806303d64a4a107c3a1041d06e630f938d0c9a1d2449041af869206bc3c78795179906be5d28787174d05be15981af037205ba1d9c03d0082394a02dc9cd00b635dc3cb8bce841b0ecc1068bf50f2e2f9a106c79904190ece5f88bef0f2a2f921d8c8470af258947fe43a58ae63e0a1cac5750af2440a1bbcba117761e0c5e043598f261e045e741898786062219fd2a925ce0bba19ac377177d0cce199833506960cfc5c9433596e60cd45ba433396a22d2c1998b528487090c1ac87950f062f3a1bec1c320490d665e3877f17950d265e48bc70f162e8a13fcb9717420cdc5df41d1812607420eec27f03b90c4e0988f4a856f0adc7a74311934651248dd42b7856e43c215dc40509ca100214ec70706b10306060901e84ff09fc19c93a684ff2e1c1a28b9284972ec43c18bb684872e8c5d2877b1751083e188826d0cfd07d65c4964b066e0d245c341bb837640920e4c3b1075a19fa0e1c1311e3d05ae0b58296837704c412540e184ca056c1d940c998b646e463b877f18b100be30f8695271a00bc07080c88363297c3da89f703921e1c63340e1846a1a5416b81d50fee06c432640c9846a1934448895901920a5a017c02f0c3e1a549c682350c9a22440de80c904ca053c07040c998ae2254472402f8c3e1a549c68235003600bc06280c90376070c2df81f318ae39043b241d58d2a099497b83a5051d038e33587f70c99006600c81f504fd006600c84730b9e1a4430f8209271a083c0478467251e090c071806b03a9090e0478467251e14841ca420f872e01b20fac0bf053a401400c81f5048618a40288467011e4a3c107837c83eb0a7400c81f5017e0aec75890ad09aa0c4c20790be8627119c11d8313184e433439a85110ae651e4433888326624a321cdc731065109562598254841f119c30f808f08ee116c28e8691271a083a14ec01927ce0aec14e80bf03ea3a3214ec0190c52014414e831308ce187c047847708b6147428786270ce20aec0fa80bf0d224e342d89621101a1bb49dd901120d643bc80f812f0516165a189c4670c3e023c23b845b0c4e1a5411d8312853b0e6c15d829d0d22006405f861f077e16cc94b95b72776101c39a84b321f6064e0c99478877f02fc7db90fb1b9e37340cc90ee853b0064233823b184e02fc15d839b077e0f4c26a91bd043a2dcc14e8f95205e40f46b3819887a72da400c43bf9f86409c6f28de1033248ec88a4199860206621cdc0bf00320aec31480510a6640520eac08f08ce4a3c239861f153a1a440ea4395811e119c947837d88e6187c34885cf27850c5603581a709ca101215fc15b0ece15a215dc691062a0afc15d8019011e119c94784730c3e2a740eac5cf01c60754031436d88264ec218ac019011e119c94782bf00d6038e23985cf01c6101439584ac8627193c9228d9685cb04cc46e42bf8d220064239861f011e119c947852127e50aee00c808f08e6187c34a846704764a3c6cb865f248d095620993cc848b0ec499a4019848a006480342458032091413f40cf865e015401d818b043e25ac3e387bf0f8623d43ff879f0f5a093c12a8251019e076c1e1828e819f087c0c5803b10c6068c7ef82f5019e25d213fc0bf20750916978869108e6187c2e78209153a0aec122801919fa1a44239861f0b9e08249c6806c848b4bc4122801903ea09fc34884730c3e173c1048a9d057709b403792d484ff2a74127955f04fe101c1728ed50ebe3f1a13fc3970d2211cc30f85cf04124e34484917b255207bc1df42458032409454e824f03ea4bc412293150f7e1f2c76089d31f71091600c902504521a44239861f0b9e0824071938d153a07d41cb89a3048a107c48486090e224aa2122c20104f209fc15d81dd96e22dcc1988b74819b275cacf401983ea033474280cd1e2a033405f8245003242b200ed1a1026d006606680bf048a36bc01c862900a21a540ee8fad00aa567485f8019219a0b7c00e905e848b033412292f1057e14442b98473153a557c2e7824f1f56038c18a89d2857f557c9f290c2848b033420782bf062651e443287cb048a2a7412789d31f1909161228313a7ca42c2172ce1d058d0afe70e959c819b0b9418980cd03ea0afc738847306fa15cc2888a9d0b9e093c071875725aa107c029836d22dd0df69f28ec285cb0b94066847306fa15cc28885cf01c61d5c10f943f12d61efc203885f06ae45ba1bec2e5062603341be8a9d2abe)) (q (ReplayFast.packedGroup 6 0x2e32071c271027637045a68b5b16ae038c5aa41038e0207544729375038a052a04dd5c10135038e1ee8c12813700b480f85b524422244016801902e21d4439a809b0486021c4ac836302f205cc0de9351024607ec0f580e302060eec6e0824081c7038c80b4103883e0a7419f409b8b6a4884448802d02e21c043718711013625641b181bd26a207ac2ff85eb08020d0c0818807078e12fc17384dd02ce009c1be902502fa05e40ba850482fb2d3c5a883391695059e20e83d316ed040e1b187350e8e0eec36582ef02ce02fc0b980e3072a06045d640e3804e15e40c9817c813705c4371802d01361abc3a7872703ba404204dc5b502e21c4437187012442224401680190ea21cd43a3810303d617fc2f5824b06861b2c071815302ce026c0138181851643c20b3c13505a1054e26783fc81c71c041b480e307520cb417741038dc606f493589b9072a00bc1bd812506ee348c27d8103186e0a2c125414b848a4042044c135024500b6ae0802c805f1c9c1b2874e805b05c411a81f70b6a574400c814b051e0b2c3fb8171046a16d40a5802d03ee0a3c4dc929b11220234ac68c6d005e02240a9841f2c3500be013802f1ef9054e20f83ff0302135c0b340898112054a0a5c1f71c420f0c1e294b8805b05c411a81f71c4216d400c828f059600b4a5c41418072010476a405980b200e40208ecb1192164476d40598af20e048ea8cbd0a2e1a2c850402d83ee08d42da929b1122006404681710e6a1d1cac68c6d005a180cb0d820d03a6101c20f8571037e00dc02c8f1f005e114202cc027032605040f2402d83ee0a3c4dc926b1c4200b478f802f03ae101c20f8450805f01640a5402d805a07dc4028735004e075c203841f09ee13ac017819303ca0f9c01b814083af1d4439a860503ae09dc1d681810136064c216418182060ffc277818084c3088c7c0424196be2d743bd8b62841b1d1c00c8751037a49ac1b286bb024a0832107c12d1ff5083606483b1041905c6ae093d700320974120821b0c7605c480f41b9a96a454a0b8d011056e05c40bd868b0e822f220bdcf55296a442a0b8c27118261d045c2415589ce362a049c39b2376024c22d410389ce13ec1ff40f7887e4de2063c4cd07f502fe063932d07b1026e0c98089005e40bc01883b30a22475478e402f8af215d489e4019805e00641a480bf08a64052044cb1d224d00be174802e810f021c1ac8bc70efa2f2a043cbc1177a1dec5dd402f8d22187c0448477271a00bc1d0801927d602fc1a482ed0c5210a454b85b5041e1d8c04d83d30f660f1c1858305061a586c0de80f70c9211dc0e8857d010e116a07bc389080e407c877857d066a0fcc27484b30dee0b3a04dc6910c3e11dc9c683a1152e16d40b8823f0c7606e4221835b037a4d440e284d9018e05542b3817b01c9022600c8691011207f407b84352c35022601783bf09721cd405f801927d60d2417685b50d22113c1e980892022407c130809b103e19ec2f585ed1762125c5d9409b8692006434880f70b6a02fc9f582ed005e0efc22783d30e6a0224808901f04c20d8c13686290852187c107844b2442040c16b83a3072a026c1fc81268207201c602836307a60d8499683c707120b6c08184dd0a0e12cc1eb431186560c4223dc44b27850bde19782f687f711e41fd41718b6a05c21afc40f13f90aae17082aa850311c4140431588ea0c521adc30506bd0d0e2d7834285d718a464142bd883e0af2155c2eb1a6903de01782ed00321a442da83bf089e201c9f580bf06921cd41e98089076a0c3c3d983c725160b9c1d1867b09ba17a423d80f917b60aac7a69011272e1f1c41c80f706b511ee1e99011203e09845b28bb71756154c87d444f8c3e08fc3a3922114fa083a1dfc2ed005e00642da93eb0d2202fc1a4861f0c764f5c325843f0886083c1d083be87af43bc2748f4c877f268c3d9821b06c20f1c24a8a7d07120b6c186860b0d86101c26e8103080e404480f90ef2b8e141ca3f83be820715c40bc812502050bb6017801904ba2564ae8426d85da09b2017c02f05d3570400c4103a1de026e1e98f4d272e20943df913d1fa242340dd899e8113447c7b0911522420f5c081809a805f00642da8691005e07f4a6380190b6a18a405f8349085200bc044843503fa03e43578bda84db0ba41368548805f02fc1a4802f202910761e99011203e0984877424b84962e7a130c47b006252d47b642458d5e0e2460d81d5024a049c0b6958f0f321e045d441d59b8204ec69141939e3a04b47f9417da1de0ecc0a08e5f081e07920a0c38123aa145c84740e382fa13fc0c1402f817e0d2400c93eb0c3e472411a869103ee0a3c2da80e30cee182c2038141005e15f478c815102d6107410681539eea0b1c893402f817e0d2400c93eb0b6a08d494d8629085200bc6e08152828302fc1a4801927d607dc2da869101c6182c2038451046a0a3c33b88050c5210a494d81d504c24cb44dc926b04ba1cd44488a972b1a08640dc8c6d05de134425880e5096613c40aa814103260ecc89040e38032187c8e482350d2207dc2da89b924d6111cae88711048a038a20ec41d0262113a0a9c1531eda44f48a1911f06bb0d74812415382a611ec16381e488f700c458e840f1cbe3b341aec2232969054e7e29081222a3b4c890805502a5091600c85b50d22) (q (ReplayFast.packedGroup 6 0x1d40e986ad2a3e3a1a0e9c23f00ba010434585770eb2006420788f729664d6465e886d10d2164c36e8129117e222c3d6864d24424874a2f873518f631c43cd84e5234e1be4639824f0936185c33641bf817e1a2c3ac8019037e42ac0e8cb79289a2f2a0dfc23f017e1a2c2bb862900a21d6403a8019037e547c75e8cad01e506fe01c8cbd0252517c5e540bf817e006482441ab8d5a01d2079cb7904c6097c11c83c3052e02449e78c571732019c91082cd03561d1c30840bf80ea02fc0794193988e23fa0bac40f104905b634080f681e700640b69037203a023474a80f30aee103c792846707be4a3411d812900861444337902b1ff6183418c821d0b8103ce046857701e6064c768416d803205b40ba9011216a06fc8d98f54837f1d04220417582ea06fc23388cd201905d6046857701e63b446d294b481e7103c01393af104a219c4eb8ab71a4e4f54111911c817f01d42bb8397003203cc0ba901d27ce006411c83c316f20a5c12f8263289a074468a880903de24145cc8067059a48843a380bf0b61074614b81db011a026c660818b043e20242578b991dca488420491988137103c04d824282eb4f9c87b8f6904720f0c5bc944d043e2dd45c1878316fd03ce03a8397003205d480e857700324f9c07981bf8d5a3d1a079c2390c520174356956501e6202425790d082eb00640b6d0f70d5a431a03ac16d02ea01d4881417582ea06fc0b6807521e20e5c01690af07963ee428893e702ce40420dfc07502da0e5c01690af1e9e3ee40ba829921e105b600c80750c520144016816d037e442c345839521e642c47dd8027091243ec43484211d86103c0e9417580ea05d20b6c62900a200b403a801902da06fc88590b100861a2c1ca954d1ea106fe03a816d02ea05de34583cb037d05d600c901c82db01d48798579003201d487b868b091221b445f80750032304c30c8a5280eb0e5c016807501fa4a349b8813302da40948039045003241247cb8e8f00aa3fd40c58619043a32ca0b6c07508ce006411d858f251a4dc407e8397005a07440ba816d204e413c345821d16fd05b623380190476163c946813301fa0e5c016857703aa1a2c3ac8c7b187a05dc0bc816d17ae0a5c6318c07280a0bec1c78c5103420d1464083b70bee21041ce8c8483ab15dc7ce862901da4c4c0a18ffa82eb05d47e49027226606f476b417582ea40da0e8d0012012052e2bb900d0d161d6463d8c3d02f2318c0a5834d190d06f602a850083731d04219414b987a0a5c0a58c6280eb023403a41818af2096a0bac68b2989059698a91a30b31052e1a2830718a1051e9bd94c080eb051c1e58075072e00b400c814b204a05d40b28f091ef63ddc288816682fb1f2c236882682cf062c30c8257043a2cb20b2d31504521f148d08165296a3ba20b2c019045206e42cc92531fb5052e0a383cb00ea00640b28e611e123dec0a58f7682cb00641cb802d00ea051c0b281671dda0a6473c4167828e01d400c8239072e00b40b2805d0796059c71780cf1fb505c69d288932321059e00c8239072e00b40b2805d02ce010cb01921282cf0f2c71c80cf1fb905961e590d91d6643547d7814b8a22186497a8a44828f01d41cb802d0032059a03ac397005a00640a383b5078605940a581bd03a21a2c0ea889d1cb6398c24487410eb201d20b2c57902fa1a2c244886710da220c445817103023d647b2874129e1051e1cb802d0032051c0b2814b037a074472981d5881e0c6c43288692c0607520e8c68b2b3a2274244886713ae2db49cb41bd9afa06f4ace8ed11de6064e11494b482970f2c0a5868b0326395c7a18cd919aa00f420786b926b24f74a59419380825674756889d04b505960a38397005a08e40c9868b03a205940eb889d0912129c43241d780861a2c0138019081e0c6ca5988690b2619343a881d71e163dbc8e7841f1859075e207831b10d21a2c013875918e230f48e7841f1e0d07562078f0b03a701548e792d082cb1a2cace889d0912219c4eb816483a31a2c0e88f011cae3d0c66c8cd5007a103c13993f683a30f2cace8eb5037f186435c4193872e00b400c8d7d0296064c0decf0f1cce344c0cc8f8083270064ace8e9482973d1cace8eb8828f009c1cb802d003215e40a5817d0d161224433886d10ca220c44587cb10be05c40c08f591cba3c146788f6519da1d0428880550eb22a6403d879b0f3a02b42aa8147028a234c17e825925550606244886713ae00fca57809882fb44cc88c8edb1ed2431c3a0813100760e020a5c0190af205f424488650f96052c72e8f05148a3da20a5c019072e00b42bc817d0912219c4eb88650f9650440a5417d847200641cb802d0d1635f48998e031f9a3b6c7b490c70076015416f9089026a517c067821f13fe1e0c51241759d6643547a0803d02621d0436d4171a16e430c2cc8f3c82cf3d8c76a90c11f8e494c896414ba18e3eac5228eae805b46cc0164103a45a09d439191c2805b35ac01640e398b6032407187970f0a3212071c0c918b6318c3be8c5e81370ddc27d824a805b05c404d823f0c92086c2da802d0032570480f875101c6021c121817912b20d8c120837d202209a4189868b02f5038e0e8880704e21d440cb86e30d5e1d3c25f87270e4a197c23e8103061e107c1e383a301c6048c0bc8175072a2d9c5a48bb90ee2) (ReplayFast.packedGroup 6 0x26617b8c8f1eb900760648059003216cc043801d28de10ac279860b050a090a043c7290ea256da00ec21b010e1c0491b862900a251bc21591ed1e4a16cc23183eb006e026400e87c48193016406480270c52014400c81408193016423180190b1e03240139237238216cc311864d23861d3c08194710dc60bc436640c98296016400c80c908c608e42c794c48223044417c414b80b20064013868b047218a402891c123f210ac2268c3f1c45032602c8463003208e42c7862900a203240138141a38247e4a37842b089a1c14a3b8e2281930f0c2bb80c88223083c79240c98c52014406487010af502fe1118110813700f420794b28117163c61a40759a52388a02fc86d10ca22fc42f840280b3017c822807500b2017c04583df1e41022e00c807500be0164045809b204e15e402080bf01d31a2c0c040bf87be0064885808d04c205d4779409b803201d402f8059011615e480c81350c5201440a68019011a08e41e18b792c22517c3538263013632ec996408b87be3d94899868b011603fc87983df1eca02349ea8ed7142a4482045d1330d160f7c7b28df90c52014487980f302ed016602f90450032017c045902700b203a4827868b0af21d0400c9027209e186405f91b3201208740a0906f025e145c18c85c0828346cc946823b185e30ec0bc91bd18460a5c60f94050662305a05fcf351ea2145c05f40e9a26615e484287410a2e04bc29f8ad51101016604a89d1204e0164074868b00820f2c1118619013a115c3df8827036a2324046906e81d3025485085790e82098490d4059812a274481390f3011a1d0402c408b80be00649f3808b1e6a3d947c085790a2e1a2c7a880bf879602347318619081e4c3a045c141017e017c00c8619029605dc1e58041035608e41e1808b03a618643ad80e8835742c4837821f230903a6197877f0f0a0f540d58457037e30e461784ff17aa0bec074408b811606ac61181bf84720dd20d5c21f21d2418a045c0410796402410f8c23013a08e404587be82ef43cc8618239043e2dfa0a5c05f035643cc874906e8283017c00c9133221602340d585791de6564c86f40bf8c52014402f807500321a2c899910b0d5a02340ab857921be00c4a1f405f80be405c0bb814b00be02fc03a9031079605040df90250c3207441ef8f6d11da1d040e1919e83a340941e581d10422186421e91a1290d0746094928d037506fe5bc824f0c3214441814141817e017c818808d028206fc81283cb10c106fe03a80bf00be0e5c0bb81d12061052e0a5805f017e01d40bb81d5037e405c04686ad204a14440eb83df2ac2521c0f2d6031101075e1e58f6d1cc23d04205818b043a075a0dfc05f03aa06fa0ebc619165a49c4330839e83ab05dc0a580bf072e017c03a93e703aa33fc7a78f6d01e6023411c8b791e823984404825f04c600ecb01840b1732211493a922083ab01d40bb814b072e017c05f901703a32de4131825f049e08e440486ad011a14441e596030416211475990cb1b6a102c5cc926f06a105de0bb814b079602fc1cb805f00ea074480b84af0d5a4d14404824f043608ec5988f4083a3017c0dfc35d029505de03a8177072e055c1ca4177829601d405f847500d61d6428883cb0c3220ac4468555083e4b820abc4af047220220a5c05f2061051e127820a81ef11d4035868b0aee1d64436886527f622fc42f85c514a6101421d835680bf017c0bb80be80bf017c05f80750032404c3458759011a03dc1e68b371da651349a240f78a22186434585770eb2051ca84937b049e223445c93450aaa47849e2405f80be02fc34585770eb201d400c803b01ee052c20788f710ce12641f1859317961dbc3948751289a055cb10864d1392086c01381751e99052e03a80bf0eb215dc34580f70032052c3b7944d02ae272401390ee829731ec013848921de4fec2e2831481ef017c01d80bf0d161d6403a801901ee006403a80bf0eb215dc345814b03ae18a4028801917961c0c3b7896d2a1e1da4a26815716d61ad43608293268a008c10d823b1ec255247ac855d1e5d052e05f868b0eb200640e8405f803206fc02f81e503aa3ffc0468ead1cae119c946823b0b1e052a0f2c05f037e02fc345807503aa07948558f390796103c1ef88f720b2485443241e580ea02fc34587590032079401e80f7881e23dc433849907c6164c5e5876f0ea251340ab80f70175079679e90b708ce0f7c11d87410d8e163c64391bd18a907560df91b303a9017e0df80bf00ea00649f381e500be0bcc79c405fa7ce1a2c3ac823f0d5a396402f8bcb0ede1d441668cc283cb4f9c0df80bf0d16079479e83cb081e551c47b41e5a7ce07560d58f16837f075400c80bf0eb215dc34581bf03ae07947ff808d16da52d475641e583ca40440f5821b296907ae05f8075003207ac3a893d683d7547c34585770eb231ec2cc813123422fe443593f905160c6a0f2c0bf0d161d6400c823503a5075e01c8489197a219c43689d71116026410d81d320220d541a5879c83ab06fc05f868b0aee1d6400c81d50e72006403a80bf0eb215dc34581d503ae547c75e41d7811a08d47658619044614442cc8a17259d075604a8039091232f443389d70132086c0e983132021074e5e5950f289a0a4a0dfc1d3037e0f2c05f868b0eb23ffc5bc824f0c32051a0e9c1bf017e))))) (q (q (q (ReplayFast.packedGroup 6 0x39740798f690c3203e4782805504ae02b43e588650de103e60138f61095e01ac23a88af279e08647b286850bb615cc35c82bb126503ce0138f6103ee038e34c82bc81070e5c04190351d16089c01c93052071030681a8b231f25020e041808b826a08c412e869d0b6a07dc9974083986e020c0458f93147e3a2a045c3c3004e08c404881d501e6091c257847505ae0acc10c86410c7e18f4adc81890e62116a041c47f003240da022c045018101962bc85732291017e55287bf287101262b985f0808f15cc28881c2808b0114024808b284e179c2f98945087e2a1a022d01300ca0064023805f008a119c94a8083018307ec80b405fa02e019400c80472512022c342805f25c6407c2fd839503ae03e421a92890d7e120c433849927c212cc28480a38982407480c85110eb24cea032c0472b92372c0c9808a80bf05a4023c05f00ca011c0229498808f011c7a590f100be01940458685039e09848554065808e028c8778421008e028c877808b21e21a147a5806501f24b748db80c12156296c61840a3808e009c878405f808e43c40458027040a43ba023c05f008e01140458421086a407c071801908ce526413880a32022191480a8f8f0e82102480e82571895038e04580471ad6108402f86851ffe406c0da901480bf011c0228d6b00be006495e94990416404202fcd6b215e010c97181db203e44141b8873d1001011e023817b01c610d4045901f00321a140e880271e9a4b747a88f031eaa095c02f41d1839e022c80f80190082074496e83951ffe1a14aa641d18486009c87f82992159038e0bd80471e9e073c07190ae839f10d411f81fc836b59240e7417ba02e009c04582052029011e0da80471e2e03e4045901f00321a14107806525ba05ec8db8ffe82f7404410f931502f6275c0f541b59e9e011c7dc90110032568c883404781f206d480b808b0d0a3c5c020825b008e074401394ad21f906d680b84090796022c34282691ea63d3496592dd1eaa06d47a8426981f210240208269008e074412090fc84d30104204808b0d0a42a49cb89d710ce09a4982901e84d343f49fb92dd2211098601390ef25ba0a7ca08425b808242a41f241fd83fa16d41fa424b9f223e6c6c68f8a848f009c817405f8aee017a11ec5790749083e2bc802700820f4c3dd4205a5961a8a041c0832689064e11e82050d4505a6045823d0325022e0b4923f0115082e87891071f7241b485783cb0a2e059a0b4c1690116407c96e805883d7219c2344169811648fc0458019203e05a480b80270d1643fa0b4c08b203e016480b857d2b29038e7dc80190532441a045c08b01c6082a045c1eb02d2082c0458f53216600fc80f91050af2083a105c20b03d7405c0b481eb03f603e402481d083f7009c80a41eb82d20a6c0b481eb082e407c80b868d00924b74a13839503f63d4439e848910ce220c03d84b310e251b421f85e1283107ee3468fff045a30c20f5d01703d6405c0eb901f202e08b401f930482d3406c809901702d207eca018755203e1a34a0188e9202107ee80b81690842407c34685790e7a4b8c0ed81fb039e3ffa0fdc1fb21590916b0b875518f105a680b816921ea091401380e321f90916859802721fa3d4c020901f25ba44242bb820fa5962b0caa64169a026083c0b48047202e03e40e881d68487009c7db42418226407a107c20f1e9642ac01f89c3202e407c34687bb004e030496e90ee841f405c80f81691e72167c0138f4d25ba4b2c7a88f550aee0bac9a54169a02e05a480f41cf88125274a4541698082044e3468579044e1eea02fc05f091100261e083bb05dd000e096811300060022041c06504e223fc9908169039e020a106c5170a22423a0c9cd290325077e0ef8cbc8417441401390fc840f4d2c0f0821b270907ee021859f100107ae01390ac800f184c0038a4083af009c7a6414f8a2215cc0a741d59a5237ca0e9c03d2ca107460fe842280e30b8c17080710ccd072684482472231001e00386b8838722f49dd84b3080e271a0dfd3b1184227220dac60f0d71053e09893ff06d502260a78321011106ae20a8a8a833f19f40e491f082f3086c9a5411b887e046a0bbc41f0b9e573c30081db0b260d7a045c465011505ce25d831f082a173c2398663061230fc27095cf040e0b544d7964508f5040e89a840f1de9038e02381fd284d022e4d48a6d28d90146028801d202d021e310862306e501462ba8059003a01443ac8019010e16cc91f810318ea2c440458239046a08ec81280e3050a51446048c4f033e3d04759814b80722182071c0e318ba1b8c958874f189e1c9c1988c528117007402c85b30032021c08180510eb2118c8e0808b0c46570491b85b318ea05049089319189e06847a04141820e16cc2bd842b02231c14380860080a3041c00c8e3b00a247e2081c64d0472409402887590e8231fa028c23b00323dec00c8239046a40940b290d8803b040c00c8751028253140138059020605dc0a585b300321d4439a8141003a18a402890ff28de10ac91884f30c02044400d87050b9a0a1c0b9824282ef05042bb8bba8297052c32391ac829701341f784f11179040e02c95b7028218a402881032b6e18342bb8b010d71050600e80190d16407200ec01d0eb21a2c00c8059010e2f2a081c5b328de10ac27991ed0e0a1802064c42f0bb1) (ReplayFast.packedGroup 6 0x409c2b981af00d64454b1183cd261d06be2b98517119a10fcb0588ba82d315cc01386b9222a4fe44994125a0ee1d144e088b1234216241b740ff87be03f4a058237280604e400b80a5087e40d430c91a7049e1a2407f90030442518c3d391a510da22ac31b853727d903fe3448619234e093c98d81250a2e05a40c5822101fd05a628b931b218615cc45d87592191049682e90850316088428880ff92fe2cb2079c0f3024a03fc0b491b31f2629143e6880f035e004481041afa0ba17e483b41699f96421c008902881ff0494079868901fe29143e687cb0da221944e0816881ff03fc7d1412581fa500c81a8f9300aa030480140f380e604cc946812501e63f2c81481bd218903ce34480731f2601540608a450f5603ca092c133251a01cca05823700360294a4d84430242049409e8317206a1a240d7851127ee219c432880f0f96562c05595891f5506be7e480cf2185004628b8619148a1f343f6882b00225022079c9c1216d033e02a80c184424b42044ce8b206e11fc00c903500d202241cb80c1019e009c0da81cf01e6073c0da869908fe00640cb84730b9e0c4420f8153187e01b43aa82d7077a082415c89ad03ea1c3c0d741cf8d3201541e1823716120a4a0dac027205e06d40e4c473019a107c61f41b5826611dc0a8852112ce4d5407189a32369033e0678fc9036a3f1420683cd0c261ceca8441b583923e8c04181b51f81072669880cc81c704cc34c83c3046e029414b81b30886554a067d3e51f8a0f342068699019e3e8c28b8fcf0af21a34a4940cf88fe006409981511f9e2e742be85790d1a006ca058244819b1a642e7847325aa01b40118265074e082433d84552795027e96a8017013d02261cb8069019a030423f8089039e00647e590c500aa08cca018073119a58b40139029210e110c09491230632163409e80e28113033404480cf03aa08cca0180732c5a04a40e580f3a22a020c84040cf8f4a033c079905d010642da079c233119a111423b81f70d32173c404895b14724e341408e408113431ca0180730111033606081c903aa074403980f30199075601390be839307240e8c47f039e006481a41cfa18e46cc89b41c98c52030406680f300e6430c30981b5216e1d1483d873f0d7106d659d940a81e7033c079907720ba42143a28225046646fc2888613121604a441381899102162207fc0831f8103ce30980f3010640047e08233237e01540a1920703ee1a640b5890081e7020c81340cfa806400a066d0c722663f34a0191bf00e615cc0e4812914764222060c70d206d022688c9089010708942c240699e36020c03480891d963abc0608edb026203fc9d140c1807e08a423f801901e63b62044c0690106022406080cd03124c544eb886708d2033a0c4d2531f8103367d590b7026228fa060c08900d2020c0608027295e25ac3e389d70f4e219c23480cd224d030685b8131156e275c4338248811300e4034808308fe022406080191f9a446402a8131254604f434e802708fe00648928039227615e40dc80590a1e038e2be899081830304013818901c640a489193150f8a46849f291310b3244e2071c02729924ccc4eb88672956449ca55902d27ca053c89a40c188fe431c00c90c5299206d2044c069072e0302034c08300d23abc0448e7501c63b6c07cc03f2b36503a071ceaf007e11fc00c8ed9045a03ca044c03f004e3b4c0448edb27aa23fc74f813d025a0abc30c9556819b53dc9a24089804e3b4c23a806b08fe00641338ed913924ccc4eb886728021a642e784070cf61014a3c85631dad01a60418069019a0222067d2531f9d0336067925301c6033443340e388d23f3a067cfab14560922044c039004e020c23f8089217e449400c9123045a038a044c069010611fc1cb8089003208e47018dff1f9a431c1e1869d00aa0cbc067821f13fe25ac47a838d0f7e1f0c12782510f961eb414780ab03b63f7c17d837e81131a8481a81b512d6275c43387bf0f961f1c3d394ab28c6093c07c86991542152422a8fcf27ca01b489a8089274a422a07cc96b13ae219c07c41b592d6275c43390c529564322034c083072e06d40138069047206fc85f80270c32087c4b5890b0f8e1efc16187a7103644820dfc69d02ad01a60138069217e448c1168081224d01a6350896b13ae219c234913912d6275c43384690c321f1c3d38069117e22cc3df86892b0e553caa893ed27ee533c20386d70e6e0e2c0d3801307a20f3c2e28217107619a44788760836b0e5c01381d5094640da0c9c60f0d1224b20b4c4692059038e98291268183009c0ea80390946449488c806b08ea4f548d385fd2111020e78d8083072e05a407180c11d1503fe4eb88670dd1030607f8027156e1efc3e580c1148a3f12060c1930181038e0718e8a81e74c1476e40e381fe009c23f8ab713ae219c0719125003203cc89140e381c6064e34e841f02f5038e0fb80e3031303fc55b89d710ce03e489b4169810605a20bdc1f72c361abcae841699d1605a407f8027156e275c4338469224e03fc55b89d710ce11a423a806b27aa1ab48d3813b18fa2d2c13e8b5d0d1244e20b4c027206e05a4a0f8ed282d3099c23f801901fe009c01c8ab70f7e275c42f886702d215cc1c094792c2e101c0df912682d3507c97e912081f352ac89d40f3a956449a041c3970106)) (q (ReplayFast.packedGroup 6 0x33ec03a8f31115e3dbc7ba818b044214442b9873d01621d6445588b1234a217c8d0935d0ab204042c44075878605343539611265a2dac01181ec809301940248074819f14840b089a307d9012606f842b115e033c232804d294648dcada80a1279a40a409484b3009243740e7909e809310342b98511009214f433c8880819f22bc21580df081a0f3432b838308c651bc34e85b32b8212cc25e83eb0582006c00b8b6b0ede033c086823d027637048dd8beb17da2f7c5f0868b0cb60cf45ec8f8281c30c6c456948681bf593445780dd1efe10341e68619254a542203ac06508fe22bc03a80df1ee23dbc34e801d1ee9037ea5192372b6a433c81481cf212101d6b2680dd1ee1019603a88af004e019401c87c081af18648b894f3049e0c5c05a80bb004654fa03ac075004e0254457842b01c2118c34e85b32b820fac178801b002e25ac5b589d710ce033c8dd810d08d2370409d898716a1033e0a680b5016e035c0b680b280eb0cbc03a407780ee037c01380cf1e0e56d4b2681251f49033e01380cf021612447ba81138d9e2912085cf3f235a56d4b26821b035e417a06fc0771646089c01380811fb101de03b8027207e48dc34e95c102823c1c79f81bd1eb501de1cb802700ee15e403a8131156e1efc3e58a451fb1037634e814080ef00e40138075065e04c40ef8ab70d0a1a2c3e291a1229a51bc25985430e6a56dc71591ec80eb009c6b4903f0af6408a01ac06900ee0e5c03c80750216044c792802ba68a097c9ea88ff25a611d4035809108ca0134a518b0f005600d406f80dd276210142ef93ba8227044c0d6964d2b6a051445790a08227044c8d6964d2b6a2c3c10d8129026e0f3409f8145810640aa09fc51120fe2a943a28188826f072484941139ee610341e6861302925422085c0751e4a48dc829407580ea044c08592d3095e4f5482785730a2216ec20a92b9043212cc693822726fd044e03a803902164d1425793d5049e1ab42dd90a504323c4c814407580ea044c969934527aa093c07f87c70f7e275c3d3885f10ce048ca3190de824715cc28895588227009c868933313ae219ca55914e80eb044c03a806b08ea4b4c47f841507fe04f426080ff0f7e217c08f915d21be428434e821f055a055c815411f8ae6326a07fcde712d6087c8334075804e01d48a580ff115e451a089c02700ea02449ea814d2296118c07f914708f237a464a83f70a42008c1318d8481ff009c868821f12d6275c43387c523421a74a3c8407010e04da04cc9c11e5901e61cb870c80ef01a407f81d500f235f479280770072044c82b407780ee3e140138f7308fe1a749188017244e3e0400e8f8880ef01dcae0905280ef042c1cb8077023e1a740a08098823f104c02a896b0f7e1f143e591a1015604f408f84710afa233c2698991187e005c2d6826a823f1a74a3881410966043409889e720ad043623f902d003a409a03bc10b21c6087c7248055072e25ac3df87cb015604f4010915d00ee458a010c4710afa233c2698991002e008445092ea80ef00e42bc87bb0d0a01544b587bf0f9602ac4e98399049e391c03b410b804e410203cc079021501de0b2814520520f0c0c58251231601da085c47f003206d4070c027207d01de4b587c30f5a1f1c3ff803900ee068c17a8ece80f3043403c80ff036a11fc00c839701c200e401380551aae042c4b5930505be053c3e387bf21a638ac84a902d0f4e1f2c0c5813501564d7409e83170246047c221852500364b02070c57d08ee06d401c847f0032009c02a83971aae25ac982869908561f1c3df87c513ae434c7158e251c521e9c3e591a110ce184c0c5946301564d74127813d062e03840e8909503c6145c09f83c3154a072c0eb84811281075e24490bd151e18bc1dc886283a315f42908a3128c209346cd41cb95060ee4931410d80f211fc00c8027021a072c81f410d8072072c01381132085042e089914880f311fc00c802701fe0e5c03c81d102160e5c11e80270c2605a479f8f7504420432085c02702161a340eb410b804e184c0e58f6f0d3207dc2b685730d722c04279957880f311fc00c802701fe0e5c03c8f711a1a042a03cc05501fe0e5c03c41d783963dd203cc0270afa075c2bc873d0d1a122443388650da21f2c03c80ab027a55140858f3f0c26088431b4079804e075c346857d08fe006401381d70af21cf403c87550d3231e20ebcf751a3a042a03cc579091221943e58079015907560348f9d004e06d47ca410b88260c24239857d09a650a415f85d5265a042ca3441d182d23dc20e5c699082a173c2dd81f70c0906d61cb816988e6104c61f86990b9e5914104806c81ff0e5c91b8b0f025205a40e5903f01fe414a0b4cb0f025246b410d804d281656d40e58169036a161481541c98b0a44720dac1cb01fe020c81141af8b0a42e20b4cffb01fe3fca092c0831f8503fe239804d082a1a642e78c3f00da47bc10440f39fae00647ea4089a7ca0722034ce8b011201a41cb80f301fe04940d781b502d2400c0e7c5170c3255a410e87a7087220a20b4c61920524a342de80172bc64c6c0b49026836b0f7c7f841afa36640d2092c0f301fe0f7c09281af010640820d7c61920ba41dc2a388ab234a518c1279345192a42044769084824b1a2430c80f301fe0f7c23f91bf0252049428b8083115e) (q (ReplayFast.packedGroup 6 0x6a207cce5f1cee03e475840f187920bba053c0a72a15037e1108225200100ae30c802a81831a7402c40a7a30e55a2037c41f244e15f4269942900de26e42ee85b90952140a031c68b197900767f2868b1fcd001e00e80071d0d007ea4d80ce800f00740fd8007003a404a003c01d000e07fc0d54007803a007c7c7805508e6001c0268465011e0e5c20a86630b9e22f49e68c3f098200848f785b714c605cc287868500c6406203dc5a12749018e2b993f700f6219200fc01d000e0e5c031801f01823e840108fbf1f7a1a2402684651f7615cc20a831f117a3e9c2c982b1202204e40bc80a681833ef47df839705ca086c0108fbb0ae645ac9a54063803a001c2328397003e030420a831f117a4f342c984b30042018c839910f2216032e9d287cd1106079a031c0550196018c88440cb8ae6032c8388689040d032e0b8901e81830074ada800680c70304858401fabbe001e23f801f0032001c06f803900c609048844063872e0082003c47308fe00641cb85730a22032c00380551086105433185cf00de30fc260964500f6018c4328194800f3ef438e8006819714442b9847308fe00641cb8ce31e063d4c02a871d27ee219433185cf2c8a130403dc7cb10be02b42aa824f0d05007e1cb801f00f6037c01091091f762c8c885407b87e215cc28880cb203601ec80e40cb88fe3d547a98689267e1a8c4a0401f872e118c065831f01be03c406c801e81e30e5c0108fba81bf0e5c0108f508197118c18f80cb203a3e3c06cd2531ffd032e1388f031eaa291412b86190f9a24449bd401f8042442a00ec01d003e01a2058ce5b1caa020c7324097a90e39a2024c12d0a2e0122034c0271d1900ae12b8a52803f0074034801f005601a400e809703fe007a01fce55007e396a032c8c900c9025e1cb8069003a007c74a92d3268a12bc04b824f037e3a4c44e8413034e171488688bf10da4fb204bce9527aa0f1496988c91b8204ec04b80650d12227474487450a7e221c45989c0812f0db407d818709be51ba032ce6520523a9c64580498c32088c18c84391ebd007e1cb801f02d23a52003d3f710ce275c00340359de20004753401f803e593400f83972bbe0084ada80351ce639ec7368e7d0e8a04bc34482f8806b56d4464804d08ca46b410d8233014204a40248573006a1a248148ea7039e3ada024d0271de2161475240358912070c4338593101e4d2c75b803504aa078201ac5f9204d007e1cb8035003e03747498b231cd5003630782570442062c596800d22e500d61cb801f1ca203747328689006a00847314035a7ee21943e5825728760b0a00fce53003e00d4749401f8042007a001ce550a2e000a01fc1cf1cad00d60c98e88803f007c3458e96803f03c4748857303c232f4259803f245a3a12001c5911cd100069de81430f7e220400180970b1200041a08108803b01a401a8049003a00ac0348035003a01241cb801f072e104c9d884c1034e1714a3e847500d634a42578b6b268a0b6412781bf00ca443445c88bf13ae21b49f68571188604a455b823c80cb01942b9904c80cb23fc09e93d51e4600e403b8ab7197a01943df868b10be048c8af40938d124fdc4368865117e217c08784c1023d0196433886513ae217c55b811f1efd011e194872f0125007e035809125a612bc9ea8b6b268a0f148dd824f1b8204ec00f902d204e03dc234401f96a62d4416d833306620cdc5a786d916c20ad400f823501961d4a00ec01d2c9a0e5c024801d00ca013423295b5235a48dc10d80a102523e6c3448f8b0a2e104c010869b0e8a011c8134065803a01240328415117a164c344860f235a086c31a924d1155019602a95b52c9a46b491b8233205214040089064803b01241cb80b100ca01241cb80df01b23c3434e847f00423c2c00e8f1081b3015420a802102021a74ae0810b0a02336c7a18a45010e03643e6410bab8233ac1c88f3a82033dfc52287cb10ca4a949fb40df80ca037c0808223043e40a4ae08fa8820325ac4eb886708d23e7a06fc0390c32095c92988eb044640a4ae0900080cb0194024839701630fc403d802101623c2c34493f710ce220c3b982211e0215b425988351e2102c63448a450f96219411e848880f71a243078039044e290449f80810f8e1efc4eb87430e6e22cc45f87a710ce533ca5f848927ee0e2c00983d1079e084ca5e883b10b2094c47888a70ec21724334406580920e5c0324077825a3fe2032c02100ca01da010c41508e2233c269857d187e01bc010815b27a60cfa03bc0dd00ee3f84089915e80ef4fdc43287cb148a3e6a032c0dd254a1a2c34280dd00ca086c10f90e50ada16ec0fb831f2af226e408d406592d61efc3e58a451fcd01261cb8077009201ec1e6840d00ca46b410d95b50d12183c21588af117a164ca8494d71fed019603d840d00ee0e5c024806501620f34344860f2a1222bc81382252ae63e0a058c07b00ee0e5c0248065081a0f3430786892a1222bc68380751e6a145c11e94d480f701dc1cb8065009201ec34480b0808f1a242b995f7008d02c6ada8465009a028409491ad046e086c21588af041a4dac34d407b872e22bc7b7842b0d1202c47ad87451382020c11288ab11623cc48d291a1029a01ec06b84b32572042a058c42b19f602c4085804f0b7607dc11883eb137208640c88ddc8163) (ReplayFast.packedGroup 6 0x11e00a801107be0e5c003801d081e12bc47f8047237e08cc8d9940303e640a40b58685090e21947fc8ad520a5011e0088397095e0f1416d806b16d634a400a8007003a22bc023806f081e03ac8ae4047802a00449a2824f072e12bc1e2806b16d611d400388af081e01dc233823b251a03f402393f9289a016c813902d01ee51e202dc1dd25620b04377805b04fe15cc8284077800e0e5c00a8011003a12bc457840f07b601dc11b88ff027a042440486c910ca130442f811f209901de25783c505b201ac5b588ff268a34a41ef9029064e4cb403b827d04f20b6420f87110792182c379858a80ef077419992b105824fe437a841f0a1901be11d806d8d3a520a00ec011072e1c3400a8011000e103c1e5839707be22bc0369403003901b61cb8007002222bc20783cb2a4a409c8278689067651ea00ed5250796413c2cd92c920c500460088007072e0074037847f004e195c079801900da4f947f0406d88fe0064013865701e6173c34c84731a72103c1e5947910ce4dec036860d041101be00e8011002a001c23f8019079601bc0399403049501be0378027007a103c03d8fd300ee3eb203dc699081e107c5d8868d1f3d01de2cf883080df009c635401d8022001c00e8027072e11fc00c807b207d00760088007002a015401e840f003a009c03b806f200a0e5c03dc5cf08e61a6420f8177187e054c387952f00d901de013807727ca401203bc03d081e167c40a94b3175e1a3411b82a5205900761199403175e0f8c2c9869903ee20249da82910fee093c5bd86312671004600a8007002200747ce80770476119c01e840f251a04a40998f990ae620c42c980291f1501de1e58f9909863e6a00ec01d1f3900a61e593af10ce220c28b911b26010076013801d0b7a005cab5401d881e00f4013801d090e026c43485931f2a00a43d692270466487200ec689003900a67c692c91f35004600a8007081e00a403f8077002235f403d928d0266026203dce4722ba06648714011802201de20791b300e6413403d8ff8802301dc0088055007a103c1e58db921ba36ec41880ad26b24f74a84407f80fe35f4040840f00e60266827807b1ff50206037807f007a103c86f8dbf089101be01e840f0b3e20544188baf046e1de2014c397005201bc013840f010216f400b922720810206013914b0afa107c8b18579175900a61cb806f010246cc0144081872e01bc03b808100234a3407e8133200200447f54081804e433c04c868b21c900a6013903f00520262037c02700fe020405f8233119a11148208d8103ee01ba05fc02721a21ddc04c408180fe00f420783db0b3e20549cd8849175e039c4348237275e15c46ac8145054101fe01e840f0796183c344947b1b8a4d6404d94a510ce21b429786d1117e5544a6791aa80ef01542af406f869e01ba00ac007081e0e5c00a80770e1a0b1a03bc007002a01dc97e92f1004e11fc00c840f1ede1444a3c886703f23dc203bc015000e01dc013803d081e0e5c03f8f0719f233d47b79479033209ca03fc5cf08e61a641e58089083e054c61f806d041208f430689ad275e1c3c433817701b501de013801527ca3c7200ac0150102001c1cb80d100ee01fc013840f0d5a02fc868821f272e275c43388af28f2451a05fc6ad25a64f540df88ff01fe349c09e87c70f7e275c3d387eb10ce51e481380bf214101fe34e840f004e0f6c23f86ad021622bc02c810f029a044c11c83c3026a1a9c14b818301ce076c2b894fd00fd044e178903d0ae605d2087c027041a043c0969094821f0f2c92e410b8d3a1ab41ed847f25a64f5425781bf00b2202410d81750ae6409c85180a721c101de20783cb00ee009c8a592d327aa4574852811728f101de013840f00ee386c457914528f2219c4eb87e11bce04c48488075205101de20792d327aa042443389d700ee1f82084d4790636457a068c007002a009c20780d11ee64b4c7c080eb8ae61444a3c886510be5442068c015000e020406886ad000e009c20783db08fe0e5c34e88af00b23dd42579345083e20241008711049e086c30589511e9103462078f85004e3dc496995eb1efd0056003840f058e3c94003840f002a0b1c0138f070e2e1a2c7ba4015800e103c1638081002a001a061c23503ee123c913401587b611fc08480151e1a1a7402c8f10802b015420783cb002a1a2c7c180ad8a2251e40be8864802b015401e840f0796121ca59935903a603bca52886710ca12dc25a82ff0f96063454c80ad002a0e64068825901d61f7c8f980c306023412084cefd01321a2c7934099807a103c9ac80ef0966039c4734081800e020400580271e3902060848007072e020404c800b0c2601ac20783cb244e3e0498194788133002c01e840f07961a24a3d94b310ce164c368859b27aa12bc10c80988103001c005810901023c3c96b8d131a1e065c01e840f04e6121a040c007001600f4084840f0c1e1a24a3d94b310ce219443485930da21eb4040921d02150206344860f043608c404093290c6d042e1e5922715ba3c82084c0070016103c08480271ee64b2479f4109800e0424005803d081e042c7a3859f106254d2085c3cb2592166c9ea8f288213001c005840f0212343c6898f0f068e3d1a084c03d081e0f2c964860f0d1251ec7808cd519b252cc9ac886723561b44a75410186a6)))) (q (q (ReplayFast.packedGroup 6 0x11e00090d480830004857403f8002401a01ec0011e8100ce00090d8806300046da402f80023d3a014c00119fd009e0008f96803b15f49b2401ba34a4b7a00ac3af1e31000623f800100230234022400786321fca001c56d152e47aa000c001002201a2000c001002a004400383970006502c00b801d080e242411b8139014a110c21f940b002e006c1e1802927aa07b4a038027024100a6a058017003a101c07e93d11d2622744648e9507964cfa00ed40b002e08dc09c80a5087e0a74221801b01fa00749ea81ed280e048407183c3004f0a7420f81ef08020ffc14685d3059629ca00ece93004e027c74a4003802a00440038397003a022401483cb0062399c732802f0c1e1a2435c80028063002c74940298f4a00ca00ec0150022001c00e93e5283e11fc00c83cb000600a472a8e511cca184c96a8053240d00a600c8003283e01040058e7d1d4e0e1c16f401d802a004400383cb005200c400e8407007e00f472a8e511cce399428b82570c1e50a43449110807f000c01e8e551ca2399c73282570d1202ba01ec00b1d4e574c77b4031a5a623fc001813d1d26002c0498e66805300540088007079600c401980c31d72395c74c8117005100c600080150022001c1cb81bf0062101c01994290b8a3a541e5803d1caa3944734851704ae18643458ae0807b010c14c8e6d1d0204b4024401d87960b1c00e8e670b363992019c3db08fe1a7402c8e9680630b1c72940039cc6002c778400180223a240018001002a00440038033006201cc7498e910a223a14115859f0e8a0f2c01ac613154a358a019c003006604cc0a88a23173a006c05089a30afa3c62019c001002200c674980831d05009e1e5859b1d05000e00080150022001c1cb8031000600cc01a8e630ae6144473283cb004e4cfc72f80891ccd00d6020800b1de215cc28881b91df100ce23f80cf006600be013802e8067002c16387a5006500c66148e5a8007001c008801500020e5c00180310162002c64f80351cf900c600880010162001c008801500020e5c001800b00621c3477b40318022001c00a800b00c9000e23f88af007a0ecc09d8dc10eaa2d840018745006100f616380b080633bdc9f280328007000c00580e91df1000600a8011000e000401e8e8907b64a3409991b308fe006431480ed08fe0304018403d8002004474480150022001c2de8017251a04cc8d9847f003200f4203840927a23b9475081cf1d6100f69468133236611fc00c862901da00c418d886515aa3a0a018ceab039e3aea000c47f002a004400383db007e011c01f801500ba11fc0038011002a0e5c000803f008200640188ef30ae614440dc8efa806300f423f8409006201041e595a310c239ea018c04100320f2c9ea80311d9a2184772403f8002001c1cb8011002a00f4067805a8003001c23f83970022005400c803f0002396c7338e551cc604bc0f280968003322c01e80630002409c74e82a71ce5000623f8019007a322c031806f1d523bcc0008e7e80df00f4645806307b623242c881031d020004755406391921024203847f00320f2c0318ed1204e3b342b9942d0c324dec44640638082102423f801900f63aa477285fd268900fe003847f072e004400a803d00320f6c0318e67238a030c01f40638022322c031857d027640b42bc8b5880c711fc00880191d2a00446458007008201dc024c57900c500f601e83b31ca611fc00c8e951d120f2c4308e90807b0124067803c809311fc00c806f0092396c7338e551cc604bc0708e68809301bc024902708fe006476883cb0c325424342810c809301bc23f801900923bcc11194b51df5012602083cb00922184752407b9192164403b406f88fe00640378e5b1cce39540978517284639a203bc0491d5501be45782c6808f1a74023405d8d3a043202dc47f0032016c01387a51dc9016e20380270f4a1a740bd80f8808f0164734403d804e0b1c017c7a51cbd00a62348eba803b0b1c72a40159d0e00460088007007a103c23f801500fa406c38e84870136167c7c78d511a9a09ca00ac01d002a004400380291f1e00bc7f68133252240646a88d4d03323ffa017c301203100a623f8019004e538c80a401580223c5c008847f203e00741ca800700524ebc00a803d081e0f6c1e5847f02ea4ebc433886510d2275c24c87cb0f5a1f841f18531105618b40c78dd91baa473c9b14029800e103c013801108fe407c00e8395007a0f6c1e5801900b20174342817526b206049d79307197a086c25b84b52022219c4328129025a14e4298945f0f9620ac023802f083e3edc6e78028805f161c3148bb7176a1bec38d87490d62216441b889b268e16945ca81a1005e2e2a023c47f0032011c87f960321f5011e342847f00320e5405186c8805303bc06981d2803b009c2be8011203e001c2078579175a107c80a4015a9c2219a008c011000e00f420783cb08fe009c00e801500322a34a0f8aad1c2e386409e805325fa45142b9851128f2219c432886909320674415885f0f5a0f8430d8557273212dc25a885d01aa21f42644015872e001c00a8011003a22bc20783df008e00a402d91b300dd00a6013914b228e119c11d928d025200a2037c027081e016c233823b251a03f40948029211e409c0e790cc8053009c01e840f0ae620c42c980291fe5016e01395eb2289) (q (ReplayFast.packedGroup 6 0xcab69563221e442487e8685203e14441e6802a8107513c016405f88c20294094813900bd01ce588875116150106027804080e30214016404faada00b6016804f0181006e307807080271d1411289c102da22ac009801a80571864a9d802a809f013c057808901160f2c03993e7251a044c0998082811705bc039c07301d50226039803f236603aa039c073007e00340458089009e051418e408b8a220342041c00d0246059a039d4030226020c05780730135022602e83cb01a50176b2695b502260156041809a80430f2c59a808e801b0174057800d000615f402a805d01350036044805d0afa145c0108113027203f41e19403030603ac006803e8043145c044802100ba0f2c045808301d5023e11594ec811746cc0b3803e81130174027405582a204cc511805507563c6202ec7b1005a55b478b4041805a3c5a010c08b2bf2022c04780a100061194010964d119a56d48d6811304361d14067860f02c210ac45e8593028218e2010c4910082041c010805c808302840448b6f00810286047923b01d5023e01680c08117034c045802d08c20332045c0d308624eac069405582664db41bc402d811605ec016848d015e05ec01680550136030c045808f01521e940329253072600fcae080d280ab05ec02a80c2811702f480d80bd2ada03aa044c00301cd013e00180ce805b013c01680bd0111013e01680ab011e022c21280d9005a013c045c08b019602ac04780a12031032e045802d01523192045c0cb1fe202ac0479251023a04840459012824302ac0479253200504761119020819702ac02ac039011e493c157402d81a202ac02a808f01520e5c05f875904ae18649298b230fa600fc0758685005902ae05580c2817b2c8c04740abaada3a1a050c61902862912047c00300ef033cab6901c80e31a1c52940618d3a0164051405fac1e409a027c69f1591012606780458aba0192017c12d013500160028b2c8023024405e4009859203ca001c061000616040ba4003803203ac001811301060122001c02f008a012400193e50a2e04b4092805f00c9000e0548061008a0044027857d08ee10ac9f2856d0b760fac223844312c201c414481e9000607143b1856509c6138430385d10012146417740498156026a022c0ab005e018402280d102e6030a017c049005e023c03084650c4e10ac9e688bd097612f42d4812080930474017806108ca0134055842b07d212cc03b804901960282017c02f023b0184208811d0afa1a64389955b018100d61108034823b018405580190856048c060804d281646b445e81130436164c3a28755129600d2055c0af00c202ac23b857d02a214849b3815f02c6259c2b584cd0ec6041c215869914ae04740e6961c823b041c34c81ef14ae55c2055c061085600640758061020e05a40308171023a01140618055024a089c52087c70f7e1e9c3e580ab027a019430983cd11da011c0c58aa50f3e175c9ae411d80c2013c08386990ada16ec0fb8a97100a12f41f586050c1647ac29191ef087e174438884f909c204d43578389275a23140b58325023a039457d416b8a461a64472816b2a9104d609a83c304620c8c636838482fb184c976417180c256d4060416d8c264b920b1c52102c5050e3ea814282d739040b641618106024a0a1c3cb15d90186030869300310186030810b81a655b480940cdaada3d2a02fc3cd00bd0226ab6901a80c356940758161011205f403080cd0181018602a80af27ca0194205810b01620f2c0a18061030d05860c0808882bf057ca3041438afa1a6423b823303ee23348df8809052205ac22194611c810226ad28089019b002c057408981a20304057817d00aa018404d814301120f2c0b0808302e200fa044c5110216101c205806522de033426080bf111a15d42ab406182160224030807300ca044c01f818988160a92066c0b107960334a96809a830f026c0b0803e82fb56940be41818d2e325a0bec0c302f70214008417988c210620bbc2271839018609983970d3208dc1e181b3052e029421f8443088a501c9c681ee808b0184022417588ba109a024c045009105ce04d93a513b61f320b8d4030225003609e800c82df02bc91b80d282db15240cf416184420b120a9c2dd02a503369f280cc8087010cab3407599a201d2028c54500a1031e28e80c682b70b64155413f827e19ca0abc42b06cd054e16a83c8829f0a8c0b741498a4a127a0a2c8172919050645591a5291904fe22f8018800300040dd413780020df2092c0010551048e000821082430004101411f80024c6208dc00122ad045e0008e3482270004812410f80023dea086c0011ef1042e0008d6c821300047be41038002390a07fc0011c7503e60008e3081ef000486b40f3800244fa077c00122a103b6000915881d7000482340e9800243c2073c001220d038e0008f7681c300048aa40db800244a206ac001225d034e000903081a3000482240cf80024122061c0011d1d03060008f1e817f000482540b1800235c2057c001202d02b60009152814700048ad40a18002440a04fc0012105026e0008ff48133000484c40978002426a049c00120c10206000909680ff000484e407b8002423203bc00120d901be000914080d3000489e4065800240ea031c0012195017600090f880b7000470740538002450a024c0011d81) (ReplayFast.packedGroup 6 0x30400680190442006c00186850016048c007809f0796167c0be400f80b6012c0018685072e003c08982370272502c0528017087e2ab45b5815b234e093c6219463004e0aec40785c51172034405f93c5019d003e097800e8037016c342800b161e46b4b268129043609f40899345008601ea00cc0c100060034342800b011a02ac1e686130442008c00f964d0036044c00c874502460072011c03b143d007e342800b01b6027c28d802301a9006e587964d0252003c0894019a472027a008c0130182002ca01811300aa03aa007c225008500361cb80c1001a02c402d88cd087e056c11992bb17320b6c1e28010801b016c00980c100060e5c005800f2816044c00c801b0102024c288870d012e003402e809e803b164c01a401b80260304007940b02260064001800b00362c3c8d681290436048c3a2861306321fcc45a88890c7207c42a0401b80260304007940b02260064069805b02261d1430980df00be0ab4455808f007d006602d83970016026407b870d039e046a007c003009a003c1e1823705260a5c07581db049e00fc0d280d2801f03ac0078113009a0234055803f01a60624032400f80b64d1412788ff027a044c02680370016037c068809b0c260c6428d82151022204c3fe87ef022a0464007803f01a626342cf810080270114060400b80b655b41cb800307be0534386800b002601d4025802901f203fc0188619043e035c1e685111629004eab680bf00b6007400d956d0226002c1cb814d2c22000c009932d04c602ec0208018803b016cab683df026e044c00583970e1a000c084810f007a038c3a0801d021a521c343860f045624a200ec05b00060f7cab680e3005204241cb870d029a58449ea869d00b201442d9946f010e10acadb84f30192180200dc05b2ada044c1cb870d27aa000c04680ab0072006c051805300e60f34430401b80b6053400d81850ae2006602d956d0006002c08983df026e0e5c386814d011a02ac3a0805b0072044c08f8019013a10dc28887c70f7e009405687a701ad006e02d956d0006002c0898013072e0534b0883c5077a0bbc5cc8067018a10fc225844d016a049c141827b24b6047c32881c11701004e07c81650061002e02d86ad2ada0e5c38683df0006053404680ab00161a1400e824f289a09f41418013029201d435987010052040c08b874b02ed004e08981370036043407185110025006e0898039023e02743e387c51166468400d80ed290e03ba00ec05b00161a140fb86ad2ada0e5c38683df27aa000c04680ab1276044c09b80c10072047c04e87c70f9222cc00d80ef0a22002408d401b8e8a472a005c05b03ee002c13183bd0529002e02d81f72a4e1ab40a696112ada0e5c38680030ede002c4048291049e007417787070096040c08b80f9003603fa00ec05b049e55b41ef81370d5a0e5c386808d0156031400e80b3062e030401c811f013a1f1c3d382150c26186408d400b80b607dc1cb870d029a58449ea800b00ce03d406280b501ca09ec0aa818509ca0762005c05b2ada07dca9381130d5a1d541cb870d07be0534b088003011a02ac00581b7003e0f14177804b005203e407f83cd0295007e02780f08017016c001956d072e1c343b786ad03ee549c3aa83df029a5844402801f05de10ac1e287110362002c06a401b8eb21a1c00d8c0718e622e42a8819a804f01bc029806901e6018c00d88c128c5002eab680ed00160422012c047058600ca008c05b119a08cc21f92bb0021007e0888cb6803b016c033815d016d0066098803914cd0056048805a8023315c14b40058a2218640028860800700540088002802b55b4013801185a6007c64a857f0022056400c80150039008e39e816c803f0b4c05740198022056423c89972ca900461cb857d003e1d8c0ac954500324c6c0638010803f0564aa28019263647fc28f851d002300440124019a5fa007c00c8048803f007c221857f0d2e26f200fd31b004605642b7807d0afe237c015801f072e02e407d817f030a0f0409d407d827e4bf4024402f805e0302008c067002e008c0ac857d2a8a11e407d807d072e004203ec57d0ece0afc78c84ed24690096012801714ae47bc549815680e72d1c070407188de116202fc43f07be01540898139014a08dc024c07d01d1010605f80490aea017c237956d0081017e2ba80d1009311e4235802680870c640214045a36601cc00c8071019e026c01f821d008a01c410e8019019e01cc04d956910261fbc02494e300bd0126039809b00e20c6402f8019251a04a4024882d15d101ce1ef805e80e3513c9f3811280bf513c013405b804e55b4001404f8e021c0c0d88102809734a402d40438c26270428b95fa8007000c7c7404180063eea016c8610225009e0018026803b11bc0ac81c70afe4eac64a899723ae09bca8d84ed003900ae23784610925008620d8a8a801b183c3a28020800701c4001804f00820034761808300563b12001c083010a00b4ab68041203e1cf423095630d0a05e400680030056442c87d825700be145c83793730266013402580a521e642c410d840b0085017e1e695e502da004c440821b00bd00ae016956d0006184c020901f0e7a1604ab1868502f20034288802b21fe0f34476816d1102086c112805e8057407c2ba85110e7a1d64039802a810b01040168179001a))) (q (ReplayFast.packedGroup 4 0x4d14127800d0012003c0088093025a0012008c05b000e4d14127808d0156003401c80950016518c3d387c7005e50e2007c619011a02ac00680390016026407b812d043e2b32004c05b002a00041cb8007095e0f140358b6b08ea056c47f8d2903e608640a78152800b0234055800d0072089ca1c87c70f7e1e9c3f592da8003016c08980cf000e4d141278003001a02540058001011a02ac0068039001618641118f13013a02043e380050f4e40ca003c013000e016c356803e800f005c0098011001e00340058099023603dc28d81f72a4e044c08f86190256001c004401780260044007800d00161a1434e8099023603cc07b80ed0a3607dc30c800924e222e4529824f1276044c08f812b000d004e007801100ca0f3400980cf011a02ac00680390016006400b80988033003410f800f002201941e68013019e146c00c808d0156003401c95430011006604680ab001a00e400bc0dd0059004e00880030026018408d40138022000c005801301321a7402c807e80270234055806500ae0f34008800f001a146c00980a70225004e04680ab001a00e410f818b002600243e488170f52027408294f28027003434e814716f1004600883cd00c90046007800b0136003404680ab007208ba007c00301a10036ab6801301d6004401f80130022) (q (ReplayFast.packedGroup 2 0x42006d193289a0032002c10b000a0042000c0010042016a009c0012031004600080ae801f000480a400d8176016a005c46f00b50026035805a800f000480f400580e2016a000d56d00b601e402d800700d62dac6948397000212bc1e282db000a08e4036400580b6033c30c800b0006001c09188ff027a) (ReplayFast.packedGroup 1 0x40bd80aa8003000c004801128860002001c0070006005403b40038006004c002800f0816004400586570eb20034b294015ab4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36172 : (runProg 6 (evenMask 217) (s36172,get4 s36172 0) p36172).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5951 := (m.poolC false [63] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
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
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h24 h38 h39 h46 h52 h72 h74 h80 h85 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s36172 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,(R (R Z7204 u10 10) u74 74),(R u1 Z3 1)⟩,⟨(R u116 Z1033 116),Z4328,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1814,Z5216,Z1814,Z1814⟩,⟨(R u116 Z2694 116),Z6562,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z167 u8 8),Z3742,Z7353,(R Z167 u8 8)⟩,⟨Z1234,Z4514,Z1234,Z1234⟩,⟨Z2028,Z5859,Z2028,Z2028⟩,⟨Z2857,(R Z6747 u128 128),Z2857,Z2857⟩⟩,⟨⟨Z621,(R (R Z3983 u8 8) u72 72),(R (R Z7659 u24 24) u128 128),Z621⟩,⟨(R u27 Z1403 27),Z4659,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2269 108),Z6081,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6887,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 Z826 80),Z4132,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1548,(R (R Z4811 u8 8) u72 72),Z1548,Z1548⟩,⟨(R u108 (R u80 Z2479 80) 108),(R (R Z6228 u10 10) u74 74),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3272,Z7029,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3568,(R (R Z7238 u10 10) u74 74),(R u65 Z24 65)⟩,⟨(R u21 Z1102 21),Z4364,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u108 Z1853 108),Z5452,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u101 Z2732 101),Z6595,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z295 u72 72),Z3784,Z7390,(R Z295 u72 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4546,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u57 Z2076 57),(R (R Z5964 u10 10) u74 74),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u116 Z2904 116),Z6770,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z666,(R (R Z4007 u8 8) u72 72),Z7736,Z666⟩,⟨Z1476,Z4688,Z1476,Z1476⟩,⟨(R u101 Z2317 101),(R (R Z6102 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3132 121),(R (R Z6912 u10 10) u74 74),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z901,Z4184,Z901,Z901⟩,⟨(R u91 Z1584 91),(R (R Z4852 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2561,(R Z6355 u24 24),Z2561,Z2561⟩,⟨Z3319,(R Z7056 u24 24),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,(R (R Z7263 u10 10) u74 74),(R u1 Z42 1)⟩,⟨Z1140,Z4414,Z1140,Z1140⟩,⟨(R u101 Z1890 101),Z5507,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2791,(R Z6627 u128 128),Z2791,Z2791⟩⟩,⟨⟨(R u1 Z424 1),Z3825,Z7523,(R u1 Z424 1)⟩,⟨(R Z1358 u74 74),Z4588,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2170,Z6024,Z2170,Z2170⟩,⟨(R u121 Z2939 121),(R Z6821 u24 24),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z738,(R (R Z4035 u8 8) u72 72),Z7774,Z738⟩,⟨Z1509,Z4728,Z1509,Z1509⟩,⟨(R u46 (R Z2354 u38 38) 46),(R (R Z6171 u10 10) u74 74),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨(R u46 Z3174 46),Z6951,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z933,Z4234,Z933,Z933⟩,⟨(R u80 Z1644 80),(R (R Z4888 u8 8) u72 72),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2586,(R Z6397 u128 128),Z2586,Z2586⟩,⟨Z3373,Z7118,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3668,Z7312,(R u65 Z116 65)⟩,⟨Z1181,Z4464,Z1181,Z1181⟩,⟨(R u101 Z1935 101),Z5748,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2813,Z6723,Z2813,Z2813⟩⟩,⟨⟨(R u91 Z555 91),Z3862,(R Z7560 u128 128),(R u91 Z555 91)⟩,⟨(R u91 Z1384 91),Z4622,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2252 108),(R Z6055 u24 24),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2956 57),Z6851,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z765,Z4086,(R Z7848 u128 128),Z765⟩,⟨Z1529,(R (R Z4766 u8 8) u72 72),Z1529,Z1529⟩,⟨Z2424,(R (R Z6196 u10 10) u74 74),Z2424,Z2424⟩,⟨Z3234,Z6992,Z3234,Z3234⟩⟩,⟨⟨(R (R Z1011 u24 24) u52 52),Z4288,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨(R Z1734 u38 38),Z5128,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2677 116),Z6497,(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3433,Z7164,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3514,(R (R Z7210 u10 10) u74 74),(R u1 Z9 1)⟩,⟨(R u21 Z1044 21),Z4340,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1819,Z5402,Z1819,Z1819⟩,⟨(R u116 Z2698 116),Z6569,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z191,Z3749,Z7360,Z191⟩,⟨Z1242,Z4520,Z1242,Z1242⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),Z5872,(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,⟨Z2862,(R (R Z6753 u10 10) u74 74),Z2862,Z2862⟩⟩,⟨⟨Z630,(R (R Z3990 u8 8) u72 72),(R Z7679 u24 24),Z630⟩,⟨(R u91 Z1424 91),Z4666,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2273 108),Z6089,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3052,Z6893,Z3052,Z3052⟩⟩,⟨⟨Z830,Z4152,Z830,Z830⟩,⟨Z1553,(R (R Z4827 u8 8) u72 72),Z1553,Z1553⟩,⟨(R u57 Z2499 57),Z6238,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3276,(R Z7036 u128 128),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3575,(R (R Z7245 u10 10) u74 74),(R u65 Z28 65)⟩,⟨Z1112,Z4370,Z1112,Z1112⟩,⟨Z1857,Z5463,Z1857,Z1857⟩,⟨Z2753,(R Z6599 u128 128),Z2753,Z2753⟩⟩,⟨⟨Z300,Z3792,(R Z7501 u24 24),Z300⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4556,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2096 121),Z5986,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2920 57),Z6777,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z671,(R (R Z4014 u8 8) u72 72),Z7743,Z671⟩,⟨(R Z1495 u85 85),Z4704,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u46 Z2330 46),(R Z6121 u24 24),(R u46 Z2330 46),(R u46 Z2330 46)⟩,⟨(R u121 Z3142 121),Z6918,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z908,Z4194,Z908,Z908⟩,⟨(R u91 Z1591 91),(R (R Z4858 u8 8) u72 72),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2570 116),Z6362,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3327,Z7084,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R (R Z7270 u10 10) u74 74),(R u65 Z65 65)⟩,⟨(R Z1144 u85 85),Z4428,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1894 101),Z5540,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2799,Z6704,Z2799,Z2799⟩⟩,⟨⟨(R u65 Z450 65),Z3832,(R Z7530 u128 128),(R u65 Z450 65)⟩,⟨(R u27 Z1367 27),Z4598,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R Z2194 u44 44),Z6030,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2943 121),(R (R Z6828 u24 24) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4042 u8 8) u72 72),(R Z7790 u128 128),(R Z747 u16 16)⟩,⟨Z1513,(R (R Z4744 u8 8) u72 72),Z1513,Z1513⟩,⟨Z2385,(R (R Z6179 u10 10) u74 74),Z2385,Z2385⟩,⟨Z3202,(R Z6958 u128 128),Z3202,Z3202⟩⟩,⟨⟨(R u27 Z941 27),Z4250,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1659,(R (R Z4899 u8 8) u72 72),Z1659,Z1659⟩,⟨(R Z2618 u52 52),(R Z6454 u24 24),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3380,Z7132,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3691,(R Z7333 u24 24),(R u65 Z126 65)⟩,⟨Z1193,Z4476,Z1193,Z1193⟩,⟨(R u101 Z1985 101),Z5752,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R Z2827 u39 39),(R Z6730 u128 128),(R Z2827 u39 39),(R Z2827 u39 39)⟩⟩,⟨⟨(R (R (R Z587 u10 10) u16 16) u44 44),Z3868,(R Z7633 u24 24),(R (R (R Z587 u10 10) u16 16) u44 44)⟩,⟨(R u91 Z1389 91),Z4634,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2256 108),Z6059,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2976 121),Z6858,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u80 Z804 80),Z4100,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1536,(R (R Z4784 u8 8) u72 72),Z1536,Z1536⟩,⟨Z2431,(R (R Z6200 u10 10) u74 74),Z2431,Z2431⟩,⟨(R Z3258 u128 128),Z6999,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1018,Z4298,Z1018,Z1018⟩,⟨Z1760,Z5145,Z1760,Z1760⟩,⟨(R u116 Z2681 116),Z6525,(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3439,(R Z7172 u128 128),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3521,(R (R (R Z7227 u10 10) u24 24) u74 74),(R u1 Z16 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4348,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1845,Z5430,Z1845,Z1845⟩,⟨(R u37 Z2708 37),Z6582,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3756,Z7367,(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1250 u72 72),Z4528,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2060 u72 72),Z5898,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R u116 Z2886 116),(R (R Z6759 u10 10) u74 74),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z3995 u8 8) u72 72),(R (R Z7686 u24 24) u128 128),(R Z639 u5 5)⟩,⟨(R u91 Z1428 91),Z4671,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6094,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z6900 u128 128),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u65 Z859 65),Z4162,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1560 27),(R (R Z4836 u8 8) u72 72),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2537,Z6254,Z2537,Z2537⟩,⟨Z3280,(R (R Z7042 u10 10) u74 74),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R (R Z7249 u10 10) u74 74),(R u65 Z32 65)⟩,⟨Z1132,Z4394,Z1132,Z1132⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5491,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2766,Z6612,Z2766,Z2766⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3814,(R Z7507 u24 24),(R (R Z326 u5 5) u39 39)⟩,⟨(R Z1331 u10 10),Z4568,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2112,Z5994,Z2112,Z2112⟩,⟨(R u57 Z2929 57),Z6797,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u46 Z691 46),(R (R Z4022 u8 8) u72 72),Z7760,(R u46 Z691 46)⟩,⟨Z1501,Z4714,Z1501,Z1501⟩,⟨(R u46 Z2336 46),Z6132,(R u46 Z2336 46),(R u46 Z2336 46)⟩,⟨(R u121 Z3150 121),Z6923,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z924,Z4206,Z924,Z924⟩,⟨(R u91 Z1598 91),(R (R Z4864 u8 8) u72 72),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2578 116),Z6369,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3337,Z7092,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3642,(R (R (R Z7286 u10 10) u74 74) u128 128),(R Z87 u74 74)⟩,⟨(R u21 Z1160 21),Z4444,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1898 101),Z5649,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2803,Z6713,Z2803,Z2803⟩⟩,⟨⟨(R u27 Z518 27),Z3839,Z7537,(R u27 Z518 27)⟩,⟨(R u27 Z1376 27),Z4606,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 Z2200 108),Z6038,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 Z2948 57),Z6837,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 Z754 80),(R (R Z4047 u8 8) u72 72),Z7809,(R u80 Z754 80)⟩,⟨Z1518,(R (R Z4756 u8 8) u72 72),Z1518,Z1518⟩,⟨Z2395,(R (R (R Z6187 u10 10) u24 24) u74 74),Z2395,Z2395⟩,⟨(R (R Z3208 u110 110) u128 128),(R Z6977 u24 24),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R u91 Z973 91),Z4258,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z4922,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2627 116),(R Z6462 u24 24),(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3386,Z7137,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z139,Z3708,(R Z7340 u24 24),Z139⟩,⟨(R Z1197 u85 85),Z4492,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1995 101),Z5785,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2837,(R Z6736 u24 24),Z2837,Z2837⟩⟩,⟨⟨(R (R (R Z591 u10 10) u16 16) u44 44),Z3883,(R Z7644 u24 24),(R (R (R Z591 u10 10) u16 16) u44 44)⟩,⟨(R u27 Z1395 27),Z4644,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2260 108),Z6063,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2980 121),Z6875,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 Z810 80),Z4110,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1540,(R (R Z4800 u8 8) u72 72),Z1540,Z1540⟩,⟨Z2435,(R (R Z6204 u10 10) u74 74),Z2435,Z2435⟩,⟨Z3263,Z7006,Z3263,Z3263⟩⟩,⟨⟨(R u116 Z1025 116),Z4310,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1765,Z5175,Z1765,Z1765⟩,⟨(R u116 Z2685 116),Z6535,(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3447,(R (R Z7178 u10 10) u74 74),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3539,(R (R (R Z7233 u10 10) u24 24) u74 74),(R u65 Z20 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4356,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u108 Z1849 108),Z5440,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6591,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3776,Z7374,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1254,Z4538,Z1254,Z1254⟩,⟨Z2064,Z5954,Z2064,Z2064⟩,⟨(R u116 Z2892 116),Z6765,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4000 u8 8) u72 72),Z7695,(R Z644 u5 5)⟩,⟨(R u21 Z1455 21),Z4678,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u37 Z2290 37),(R Z6098 u128 128),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3112 57),(R (R Z6906 u10 10) u74 74),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z887,Z4174,Z887,Z887⟩,⟨(R u27 Z1570 27),(R (R Z4843 u8 8) u72 72),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2551,Z6286,Z2551,Z2551⟩,⟨Z3284,(R (R Z7048 u10 10) u74 74),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3603,(R (R (R Z7256 u10 10) u74 74) u128 128),(R u1 Z36 1)⟩,⟨Z1136,Z4406,Z1136,Z1136⟩,⟨(R u37 Z1883 37),Z5503,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2778 u38 38),Z6623,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z349 u72 72),Z3820,Z7513,(R Z349 u72 72)⟩,⟨(R Z1354 u74 74),Z4580,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R (R Z2141 u10 10) u44 44),Z6010,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2933 121),Z6804,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4028 u8 8) u72 72),(R Z7767 u128 128),(R u80 Z711 80)⟩,⟨Z1505,Z4720,Z1505,Z1505⟩,⟨(R u46 Z2348 46),Z6160,(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨Z3167,(R Z6947 u24 24),Z3167,Z3167⟩⟩,⟨⟨Z929,Z4222,Z929,Z929⟩,⟨(R (R Z1631 u16 16) u24 24),(R (R Z4869 u8 8) u72 72),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u116 Z2582 116),Z6389,(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3352,(R Z7110 u24 24),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3661,(R Z7308 u24 24),(R u1 Z101 1)⟩,⟨Z1167,Z4456,Z1167,Z1167⟩,⟨(R u101 Z1903 101),Z5734,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2807,(R Z6719 u24 24),Z2807,Z2807⟩⟩,⟨⟨(R u27 Z528 27),Z3858,Z7544,(R u27 Z528 27)⟩,⟨(R u91 Z1380 91),Z4614,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2209,Z6047,Z2209,Z2209⟩,⟨(R u57 Z2952 57),Z6845,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u80 Z759 80),Z4066,(R Z7816 u128 128),(R u80 Z759 80)⟩,⟨Z1525,(R (R Z4761 u8 8) u72 72),Z1525,Z1525⟩,⟨(R Z2406 u39 39),(R (R Z6192 u10 10) u74 74),(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3219,Z6982,Z3219,Z3219⟩⟩,⟨⟨Z985,Z4276,Z985,Z985⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5089,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2646,(R Z6483 u24 24),Z2646,Z2646⟩,⟨Z3403,(R Z7144 u128 128),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3719,Z7344,(R Z163 u8 8)⟩,⟨Z1228,Z4506,Z1228,Z1228⟩,⟨(R u101 Z1999 101),Z5848,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2853,Z6740,Z2853,Z2853⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R (R Z3976 u8 8) u72 72),(R Z7652 u24 24),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u27 Z1399 27),Z4652,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2265 108),Z6067,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6882 u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u80 Z819 80),Z4118,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1544,(R (R Z4806 u8 8) u72 72),Z1544,Z1544⟩,⟨(R u46 Z2449 46),(R (R Z6223 u10 10) u74 74),(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨Z3268,Z7013,Z3268,Z3268⟩⟩,⟨⟨Z1029,Z4320,Z1029,Z1029⟩,⟨(R Z1788 u39 39),Z5189,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u116 Z2690 116),Z6552,(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3488,(R (R Z7185 u10 10) u74 74),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3508,(R (R Z7205 u10 10) u74 74),(R u1 Z5 1)⟩,⟨(R u116 Z1034 116),Z4332,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1815,Z5217,Z1815,Z1815⟩,⟨(R u116 Z2695 116),Z6563,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R Z188 u72 72),Z3743,Z7354,(R Z188 u72 72)⟩,⟨Z1236,Z4515,Z1236,Z1236⟩,⟨(R (R Z2032 u38 38) u39 39),Z5869,(R (R Z2032 u38 38) u39 39),(R (R Z2032 u38 38) u39 39)⟩,⟨Z2858,(R (R Z6748 u10 10) u74 74),Z2858,Z2858⟩⟩,⟨⟨Z622,(R (R Z3984 u8 8) u72 72),(R Z7662 u24 24),Z622⟩,⟨(R u27 Z1404 27),Z4660,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2270 108),Z6082,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6889 u24 24),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4134,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1549,(R (R Z4812 u8 8) u72 72),Z1549,Z1549⟩,⟨Z2488,(R (R (R Z6230 u10 10) u74 74) u128 128),Z2488,Z2488⟩,⟨Z3273,(R Z7030 u128 128),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3569,(R (R Z7239 u10 10) u74 74),(R u65 Z25 65)⟩,⟨(R u21 Z1103 21),Z4366,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u116 Z1854 116),Z5460,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u101 Z2734 101),Z6596,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z296 u72 72),Z3786,(R Z7391 u128 128),(R Z296 u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4548,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u57 Z2080 57),Z5966,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R Z2909 u128 128),Z6771,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z668,(R (R Z4008 u8 8) u72 72),Z7738,Z668⟩,⟨Z1483,Z4690,Z1483,Z1483⟩,⟨(R u101 Z2320 101),(R (R Z6103 u10 10) u74 74),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3136 121),(R (R Z6914 u10 10) u74 74),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z904,Z4186,Z904,Z904⟩,⟨(R u91 Z1585 91),(R (R Z4855 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2562 u52 52),(R Z6356 u24 24),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3321,Z7058,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R (R (R Z7264 u10 10) u74 74) u128 128),(R u1 Z45 1)⟩,⟨Z1141,Z4418,Z1141,Z1141⟩,⟨(R u101 Z1891 101),Z5508,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2792,(R Z6628 u128 128),Z2792,Z2792⟩⟩,⟨⟨(R Z429 u10 10),Z3828,Z7526,(R Z429 u10 10)⟩,⟨(R u27 Z1362 27),Z4590,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2181,(R Z6026 u128 128),Z2181,Z2181⟩,⟨(R u121 Z2940 121),(R Z6824 u24 24),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z739,(R (R Z4036 u8 8) u72 72),(R Z7775 u128 128),Z739⟩,⟨Z1510,Z4730,Z1510,Z1510⟩,⟨(R u46 (R Z2355 u38 38) 46),(R (R Z6172 u10 10) u74 74),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨(R u46 Z3175 46),Z6954,(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨Z934,Z4238,Z934,Z934⟩,⟨(R u80 Z1646 80),(R (R Z4890 u8 8) u72 72),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2592,(R Z6398 u128 128),Z2592,Z2592⟩,⟨Z3375,Z7119,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3670,Z7315,(R u65 Z117 65)⟩,⟨Z1182,Z4466,Z1182,Z1182⟩,⟨(R u101 Z1937 101),Z5749,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2815,Z6726,Z2815,Z2815⟩⟩,⟨⟨(R u91 Z557 91),Z3863,Z7564,(R u91 Z557 91)⟩,⟨(R u91 Z1385 91),Z4624,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2253 108),(R Z6056 u24 24),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2973 121),Z6853,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z766,Z4088,(R Z7852 u128 128),Z766⟩,⟨Z1530,(R (R Z4767 u8 8) u72 72),Z1530,Z1530⟩,⟨Z2427,(R (R Z6197 u10 10) u74 74),Z2427,Z2427⟩,⟨Z3251,Z6993,Z3251,Z3251⟩⟩,⟨⟨(R Z1013 u52 52),Z4290,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1735 u38 38),Z5138,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2678 116),Z6498,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3434,(R Z7166 u128 128),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3515,(R (R Z7212 u10 10) u74 74),(R u1 Z10 1)⟩,⟨(R u21 Z1046 21),Z4342,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1822,Z5418,Z1822,Z1822⟩,⟨(R u116 Z2699 116),Z6570,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R Z192 u72 72),Z3750,(R Z7361 u128 128),(R Z192 u72 72)⟩,⟨Z1245,Z4522,Z1245,Z1245⟩,⟨(R (R Z2037 u8 8) u38 38),Z5879,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2867,(R (R Z6754 u10 10) u74 74),Z2867,Z2867⟩⟩,⟨⟨Z631,(R (R Z3991 u8 8) u72 72),(R Z7680 u24 24),Z631⟩,⟨(R u91 Z1425 91),Z4667,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2274 108),Z6091,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z6896,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4156,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1554 27),(R (R Z4828 u8 8) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2516 121),(R Z6246 u24 24),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3277,(R (R Z7037 u10 10) u74 74),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3577,(R (R Z7246 u10 10) u74 74),(R u65 Z29 65)⟩,⟨Z1113,Z4378,Z1113,Z1113⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5466,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2754,(R Z6600 u128 128),Z2754,Z2754⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3810,(R Z7502 u24 24),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1307,Z4560,Z1307,Z1307⟩,⟨(R u121 Z2100 121),Z5990,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2926 57),(R Z6778 u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z679,(R (R Z4016 u8 8) u72 72),Z7745,Z679⟩,⟨(R Z1498 u85 85),Z4706,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u46 Z2332 46),Z6125,(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨(R u121 Z3143 121),(R Z6920 u24 24),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z913,Z4196,Z913,Z913⟩,⟨(R u91 Z1592 91),(R (R Z4860 u8 8) u72 72),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2571 116),Z6364,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3331,Z7085,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3637,(R (R (R Z7271 u10 10) u74 74) u128 128),(R u65 Z67 65)⟩,⟨(R Z1145 u85 85),Z4432,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1895 101),Z5549,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2800,(R Z6708 u128 128),Z2800,Z2800⟩⟩,⟨⟨(R Z455 u74 74),Z3833,Z7531,(R Z455 u74 74)⟩,⟨(R u27 Z1368 27),Z4600,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2195 u44 44),Z6031,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2945 121),Z6829,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u80 Z751 80),(R (R Z4043 u8 8) u72 72),Z7794,(R u80 Z751 80)⟩,⟨Z1514,(R (R Z4753 u8 8) u72 72),Z1514,Z1514⟩,⟨Z2388,(R (R Z6180 u10 10) u74 74),Z2388,Z2388⟩,⟨(R (R Z3205 u110 110) u128 128),(R Z6972 u24 24),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u27 Z945 27),Z4252,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z4900 u8 8) u72 72),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2621 116),(R Z6456 u24 24),(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3382,Z7134,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3692,(R Z7334 u24 24),(R u65 Z127 65)⟩,⟨Z1194,Z4480,Z1194,Z1194⟩,⟨(R u101 Z1986 101),Z5770,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R Z2829 u39 39),(R (R Z6731 u10 10) u74 74),(R Z2829 u39 39),(R Z2829 u39 39)⟩⟩,⟨⟨(R (R (R Z588 u10 10) u16 16) u44 44),Z3875,(R Z7640 u24 24),(R (R (R Z588 u10 10) u16 16) u44 44)⟩,⟨(R u91 Z1390 91),Z4636,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2257 108),Z6060,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2977 121),Z6860,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 Z806 80),Z4102,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1537,(R (R Z4787 u8 8) u72 72),Z1537,Z1537⟩,⟨Z2432,(R (R Z6201 u10 10) u74 74),Z2432,Z2432⟩,⟨(R Z3259 u128 128),(R Z7000 u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u116 Z1019 116),Z4300,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1761,Z5153,Z1761,Z1761⟩,⟨(R u116 Z2682 116),Z6526,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3441,(R (R Z7174 u10 10) u74 74),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3522,(R (R (R Z7228 u10 10) u24 24) u74 74),(R u1 Z17 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4352,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u108 Z1846 108),Z5431,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6583,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3757,Z7368,(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1251 u72 72),Z4530,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2061 u72 72),Z5919,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨Z2888,(R (R Z6761 u10 10) u74 74),Z2888,Z2888⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z3996 u8 8) u72 72),(R (R Z7687 u24 24) u128 128),(R Z640 u5 5)⟩,⟨(R u91 Z1429 91),Z4672,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z6095,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨Z3105,(R (R Z6901 u10 10) u74 74),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z866 65),Z4164,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1564 27),(R (R Z4838 u8 8) u72 72),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2541,Z6258,Z2541,Z2541⟩,⟨Z3281,(R (R Z7043 u10 10) u74 74),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3593,(R (R Z7252 u10 10) u74 74),(R u65 Z33 65)⟩,⟨Z1133,Z4396,Z1133,Z1133⟩,⟨(R u108 Z1862 108),Z5492,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2774 u38 38),Z6618,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z346,Z3816,(R Z7509 u24 24),Z346⟩,⟨Z1344,Z4572,Z1344,Z1344⟩,⟨Z2117,Z5996,Z2117,Z2117⟩,⟨(R u121 Z2930 121),Z6798,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u80 Z699 80),(R (R Z4023 u8 8) u72 72),Z7761,(R u80 Z699 80)⟩,⟨Z1502,Z4716,Z1502,Z1502⟩,⟨(R u46 Z2341 46),Z6134,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨Z3155,Z6924,Z3155,Z3155⟩⟩,⟨⟨Z925,Z4210,Z925,Z925⟩,⟨Z1603,(R (R Z4865 u8 8) u72 72),Z1603,Z1603⟩,⟨(R u116 Z2579 116),Z6370,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3341,(R Z7094 u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z88,Z3644,(R (R Z7290 u10 10) u74 74),Z88⟩,⟨(R u21 Z1161 21),Z4446,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1899 101),Z5692,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2804,(R (R Z6714 u10 10) u74 74),Z2804,Z2804⟩⟩,⟨⟨(R u27 Z520 27),Z3840,(R Z7538 u128 128),(R u27 Z520 27)⟩,⟨(R u27 Z1377 27),Z4608,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2201 108),Z6040,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2949 57),Z6839,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4048 u8 8) u72 72),Z7810,(R u80 Z755 80)⟩,⟨Z1519,(R (R Z4757 u8 8) u72 72),Z1519,Z1519⟩,⟨Z2401,(R (R (R Z6188 u10 10) u24 24) u74 74),Z2401,Z2401⟩,⟨(R Z3209 u110 110),(R Z6979 u24 24),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u91 Z977 91),Z4262,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z4953,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2630 116),(R Z6476 u24 24),(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3388,Z7140,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z141,Z3713,(R Z7341 u24 24),Z141⟩,⟨(R Z1198 u85 85),Z4498,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1996 101),Z5834,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2839,Z6737,Z2839,Z2839⟩⟩,⟨⟨(R u80 Z596 80),Z3888,(R Z7647 u24 24),(R u80 Z596 80)⟩,⟨(R u27 Z1396 27),Z4646,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2261 108),Z6064,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2981 121),Z6876,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 Z813 80),Z4112,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1541,(R (R Z4801 u8 8) u72 72),Z1541,Z1541⟩,⟨(R u46 Z2437 46),(R (R Z6214 u10 10) u74 74),(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨Z3265,Z7007,Z3265,Z3265⟩⟩,⟨⟨Z1026,Z4312,Z1026,Z1026⟩,⟨Z1773,Z5177,Z1773,Z1773⟩,⟨(R u116 Z2686 116),Z6536,(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3449,(R (R Z7179 u10 10) u74 74),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3543,(R (R (R Z7235 u10 10) u24 24) u74 74),(R u65 Z21 65)⟩,⟨Z1095,Z4358,Z1095,Z1095⟩,⟨(R u116 Z1850 116),Z5441,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6592,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3780,Z7375,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4540,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u57 Z2067 57),(R (R Z5961 u10 10) u74 74),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u116 Z2897 116),(R Z6767 u24 24),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z645,(R (R Z4002 u8 8) u72 72),(R Z7696 u128 128),Z645⟩,⟨(R u21 Z1461 21),Z4680,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u37 Z2291 37),(R Z6099 u128 128),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3116 57),(R (R Z6907 u10 10) u74 74),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z894,Z4176,Z894,Z894⟩,⟨(R u27 Z1571 27),(R (R Z4845 u8 8) u72 72),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2558,Z6288,Z2558,Z2558⟩,⟨Z3285,(R (R Z7050 u10 10) u74 74),Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R (R Z7257 u10 10) u74 74),(R u1 Z38 1)⟩,⟨Z1137,Z4407,Z1137,Z1137⟩,⟨(R u37 Z1885 37),Z5504,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2779 u38 38),Z6624,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z350 u72 72),Z3822,Z7519,(R Z350 u72 72)⟩,⟨Z1355,Z4582,Z1355,Z1355⟩,⟨(R u108 Z2145 108),Z6012,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2934 121),(R Z6805 u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z722 u74 74) u110 110),(R (R Z4030 u8 8) u72 72),(R Z7768 u128 128),(R (R Z722 u74 74) u110 110)⟩,⟨Z1506,Z4722,Z1506,Z1506⟩,⟨(R u46 (R Z2350 u38 38) 46),(R Z6166 u128 128),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨(R u46 Z3170 46),Z6948,(R u46 Z3170 46),(R u46 Z3170 46)⟩⟩,⟨⟨Z930,Z4228,Z930,Z930⟩,⟨(R u80 Z1635 80),(R (R Z4885 u8 8) u72 72),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u116 Z2583 116),Z6391,(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3353,(R Z7113 u24 24),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3663,Z7309,(R u1 Z104 1)⟩,⟨Z1168,Z4458,Z1168,Z1168⟩,⟨(R u101 Z1904 101),Z5735,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2808,Z6720,Z2808,Z2808⟩⟩,⟨⟨(R u27 Z531 27),Z3859,(R Z7545 u128 128),(R u27 Z531 27)⟩,⟨(R u91 Z1381 91),Z4616,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2214,Z6048,Z2214,Z2214⟩,⟨(R u57 Z2953 57),Z6846,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u80 Z760 80),Z4078,(R Z7817 u128 128),(R u80 Z760 80)⟩,⟨Z1526,(R (R Z4762 u8 8) u72 72),Z1526,Z1526⟩,⟨Z2414,(R (R Z6193 u10 10) u74 74),Z2414,Z2414⟩,⟨Z3220,Z6983,Z3220,Z3220⟩⟩,⟨⟨Z989,Z4278,Z989,Z989⟩,⟨Z1712,Z5090,Z1712,Z1712⟩,⟨(R u116 Z2674 116),(R Z6484 u24 24),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3405,Z7147,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3721,Z7348,(R Z164 u8 8)⟩,⟨Z1229,Z4508,Z1229,Z1229⟩,⟨(R u101 Z2000 101),Z5849,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2854,Z6743,Z2854,Z2854⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R (R Z3978 u8 8) u72 72),(R Z7655 u24 24),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u27 Z1400 27),Z4654,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2266 108),Z6068,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6883 u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u80 Z822 80),Z4126,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1545,(R (R Z4807 u8 8) u72 72),Z1545,Z1545⟩,⟨(R u108 Z2466 108),(R (R Z6224 u10 10) u74 74),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3269,Z7014,Z3269,Z3269⟩⟩,⟨⟨(R u116 Z1030 116),Z4324,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1791 u39 39),Z5208,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u116 Z2691 116),Z6557,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3489,(R (R Z7186 u10 10) u74 74),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3509,(R (R Z7206 u10 10) u74 74),(R u1 Z6 1)⟩,⟨(R u116 Z1035 116),Z4334,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1817,Z5221,Z1817,Z1817⟩,⟨(R u116 Z2696 116),Z6564,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R Z189 u72 72),Z3746,Z7357,(R Z189 u72 72)⟩,⟨Z1238,Z4516,Z1238,Z1238⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),Z5870,(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,⟨Z2859,(R (R Z6750 u10 10) u74 74),Z2859,Z2859⟩⟩,⟨⟨Z624,(R (R Z3986 u8 8) u72 72),(R Z7664 u24 24),Z624⟩,⟨(R u91 Z1421 91),Z4662,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2271 108),Z6083,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6891,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4144,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1550,(R (R Z4824 u8 8) u72 72),Z1550,Z1550⟩,⟨(R u57 Z2490 57),(R (R (R Z6231 u10 10) u74 74) u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3274,Z7034,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3572,(R (R Z7240 u10 10) u74 74),(R u65 Z26 65)⟩,⟨(R u21 Z1104 21),Z4367,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u108 Z1855 108),Z5461,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u101 Z2738 101),(R Z6597 u128 128),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z297 u72 72),Z3787,Z7395,(R Z297 u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4550,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u57 Z2083 57),Z5974,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u57 Z2917 57),Z6774,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z669,(R (R Z4010 u8 8) u72 72),Z7739,Z669⟩,⟨Z1489,Z4692,Z1489,Z1489⟩,⟨(R u101 Z2322 101),Z6106,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3137 121),(R (R Z6915 u10 10) u74 74),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z906,Z4188,Z906,Z906⟩,⟨(R u91 Z1586 91),(R (R Z4856 u8 8) u72 72),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2563 u52 52),Z6357,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3322,Z7059,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R (R Z7267 u10 10) u74 74),(R u65 Z62 65)⟩,⟨(R Z1142 u85 85),Z4422,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1892 101),Z5519,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2794,(R Z6686 u128 128),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z443 65),Z3829,Z7528,(R u65 Z443 65)⟩,⟨(R u27 Z1365 27),Z4592,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2188,(R Z6028 u128 128),Z2188,Z2188⟩,⟨(R u121 Z2941 121),(R Z6826 u24 24),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z742,(R (R Z4038 u8 8) u72 72),Z7788,Z742⟩,⟨Z1511,Z4732,Z1511,Z1511⟩,⟨Z2382,(R (R Z6177 u10 10) u74 74),Z2382,Z2382⟩,⟨(R u46 Z3178 46),Z6956,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨Z935,Z4240,Z935,Z935⟩,⟨(R u80 Z1649 80),(R (R Z4893 u8 8) u72 72),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2594,(R Z6399 u128 128),Z2594,Z2594⟩,⟨Z3376,Z7128,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3689,Z7317,(R u65 Z118 65)⟩,⟨Z1183,Z4468,Z1183,Z1183⟩,⟨(R u101 Z1938 101),Z5750,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2819,Z6728,Z2819,Z2819⟩⟩,⟨⟨Z560,Z3864,(R Z7565 u128 128),Z560⟩,⟨(R u91 Z1387 91),Z4626,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2254 108),Z6057,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2974 121),Z6854,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z768,Z4096,Z768,Z768⟩,⟨Z1533,(R (R Z4774 u8 8) u72 72),Z1533,Z1533⟩,⟨Z2429,(R (R Z6198 u10 10) u74 74),Z2429,Z2429⟩,⟨Z3252,Z6996,Z3252,Z3252⟩⟩,⟨⟨(R (R Z1014 u24 24) u52 52),Z4292,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨(R Z1737 u38 38),Z5141,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2679 116),Z6499,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3436,Z7170,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3517,(R (R Z7213 u10 10) u74 74),(R u1 Z11 1)⟩,⟨(R u21 Z1049 21),Z4344,(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨Z1825,Z5425,Z1825,Z1825⟩,⟨Z2700,Z6571,Z2700,Z2700⟩⟩,⟨⟨(R Z193 u72 72),Z3752,Z7362,(R Z193 u72 72)⟩,⟨(R Z1248 u72 72),Z4526,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2058,(R (R Z5887 u10 10) u74 74),Z2058,Z2058⟩,⟨Z2873,(R (R Z6755 u10 10) u74 74),Z2873,Z2873⟩⟩,⟨⟨Z634,(R (R Z3992 u8 8) u72 72),(R (R Z7681 u24 24) u128 128),Z634⟩,⟨(R u91 Z1426 91),Z4668,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2275 108),Z6092,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z6898,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4158,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1558 27),(R (R Z4831 u8 8) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2529 121),Z6249,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3278,(R (R Z7039 u10 10) u74 74),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3578,(R (R (R Z7247 u10 10) u74 74) u128 128),(R u65 Z30 65)⟩,⟨Z1114,Z4384,Z1114,Z1114⟩,⟨(R u108 Z1859 108),Z5469,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2760,Z6610,Z2760,Z2760⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3811,(R Z7503 u24 24),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1329,Z4562,Z1329,Z1329⟩,⟨(R u121 Z2102 121),Z5992,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2927 57),Z6795,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u46 Z680 46),(R (R Z4018 u8 8) u72 72),Z7746,(R u46 Z680 46)⟩,⟨(R Z1499 u85 85),Z4710,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u46 Z2333 46),Z6126,(R u46 Z2333 46),(R u46 Z2333 46)⟩,⟨(R u121 Z3144 121),Z6921,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z914,Z4198,Z914,Z914⟩,⟨(R u91 Z1596 91),(R (R Z4861 u8 8) u72 72),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2573,Z6366,Z2573,Z2573⟩,⟨Z3333,Z7086,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R (R Z7284 u10 10) u74 74),(R u65 Z68 65)⟩,⟨(R Z1146 u85 85),Z4436,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1896 101),Z5594,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2801,(R Z6710 u128 128),Z2801,Z2801⟩⟩,⟨⟨Z512,Z3835,Z7534,Z512⟩,⟨(R u27 Z1369 27),Z4602,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2197 108),Z6032,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2946,Z6830,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z752 80),(R (R Z4044 u8 8) u72 72),(R Z7795 u128 128),(R u80 Z752 80)⟩,⟨Z1515,(R (R Z4754 u8 8) u72 72),Z1515,Z1515⟩,⟨Z2389,(R (R (R Z6185 u10 10) u24 24) u74 74),Z2389,Z2389⟩,⟨(R Z3206 u128 128),(R Z6973 u24 24),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u27 Z954 27),Z4254,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z4901 u8 8) u72 72),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2623 116),(R Z6457 u24 24),(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3384,Z7135,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3694,(R Z7335 u24 24),(R u65 Z129 65)⟩,⟨(R Z1195 u85 85),Z4486,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1987 101),Z5772,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R Z2830 u39 39),Z6732,(R Z2830 u39 39),(R Z2830 u39 39)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3881,(R (R Z7642 u24 24) u128 128),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1391 91),Z4638,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2258 108),Z6061,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2978 121),Z6861,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 Z807 80),Z4106,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1538,(R (R Z4797 u8 8) u72 72),Z1538,Z1538⟩,⟨Z2433,(R (R Z6202 u10 10) u74 74),Z2433,Z2433⟩,⟨(R Z3260 u128 128),Z7001,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1021,Z4306,Z1021,Z1021⟩,⟨Z1762,Z5156,Z1762,Z1762⟩,⟨(R u116 Z2683 116),(R Z6529 u128 128),(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3443,(R (R (R Z7176 u10 10) u24 24) u74 74),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3524,(R (R (R Z7229 u10 10) u24 24) u74 74),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4354,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u116 Z1847 116),Z5432,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u37 Z2712 37),Z6584,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z247,Z3763,(R Z7369 u128 128),Z247⟩,⟨(R Z1252 u72 72),Z4532,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2062 u72 72),Z5946,(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨Z2889,(R (R Z6762 u10 10) u74 74),Z2889,Z2889⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z3998 u8 8) u72 72),Z7688,(R Z642 u5 5)⟩,⟨Z1446,Z4674,Z1446,Z1446⟩,⟨(R u46 (R u37 Z2284 37) 46),Z6096,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R u57 Z3106 57),(R (R Z6903 u10 10) u74 74),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z878 u85 85),Z4166,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1565 27),(R (R Z4839 u8 8) u72 72),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2547,Z6274,Z2547,Z2547⟩,⟨Z3282,(R (R Z7044 u10 10) u74 74),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,(R (R Z7254 u10 10) u74 74),(R u65 Z34 65)⟩,⟨Z1134,Z4400,Z1134,Z1134⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5493,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R Z2776 u38 38),Z6620,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z347 u72 72),Z3817,(R Z7510 u24 24),(R Z347 u72 72)⟩,⟨Z1348,Z4576,Z1348,Z1348⟩,⟨(R u46 Z2122 46),Z5998,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u121 Z2931 121),Z6801,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u80 Z700 80),(R (R Z4024 u8 8) u72 72),(R Z7762 u128 128),(R u80 Z700 80)⟩,⟨Z1503,Z4718,Z1503,Z1503⟩,⟨(R u46 Z2342 46),Z6137,(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨Z3158,Z6927,Z3158,Z3158⟩⟩,⟨⟨Z926,Z4214,Z926,Z926⟩,⟨Z1606,(R (R Z4866 u8 8) u72 72),Z1606,Z1606⟩,⟨(R u116 Z2580 116),Z6372,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3347,(R Z7108 u24 24),Z3347,Z3347⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3645,(R (R (R Z7291 u10 10) u74 74) u128 128),(R u1 Z89 1)⟩,⟨(R u21 Z1162 21),Z4448,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1901 101),Z5704,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2805,Z6715,Z2805,Z2805⟩⟩,⟨⟨(R u27 Z522 27),Z3841,Z7541,(R u27 Z522 27)⟩,⟨(R u91 Z1378 91),Z4610,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2203 108),Z6045,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2950 57),Z6840,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u80 Z757 80),Z4058,(R Z7811 u128 128),(R u80 Z757 80)⟩,⟨Z1520,(R (R Z4758 u8 8) u72 72),Z1520,Z1520⟩,⟨(R Z2403 u39 39),(R (R Z6190 u10 10) u74 74),(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨(R (R Z3210 u110 110) u128 128),(R Z6980 u24 24),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨(R u91 Z979 91),Z4266,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4962,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2632,(R Z6481 u24 24),Z2632,Z2632⟩,⟨Z3390,Z7142,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z161,Z3716,(R (R Z7342 u24 24) u128 128),Z161⟩,⟨Z1199,Z4500,Z1199,Z1199⟩,⟨(R u101 Z1997 101),Z5842,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2841,Z6738,Z2841,Z2841⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z3891,(R Z7649 u24 24),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u27 Z1397 27),Z4648,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2262 108),Z6065,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2982 121),(R Z6877 u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 Z815 80),Z4114,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1542,(R (R Z4802 u8 8) u72 72),Z1542,Z1542⟩,⟨(R u46 Z2438 46),(R (R Z6221 u10 10) u74 74),(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3266,(R Z7008 u128 128),Z3266,Z3266⟩⟩,⟨⟨Z1027,Z4316,Z1027,Z1027⟩,⟨(R Z1786 u39 39),Z5187,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u116 Z2687 116),Z6538,(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3463,(R (R Z7180 u10 10) u74 74),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R (R (R Z7236 u10 10) u24 24) u74 74),(R u65 Z22 65)⟩,⟨(R u21 Z1100 21),Z4360,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1851,Z5443,Z1851,Z1851⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6593,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3782,(R Z7376 u128 128),(R (R Z272 u5 5) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4542,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u57 Z2070 57),(R (R Z5962 u10 10) u74 74),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u116 Z2898 116),Z6768,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z647,(R (R Z4004 u8 8) u72 72),Z7703,Z647⟩,⟨(R u21 Z1467 21),Z4682,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u101 Z2313 101),(R Z6100 u128 128),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3118 57),(R (R Z6908 u10 10) u74 74),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z896,Z4178,Z896,Z896⟩,⟨(R u27 Z1572 27),(R (R Z4847 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2559,(R Z6290 u128 128),Z2559,Z2559⟩,⟨Z3288,(R (R Z7051 u10 10) u74 74),Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R (R Z7260 u10 10) u74 74),(R u1 Z39 1)⟩,⟨Z1138,Z4408,Z1138,Z1138⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z5505,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,⟨Z2780,(R Z6625 u128 128),Z2780,Z2780⟩⟩,⟨⟨Z352,Z3823,Z7520,Z352⟩,⟨(R Z1356 u74 74),Z4584,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2157 108),Z6021,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2935 121),(R Z6819 u24 24),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z724,(R (R Z4032 u8 8) u72 72),Z7771,Z724⟩,⟨Z1507,Z4724,Z1507,Z1507⟩,⟨(R u46 (R Z2351 u38 38) 46),(R (R Z6169 u10 10) u74 74),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨(R u46 Z3172 46),Z6949,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z931,Z4230,Z931,Z931⟩,⟨(R u80 Z1640 80),(R (R Z4886 u8 8) u72 72),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2584,Z6394,Z2584,Z2584⟩,⟨Z3359,(R Z7115 u24 24),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z113,Z3665,Z7310,Z113⟩,⟨(R Z1173 u24 24),Z4460,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u101 Z1932 101),Z5737,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2810,Z6721,Z2810,Z2810⟩⟩,⟨⟨(R u91 Z550 91),Z3860,Z7558,(R u91 Z550 91)⟩,⟨(R u91 Z1382 91),Z4618,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2222,(R Z6053 u24 24),Z2222,Z2222⟩,⟨(R u57 Z2954 57),(R Z6847 u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z761,Z4082,Z7846,Z761⟩,⟨Z1527,(R (R Z4764 u8 8) u72 72),Z1527,Z1527⟩,⟨Z2418,(R (R Z6194 u10 10) u74 74),Z2418,Z2418⟩,⟨Z3221,Z6990,Z3221,Z3221⟩⟩,⟨⟨Z992,Z4280,Z992,Z992⟩,⟨Z1726,Z5100,Z1726,Z1726⟩,⟨(R u116 Z2675 116),(R (R Z6490 u24 24) u128 128),(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3410,Z7150,Z3410,Z3410⟩⟩⟩,⟨⟨⟨Z165,Z3722,Z7350,Z165⟩,⟨Z1231,Z4510,Z1231,Z1231⟩,⟨Z2009,Z5851,Z2009,Z2009⟩,⟨Z2855,Z6745,Z2855,Z2855⟩⟩,⟨⟨Z618,(R (R Z3980 u8 8) u72 72),(R Z7657 u24 24),Z618⟩,⟨(R u27 Z1401 27),Z4656,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2267 108),Z6070,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6884 u10 10) u74 74),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4130,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1546,(R (R Z4808 u8 8) u72 72),Z1546,Z1546⟩,⟨(R u108 (R u80 Z2468 80) 108),(R (R Z6225 u10 10) u74 74),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3270,(R Z7015 u128 128),Z3270,Z3270⟩⟩,⟨⟨(R u116 Z1031 116),Z4326,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1812,Z5209,Z1812,Z1812⟩,⟨(R u116 Z2692 116),Z6559,(R u116 Z2692 116),(R u116 Z2692 116)⟩,⟨Z3491,(R (R (R Z7187 u10 10) u74 74) u128 128),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3512,(R (R Z7207 u10 10) u74 74),(R u1 Z7 1)⟩,⟨Z1036,Z4336,Z1036,Z1036⟩,⟨Z1818,Z5309,Z1818,Z1818⟩,⟨(R u116 Z2697 116),(R Z6566 u128 128),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R Z190 u72 72),Z3747,Z7359,(R Z190 u72 72)⟩,⟨Z1240,Z4518,Z1240,Z1240⟩,⟨(R (R (R Z2034 u8 8) u38 38) u39 39),Z5871,(R (R (R Z2034 u8 8) u38 38) u39 39),(R (R (R Z2034 u8 8) u38 38) u39 39)⟩,⟨Z2861,(R (R (R Z6752 u10 10) u24 24) u74 74),Z2861,Z2861⟩⟩,⟨⟨Z628,(R (R Z3988 u8 8) u72 72),(R Z7665 u24 24),Z628⟩,⟨(R u91 Z1422 91),Z4664,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2272 108),Z6084,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6892,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z4150,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨Z1552,(R (R Z4826 u8 8) u72 72),Z1552,Z1552⟩,⟨(R u57 Z2493 57),(R (R (R Z6232 u10 10) u74 74) u128 128),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3275,(R Z7035 u128 128),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3574,(R (R Z7243 u10 10) u74 74),(R u65 Z27 65)⟩,⟨(R u21 Z1105 21),Z4368,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u116 Z1856 116),Z5462,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u101 Z2740 101),(R Z6598 u128 128),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z298,Z3789,(R Z7397 u128 128),Z298⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4552,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2093 121),Z5976,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2918 57),Z6776,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z670,(R (R Z4012 u8 8) u72 72),(R Z7740 u128 128),Z670⟩,⟨(R Z1494 u85 85),Z4696,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2325 u110 110),Z6113,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u121 Z3138 121),(R (R (R Z6916 u10 10) u74 74) u128 128),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z907,Z4190,Z907,Z907⟩,⟨(R u91 Z1590 91),(R (R Z4857 u8 8) u72 72),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2568 116),Z6358,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3326,(R Z7083 u24 24),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R (R Z7269 u10 10) u74 74),(R u65 Z64 65)⟩,⟨(R Z1143 u85 85),Z4426,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1893 101),Z5530,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2797,Z6703,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z447 65),Z3830,Z7529,(R u65 Z447 65)⟩,⟨(R u27 Z1366 27),Z4596,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R Z2193 u44 44),Z6029,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2942 121),(R Z6827 u24 24),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z744,(R (R Z4040 u8 8) u72 72),Z7789,Z744⟩,⟨Z1512,(R (R Z4736 u8 8) u72 72),Z1512,Z1512⟩,⟨Z2383,(R (R Z6178 u10 10) u74 74),Z2383,Z2383⟩,⟨Z3193,Z6957,Z3193,Z3193⟩⟩,⟨⟨Z936,Z4242,Z936,Z936⟩,⟨(R Z1654 u128 128),(R (R Z4898 u8 8) u72 72),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2616 u52 52),(R Z6400 u128 128),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3378,Z7129,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3690,Z7318,(R u65 Z125 65)⟩,⟨Z1184,Z4470,Z1184,Z1184⟩,⟨(R u101 Z1941 101),Z5751,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2824,Z6729,Z2824,Z2824⟩⟩,⟨⟨Z565,Z3866,(R Z7566 u128 128),Z565⟩,⟨(R u91 Z1388 91),Z4628,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2255 108),Z6058,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2975 121),(R Z6855 u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z776,Z4098,Z776,Z776⟩,⟨Z1535,(R (R Z4777 u8 8) u72 72),Z1535,Z1535⟩,⟨Z2430,(R (R Z6199 u10 10) u74 74),Z2430,Z2430⟩,⟨Z3257,Z6998,Z3257,Z3257⟩⟩,⟨⟨Z1016,Z4294,Z1016,Z1016⟩,⟨Z1759,Z5144,Z1759,Z1759⟩,⟨(R u116 Z2680 116),Z6514,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3437,(R Z7171 u128 128),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3519,(R (R (R Z7214 u10 10) u74 74) u128 128),(R u1 Z15 1)⟩,⟨(R u21 Z1051 21),Z4346,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1831,Z5428,Z1831,Z1831⟩,⟨(R u37 Z2703 37),Z6572,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3754,Z7365,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1249,Z4527,Z1249,Z1249⟩,⟨(R Z2059 u72 72),Z5890,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R (R Z2881 u24 24) u52 52),(R (R Z6756 u10 10) u74 74),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨Z637,(R (R Z3994 u8 8) u72 72),(R Z7685 u24 24),Z637⟩,⟨(R u91 Z1427 91),Z4670,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2276,Z6093,Z2276,Z2276⟩,⟨(R u116 (R u108 Z3092 108) 116),Z6899,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4160,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1559 27),(R (R Z4834 u8 8) u72 72),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2532 121),Z6250,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3279,(R (R (R Z7041 u10 10) u24 24) u74 74),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,(R (R Z7248 u10 10) u74 74),(R u65 Z31 65)⟩,⟨Z1115,Z4388,Z1115,Z1115⟩,⟨(R u116 Z1860 116),Z5490,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2764,Z6611,Z2764,Z2764⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3813,(R Z7504 u24 24),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R Z1330 u10 10),Z4564,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u121 Z2106 121),Z5993,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2928 57),Z6796,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u46 Z681 46),(R (R Z4020 u8 8) u72 72),(R Z7747 u128 128),(R u46 Z681 46)⟩,⟨Z1500,Z4712,Z1500,Z1500⟩,⟨(R u46 Z2335 46),Z6130,(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨(R u121 Z3149 121),Z6922,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z918,Z4202,Z918,Z918⟩,⟨(R u91 Z1597 91),(R (R Z4863 u8 8) u72 72),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2574,Z6368,Z2574,Z2574⟩,⟨Z3335,Z7087,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,(R (R Z7285 u10 10) u74 74),(R u65 Z71 65)⟩,⟨Z1148,Z4442,Z1148,Z1148⟩,⟨(R u101 Z1897 101),Z5637,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2802,(R Z6712 u128 128),Z2802,Z2802⟩⟩,⟨⟨(R u27 Z515 27),Z3837,Z7536,(R u27 Z515 27)⟩,⟨(R u27 Z1375 27),Z4604,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u108 Z2198 108),(R (R Z6034 u10 10) u74 74),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2947 57),Z6831,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 Z753 80),(R (R Z4046 u8 8) u72 72),(R Z7796 u128 128),(R u80 Z753 80)⟩,⟨Z1516,(R (R Z4755 u8 8) u72 72),Z1516,Z1516⟩,⟨Z2392,(R (R (R Z6186 u10 10) u24 24) u74 74),Z2392,Z2392⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z6974 u24 24),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R u91 Z967 91),Z4256,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z4902 u8 8) u72 72),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2626 116),(R Z6459 u24 24),(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3385,(R Z7136 u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3696,(R Z7338 u24 24),(R u65 Z130 65)⟩,⟨(R Z1196 u85 85),Z4488,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1988 101),Z5773,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R Z2831 u39 39),Z6734,(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3882,(R Z7643 u24 24),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1393 91),Z4640,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2259 108),Z6062,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2979 121),(R Z6862 u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 Z809 80),Z4108,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1539,(R (R Z4799 u8 8) u72 72),Z1539,Z1539⟩,⟨Z2434,(R (R Z6203 u10 10) u74 74),Z2434,Z2434⟩,⟨(R Z3262 u128 128),Z7004,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u116 Z1022 116),Z4308,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1763,Z5174,Z1763,Z1763⟩,⟨(R u116 Z2684 116),Z6534,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3446,(R (R Z7177 u10 10) u74 74),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3525,(R (R (R Z7230 u10 10) u24 24) u74 74),(R u65 Z19 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4355,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1848,Z5439,Z1848,Z1848⟩,⟨(R u37 Z2714 37),Z6589,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3775,Z7372,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1253 u72 72),Z4534,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2063 u72 72),(R Z5951 u128 128),(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨(R u116 Z2891 116),(R (R (R Z6763 u10 10) u74 74) u128 128),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z3999 u8 8) u72 72),Z7694,(R Z643 u5 5)⟩,⟨Z1447,Z4676,Z1447,Z1447⟩,⟨(R u46 (R u37 Z2285 37) 46),(R Z6097 u128 128),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u57 Z3111 57),(R (R (R Z6905 u10 10) u24 24) u74 74),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z883,Z4168,Z883,Z883⟩,⟨(R u27 Z1566 27),(R (R Z4842 u8 8) u72 72),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2548,Z6285,Z2548,Z2548⟩,⟨Z3283,(R (R Z7045 u10 10) u74 74),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z35,Z3596,(R (R Z7255 u10 10) u74 74),Z35⟩,⟨Z1135,Z4402,Z1135,Z1135⟩,⟨(R u37 Z1882 37),Z5500,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2777 u38 38),Z6622,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z348 u72 72),Z3818,Z7512,(R Z348 u72 72)⟩,⟨Z1351,Z4578,Z1351,Z1351⟩,⟨(R u46 Z2134 46),Z6000,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u121 Z2932 121),Z6803,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z705,(R (R Z4026 u8 8) u72 72),Z7766,Z705⟩,⟨Z1504,Z4719,Z1504,Z1504⟩,⟨(R u46 Z2345 46),Z6138,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨(R u46 Z3166 46),(R Z6931 u128 128),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨Z927,Z4220,Z927,Z927⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z4867 u8 8) u72 72),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u116 Z2581 116),Z6382,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3351,(R Z7109 u24 24),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R (R (R Z7292 u10 10) u74 74) u128 128),(R u1 Z92 1)⟩,⟨(R u21 Z1164 21),Z4454,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1902 101),Z5710,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2806,Z6717,Z2806,Z2806⟩⟩,⟨⟨(R u27 Z524 27),Z3854,Z7543,(R u27 Z524 27)⟩,⟨(R u91 Z1379 91),Z4612,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2205 108),Z6046,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2951 57),Z6843,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u80 Z758 80),Z4064,Z7815,(R u80 Z758 80)⟩,⟨Z1522,(R (R Z4759 u8 8) u72 72),Z1522,Z1522⟩,⟨(R Z2404 u39 39),(R (R Z6191 u10 10) u74 74),(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨Z3211,(R (R Z6981 u24 24) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u91 Z980 91),Z4270,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5053,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2639,(R Z6482 u24 24),Z2639,Z2639⟩,⟨Z3401,Z7143,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3718,Z7343,(R Z162 u8 8)⟩,⟨(R Z1200 u85 85),Z4502,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1998 101),Z5847,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2850,Z6739,Z2850,Z2850⟩⟩,⟨⟨(R u80 Z608 80),(R (R Z3974 u8 8) u72 72),(R Z7650 u24 24),(R u80 Z608 80)⟩,⟨(R u27 Z1398 27),Z4650,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2263 108),Z6066,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z2998,Z6881,Z2998,Z2998⟩⟩,⟨⟨(R u80 Z816 80),Z4116,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1543,(R (R Z4803 u8 8) u72 72),Z1543,Z1543⟩,⟨Z2443,(R (R Z6222 u10 10) u74 74),Z2443,Z2443⟩,⟨Z3267,Z7011,Z3267,Z3267⟩⟩,⟨⟨(R u116 Z1028 116),Z4318,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1787 u39 39),Z5188,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u116 Z2688 116),Z6540,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3465,(R (R Z7183 u10 10) u74 74),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R (R (R (R Z7237 u10 10) u24 24) u74 74) u128 128),(R u65 Z23 65)⟩,⟨(R u21 Z1101 21),Z4362,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5450,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u101 Z2729 101),Z6594,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z294 u72 72),Z3783,Z7389,(R Z294 u72 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4544,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u57 Z2074 57),(R (R Z5963 u10 10) u74 74),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2901,Z6769,Z2901,Z2901⟩⟩,⟨⟨Z665,(R (R Z4006 u8 8) u72 72),Z7733,Z665⟩,⟨Z1470,Z4684,Z1470,Z1470⟩,⟨(R u101 Z2316 101),(R (R Z6101 u10 10) u74 74),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3124 57),(R (R Z6909 u10 10) u74 74),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z898,Z4182,Z898,Z898⟩,⟨(R u91 Z1580 91),(R (R Z4849 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2560,(R Z6354 u24 24),Z2560,Z2560⟩,⟨Z3317,(R (R (R Z7052 u10 10) u74 74) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R (R Z7262 u10 10) u74 74),(R u1 Z41 1)⟩,⟨Z1139,Z4410,Z1139,Z1139⟩,⟨(R u101 Z1889 101),Z5506,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2790,(R Z6626 u128 128),Z2790,Z2790⟩⟩,⟨⟨Z406,Z3824,Z7522,Z406⟩,⟨(R Z1357 u74 74),Z4586,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R (R Z2168 u74 74) u110 110),Z6022,(R (R Z2168 u74 74) u110 110),(R (R Z2168 u74 74) u110 110)⟩,⟨(R u121 Z2937 121),(R Z6820 u24 24),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z735,(R (R Z4034 u8 8) u72 72),Z7773,Z735⟩,⟨Z1508,Z4726,Z1508,Z1508⟩,⟨(R u46 (R Z2353 u38 38) 46),(R (R Z6170 u10 10) u74 74),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨Z3173,Z6950,Z3173,Z3173⟩⟩,⟨⟨Z932,Z4232,Z932,Z932⟩,⟨Z1643,(R (R Z4887 u8 8) u72 72),Z1643,Z1643⟩,⟨Z2585,Z6395,Z2585,Z2585⟩,⟨Z3372,(R Z7116 u24 24),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3666,Z7311,(R u65 Z115 65)⟩,⟨Z1180,Z4462,Z1180,Z1180⟩,⟨(R u101 Z1934 101),Z5747,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2811,Z6722,Z2811,Z2811⟩⟩,⟨⟨(R u91 Z554 91),Z3861,Z7559,(R u91 Z554 91)⟩,⟨(R u91 Z1383 91),Z4620,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2250 108),(R Z6054 u24 24),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2955 57),Z6848,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z763,Z4084,(R Z7847 u128 128),Z763⟩,⟨Z1528,(R (R Z4765 u8 8) u72 72),Z1528,Z1528⟩,⟨Z2420,(R (R Z6195 u10 10) u74 74),Z2420,Z2420⟩,⟨Z3233,(R Z6991 u128 128),Z3233,Z3233⟩⟩,⟨⟨Z1003,Z4286,Z1003,Z1003⟩,⟨(R Z1733 u38 38),Z5117,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u116 Z2676 116),Z6494,(R u116 Z2676 116),(R u116 Z2676 116)⟩,⟨Z3432,(R Z7151 u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3724,Z7351,(R Z166 u8 8)⟩,⟨Z1232,Z4512,Z1232,Z1232⟩,⟨Z2011,Z5852,Z2011,Z2011⟩,⟨Z2856,Z6746,Z2856,Z2856⟩⟩,⟨⟨Z619,(R (R Z3982 u8 8) u72 72),(R Z7658 u24 24),Z619⟩,⟨(R u27 Z1402 27),Z4658,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2268 108),Z6072,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6885,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z4131,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨Z1547,(R (R Z4809 u8 8) u72 72),Z1547,Z1547⟩,⟨(R u80 Z2470 80),(R (R Z6226 u10 10) u74 74),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3271,Z7028,Z3271,Z3271⟩⟩,⟨⟨Z1032,Z4327,Z1032,Z1032⟩,⟨Z1813,Z5210,Z1813,Z1813⟩,⟨(R u116 Z2693 116),Z6561,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3495,(R (R (R Z7203 u10 10) u24 24) u74 74),Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36172 ok36172)
