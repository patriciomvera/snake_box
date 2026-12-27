import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s22817 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123156980039726) (lf 57349) (lf 57349)) (node (lf 12684992653) (lf 84671790792716) (lf 12684992653) (lf 12684992653)) (lf 134154714497220) (lf 139104664527037)) (node (node (lf 927837190347636870) (lf 8265096191712208519192) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 8120639541) (lf 8781650056275731136526) (lf 8120639541) (lf 8120639541)) (lf 15369789603) (lf 3260685)) (node (node (lf 1279055281669775386) (lf 9298185919634883772444) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 9298010295745849426076) (lf 1818718) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 16040960235) (lf 3309933)) (node (node (lf 1008911880453062808) (lf 1144046259633373248) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 15503843529) (lf 2056437) (lf 116561655455828))) (node (node (node (lf 1105927) (lf 16107651130) (lf 1105927) (lf 1105927)) (node (lf 855780697969049742) (lf 130851279847436) (lf 855780697969049742) (lf 855780697969049742)) (lf 1549304248956272664) (lf 140204578824415)) (node (node (lf 14295670937) (lf 1080956280014962716) (lf 14295670937) (lf 14295670937)) (node (lf 16711622809) (lf 107762474844186) (lf 16711622809) (lf 16711622809)) (lf 15906676963) (lf 3375401)) (node (node (lf 88521357615255) (lf 9297996775047603634216) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114325179) (lf 107764756545596) (lf 17114325179) (lf 17114325179)) (lf 139104396091565) (lf 3539325)) (node (node (lf 125356406571170) (lf 1117024664016584800) (lf 125356406571170) (lf 125356406571170)) (lf 647179) (lf 7852564533) (lf 105563317338136))) (node (node (node (lf 1188972292462395396) (lf 1966280) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 132503030849705) (lf 140746884644876) (lf 132503030849705) (lf 132503030849705)) (lf 105785658228184424664121374) (lf 70926620958785)) (node (node (lf 7895918115861830975622) (lf 8412499009715336232988) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738222026797) (lf 96767761055776) (lf 35738222026797) (lf 35738222026797)) (lf 15638257891) (lf 3391803)) (node (node (lf 7010483411371519295630) (lf 1008916279237279788) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115691421857) (lf 129757942218856) (lf 106115691421857) (lf 106115691421857)) (lf 13503584176538181550126) (lf 14228217940)) (node (node (lf 1384489) (lf 78074452492296) (lf 1384489) (lf 1384489)) (lf 15906480269) (lf 141303956185273) (lf 16107405340))) (node (node (node (lf 1269899) (lf 139653010145376) (lf 1269899) (lf 1269899)) (node (lf 12685090997) (lf 129751902421006) (lf 12685090997) (lf 12685090997)) (lf 9371954918370892693662) (lf 9482770506747171700928)) (node (node (lf 87421711769747) (lf 131954818383900) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723570810925) (lf 107763951239216) (lf 68723570810925) (lf 68723570810925)) (lf 132506789404841) (lf 3244369)) (node (node (lf 10625756967207516225560) (lf 8265006138411358617658) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 9445602264933595545760) (lf 132507192107241) (lf 1035913685531148316)) (node (node (lf 101716705222793) (lf 103363220307976) (lf 101716705222793) (lf 101716705222793)) (lf 2752590) (lf 17114816731) (lf 16107503656)))) (node (node (node (node (lf 155655) (lf 136351119769646) (lf 155655) (lf 155655)) (node (lf 1433647) (lf 6493974566855176880140) (lf 1433647) (lf 1433647)) (lf 14967038103) (lf 1139548161054703804)) (node (node (lf 1269907) (lf 1080987066072563736) (lf 1269907) (lf 1269907)) (node (lf 3825541145) (lf 87971265249306) (lf 3825541145) (lf 3825541145)) (lf 1053968771944571042) (lf 3211535)) (node (node (lf 10537361549) (lf 1117024659453181980) (lf 10537361549) (lf 10537361549)) (node (lf 4362592303) (lf 2097280) (lf 4362592303) (lf 4362592303)) (lf 16846282987) (lf 3391859)) (node (node (lf 12148088995) (lf 131956429357152) (lf 12148088995) (lf 12148088995)) (lf 15503908999) (lf 2056403) (lf 131956428857440))) (node (node (node (lf 2617368583) (lf 13423345728) (lf 2617368583) (lf 2617368583)) (node (lf 1071961176664227982) (lf 8560081960708442816524) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 16846151899) (lf 1153061709118423230)) (node (node (lf 116560313385106) (lf 6862963500321660567580) (lf 116560313385106) (lf 116560313385106)) (node (lf 11585104751533025091610) (lf 127553684439066) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 15638241477) (lf 3522863)) (node (node (lf 88521357582479) (lf 1080987067146305576) (lf 88521357582479) (lf 88521357582479)) (node (lf 9371810785588751483038) (lf 129754989428796) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 130307497500845) (lf 3539327)) (node (node (lf 6912548903) (lf 9372063005305799114848) (lf 6912548903) (lf 6912548903)) (lf 1794253) (lf 16712114357) (lf 92369446043676))) (node (node (node (lf 110511187370119) (lf 123159530176596) (lf 110511187370119) (lf 110511187370119)) (node (lf 132504104607917) (lf 87970459942926) (lf 132504104607917) (lf 132504104607917)) (lf 140202833862871) (lf 141304359002305)) (node (node (lf 10805780631) (lf 9297969746852769595420) (lf 10805780631) (lf 10805780631)) (node (lf 33539064504349) (lf 8560136014899087638560) (lf 33539064504349) (lf 33539064504349)) (lf 16040911075) (lf 3408193)) (node (node (lf 8191210140627843072142) (lf 9371909854331165917228) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115557171377) (lf 140203907735783) (lf 16644137080)) (node (node (lf 10920940896786848227366) (lf 87970057289736) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 909391) (lf 136905574121656) (lf 116558836432926))) (node (node (node (lf 1206988890263601156) (lf 16108011622) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 2007221) (lf 8560081961807954444302) (lf 2007221) (lf 2007221)) (lf 8657838175) (lf 9482761497348356702400)) (node (node (lf 102815008776339) (lf 8412670146501176623132) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115557187741) (lf 140749300564016) (lf 106115557187741) (lf 106115557187741)) (lf 136904835899593) (lf 3162463)) (node (node (lf 106113677910169) (lf 8486457139288823463994) (lf 106113677910169) (lf 106113677910169)) (lf 565315) (lf 132507192074417) (lf 1008898684836642856)) (node (node (lf 8560118009301034123400) (lf 122054918258696) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6107603027) (lf 9372081034554964132026) (lf 98967589650476)))) (node (node (node (node (lf 1335431) (lf 123157382692916) (lf 1335431) (lf 1335431)) (node (lf 11142328850567594819598) (lf 8707583855704349605900) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 5839167513) (lf 14093889002893577404478)) (node (node (lf 10537345171) (lf 9371657643955939688476) (lf 10537345171) (lf 10537345171)) (node (lf 12416622761) (lf 107762474844186) (lf 12416622761) (lf 12416622761)) (lf 59930430971973) (lf 3375389)) (node (node (lf 103914654638221) (lf 8264916051025648255006) (lf 103914654638221) (lf 103914654638221)) (node (lf 4228243487) (lf 129757942218856) (lf 4228243487) (lf 4228243487)) (lf 1639378441399517284) (lf 3375481)) (node (node (lf 15369412771) (lf 1135043458961997944) (lf 15369412771) (lf 15369412771)) (lf 126458200129670) (lf 8389599349) (lf 136355549110392))) (node (node (node (lf 1122439) (lf 136352327729216) (lf 1122439) (lf 1122439)) (node (lf 35737416622121) (lf 8781496932788888633356) (lf 35737416622121) (lf 35737416622121)) (lf 1126021967331868826) (lf 70927023841401)) (node (node (lf 1677910023) (lf 8264916049926136627228) (lf 1677910023) (lf 1677910023)) (node (lf 138001528610971) (lf 96767761055776) (lf 138001528610971) (lf 138001528610971)) (lf 16443547845) (lf 3391797)) (node (node (lf 122608365609119) (lf 6862999537914772619308) (lf 122608365609119) (lf 122608365609119)) (node (lf 70922862567473) (lf 130855037943876) (lf 70922862567473) (lf 70922862567473)) (lf 9298240007368015970476) (lf 10604339230)) (node (node (lf 11342766215) (lf 1117024664419237990) (lf 11342766215) (lf 11342766215)) (lf 1925327) (lf 16443547861) (lf 102265050841116))) (node (node (node (lf 109962438189190) (lf 123159664394326) (lf 109962438189190) (lf 109962438189190)) (node (lf 1080961229026328744) (lf 87970459942926) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 140202699612375) (lf 141304224751841)) (node (node (lf 12416458905) (lf 8264979100320919928860) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860061) (lf 8781532972581023940640) (lf 68723570860061) (lf 68723570860061)) (lf 66527500755045) (lf 3195205)) (node (node (lf 35736342749213) (lf 1117002670428586030) (lf 35736342749213) (lf 35736342749213)) (lf 141300197728433) (lf 131407411994799) (lf 109961364463640)) (node (node (lf 97318121824393) (lf 8707583853505326350344) (lf 97318121824393) (lf 97318121824393)) (lf 7449731087) (lf 8389615675) (lf 136350046027806))) (node (node (node (lf 112161729912970) (lf 17047617662) (lf 112161729912970) (lf 112161729912970)) (node (lf 1515671) (lf 107761669537806) (lf 1515671) (lf 1515671)) (lf 8657838113) (lf 3383707)) (node (node (lf 8043618172539944263818) (lf 8265105201110486532124) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 139101174472877) (lf 127555966140476) (lf 139101174472877) (lf 139101174472877)) (lf 132506789159081) (lf 3391845)) (node (node (lf 123705863938201) (lf 131954818678848) (lf 123705863938201) (lf 123705863938201)) (lf 1459221259480481796) (lf 141303419347121) (lf 1135006071473012788)) (node (node (lf 59926672416781) (lf 8781695088973470040072) (lf 59926672416781) (lf 59926672416781)) (lf 14698602707) (lf 114852675792889672658419772) (lf 117659287601196)))) (node (node (node (node (lf 89070240874630) (lf 13423296570) (lf 89070240874630) (lf 89070240874630)) (node (lf 131404458762415) (lf 1146892) (lf 131404458762415) (lf 131404458762415)) (lf 8120967253) (lf 141304358985967)) (node (node (lf 14295474323) (lf 7822176177757792567324) (lf 14295474323) (lf 14295474323)) (node (lf 12953526425) (lf 130852219371546) (lf 12953526425) (lf 12953526425)) (lf 13134568226422340206660) (lf 3211553)) (node (node (lf 18144022454287) (lf 900814494748737576) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953575583) (lf 107763951239216) (lf 12953575583) (lf 12953575583)) (lf 139104396091621) (lf 3219847)) (node (node (lf 15369412781) (lf 9150593983432754987092) (lf 15369412781) (lf 15369412781)) (lf 15638012041) (lf 8389566565) (lf 1144052853146370172))) (node (node (node (lf 1237127) (lf 14362935382) (lf 1237127) (lf 1237127)) (node (lf 1369129474381430824) (lf 122055186694156) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 69825498701855) (lf 70927023611969)) (node (node (lf 14429642899) (lf 9150359765465805717532) (lf 14429642899) (lf 14429642899)) (node (lf 137451571470490) (lf 122056528871456) (lf 137451571470490) (lf 137451571470490)) (lf 13208364209916567371814) (lf 3359031)) (node (node (lf 122606218076303) (lf 7084387488397454164012) (lf 122606218076303) (lf 122606218076303)) (node (lf 96718788228421268288241712) (lf 127558247841886) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 69826438291503) (lf 12080734260)) (node (node (lf 11745419399) (lf 76974940848136) (lf 11745419399) (lf 11745419399)) (lf 1925259) (lf 8658034793) (lf 117658213859356))) (node (node (node (lf 122891) (lf 126458870415456) (lf 122891) (lf 122891)) (node (lf 169328817668149) (lf 103363622961166) (lf 169328817668149) (lf 169328817668149)) (lf 9371954918371161194702) (lf 141303956250817)) (node (node (lf 1269787) (lf 9297996768450533867548) (lf 1269787) (lf 1269787)) (node (lf 35738221912093) (lf 130852622024736) (lf 35738221912093) (lf 35738221912093)) (lf 1621353597059760168) (lf 3162443)) (node (node (lf 53330676293661) (lf 8265006135112823734324) (lf 53330676293661) (lf 53330676293661)) (lf 141300197695649) (lf 8855513644349823500462) (lf 109961632899100)) (node (node (lf 15637815465) (lf 122054918258696) (lf 15637815465) (lf 15637815465)) (lf 16040845519) (lf 16980599019) (lf 13423149096))) (node (node (node (lf 9961593105863866925062) (lf 963880281621315608) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 104465954029718) (lf 127552879132686) (lf 104465954029718) (lf 104465954029718)) (lf 140752589668512) (lf 3326217)) (node (node (lf 18143888236557) (lf 9371954881531346681884) (lf 18143888236557) (lf 18143888236557)) (node (lf 7084401006900703232156) (lf 1605700) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 9150666052578913616040) (lf 3539303)) (node (node (lf 1008894837821505688) (lf 9298167925027583557696) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 116561924391109) (lf 1153054011731804336) (lf 131954281373760)) (node (node (lf 15906250925) (lf 6936615359831718608908) (lf 15906250925) (lf 15906250925)) (lf 1744981) (lf 139105067180221) (lf 136350985551916))))) (node (node (node (node (node (lf 155653) (lf 125356003328046) (lf 155653) (lf 155653)) (node (lf 15906349229) (lf 8559982881516640485388) (lf 15906349229) (lf 15906349229)) (lf 1761367) (lf 1153060609606975724)) (node (node (lf 927837191354310794) (lf 9150539907251877609496) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4362543145) (lf 8707908115977032499214) (lf 4362543145) (lf 4362543145)) (lf 15772475619) (lf 3293453)) (node (node (lf 10805813403) (lf 1080990364875931676) (lf 10805813403) (lf 10805813403)) (node (lf 9298023808193998979228) (lf 1900648) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 15906726115) (lf 3285391)) (node (node (lf 1368227) (lf 1117009269243183188) (lf 1368227) (lf 1368227)) (lf 15503909065) (lf 2007267) (lf 16107765899))) (node (node (node (lf 1006706695) (lf 136351925076026) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176731410598) (lf 140746884644876) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 1549304248956256280) (lf 140204578824383)) (node (node (lf 14295670941) (lf 9150341751067296202780) (lf 14295670941) (lf 14295670941)) (node (lf 9150449853405299277976) (lf 8191237158922709663770) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 15369789637) (lf 3457321)) (node (node (lf 88521357615247) (lf 131954818482216) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819226783) (lf 8560172059089269456956) (lf 12819226783) (lf 12819226783)) (lf 132507057627309) (lf 3359103)) (node (node (lf 125356406571176) (lf 1135039062526099552) (lf 125356406571176) (lf 125356406571176)) (lf 876635) (lf 16980582645) (lf 13423018008))) (node (node (node (lf 1188972293469052934) (lf 16644636792) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 132504104607919) (lf 8707863078881247084556) (lf 132504104607919) (lf 132504104607919)) (lf 105785658228184424395685918) (lf 14167680482238421467232)) (node (node (lf 1253401) (lf 6862999529118679597084) (lf 1253401) (lf 1253401)) (node (lf 35738222026781) (lf 8560081971703559094304) (lf 35738222026781) (lf 35738222026781)) (lf 16040927463) (lf 3522875)) (node (node (lf 8191075032088930599054) (lf 1035937877001551916) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691323553) (lf 140753058660456) (lf 106115691323553) (lf 106115691323553)) (lf 132507192090855) (lf 15033524320)) (node (node (lf 26940786663433) (lf 8559928836122088685576) (lf 26940786663433) (lf 26940786663433)) (lf 129756131000460) (lf 140754200461544) (lf 136349911810076))) (node (node (node (lf 1155085) (lf 16107995236) (lf 1155085) (lf 1155085)) (node (lf 1515701) (lf 130851414065166) (lf 1515701) (lf 1515701)) (lf 9371950412022486253726) (lf 9482770506747171569856)) (node (node (lf 102815008792731) (lf 1117002669220626460) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570810909) (lf 1441840) (lf 68723570810909) (lf 68723570810909)) (lf 136904835915977) (lf 3293521)) (node (node (lf 88521357631641) (lf 9298023806540972556346) (lf 88521357631641) (lf 88521357631641)) (lf 9445602264933595480224) (lf 141303419363565) (lf 131951865454620)) (node (node (lf 128105521225897) (lf 8707709954294892953608) (lf 128105521225897) (lf 128105521225897)) (lf 22549364814) (lf 17114816699) (lf 136350717116456)))) (node (node (node (node (lf 548871) (lf 102266661453876) (lf 548871) (lf 548871)) (node (lf 61026184060943) (lf 6936696424625011425292) (lf 61026184060943) (lf 61026184060943)) (lf 122060220809366) (lf 1153060609204256956)) (node (node (lf 1728659) (lf 9150593950447406153752) (lf 1728659) (lf 1728659)) (node (lf 8120639529) (lf 8707583863400931000346) (lf 8120639529) (lf 8120639529)) (lf 1876069) (lf 3326223)) (node (node (lf 12684861595) (lf 9298275991627431346204) (lf 12684861595) (lf 12684861595)) (node (lf 8523358271) (lf 127558247841886) (lf 8523358271) (lf 8523358271)) (lf 1126030764565946594) (lf 3473779)) (node (node (lf 15369314467) (lf 1117015866312949856) (lf 15369314467) (lf 15369314467)) (lf 126458200178888) (lf 1859795) (lf 1117015862219309152))) (node (node (node (lf 9597689991) (lf 117660629778496) (lf 9597689991) (lf 9597689991)) (node (lf 1450033) (lf 7231970430594467725324) (lf 1450033) (lf 1450033)) (lf 14967070875) (lf 1153061708313116862)) (node (node (lf 116560313417874) (lf 7084324429206577840156) (lf 116560313417874) (lf 116560313417874)) (node (lf 105016045559963) (lf 129752707727386) (lf 105016045559963) (lf 105016045559963)) (lf 134706081079493) (lf 3211569)) (node (node (lf 122606352326807) (lf 1080989266169593896) (lf 122606352326807) (lf 122606352326807)) (node (lf 1581121) (lf 130854501072956) (lf 1581121) (lf 1581121)) (lf 9298240007368016167116) (lf 3309953)) (node (node (lf 6912598055) (lf 9372081019704308629600) (lf 6912598055) (lf 6912598055)) (lf 1925325) (lf 16980549861) (lf 94568469331996))) (node (node (node (lf 110512261243017) (lf 16107864148) (lf 110512261243017) (lf 110512261243017)) (node (lf 132504104607913) (lf 6493974567954688507918) (lf 132504104607913) (lf 132504104607913)) (lf 123710025162911) (lf 141304358969569)) (node (node (lf 10268893321) (lf 7084387479601361141788) (lf 10268893321) (lf 10268893321)) (node (lf 68723570860085) (lf 8707709967489032486944) (lf 68723570860085) (lf 68723570860085)) (lf 16040911015) (lf 3522881)) (node (node (lf 8191210140077751713934) (lf 9150593961442522431532) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115557171361) (lf 132507192058031) (lf 16912572540)) (node (node (lf 11879653543) (lf 6936696422425988169736) (lf 11879653543) (lf 11879653543)) (lf 647183) (lf 140754200363192) (lf 117658348077086))) (node (node (node (lf 1206988891270258698) (lf 136354877866086) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1396149973103722518) (lf 7231970431693979353102) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 6510338081) (lf 3252619)) (node (node (lf 120409073901723) (lf 8486457122796149047324) (lf 120409073901723) (lf 120409073901723)) (node (lf 139101174472891) (lf 107764756545596) (lf 139101174472891) (lf 139101174472891)) (lf 136904835899561) (lf 3318163)) (node (node (lf 123705863954585) (lf 9150539925943575281722) (lf 123705863954585) (lf 123705863954585)) (lf 1613893) (lf 141303419363505) (lf 837764098019508268)) (node (node (lf 1417261) (lf 127552476479496) (lf 1417261) (lf 1417261)) (lf 14430150867) (lf 2072701) (lf 102266124582956)))) (node (node (node (node (lf 1204363) (lf 16107601972) (lf 1204363) (lf 1204363)) (node (lf 97318524477583) (lf 96766418878476) (lf 97318524477583) (lf 97318524477583)) (lf 8120967255) (lf 115457138711704186097745982)) (node (node (lf 12147957907) (lf 6346436651858344083484) (lf 12147957907) (lf 12147957907)) (node (lf 12416622745) (lf 1261594) (lf 12416622745) (lf 12416622745)) (lf 64328745918533) (lf 3490077)) (node (node (lf 12684861581) (lf 9371720695450234617886) (lf 12684861581) (lf 12684861581)) (node (lf 8523341871) (lf 130857453863016) (lf 8523341871) (lf 8523341871)) (lf 1639370194860933164) (lf 3408249)) (node (node (lf 12148121769) (lf 1144050658216755320) (lf 12148121769) (lf 12148121769)) (lf 126458200178822) (lf 8121131109) (lf 138554572365948))) (node (node (node (lf 10134610055) (lf 138551351017536) (lf 10134610055) (lf 10134610055)) (node (lf 35737416605737) (lf 107761535320076) (lf 35737416605737) (lf 35737416605737)) (lf 1826911) (lf 70927023841345)) (node (node (lf 10671562903) (lf 8412490002516081475612) (lf 10671562903) (lf 10671562903)) (node (lf 104466222637210) (lf 103364830920736) (lf 104466222637210) (lf 104466222637210)) (lf 9003074085041039229124) (lf 3473717)) (node (node (lf 87421577519247) (lf 7084360466799689891884) (lf 87421577519247) (lf 87421577519247)) (node (lf 70922862567457) (lf 140750642741316) (lf 70922862567457) (lf 70922862567457)) (lf 9298226494919463764140) (lf 11275427880)) (node (node (lf 15503532199) (lf 1135043461646352504) (lf 15503532199) (lf 15503532199)) (lf 1695883) (lf 16443547829) (lf 105563585773596))) (node (node (node (lf 900812294652502150) (lf 16107880534) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1080969475564880044) (lf 8560009904213916385294) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 122610245099679) (lf 141304224751809)) (node (node (lf 12416393353) (lf 8412553052910864777244) (lf 12416393353) (lf 12416393353)) (node (lf 35738221977645) (lf 122056528871456) (lf 35738221977645) (lf 35738221977645)) (lf 57731273498665) (lf 3227973)) (node (node (lf 53328528793629) (lf 7084387492795500675124) (lf 53328528793629) (lf 53328528793629)) (lf 141300197728417) (lf 140203773452463) (lf 756690508633669660)) (node (node (lf 128104447402121) (lf 96766150443016) (lf 128104447402121) (lf 128104447402121)) (lf 1827023) (lf 8523833435) (lf 139648580960286))) (node (node (node (lf 918828892453707914) (lf 138555109113976) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1564839) (lf 8191237152325639897102) (lf 1564839) (lf 1564839)) (lf 141302345490593) (lf 3178761)) (node (node (lf 8043618171440365453450) (lf 9371909845535072895004) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472861) (lf 129754989428796) (lf 139101174472861) (lf 139101174472861)) (lf 136904835670185) (lf 3457381)) (node (node (lf 123708011454621) (lf 1144024269400817728) (lf 123708011454621) (lf 123708011454621)) (lf 117111747322053) (lf 141303419314353) (lf 954865384912748602)) (node (node (lf 59927477723149) (lf 9445795890026731372552) (lf 59927477723149) (lf 59927477723149)) (lf 14430134419) (lf 14020102025499227619388) (lf 123156845821996)))) (node (node (node (node (lf 872488965) (lf 116560715481146) (lf 872488965) (lf 872488965)) (node (lf 131403519221903) (lf 122055186694156) (lf 131403519221903) (lf 131403519221903)) (lf 6510256153) (lf 141304358887647)) (node (node (lf 14295670931) (lf 8264898035527627112476) (lf 14295670931) (lf 14295670931)) (node (lf 16711688377) (lf 96767358402586) (lf 16711688377) (lf 16711688377)) (lf 13134604255219359170628) (lf 3244321)) (node (node (lf 52229017165851) (lf 900815594260381736) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114341567) (lf 122057602613296) (lf 17114341567) (lf 17114341567)) (lf 132507057823949) (lf 3375485)) (node (node (lf 98967590600866) (lf 1080987070233313366) (lf 98967590600866) (lf 98967590600866)) (lf 127556839309448) (lf 8389566549) (lf 85772107743256))) (node (node (node (lf 1368199) (lf 15034024032) (lf 1368199) (lf 1368199)) (node (lf 1369129474381414440) (lf 127552744914956) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 69825364418591) (lf 70926889590881)) (node (node (lf 10671546503) (lf 9297933718055750565916) (lf 10671546503) (lf 10671546503)) (node (lf 137451705688218) (lf 127554087092256) (lf 137451705688218) (lf 137451705688218)) (lf 1612345848116297766) (lf 3424567)) (node (node (lf 122608365592731) (lf 9297996777246626889772) (lf 122608365592731) (lf 122608365592731)) (node (lf 96718788228421268288241696) (lf 129757271130206) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 13503584176538450182222) (lf 12483387450)) (node (node (lf 15503581351) (lf 6936606350433440595976) (lf 15503581351) (lf 15503581351)) (lf 1053962173398220938) (lf 13872528070710125199416) (lf 123155772080156))) (node (node (node (lf 221195) (lf 16107962464) (lf 221195) (lf 221195)) (node (lf 1387172460931514421) (lf 107761669537806) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 8265145767599913156766) (lf 141303956119745)) (node (node (lf 32437673631771) (lf 9298023790048298139676) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723839311917) (lf 140748226822176) (lf 68723839311917) (lf 68723839311917)) (lf 1621361843598311464) (lf 3195211)) (node (node (lf 10625612834976808796184) (lf 9298023803242437673012) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 141300197630113) (lf 9372026984762365821102) (lf 954848892238331932)) (node (node (lf 12416524425) (lf 127552476479496) (lf 12416524425) (lf 12416524425)) (lf 14966972559) (lf 16980599003) (lf 123156577386536))) (node (node (node (lf 9961593105864873598986) (lf 1008916277895102488) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1515577) (lf 129751902421006) (lf 1515577) (lf 1515577)) (lf 17181712544) (lf 3178765)) (node (node (lf 33537319477275) (lf 8486529180390187106332) (lf 33537319477275) (lf 33537319477275)) (node (lf 9298023808194401697964) (lf 122058944790596) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 7449976939) (lf 3309929)) (node (node (lf 8265006124671624773784) (lf 9371954901322555981888) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 125358017413317) (lf 1153054011597586608) (lf 1116998270033264704)) (node (node (lf 103915728511117) (lf 78074720927756) (lf 103915728511117) (lf 103915728511117)) (lf 5704933445) (lf 141304224719085) (lf 138550008840236))))) (node (node (node (node (node (lf 548869) (lf 126455514972206) (lf 548869) (lf 548869)) (node (lf 15906218125) (lf 8707556834106585333772) (lf 15906218125) (lf 15906218125)) (lf 14967038163) (lf 1153060609606975676)) (node (node (lf 7600842271574514024582) (lf 8265105198911463276568) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4362543129) (lf 8781713106670514438158) (lf 4362543129) (lf 4362543129)) (lf 15504007331) (lf 3326221)) (node (node (lf 88521223397517) (lf 9150620974244193681436) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564735) (lf 1933420) (lf 1564735) (lf 1564735)) (lf 16846266603) (lf 3309935)) (node (node (lf 1859747) (lf 1008923977697722454) (lf 1859747) (lf 1859747)) (lf 14430052487) (lf 2007251) (lf 136352864755832))) (node (node (node (lf 1543577607) (lf 138550948364346) (lf 1543577607) (lf 1543577607)) (node (lf 1071953480082833550) (lf 96766418878476) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 6376087579) (lf 140203773386943)) (node (node (lf 98966516727954) (lf 9297915703657241051164) (lf 98966516727954) (lf 98966516727954)) (node (lf 34638710399003) (lf 8560172040397571784730) (lf 34638710399003) (lf 34638710399003)) (lf 130307766132933) (lf 3359023)) (node (node (lf 105014166282395) (lf 1135017068535447592) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114325167) (lf 122058407919676) (lf 17114325167) (lf 17114325167)) (lf 139104127590605) (lf 3383707)) (node (node (lf 1368103) (lf 1144046261780856928) (lf 1368103) (lf 1368103)) (lf 12175328519692063621130) (lf 16712114405) (lf 123155503644696))) (node (node (node (lf 1188972293469052932) (lf 16913072252) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 106114751766697) (lf 7231817309306648477710) (lf 106114751766697) (lf 106114751766697)) (lf 123710025195735) (lf 141304359002361)) (node (node (lf 2214797321) (lf 7084360458003596869660) (lf 2214797321) (lf 2214797321)) (node (lf 68723839311931) (lf 103364830920736) (lf 68723839311931) (lf 68723839311931)) (lf 131407277777063) (lf 3350935)) (node (node (lf 8191210140627843104918) (lf 1117002670294368300) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197744817) (lf 130857722298476) (lf 141300197744817) (lf 141300197744817)) (lf 140203907735787) (lf 15301959780)) (node (node (lf 57727649128457) (lf 84671522357256) (lf 57727649128457) (lf 57727649128457)) (lf 1695823) (lf 1153058410180968632) (lf 138548935098396))) (node (node (node (lf 24740957888517) (lf 136354743648356) (lf 24740957888517) (lf 24740957888517)) (node (lf 1548469) (lf 140747018862606) (lf 1548469) (lf 1548469)) (lf 1843297) (lf 9482770506746634698944)) (node (node (lf 120407194837147) (lf 1135017067730141212) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723570745373) (lf 127555160834096) (lf 68723570745373) (lf 68723570745373)) (lf 136905372803301) (lf 3342673)) (node (node (lf 106113677910173) (lf 1035937877941076026) (lf 106113677910173) (lf 106113677910173)) (lf 9445602264933327044768) (lf 132507192107185) (lf 1116978478823964700)) (node (node (lf 128104984289417) (lf 107761266884616) (lf 128104984289417) (lf 128104984289417)) (lf 22549364814) (lf 16846250171) (lf 138549740404776)))) (node (node (node (node (lf 1138823) (lf 105565196386356) (lf 1138823) (lf 1138823)) (node (lf 61026049777679) (lf 87970325725196) (lf 61026049777679) (lf 61026049777679)) (lf 6510272597) (lf 2089087)) (node (node (lf 14161207443) (lf 7895918118056491204636) (lf 14161207443) (lf 14161207443)) (node (lf 8120639513) (lf 96767358402586) (lf 8120639513) (lf 8120639513)) (lf 59930430972003) (lf 3162395)) (node (node (lf 10805813389) (lf 7822176178857304195102) (lf 10805813389) (lf 10805813389)) (node (lf 4228341791) (lf 129757271130206) (lf 4228341791) (lf 4228341791)) (lf 1941613) (lf 3539315)) (node (node (lf 12148121763) (lf 131956697792612) (lf 12148121763) (lf 12148121763)) (lf 117661570236550) (lf 137455329886418) (lf 1135030260728823904))) (node (node (node (lf 10134560903) (lf 123158187999296) (lf 10134560903) (lf 10134560903)) (node (lf 26941189365801) (lf 103363488743436) (lf 26941189365801) (lf 26941189365801)) (lf 14698569883) (lf 1148555359906676926)) (node (node (lf 116560313417880) (lf 900814493943431196) (lf 116560313417880) (lf 116560313417880)) (node (lf 138001528627387) (lf 130852219371546) (lf 138001528627387) (lf 138001528627387)) (lf 16443613413) (lf 3309873)) (node (node (lf 105014166282383) (lf 1080990365681238056) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356260897) (lf 122058944790596) (lf 35738356260897) (lf 35738356260897)) (lf 9298240007368016167084) (lf 10201686040)) (node (node (lf 11342766243) (lf 1080990369707769956) (lf 11342766243) (lf 11342766243)) (lf 1679499) (lf 16980549845) (lf 95667980976156))) (node (node (node (lf 92369178402950) (lf 138552693194836) (lf 92369178402950) (lf 92369178402950)) (node (lf 864788446912544936) (lf 6936696425724523053070) (lf 864788446912544936) (lf 864788446912544936)) (lf 123710025097375) (lf 141304358969537)) (node (node (lf 88520954929289) (lf 900822190524940316) (lf 88520954929289) (lf 88520954929289)) (node (lf 33539064438813) (lf 107762877497376) (lf 33539064438813) (lf 33539064438813)) (lf 1071984270166999206) (lf 3547567)) (node (node (lf 1318945) (lf 9298167914032467279916) (lf 1318945) (lf 1318945)) (lf 141300197728441) (lf 140203907735759) (lf 17046790270)) (node (node (lf 11342766217) (lf 87970057289736) (lf 11342766217) (lf 11342766217)) (lf 7449862223) (lf 8523849851) (lf 123155906297886))) (node (node (node (lf 94568470126730) (lf 16644964472) (lf 94568470126730) (lf 94568470126730)) (node (lf 1564857) (lf 103363622961166) (lf 1564857) (lf 1564857)) (lf 1056865) (lf 3318163)) (node (node (lf 6862900449933387776138) (lf 9150539909450900865052) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139100906021045) (lf 1540156) (lf 139100906021045) (lf 139100906021045)) (lf 136905372803273) (lf 3514795)) (node (node (lf 123708011454623) (lf 1080987068354265146) (lf 123708011454623) (lf 123708011454623)) (lf 1459221260487139394) (lf 141303419347177) (lf 1008900883859898412)) (node (node (lf 33538393350157) (lf 140746616209416) (lf 33538393350157) (lf 33538393350157)) (lf 14698586323) (lf 68727732019261) (lf 105564659515436)))) (node (node (node (node (lf 1335435) (lf 138550545711156) (lf 1335435) (lf 1335435)) (node (lf 131403519221927) (lf 103363488743436) (lf 131403519221927) (lf 131403519221927)) (lf 6510272537) (lf 14093889002892771967038)) (node (node (lf 14295441555) (lf 6862945485923151052828) (lf 14295441555) (lf 14295441555)) (node (lf 16711622837) (lf 127553684439066) (lf 16711622837) (lf 16711622837)) (lf 107598678076773038304280644) (lf 3522845)) (node (node (lf 846764701413228684) (lf 131954818400286) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953575611) (lf 140753058660456) (lf 12953575611) (lf 12953575611)) (lf 1639378441399517228) (lf 3449251)) (node (node (lf 15369347241) (lf 8265105231896812109908) (lf 15369347241) (lf 15369347241)) (lf 15638012101) (lf 8121131093) (lf 1135043454868357240))) (node (node (node (lf 11208351879) (lf 139650862661696) (lf 11208351879) (lf 11208351879)) (node (lf 1369121227842879528) (lf 8191237151226128269324) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 69825498701911) (lf 70927023808609)) (node (node (lf 14429659287) (lf 8486276978811053899804) (lf 14429659287) (lf 14429659287)) (node (lf 137451705696443) (lf 107762877497376) (lf 137451705696443) (lf 137451705696443)) (lf 1892455) (lf 3506485)) (node (node (lf 122606218076311) (lf 8264952087519248678956) (lf 122606218076311) (lf 122606218076311)) (node (lf 70922862534705) (lf 8781650085962545086532) (lf 70922862534705) (lf 70922862534705)) (lf 9298240007367613317292) (lf 11543863340)) (node (node (lf 11745419427) (lf 1144050660901109880) (lf 11745419427) (lf 11745419427)) (lf 1925339) (lf 16443416757) (lf 13423050780))) (node (node (node (lf 109962438312073) (lf 139652339056726) (lf 109962438312073) (lf 109962438312073)) (node (lf 1080969475564880040) (lf 8707583856803861233678) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 140202699612319) (lf 141304224686273)) (node (node (lf 101715631349897) (lf 8486340029205837201436) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738221977629) (lf 127554087092256) (lf 35738221977629) (lf 35738221977629)) (lf 66527500754985) (lf 3293509)) (node (node (lf 53328528793625) (lf 8264979113515059462196) (lf 53328528793625) (lf 53328528793625)) (lf 106115288670369) (lf 9372026984762366017742) (lf 774704907143184412)) (node (node (lf 12416589993) (lf 103363220307976) (lf 12416589993) (lf 12416589993)) (lf 1958095) (lf 8523833403) (lf 94569274638376))) (node (node (node (lf 1171471) (lf 139654620758136) (lf 1171471) (lf 1171471)) (node (lf 1564823) (lf 8560172033800502018062) (lf 1564823) (lf 1564823)) (lf 17181712606) (lf 3211529)) (node (node (lf 8043618172539877081226) (lf 8486511165991677591580) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139100905971869) (lf 130854501072956) (lf 139100905971869) (lf 139100905971869)) (lf 9150666052579048063144) (lf 3359079)) (node (node (lf 123708011454617) (lf 1080987068756918336) (lf 123708011454617) (lf 123708011454617)) (lf 125907840344261) (lf 1153054011731837160) (lf 1135009370007896122)) (node (node (lf 12685025453) (lf 78074720927756) (lf 12685025453) (lf 12685025453)) (lf 14698569875) (lf 141304224768237) (lf 125355869110316)))) (node (node (node (node (lf 4630585349) (lf 123157785346106) (lf 4630585349) (lf 4630585349)) (node (lf 131403384938639) (lf 127552744914956) (lf 131403384938639) (lf 131403384938639)) (lf 8120868889) (lf 141304358887615)) (node (node (lf 12147990681) (lf 8412471988117571960860) (lf 12147990681) (lf 12147990681)) (node (lf 12416524441) (lf 103364428267546) (lf 12416524441) (lf 12416524441)) (lf 13134604257418583777348) (lf 3277089)) (node (node (lf 52229017165839) (lf 900822191330246696) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819325103) (lf 127555160834096) (lf 12819325103) (lf 12819325103)) (lf 132507057823917) (lf 3391869)) (node (node (lf 125355869667490) (lf 9150593984532266614870) (lf 125355869667490) (lf 125355869667490)) (lf 745551) (lf 8389566517) (lf 94568200896536))) (node (node (node (lf 1122313) (lf 15302459492) (lf 1122313) (lf 1122313)) (node (lf 106114751783085) (lf 129751768203276) (lf 106114751783085) (lf 106114751783085)) (lf 105785658228184424664186958) (lf 70926889590849)) (node (node (lf 14429708439) (lf 9371720694350722990108) (lf 14429708439) (lf 14429708439)) (node (lf 1548349) (lf 129753110380576) (lf 1548349) (lf 1548349)) (lf 1612349146651181094) (lf 3522871)) (node (node (lf 122606218043535) (lf 8265006130714777223212) (lf 122606218043535) (lf 122606218043535)) (node (lf 96718788228421268019740704) (lf 130856782774366) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 13503516619794991923246) (lf 12886040640)) (node (node (lf 15503515783) (lf 76974940848136) (lf 15503515783) (lf 15503515783)) (lf 15906480325) (lf 141303956283625) (lf 125354795368476))) (node (node (node (lf 1155211) (lf 136354475212896) (lf 1155211) (lf 1155211)) (node (lf 169332575764533) (lf 1163278) (lf 169332575764533) (lf 169332575764533)) (lf 9371954918371161194654) (lf 141303419248833)) (node (node (lf 85232590831888008332066826) (lf 1026930676673052700) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723839311901) (lf 9445732852826087604256) (lf 68723839311901) (lf 68723839311901)) (lf 132506789404901) (lf 3178833)) (node (node (lf 10625756950164884652056) (lf 1080987067951611956) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 7121298999747529801888) (lf 9372026984762097385646) (lf 963856091493089308)) (node (node (lf 15637881001) (lf 129751499767816) (lf 15637881001) (lf 15637881001)) (lf 16040714383) (lf 16980598971) (lf 125355600674856))) (node (node (node (lf 783713206178758790) (lf 1117002668952191000) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362543157) (lf 130851414065166) (lf 4362543157) (lf 4362543157)) (lf 6913040483) (lf 3195149)) (node (node (lf 33537051025421) (lf 1080989265364287516) (lf 33537051025421) (lf 33537051025421)) (node (lf 9298023808194401697948) (lf 129755526299716) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 7449960547) (lf 3178861)) (node (node (lf 1008911880453079196) (lf 1117024661869101120) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 125358554284229) (lf 958563) (lf 1135012668542779456)) (node (node (lf 130304812916909) (lf 8781289767206029213708) (lf 130304812916909) (lf 130304812916909)) (lf 14295916741) (lf 141304224719037) (lf 98967723868206))))) (node (node (node (node (node (lf 90119) (lf 16107552814) (lf 90119) (lf 90119)) (node (lf 130304812884109) (lf 87970325725196) (lf 130304812884109) (lf 130304812884109)) (lf 14430134423) (lf 1153060609606910140)) (node (node (lf 1237139) (lf 9150548914451132366872) (lf 1237139) (lf 1237139)) (node (lf 8120705081) (lf 87971265249306) (lf 8120705081) (lf 8120705081)) (lf 15772442787) (lf 3162383)) (node (node (lf 103914654638235) (lf 9298194926834138529820) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362592315) (lf 1949806) (lf 4362592315) (lf 4362592315)) (lf 16040943843) (lf 3482023)) (node (node (lf 11611218083) (lf 1117010368754810966) (lf 11611218083) (lf 11611218083)) (lf 15503794311) (lf 2056419) (lf 138551888011388))) (node (node (node (lf 2617319431) (lf 139650460008506) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176731410574) (lf 8191147079233580695564) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 14967070931) (lf 1153061709118554334)) (node (node (lf 116558702772370) (lf 6641602571436743295004) (lf 116558702772370) (lf 116558702772370)) (node (lf 1414197357364871227) (lf 122056126218266) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 15906709733) (lf 3440943)) (node (node (lf 122606352326811) (lf 1144024267790204968) (lf 122606352326811) (lf 122606352326811)) (node (lf 17114325151) (lf 127555966140476) (lf 17114325151) (lf 17114325151)) (lf 139104127590573) (lf 3408255)) (node (node (lf 3154452519) (lf 9298276029010826690656) (lf 3154452519) (lf 3154452519)) (lf 1695949) (lf 16712114389) (lf 16107372568))) (node (node (node (lf 92919001325703) (lf 17047289982) (lf 92919001325703) (lf 92919001325703)) (node (lf 132503030833321) (lf 84671925010446) (lf 132503030833321) (lf 132503030833321)) (lf 123710025195679) (lf 141304359002337)) (node (node (lf 3825410057) (lf 9150395794262824747036) (lf 3825410057) (lf 3825410057)) (node (lf 33539064504365) (lf 8191201133424225517600) (lf 33539064504365) (lf 33539064504365)) (lf 15638257831) (lf 3375425)) (node (node (lf 8191210140627843104910) (lf 8265105209906579554348) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 141300197744801) (lf 8781713150650979549278) (lf 141300197744801) (lf 141300197744801)) (lf 132507192090799) (lf 1966219)) (node (node (lf 10920724719606218145800) (lf 84671522357256) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 778319) (lf 140754200461496) (lf 139648446742556))) (node (node (node (lf 1206980094170578948) (lf 139653278580836) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16443220149) (lf 96766553096206) (lf 16443220149) (lf 16443220149)) (lf 794719) (lf 9482770504547611443392)) (node (node (lf 120409073885339) (lf 1144024266984898588) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115557187765) (lf 129754184122416) (lf 106115557187765) (lf 106115557187765)) (lf 132506789388489) (lf 3227993)) (node (node (lf 123705863954589) (lf 131954818629690) (lf 123705863954589) (lf 123705863954589)) (lf 9445602263833815416992) (lf 141303419363561) (lf 1134992877333479452)) (node (node (lf 128105521160329) (lf 8560172030501967134728) (lf 128105521160329) (lf 128105521160329)) (lf 2752608) (lf 16846119099) (lf 139649252048936)))) (node (node (node (node (lf 1204359) (lf 13423247412) (lf 1204359) (lf 1204359)) (node (lf 11142112670088899641358) (lf 8191075021639542636556) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 8120885333) (lf 70927023726687)) (node (node (lf 14161240211) (lf 8264852999531353325596) (lf 14161240211) (lf 14161240211)) (node (lf 12953526453) (lf 103364428267546) (lf 12953526453) (lf 12953526453)) (lf 59930162520133) (lf 3195163)) (node (node (lf 12684894365) (lf 7895981169550786134046) (lf 12684894365) (lf 12684894365)) (node (lf 8523341883) (lf 130856782774366) (lf 8523341883) (lf 8523341883)) (lf 59930565189677) (lf 3252619)) (node (node (lf 15369347235) (lf 136355549610104) (lf 15369347235) (lf 15369347235)) (lf 126457663258758) (lf 2007157) (lf 1144037459983581280))) (node (node (node (lf 11208302727) (lf 16107700288) (lf 11208302727) (lf 11208302727)) (node (lf 35737416622125) (lf 8560136003903971360780) (lf 35737416622125) (lf 35737416622125)) (lf 16846119067) (lf 2105473)) (node (node (lf 2080579607) (lf 7822194192156302082076) (lf 2080579607) (lf 2080579607)) (node (lf 138001394393243) (lf 140747824168986) (lf 138001394393243) (lf 138001394393243)) (lf 15906676933) (lf 3375413)) (node (node (lf 122606352326799) (lf 1117024660258488360) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738221944865) (lf 127556503011396) (lf 35738221944865) (lf 35738221944865)) (lf 8855504637150434525356) (lf 10470121500)) (node (node (lf 11745435815) (lf 1117024664285020260) (lf 11745435815) (lf 11745435815)) (lf 1794255) (lf 16980549813) (lf 98966515908636))) (node (node (node (lf 109961364447366) (lf 139652204838996) (lf 109961364447366) (lf 109961364447366)) (node (lf 8855301943827497320616) (lf 7231844330904412749838) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 140202833862815) (lf 141304358904001)) (node (node (lf 10805780617) (lf 7822257242551085383708) (lf 10805780617) (lf 10805780617)) (node (lf 68723570860077) (lf 8191237162221244547104) (lf 68723570860077) (lf 68723570860077)) (lf 1908841) (lf 3178821)) (node (node (lf 18144022470681) (lf 9371954890327439704108) (lf 18144022470681) (lf 18144022470681)) (lf 106115557105825) (lf 140203907735727) (lf 702645114081869848)) (node (node (lf 15637749927) (lf 8560009900915381501960) (lf 15637749927) (lf 15637749927)) (lf 6375989263) (lf 8389615707) (lf 16107421726))) (node (node (node (lf 112160656171146) (lf 16913399932) (lf 112160656171146) (lf 112160656171146)) (node (lf 1515687) (lf 8560136005003482988558) (lf 1515687) (lf 1515687)) (lf 794657) (lf 3547567)) (node (node (lf 8043492070650799079562) (lf 9298113862040845713436) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139101174472885) (lf 122058407919676) (lf 139101174472885) (lf 139101174472885)) (lf 136905372803241) (lf 3375461)) (node (node (lf 106113677893785) (lf 9298167921729048674362) (lf 106113677893785) (lf 106113677893785)) (lf 1459212463387459588) (lf 132507057856689) (lf 1135001673426501676)) (node (node (lf 59927477755949) (lf 8707908112678497615880) (lf 59927477755949) (lf 59927477755949)) (lf 14295916691) (lf 70926889492541) (lf 13423181868)))) (node (node (node (node (lf 1335443) (lf 105565599039546) (lf 1335443) (lf 1335443)) (node (lf 105015240155279) (lf 107761535320076) (lf 105015240155279) (lf 105015240155279)) (lf 8120885273) (lf 14093884496544365527102)) (node (node (lf 12147990675) (lf 900812294920142876) (lf 12147990675) (lf 12147990675)) (node (lf 12953526441) (lf 129752707727386) (lf 12953526441) (lf 12953526441)) (lf 13134604257418583777378) (lf 3178785)) (node (node (lf 1302559) (lf 9150539910550412492830) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 130857722298476) (lf 12953575599) (lf 12953575599)) (lf 139104127639781) (lf 3187075)) (node (node (lf 15369412777) (lf 9150548947436481200212) (lf 15369412777) (lf 15369412777)) (lf 13490495625) (lf 8121131061) (lf 1144050654123114616))) (node (node (node (lf 1171591) (lf 14228717652) (lf 1171591) (lf 1171591)) (node (lf 1369129474381430828) (lf 8560172032700990390284) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 53332690001951) (lf 70927023808577)) (node (node (lf 10671546515) (lf 1080958479038251036) (lf 10671546515) (lf 10671546515)) (node (lf 1126004373065261210) (lf 1310752) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1612349146718330978) (lf 3522869)) (node (node (lf 105014032031887) (lf 9297969755648862617644) (lf 105014032031887) (lf 105014032031887)) (node (lf 70922862469153) (lf 9445732872617296904260) (lf 70922862469153) (lf 70922862469153)) (lf 1957999) (lf 11678081070)) (node (node (lf 15503515811) (lf 1144052859924365436) (lf 15503515811) (lf 15503515811)) (lf 1794187) (lf 9298276040562678857908) (lf 116558702215196))) (node (node (node (lf 106507) (lf 125359358771296) (lf 106507) (lf 106507)) (node (lf 1080969475564863656) (lf 96766553096206) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 140202699579551) (lf 141304224555201)) (node (node (lf 828750302635278472) (lf 9150422815860589019164) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723839311925) (lf 129753110380576) (lf 68723839311925) (lf 68723839311925)) (lf 66527500738601) (lf 3342661)) (node (node (lf 53328528777241) (lf 9297996781644673400884) (lf 53328528777241) (lf 53328528777241)) (lf 141300197695665) (lf 9372026984762366017710) (lf 837755301926486044)) (node (node (lf 11879653513) (lf 1114120) (lf 11879653513) (lf 11879653513)) (lf 1695887) (lf 17114833147) (lf 95668786282536))) (node (node (node (lf 9961593097067773902854) (lf 139654889193596) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1368215) (lf 122055320911886) (lf 1368215) (lf 1368215)) (lf 15101313184) (lf 3227913)) (node (node (lf 1286173) (lf 9298167905236374257692) (lf 1286173) (lf 1286173)) (node (lf 139100905906333) (lf 140750105870396) (lf 139100905906333) (lf 139100905906333)) (lf 9150666052579047833768) (lf 3408231)) (node (node (lf 864779649745649816) (lf 9150593972437638709312) (lf 864779649745649816) (lf 864779649745649816)) (lf 125908377215173) (lf 1085498367919587504) (lf 1008911878976176192)) (node (node (lf 11879686285) (lf 6493893502061884063756) (lf 11879686285) (lf 11879686285)) (lf 981902380739747986) (lf 141304224768189) (lf 16107536428)))) (node (node (node (node (lf 4630618117) (lf 125356808634426) (lf 4630618117) (lf 4630618117)) (node (lf 131404458745999) (lf 129751768203276) (lf 131404458745999) (lf 131404458745999)) (lf 8120967193) (lf 141304358756543)) (node (node (lf 14295474329) (lf 8486258964412544385052) (lf 14295474329) (lf 14295474329)) (node (lf 16711622825) (lf 8707709964190497603610) (lf 16711622825) (lf 16711622825)) (lf 15638241507) (lf 3326241)) (node (node (lf 52228882915343) (lf 7822257249148155150376) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325087) (lf 129754184122416) (lf 12819325087) (lf 12819325087)) (lf 139104396091597) (lf 3416479)) (node (node (lf 125356406538402) (lf 1080989269927690336) (lf 125356406538402) (lf 125356406538402)) (lf 876623) (lf 7852564565) (lf 95667712540696))) (node (node (node (lf 1188963496369373188) (lf 15436677222) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 106114751783081) (lf 130851279847436) (lf 106114751783081) (lf 106114751783081)) (lf 105784551419033653416149022) (lf 70926889394241)) (node (node (lf 14429642887) (lf 900815593455075356) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026805) (lf 130852622024736) (lf 35738222026805) (lf 35738222026805)) (lf 131407277777123) (lf 3359035)) (node (node (lf 122608365592719) (lf 9298023798844391161900) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115691421873) (lf 140752387571806) (lf 106115691421873) (lf 106115691421873)) (lf 13503584176538449985582) (lf 1638539)) (node (node (lf 8486285992611741450374) (lf 78074452492296) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13758931085) (lf 136905641238713) (lf 126454307012636))) (node (node (node (lf 1171595) (lf 138553498501216) (lf 1171595) (lf 1171595)) (node (lf 12685090997) (lf 127552879132686) (lf 12685090997) (lf 12685090997)) (lf 9371954918371161129118) (lf 9482770506747171700960)) (node (node (lf 85232590957989897477251082) (lf 1035937875927810076) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 33538661785629) (lf 103365904662576) (lf 33538661785629) (lf 33538661785629)) (lf 128108608659625) (lf 3211601)) (node (node (lf 10625756967207516225564) (lf 9298167918430513791028) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 9445602264933595545776) (lf 9372022478413690945710) (lf 1008892087766876188)) (node (node (lf 15637749897) (lf 130851011411976) (lf 15637749897) (lf 15637749897)) (lf 22549364814) (lf 17114816747) (lf 126455112319016))) (node (node (node (lf 927828394254614662) (lf 7896161310237346398232) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3825639465) (lf 140747018862606) (lf 3825639465) (lf 3825639465)) (lf 15504023779) (lf 3244301)) (node (node (lf 33537319477261) (lf 9150611967044938924060) (lf 33537319477261) (lf 33537319477261)) (node (lf 9298023808194401632412) (lf 130855037943876) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 8255299691) (lf 3195245)) (node (node (lf 1008911880453079192) (lf 1135039060378615872) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 125358554316997) (lf 1666398940121808978) (lf 1144019867797536832)) (node (node (lf 130304007577741) (lf 6936669403027247153164) (lf 130304007577741) (lf 130304007577741)) (lf 16443416773) (lf 141304224653501) (lf 13423198254))))))
set_option maxRecDepth 524288 in
private def p22817 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf2c1cf86a903e6145403585ed0d0619ec37587170d5a1a3406f82a50c36018c31786a903e614541628613156e186c0978a670e020d6c2b5838312e11aa656b812f14f5184e1d583a7046e08ec10481a70abe08441c186a90d9a1ca4309897311ce059408a49c18796296c05883c908ca0ea41d389c117ea117a4e0c9c1016117de05883cb08ca0ea41d385f7077e2fec538861b08be270609785fd88de2b322fbc3c9079611941d483a713f628fc237861b141a04bc22f44bd8c36117a246c0b117ee0f241e5846507520e9c031848d14fa186c22f8459180e02f4202846f0786294453c8a7b06a604c438083890992132c1c182790bee198c332829f0542014c2b589c1097a299a2fbc5f70bfa1632380cc0714f20eac1d3855f0aaa08242b58a6703e22ddc4e086f980620e5c1c7448d88ca02c45fb83a9074e1c0430d845f08b204bc237803700c6301455a8037074e2b5c37c838309191be601b83ab074e0e3c2af83970412086c4e686f91581301e1d583a70ace130c2aa4c05874e0f0c6008ad48e0300dc1e480b1075a0e9c2378ad90dfb04bc03f40038dfa1c0438b86eb0d1a1a0c00146fb8df601a2058cbf701622ffa601c1f504992d761a3835904f11bee5ae85148df307c45bb44bd838a1f62246cb810a962102058c3c70162031e2378ad281630f1c1df8a39074e2cf4601803718022ce41d68b8100fe086c10e8b1b006e0f1c05889e90f2a0e5c06a804e8163006c0e283c707920e7c59d81f100d22ddc341867d0dd61c6438086ad0df619d4289823b0082011424683090162009c063841f04d6136c35e86f90979300e1e383cb14ed2cf61e383c916792dde00d81c516ed30062618395071d2ffe1e38afa97ef2ffc5fb83bd17f6158c4204bff877a11b45994bf7877a0f1c5fb8b2c97fb1bac3564bf7877a0eac1d38bf717f6158c30d83830aa92fee1e48b3097f3186c32f4bf7877a0f2423283a9074e11645fac61b16612fce2368467167d2fc65a98279071e0e440d683b307a600641f9840a8f33079c06980528f2b04a409682788f271bac3804791877e01ca230c29d01ad117623083af08b91e2e05c840a8d730c8435c477f811200623bec29f03d11dee3ca877b0efa18c43bf477b8c6e18f43cc46878f261e42113c03f0d0e1c5c33941478ef6051c113878a97df2ee43a44bed80462fae034867d0e3219d401f4be986d2007c1ef836f17cf1b4436f4be5803e2f8e0348be187be2f7e34286c50dc91dae18f82b28d231a4408046778e1e19da3abc7490c761d0a3aac76b0eae0b3c3aa476b85a20b943b54bdd844206ec2aa4bd9876e0ecc22f8bd908b11bfe38c86fe97b70a845b34bd980c2017c18c80bd02811c8e138826d02811b1e36387250e451dee0a3877a97af0a7c2e24bd584ea0d925e9c17306c5000e033800301b91b4638c86d097a30da45e5c01f1796019a5e7c4f317152f361b4806917970dbc5e4c6850d8a1b5a365c6cb0d9a1c8235fc7250d7d2f1e1918220978b0bb45cf4bc3845e1cda5e0c73d0e9218dc3a64bbf862e06bc11f8220975713ac2e24b89835e0882192c3250ab11de63c487910c821de25b2c2970636092c1af46b78d6e2e223c7c1c904d62d9435046b797561e3a337c66f0d6d2ef62eb86269777146430347938f2618f43bc4bb98e9618f439e46a38e0e1a8a3c7c77f0c821e3a5dbc5ab0c092eae31a86370eed1e360308baa828f051c3c6863d0eed051e31d86410ef9050e0a18275028d2ed62d585190966161c3014bb38b5e18125d8c5af0bae18125d7caa9147603e456a4bad88fe12ca5d5c31505652ea62d482950b891ac638f86b08d73178c31446718ce21ae413546f58e4a1bd25d3c5a30b891be633786f8974b175c2c64ba3818209e23cbc5e30b191dc616982db0ee11e563ca87970c661dea5d0c1f315bd089e31f8794844b089413982268c17060c0df4121824a048413c46078c1616043034b9f8bba0ae25cec0b517370fac2054b998b4a22024dac5ad0c1112160db848509990d9e2368a7e86c70d9c136836293670a7c2d385c892fb25f44d9863313692e5e2d884b2972b0a740f44b93821a01be02e806e86af0d5c1a2827889b31b5426c866d8cda1bea5c8c05d040a0f0403846d38e1e1b4a5c7c29703d21c56139835e8d770a6c2e546a78d4e1c5435d4b8d80ba0efc0384b8b853e172a5c4c7970f1618e43bd4b87852e0a740bf45458a8a0eec1f884510bc2102c13a8628970b16042c48400911707dc0384887853a220e05a80d691030a7c2e4440d9102220c443840d11152e0e15085ca910b0a842e4488190fe2214207888090ff104c20c887e9703017c0404b7f83762df623f84cc96f716942e14b79817a115c193840b0b1218a25bbc069046a1aae33e87190d552dd602f807f0102014402780bd06460a745a94b7386d2124400e83708cd701a433f866b0da60dc25b8c3ed0b192dbe28083ba96db109c2c64b6b841601e25b4c42b077501a602b806896cf168c2e3407980b201e25b2c7250d712d8e0eb805096af0c9c2eb8b5696c31c5c3434b5f819a09e25aec7010dd61a0a5adc59b0be52d6618382c1054d2d5e22786470c512d56048801896a706cc13c4b5187ba02125a7c18b003126c61df837a925f26c4269892e969b06cc2664b4b816a102a5a4c1870031) (ReplayFast.packedGroup 6 0xf7403f4ced806600d413c4cd5877a3352675c3a9085e10b4674c4a306fd30f609b8c3c99cf0ff42514ce581a600ba671c011033d3386065827899bf00ec13c4cdd879e047403b4cdb863e0ad266cc50116d301845b44cd7863e25ca66ac4af193d334e14980d699a3007c2488bc99792019a43fc3d510fd333e1e08b92999b0f041028072999714046284cb78b5232da664c3cf023e01ea663c061011202940c48018998b02942da80a68d1b04bc1ed868c99870f7404087950d1931a61ee8c6897932f241b84cc18a0a32fe281858c997b0ef41dd4cbb899a162c20546438b72190a65cc1c1008132a61de8ca898c714041ea856118c513060c284c1091132de14a85c6996b005c0ce4cb3885a163224bc6f70de2125a658c1f903b232be0ce8017014d327e28081f9193d32b62fd858c99570ef41cb8ca9895e0dea653c0cf18fd31160fc8c44994b12bc1bf462d8cd2199c2eb862c8de70c842f1862c8db7125c37986da99470e9c1d8852e994301fc0198278993f15942974c8187a2320264ec3db08bd311e15185710ade2dea622c56503ae09446228257042a311c5afc0d516bd326e20480c0993315bc253852e89570ef425585330b5a0dfa64bc5ad0c0932560fb806c98ff0e5c018804e897b159c25e861b18fd324e30d8458856f179c15b4c9184f2323e05b80bb003132365b0807699170efc5c9438b89860e2a5b4c3d916d132265ce838c990f31541b84c85805e0132641c3bf00dd32060118b6a98ff0ed42aa44bf830a12fa384c7090ded31f60818c6e8d931b043644c7b842e0ad263cc18300311ca61fe858c8d871b0c3944c0182063002251c4a30962163263bc61b0cc931d6018839700a131ce011803e98e3075c0264c6f811203ba636c01b00cd31ae067804c98d3086c5c04c67803e0dba632c12b04f1318e261855898c3008c03b4c47988e013262fc1f10919317606480d104f1310e1ea838c897f127c25f84889863008c03c4c1387ae020a600c089014d2fde000807897a3178c19082b49797002403b4b75802e0292445c4fb041614fa43fc4c3071d1cae01b86c483a307440f082788e4b0f5c01b807e8e3f006c621454d80562dd22a2c54d0a891c7602b8bca8e3307bc61a471786d2304a309c1f10c251c3e02b8bd0897b0f6425e470d87b22fda383c05d11151bb620f887e86df0da41b7436d86d20db21b8c36906e1037602d80dc80f7016403d407780b201da033c05700cd01ae02b806a8d9b0f6c61846c587aa3002361c6cd0d851a5636686948d171b1434543a58e320e92349c6ed0d251bce38386f28e131c7c384470b8e3e1c72378c71f0de11b0638f86c08d4b1c9435246eb8dd61caa373c70f0dcd1b6638b86d88dd31c5c374457f8e1a15fa36dc70b0afd0e9636d83a48db31b641d24bab80c2017c0a14b99820a01bc1d480ee8f2301743c8478b87e61e2a14fc29f17552d963278b6481e3018407840ed80c203b2079c06101e503d603080f480fb017c03e4b5180be2d42042c05f010903be03080ee80e70174039406d80ba01b203fc05f00fd01c602e807081030f7404044eb89d62e6262dc4cb037d316613c80d118af098c0524c558da219d2629c4b106fd31461ea83ba989f16e44364c4d8426182a625c21304f11c1637587049893183c29f4c41819e3102623c355005f00b40174c458686086412a402f805e09e2620cc41014d310e06f803f05121e3a620c00f009919e636286788d0b1a1436286e507c130fe0ee82788103017c01a821d010130f609982788cd7007c33546bd822a1eaa0f3c1e704f109ae13586cd0d791a3e38c868e9877005c0544c3180be10ac09c8c30987328b461bcac501f22a7261ac1f1142930ce0e280428cfb1c6433e4337866e2bda618c0ef001e01fa617ca3901fa2a9a616c5e10c5130ae00d81c500d21aac11d40b1803602c2614c1ef0fed309e015804c856f0c7c15b4c25818a00fa544ca8901fe03ec5004a89941a03f45444c23906a20b431a883098430cbc11b4c1f82fa05e414c835e983b098c0cd4c1b87d6163260cc1db01a6013260bc56704f2170433047098e1215fa60ac109011202aa353c0110339084613586a70421304e00f84910cd516fe0628042808b007c2df8068808701140008042982306bc1114c0f854209e234fc6c50d3d30361dd8c0b8a12141c2c6408380be020a604c32f02bd301603083ba97f7071402044bd88e612f25fbc62508bd2fd62a383ba9383186c2ad49738bba0ad24b8c29906b9239e06982788e07033c027470180562e0234ec7030d391bf636f86fb88de0f9a356c47107cd17b602e85ec8d530efc254837a8d1b017c2f6461380360d9a2fbc46d07cd17b6015807e8b7f1a1436286e507cd123600d806887430f9c11d839d97fa1b8a1b3c39f0df502c6033867b0cfa1c5c38c868d0cea03740048040800711bc00183cb06ce02c400183ad074e00dc37e846d15b50a962df858c81bf006c020400381620ea41d384650006116430d845b08de037a001c46f138202c42fb848d17ee0f241e5800301be0eb41d38a7d006e01fa06fc3c9079629f40978ad880070f2c23283a9074e186c22f80df054a03f400142a5854a294409c8a88854b04bc0938a4681bf29b40978ac480070e741d083a70752119430d845f022e000c06c83c70792)) (q (ReplayFast.packedGroup 6 0x2bc38f4dff812600626fec0c3195d359e1e38d669bf7008c66e4df983e21c5a687c1c51a1e2dca6fbc4d110d20e0c0d98853172a105c3d34df58f4e105c4294df38f4a105c42845c38b4e170a688c2091a21049e21581269be30ef41bf4ca5877a329215bc39706f103ae07582b69bdf022407a4ded879e01da687cd0f0dad1b0e0158c688c2305a46bc455d861e175415386c30c21155e2ae83b10aad01ce1e080728d970224076462b807631e22e6c62b0d720c6c17f430b8b9a1b2c18545f38ba217ca61cc06100ba2f665448c3887670edc1d98bd902d2117a6f5c59309ae0a2e14585ba97bb0ee41d9805f17ba0892363c0bd0295185636386148d5f1afc3574de984ca06826f3c31d044113ce2d384f286770a1c2c882c50ba20cec365c6cb0be137962778b8a9bc7165c12d4de183ae06726efc5d10551377618e855a9bb7005465b8b8b033d1d8626a87609ab315946ac42958b520a542e44dd987720eb40fc853097331d0c00c4105824604145cc806f001e0e9c03f4d4d8646013c0288d4d01a606bc13c4dd78b722172355c23b0d5601aa6eac5a71109374e13a840a9aeb097c0ed819a892b12546ba85ba9ba3013c278804c9b9f0f2c01181c501bd37360e78dcb898e182a6e4c0690cfa1b7c6984dc7884e1162058c057016135861e78d609b8b08040384dc38dc21bea220c0370dc6110438283a30a75370601880509b7f086c69e46738ce600fa6dec1eb049936ee08b80c302f536e60448c7d085a36de6628401014d36d60088485071d36ce30789a89b630f2c01183e11a46010206fc3e11a46037a088c11100d936be132819a9b5b042c3664dab821e0d4c1814da9839a060c0cd4da7810e032c0544541895a12842c6444187ae1b8c36e87050dd2110421e8117080602141c98209096a15026d2c1670e49000e1f0800307cd2cd61e483c7166934be1d48d2e835306a425d4da38306316225dc47d09750bc617886069b430f241f14d9f88de031464944ff89f613fc36d49999332340a6cec01d06dd366e0f8806886cf07c41b34d99817a102a6cbc4a70a59365626e8b7e9b27048c3924d7d88de03146be83e69b2304bc3924d8f8bfe14b26c6c34903aa095a6c5c39506f5362600d8c9299bf00e466f4d87877e0de26c2c0b308b5360e61d81a09b030ad40794d7f81f235126becd23008535ee01b83d707190e2e1ea838a9af30a641b04d7784ea09b406b4d758de21c4a6b9c7c30f6e103c3dc4c9380460f2c649803e97d7008c00d8bea9ae31f0c20c87ba9adf045c5a84cdb81e6336c0774d6d88de0f7a6b5c0a91ad3005c0cf4d6788d60f7a6b2c2c11019358e1e583de9ac3047c6304d5f8382010a301c5ad0c05357604a80189263102c20648ab85b20b7c1668952914f24c46ad88a7057e22aa6adc93105860b244994d5983f234da6abcb111aab07cc578493989861564110803708160e4a498c8a912620b5449c4d1583da2e84573493b9a2a24fc49b82bf1275345668a8939059624ca68ac2c505ae24c2643c01d190e345269dc37117ce0f7a68ac01d007d01e61e58078844f0f2c011822700f1340e24883709793158c69b498b803e2f224c3c0b900312616264839290fb02dc00c487b8b9a34ec2f9870b0e4d21e643c898510f6104c43e4985882e10544c54879930a21e420f8986979b0f2c03d43e588ce0f1c1f2499d87960f824cccbe707c1265e2cb8d028cdf19bc390490389aa240a4cac6bf0e35263e00f8bcc92cf008c020491580720e3a470c0231a711bb627185c88823259c47080db1229103620686ed131e10542088998931f265c20d899c8ddb107437684171329263668a80a69247248c4c684d7131d354e27d83c90db1110e08b840308852f2e5e580dc9aa30f2c6304d4f8646088a6a4c67d16c235240334d4d817602cc027454d872e15326a5c01b004630c403b80df007e0c44057822d034e1c7a6a4c00100ed351e5f3836e9a8b007c03341ff878207fa29ac19b033a13945d444f389e62202296c52d075614d26a1c54b0bb706ec26640f1885603c20dac019036a09e22ecc5d90bb60eea150c2a101ad350600881a09a7f087c096808290ff0e64018887e8cd70da43354d3d806e0f5c5c04d3b8b9a1842185c63306160cea69cc3cb07c234a403c4d378a0214c269ac5d70c5134ce2b283dd0ab134c61e483e099ff33fc6374d2f876a14ba394c3ff0e51324e69183de991b0f646494673991a19ca093c103024e31ba658c4a7196132fe29a852f0bb232fa696c1d903f2095a695cc8d0db9349e08c83cb1a4e0f7a694c68b0dc9349e36e8b6118c1349608c80769a4719e43724d2192e603d268fcbdf00d132760978c9c9a3b10ac0a44d1b833202b268cc5010ab5345e0ed81cd1692345604382788013002461246a9872a1aa2689c019012e0682688c1c104a1343e33c80409a1b312c685c13d00fd34263688370982b30540cc87909a0f17b41918700981b0f546064d05841601ea66bc0f319ae03ba2a6c3d700620e3c2a6838c96d70f445b54d03850216ea680c277044533fe18f80f283ff07fc03841e78056312c0e880d3184d074e0e981e6989701fc6258b8099fb087410f827899f7021467cc13d027e09e2625c323189533de1dd80f30bca0ad267ac08b080a0fda679c0c302b933c60c8801899df) (q (ReplayFast.packedGroup 6 0x11bc0f383670bd60f1c1e2868317fa3a2c1b5803710fe35bc69e8209046e0cac06387251a7a0c8c05e808108ae305c56d4e8d878e119c5f246fd8cfa1bf2745c1051d12007c6cd867f0da6340c33e86df0df62aea744c1051d223a3436f867d0da2007c0338c6707f23a240f68e8a9d23041400f80690cfa1b7c7464e8f81fa03e45654e8d8df62af2745ca971c622bca744c0f915790bae18a82eb12e53a1e0c280189d0b135c47e413d879204f2741c3c90d8513fe00f899889fb13f427f4e81851e09e2270c4e10aed2d1e1e38b469cff077c27c4e7d806e0f5c1c78d3d0376353a73dc3cd0db139e604584009ce3153c2a984f4827b13ec29e4105827a28647388e7b160a041473c4e7b9cf20f1c1f086df0da236741fc810d010234fc1ee8ca118ba39d273ccd91160139de5c282ba820b0f1c1f086dd06d2041458384fb0db22a4a73ac263015939c609e8e6b13ad131e0408d3f16be39c2088c2010221074e0c980ac825b0f5c1c78725098e04b409481d316be0152152c279187e0a9427a4e73836a06ec3c583929ce300ac737804d07ae1c940e6812d194139be06a8e329cdb0c5c1af4e6b984e07340ed87950e49394e1328113015a02ac06180170086070472944b98cba0d8a09ec13d143212e45714e698bca0ae26b7c38d0726130c1cd457f89960e4a25cc4b9156d136e20e84da84d709ac1f4857e91071e2c05580a70526220a25cc9d7160a35bc25c8e619a622c1a25cc6df0dc61b945fe869f1cc212e45764e61803a1b441b8848b1b3a0fe473044d9830a122225cc32f09b2082425c4d6f960a275c37d801d0dbe1b446ce837107f2122c73086e317fa2bb419784d904121b9434f86e10cee03142378c2502c200846b744b99826045c06284b893b3130c1c949c593b21b344e24e678c4217a2732c01701553986100811304ca39760558df5802e068225cc46f02c1125e23e8497097136de1318d6a98af034c62b4d0184ea34026a6cdf510d90e761f0839d0469341e089806c9843032c04380a69833076c0e682788e03042c07945ed816609e226cc1ef184105660658087018104f650c83d70e0217b46a683991a0e00ac02f84d91832398409e857704de07340c181bb0c563214729839301220d740ac8abc983313641eb85ed1a9a0e643808d071cca11dc7338abc89b30f5c3808d4d073217b4683802b00be1364730813d0aee09bc0e68183037618ac6428e53072602441ae8ab702b339743e08159105d13661eb87010bda35341cc8d0700be11dc7328e6709b202243158c1889b30f5c68385ed1a9a0e64015805f028a02f405b8db7072600640e08189096a369c1fc8abb092213641b64e679cc6216a732c3d7005615dc2a580810726306405e81449cc711ac0634e61827e1c94040813c9b87340c3698dc29cbb112c42d413d805604f472e4c198056306461e4c1d83b6307272fc0170335397660c8278981303ec604413f827e396e10f8c129cb31e2c00c4e5784ca0bea72acd530db9394e1008dae987f073c61f44c5898a182a728c0890216029236cc05b0db1393e2158dee9a9f1c946a78d3c9a9b00ac2f68d4d0e0132e60ea8263034530de0108cb90d4d2a260318a89186d342e6f78114806700cc6854e4d84ca043c725c34f060539261d483b50a61391e72381a31a82072c0ea8d1f1941391e1318e44989700d46254e45806e1c940948c4a96572cac07e8aac964b03dc07f8c370d9a2c92721c3eb0801347e10b812d00f9078e1aa81e304ad309e0678c268107159404146c3803e079e68f83e083a3074469e821707ae36dc0f341d183c2079469e821704261c941eb86c30056387c1c9848503a1385670a8d669c830f1c36cc4250db1357e6c181a30186357a71fc1a31a8209045c04e3d8ade365a71dc1d51a6538e605b80b3014931560d181a10382005c05280ab01860fe40218c551b3938de2358471167d04ce03f8133189538d61ed813900fd38ce0ed804c9c6302240858265015532ce2178cb29c5f2f9c1f34e2d875238ae1da85329c5317745d94e2783060672712cbe100cd388e1cd838e9a67097c0d143b1874e0ec4299410785f6041c15d4ca18f2a328205dcb530725020e10d83dd0a0234cc634855b04a2094c04180bb064e0a5c5a94e218726387e05e82789c3b09e40c18dae9c370bec07183029b7317fc69a4c498792007c342806690fb0f3462441d18056017c43e81d09b6f032c6134d5b88ea05f205cc0b91b6d0c2e319830a977b040c6dc45cd977a173219dc63d067522ae4558d5a982b305428344bd87b212f270cc01d1849376e5bd8dda9a2b0af468a4ba183e22e82696c56f1a5934ce10d8d32993700e464d4c9983f23262243c4870a15081e1e082068c230c643084de38502378a0d4c4d3035126161ea89848ddb169c37642a1816a0a8269fc3dd1a7d19463288bda8a0f0efc1bf44bf8a0e12fa14fc5a5053d21de13281a2906b21d441a863d10ed385e1f08e1597ce0dc23bfc0610efd384670880529c270f2c2368be89c232f6c27c4e0f8dbe38362378d629c170dc45f38d308a1717942854db7816a101c6db4c01819e3002192c3250aa9137e23f84df16993826132862b1c0f31740524e0589520df2701c3bf0e0d0dee1cb837a840f081c0384d6d879235b2700c3d307751c7e01f8311034e) (ReplayFast.packedGroup 6 0x263e6818af091c3094412b831706ae35e212ac279042a09543c7c31b0ab51a061b8836f09160fe46574215842a1a0237ec67d1c1d1b560858c6e8d9b0d44757466b82aa074433546a58196321234ec6d30dc23832335c66b02aa075c00f8e9d09160dc436986e11c1a2972340c21904f119ae00f815503ae3a7424583710da61b84020899d1491143e00f8e9b00cd0cb67538154850703fc4f0421b9d02067a107c01f1d3a09946d7848b002e0dc405286d7018619e4639415b8382068a0aac20f02aa010400f89db0922340c36986e1133a272470a8cd101ee03e44e289be82ab083c141821b02aa1a9438b801f00d21a04196850f0d3a19fc33b81f504562bc4609811702b5143e00f80690cfa1b7c1968d670cfe19dc38b866b091630dc5a88cb91616143c67c46a59d061c5c589450f806e072c2658c4c82ab083c141801f0e2e0cb40aa8a5e865b1c5c0208aba8437083c14187171d0608244708a5f04362c4a0aac0690cfa1b7c33d8b6107962fb463081551ac50a0e107850d003e0dac0f581f3050614442df832d0a1e12445b98cd11c2a1b5c36980f701f219e437083e702ae010c0e086a515de1b3454746a584ca3a746d78017030a2e5c055450f83d607cc28885bf065a304c0f581f30b7e0cb400f850f1316385407b80f916161b3454a450f8a1a355c13281eb00ae0da4245850f1c763a7462a81cb01ee042c67c8c6d152a2c2c720867a8b7f007c6cf451180822ada141c041003e08244708283065a086c00f8b03092233447058e1501ee03e458786cd15310cb600f8a5914be12445b9899919a21b54369839f01ee1e4c37085110d5a09942f58a6506a20c0a141cabb1492124410d8e0b157d056e07f80c51c3216fc0ad8025004e0a0c196878e841f083c4c780370d4a31a400f8e9503b2007c31c848b1316385407b80f913891a9610780411391131601a84c4841f083c4c786a50dfa304c08b866b091601044f8801f00d219f436f8d670d021a74062846f164a057237ec01f1b92086c58346a5931e083c00f8dc900821a9437e49f183b23a7237ecc13006e0f5c1b58abf0ad2130c6b785571d1a115c55c46a5803e3724020821b157d083e0ec81eb131e0dac1eb803713e21a946e58c13041e15a4261824f1ade155c5bc80bd06ad083e11584cf00ea1a946098117041e07cc57a822b099e01d43528c13022e083c0ec801f0df91a960ec81f3003e086c3528af50dfb1bf463680f701f22a6474e86cd0916385458746a580ea133c11586a493e3263c0f981eb00820dac61189f11566304c01b83d703b22afc2b484c3049e35bc2ab835116f127c60ec8041003e27c2611c1d90082007c10d8abf13e32acc7598d308d4b1c9408b820f803e34c436f86e30dc21b9436887050cee1a7c1b88c25004e03142df846f02c20a0c0e486a10dea1a9425d813d0612083a4c7c01f131e27c4744801f03b2308a4f8c9bf131f007c52e83cb13e22fb44c7841b17c927c64f88a5c829f0f2c36f86dd0dc219f45b0867718da31840a78c728c9b130c2ab864d09e9308e4ce86df0da20dc4245863983e63a92091c60d184618dc31c885c808301046df81229d5f07642b982569d47040c7574e3b83ea38ea6aac13d18071c143718d3094c70d3c6014123960e01041b48d910e4a2c040918eb7084a2a4a1c8c0310721180e66f8409072501067518a63003e3ae40208d5509223afa020ceb90082007c3018ebf86e23af636986e113393aee18e82288c070d3c0f5810f04ca0be472585dd0a1a122c0d080170c0602aa75cc1f314b2007c5318a5f09220dc436a879303d6043c1328e4b0bd614441cf84fe8ce7008c3394eb780ae395672a8d309d6b099475646898cea1a246a54eb38dbe1b441b8848b1d393ac61e5899d1a5201ea757c08918b13ab65ba8dae9d57098c66f4a6394c63a9e0f28dc094c73a8c7538a629d530c747034ea783b207cc00f89f1133a1b7c368837109163a9674e89d493e30f2c26789f094c73a8c00f81f303b23a9c24583710da61b846988ea50ad2298a753ce9d14b13a960ec81f31cc22962751c01f1d12010453f8ea188da0112730c34f1cc13a7e0188b6280830104749c0cf1d253a760fa88769d2700c46384db783ea3932020ca5d1d26010400f83cb133227ac00f83cb133227c64ce86dd0dc22d8433b8d4a80833a4c52e8db7003e0f2c4cc822b00811c7e16b87e8808301a433f86770cf62d841e58dc913e2008c61880770e3e01026dbc01f079626641ad856b1d1636dc4ed4e9b8cfa1b7c4ce4e99873200c43814e97996603d2384c5d30e11351e6a383e09d2b37244ef4e9383b215cc1ad8e9103d6095a748ce8b14b937061cc8dc09d17007c744c3cb03cd39860fa82569ca336bc087826516e9305e011801f091a263c33f867d0cee1b7c60b803e9b6f07ac00f88e10412093c0e08db0982f106c6b14ad9806e0e3225ec2651ca10ed65ef8c6c820b04145714367876a0fdc605412f825e12f2082c10506ce07c45824367820a0d9c56c801f00d219f436f8e6095b3007c1b58b0503e2366c33581e7131e1a0c24583c707f22ff47358b0107ba04bc01b813f182635bc104821d081208d40e08c5d1b6e09e21e2c39b10810d9e082801f1d12366c33e86df1a620f9c2378ad9020a3a240f8801f1b3619f436f83e708da)))) (q (q (ReplayFast.packedGroup 6 0x35c052400594320014003853703a204e40b08d6d0dbe19f44e486cd00d607cc0da89e082c310cc1e4853707c21b7c33e8c6d036a2c9209cc13903a2273a09cc3c90a1a14dc03483c302722a841f080f90769001600381d1050626f4003828302c210842378da10dc219dc36e8a39000a2802210c53708de3684372869f006e0f5c02f8089003236d42428393006e017c044801907ae143474389db07fa0ffc1b9858d081610bc05e83bb090e03d2002c3c909f6109400286d88507273429b8161006e0f5c02f8e631b421b7c33e8c6d01f20a0c1c9848500320224549428381ee074444183fd081602f439241618a6e074401b83d700be0e6c56c8db51cb1002e0f98966800f0744003839500160a0c4de803708de0f5c1c784b515b2100c1e484fb1b421b8c37086e50e0a1b9c34f813d0a7608246098117089603142108161131218dc2b98a408507001c00589c3006e0f5c1ca838f096a2b646d086e30e0a04f41048c13017a11dc20583fd06fa13744c4400b83a2002c14184331a621b7c33e8c6d0f462c92005c1d100160a0e6b686df0cfa18e4141400b806e0f5c1ca838f096a2b640e88e631b421b7c371867d0e0a31b409e80f70412220c60983fd1b31001e4e2800b0dae133c2868537078604e42858a32800b001c0028c248a1711bc6d086e50d3e00740628a010e3a274209ccdad0272393c2858c130b0e31ea4e8c725022e057407d8a148017271436b89c51a6227445194007800e002c6a949d193861b9434f86df0da236741fc89d11402276e02f80890c561c940448117187a098c05580a901ee33ca4e8c3690dba13ec02d8e411435273e03489e4939b07444eb49c580d22be20dac1f5006e0f5c3808daf1b6a12141c987011b5e09941eb81d100be102420281b5094610a41bb8375187617641dd80d70bca0d244e24701806e0f5c0e581d513990abe04482af0e01273667c807e939300dc71a450b87ae017c21581391c9e142c1dd49c583ea395a4e1c46b1471120e24184cc92cf006c6e446398952076431c428380d61e8c14148ed8da20dba475c0890229226607c8aa08f4707642548e9c8e3b28ec69881d91d65089e0ec8226836b0f6c65c819d0d4e32d40c181b519f51c5e1ed8d0c8dfb04e472746d783a226e210bc5b91b6507ee0fd8d06836b017c10b81b480670f6c01946d39aae1eaa17cc10f04ca0be2367ca5101fe29b21b7c26506dd1b364e680f9138d1a767478a9f01fe2a2a344c67319691a0668e80f28cf7226447584d511d919ce0ea81cb04f119ae3d484d30f7d177659480ff15ad0dbe1b8836f09160fe472e45bf8fde092441440bb81763a42226c9e908d227b21b0caf708e211a4563432d826a09e2176c843083a1e8a107c3c9150102ee5818ea703b207ac12684a7033a060c65c8e3d017615bc15e82ed029a34b41288317041e0d82176c1eb017609341768a5d13ae007c033867f0cee19ec5b089f085db07642538cb90ade03dc07e8ab7094e06740c18d2f152604860908c6e83cb03e455541538112040c05240bb82a6297405d8b0300d2007c0f28b2905da15bc0f5801f065a053400f8a890d3a02241b8848b05eb34bc66b852c85db03dc19641e583ca07ac1b4824d0ade0bb407b871d13160fe4245852d0bfe0bd422680a9001e143e1cc8052889b2f6c1cc84f885db007c176832d8dfa019a176c01f03d615bc07c8a930d3a02241b8836f09160fe4697852d01e60bb4055424d80d22c1205dca5d02a63a9c05d8af08453033c0f0c031009902ee4e28abb079607ac00f810f019e0d3c11481770302078408b84651ac61b7c36e86d116c20dbc03d807707f208240108c2104a615c423a844d0262112c05d4229819e0d3c0bb824d022e08247584227894e3a720abce2f06e1054e0ab82270452143c0a989da8453055c52f420f845219246038c9e82af089c0ab81eb003e29641e5820f0ade0cb4033867b0cfe2d8433b871713c10cb64ea81538796007c0a7815307bd083e03485bf13c5055e0f58069003e07643668e9d0916129c1b886d30dc2055c4c580f7041e27cc2388d6282af076474e84a70659054e0a981570ce5089e2ee8af10bba07ac034801f03b21a045268acb13960f2c2b7868904a219ac33e820906de019c11383f901ee030c658468194da27840ec81eb0d9e129c0ce81830ade0f2c00f89670d0203dc033867b0cfe2d8433b87168d0307ac00f86d70d01259e62e834304ad1b5e1e586d10d111b3e0348af28cd71b3c36b8b610cf21c5a2eec1eb003e099433585dd14a6273c1e586890cfa1b44033837101ee122c62a45dd84ca07ac034810f1c9a0d3c17c89c912ce17744e18c550a32150412b82530116072c7544967821e099400f89d109160dc436b867913d6007c10781c112cd274662a89ea939307ac00f89ef150631541e5848b1a121a22335c26503d601a400f81d90346122c25383710d9e1b5c3698b610cf21b8433589c913a227c61e58d4a939309940ec819b0306043c7308a63069e0be42b48eba8cd707640348a550cd639824e2c06916211c5e4b38d11186119ae2b48d31150914462b78ca2865b01a4530415596c230c2034c15503a21444335801f00d219f436f832d0e2e383452f498f80a2339402a466b82aa07440f9832d0cd6007c4e28be7131d27160f9899d14b1) (q (ReplayFast.packedGroup 6 0x12442146758e9233c2010c843013a00843e140658a360dd41e1403f82ea035a010c29301da027443280930322325406182cd142a2754032874919e2008401f86750da20dc4575888d06861852452c89101da06340cc82490e8a22944914891832e092c43180ed81da072c44883430521224607681d719a503b6149889111e203b4446c39701ad03b6478888d091603b40c68249114b1a8c1c38dfe81db122c44880ed0d3a0674451c18311c11a7632e847a81db122c0ce818311e2224407483570c2235e418d88e1013a122c65a819d192a03b445184cf090a0e0c2b288a50d3a285c2488af3140a03ec508469d88ba093434e88f3121e07cc57548f395de03fc56748a588ba084c452824d15f5229651a84911485228e5ec866a9123223424588a3112122564798895114a0b3c44948f388ba30bc48782e5059a2482478c84309ae1f62469c89709ae238a451c2490d4e0d0c6ff81831d0122461a1888d09161a8c0db8e80911b122c0508015075a0274364819d06fe092449184cf187221ee067839a8f1b30e439746c98eca135c3a946b38c622bda269c90509a6228a340c68101d90cf648088d3059e22ca0dbc1b706791a8e495892f135d18561498cdf1bfd14e65f5824d14e90cf60de8dfe8627185441f84d511c625444c98983128a264418985390b360cf230ac7e30fbe246c44b8925124e246418985390b220cf6172887a81d31e34149831504f2027419e82b301d218aa19ec315067a31bc159433d875e0cf22ddc3150569084e10985bb11e210ec47c45bb887210dc4794213911e223421a8890806b00d4109807c8b2b06c4364433986120ce22b5c9e91861053e00d814e888b14241dd443380023052209c69f02b90cf61d48932848f02ec5174241823a29920e3c7c3038e1ef42c98deb0b761f043d484cf09a21ed43df893f04821e6c20b8246848309043dd8413048f0e0c3dc4241853a06cc02581e904821eb412587b30612091c19e84850142068219ec22b0a6e15242b587c708f611d40a684330c2a0cf20e3c7c30e5e1f042ca87af132e133c0e387b71ae6106420e87bb0f361ed422287a909aa0e0c3df4445816a0a74025839b01ae329425883750156022c3c5844508e630342ba41c78f6a133c3d781c70f7e13543d483770b6210041f789370149071e1bb8a6308fe1eb41c18b970f72147428c84170f561f143cd82e11bc60e6c359803d00961a8c3d481a7045a071a49bc04b07351b260d68018867308bc5ac86c90671120624080188b2b1f0c0cb87a9128e16ec2ca89370f6d251e3e184d50f6a1efc49b893f870635ca49bc72f0142026c3cd8cf1082e1ed41c287b88bbf177c31343dd80be0f745b7492d80d22baa30fc61f0646117a2c5c95f057e25e22c3c58b0b0e10c22c1c58b0b061002495c93712561344496493789ae13544d6493385660ad4044842f17cd244e00e8d0e8d7f0ff41ff8cbe856f0ef415b430f80022662171c6bf061d0b7e18c835e85bb087c5a842d585aa0b7417282df12b50b7616a893f05c624ca16ac2d905ba0b5449b42a9932a0aa20e4c1a7045a0722148c29104f1244617082cf12a5243e4878947122210ec4a7490f9292243c21a8912929310dc21c894892af0b0416d82d312ad25f64bf897d136e2602618c031072e31fc0288b9d09be0e4260accdd1a52359a565c3970062014a4f7cd15159525fe306897e898b18dc4f7433b839e13120fac1f51b190c1e183833a9117042460a43d187a2222a244c4a10911139614d84e4939b022467f430f861e2732612c42719e905660168158984707e471e4a51817a294249cc3d512712fc60878e0897cf018467b4bdb99be2fc2220c3cd08812e6e2ef83ba96e7152422c4b29811233fc4554b1381120424215811701dd2c3e1ee8b0b810234fc6504ad98c4a0d0c1944acb97422bca563c3970062077c254805306f60df41d38c88957f04240364ab983be370254fcb910d992a660e28d7c891306142648488952b082c69c4a8f87c2348c6394a8b821a3252542c32504412a0e2aa832518592a065bd85c306fd29961e88d0494c7152c6ca4a598b722bda52ac40b0719245648a8b9a94a3112c5cd4a4d879626640008d389437033c087817693e7004402849f1862e0c8c0bf497f92fa25fc4dbc637136d25fe318897e936f18f44db49ef8c6218d44bc45518aa206ec24142af885e0aba078cd0b01e127b621580611c0127a61e989e580620e3c26f805093c711cc63b46b58bfe2f22349c25b02021a4c35a44e58cb213942e248cb89ca2dea455c08918ae018401788ab019631e413c48ab81122e1466284bd08020fb46c048a7914e22ac46588c305822312465c2d3058e232a4edcbf310a221742078848906718c441949d182462182244c5030911273e5c0832300fd27362ea82a6939312bc0ce49c587ae39124e1c0231bd926261d583a906360c542f448db872e3a7a441c03707ae0e3a406c3d913811e8e0fc81d9094e068a38ec5c709e91b660e28db08daf34c46948c808d9b07440824639903a2044165885e8a771cec39c82bf0e7912961de84a51b15039607281148a170efc6e244dd901a205c1658832890f006c0f344218dbe352436e43b596c21b7470642838036367a0dac8db0596232a0b0c81d10220afc41641398f621ebc15f87b2800f) (ReplayFast.packedGroup 6 0x3a401a809d0eaa0a4c06b8dff0092193a31dc8d712160b3c45c44e9806a008405084e906c605d40b786158f6e32dc6b8461188321f0a274c0350c22024c04e84e90f6918461498b5d01ad01be468806f11ed16fe46f88e28b0b1ef43e184d70f5113a602e80490b0a0062189c09d062512e60ba84b8886f234c46e431381d23a0418c86ca806b3a0418c80e901ee1b2c21b817517b200d41498199004210dc0ba83630cba2f6402e865b031a064c18984e8886f03dc740831901d210dc3658bd9086e017466980310b7e37fa063c467018d16fe07b8585831a01b22b4c1850b1913a649184f90ecd10ee4e389bd01fa278221bc0e912023a0418c8347196e03dc36580a108760ecc27184e9086e15a42c28bb307a617622c2c84d0aff106443945698ad20b4440d8419104515a657b8a9d0c76036c41144e9996e207442e886107a6117c2148bb310be0b4435944e3874e0ea422f443b81ee1b2c21d8aef082233343038bf3103a0b4442f443b84862d2c2c285890c0a10ec40e87cd10be036c1688a9c887710dc21c88750832213a21bc7c9086b10643e842438876090c3e984350f9510466178aee84932bdc2348aee848710dc21c8854847b0c5c740421b844233bc11141b9862e06e474041bf97e61eea076c1bf0ec901be16788b0807f00ec1ea857e8043008404e806f196e03b401f87c281db027401080a10f6d00fe20c803f004202743dd403f8526008404e824302ea00fc433804b0e5e37fc34e80ec80df0a4c010809d0126090c1ad80d700960124037865d01da1d8c00c40ed831a228a037c06f05260284010809d04860d6c06b804901da06fe3ad84190ebd01be121829306b6035c025804900de008404e81be80df0a54274835709c6060c0378e26837f1d94076c2491bfd01be11e81be8043008407b80e9012603cc1d4806e806b03dc0364021806a03dc036802101da076651d824715e103b601a80f701d203b42b9861100da1b2c076824309ce076401a8bd90686389c74040ed83b203b40c880350436094418b861481db00d407684f5033a32dc124c18306ad03b6446803581ee32540cc8021049203b41a1835b048a086c65b803514763a040db84f4806b03b4074834302d2104406781eb0526030c2b480fd138e3a0400d803517da291a2b4c27913c200d400d8bed14d9104607b86ca81db086c1218293031a37fc02480d680df03dc0748293012601bc33a80ed1d010c4e4338dfe84970e0c231421b80c201745ec835b0496064c00a800d00be008406180cf043627ac51d8b4314f211b46c4421b868608f40cc8dcd0435092e02e805f01ee090c01080e904961d545938a2d01760e54590424b8142090c1dc83ad00c201745ec835b0c0e329464c887a84871cfc0748411013a090c19587b50b7e0b3440c424781fa2aa2121c24302ea0d6c57b846d1075090e33d809301d210441248243013a325412580210142091c2b9856f0ad212a43088af715e61b2c1898a0b13fe28c4238800513f2349c6e089ba862724b45794247992a28bc1898b231a7a091a189cca506261b4a33dc4110492092c0ce818313e61e1c74040ed8d9603cc0b4867b01d914e63d587b1059e1f1227bc8af119e0b3c47742e585ca209416687fa85cb0b9416887ea88231dbc1a18093082207e474081830396067467881b904a110463b783430126104411e823f1d02060c0dc8cf1033910463b7835b196e03a404e81690d96033c1a180210142030c27b8c950822355c3398e8104a200d40cc837d017614e44f344118822280a27bc1d909f213dc0cc888c88772184428843b0f990e461c8838d07aa1212446c8a504a11dd65528b2301fa28da3b7c76f01d202746bc8c950cea1ed21b3c3670ab51d9e593876715a91dbe149876f03ae035a3b7c345131e334a3b3c0fb155100862678295004119ee1d78c4a8c9f239446682cf11590c4e3c8831317b1183631584cc8c17132c28083d51202156a0dec90912062282076c31910c9008605088f301da027447481bd0c1a00843278c95052603a447088910c1619ec33a8e80842711741098aee8c1709cc66f860a8cf719ec20c88f509aa226a327c5b3013a0a4c12484cf01d2193c1a18e81036e16e457b8bbb0eab1d543b78775059a1d9a327c47f1af209cc26685650c9d18360de80ed0b6623cc267829306b615c4306847f0c9f2234259460d86b60d140de829311c2224406b80490c163a02189cceb01e506f604e80e911c223cc124802111220284327860d037a2414317865506251e1e1a18d76837b028407681bd16c60a4c049809d11e6092401080e90f0d193e076809d0526024c07488f30492008444880a10c9e06f45b1878781ae0d6c67884cf075a0de42dc8bb515ee1d543c341bd837a3a041a180311aed193e423864f120b243c48c890511bf225c26a88de9233259426a891c921f246426a8942920b0b3452c48e991d223ca433c049007d207e1fb85e90b1903b607488f30492008444880ed014202740ce81831202219c40f88e982ea1a7240fc857103e18d4482841911d12416124835715ee0b343fa490186363a02479c8e111220944076819910c523860108891048622943f084d510d1229618b81bb1d0100860748823114a00843fc48658d02050233ac31906861b2c5ec402181da219404986750042))) (q (ReplayFast.packedGroup 6 0xe2a14ec29d0c891a1618c816506b919ee60e801718ad19d614c831706ce09e405a8462847f0c5c11f8364848b0a5c122835e8b4b05bc4b844e58b4a1392338c68500d5197666f8392810b33b4042465b8026029232cc0c9004119562aa81bb0ab515f628085610aa9127619780ff0d55126624c857d0939194e1058afe8c9f17fc13282031b5519160d783668c77099473285848ad317e43008ca5095e0ff42b485848c2b0f2c5f146119342268c31e89748c1716e441a88730c6620c22f9c4670b8d17b60f881e68b8f2f846cd45bf86a6278a2d9cdbb00ed16be4d489ab0c7a25ea2d4c4c909b1166e138826d0291145e28b85250775164600e8e168b0b080c6f4457f84e609b40f4454388a63662287c319029113de0008d2a89df10ac07744e988e22b1202ac1d713e6015404e819a89ab00c428744d3880a0e4a23fc6370c8223e20e3c6b10e26071a0a2c9cf028911460118912887300ec265838e886f1a9c0d1809d18e110d625786bf194910861cd8d7a8833140423b847b07730f642b189c08767191469a43b1853617121bcc31b18590d9e19185ec84b7167416b825a867b10a422c43138c920bbc1af430d81c61daa05fc0bf130d0b4605380a904ca0452154c3cb079227f209ec4b502790a4e01b83d71c450a2e23e86f70de2126a11ec63d15ed084e3f187df09a21f720f2c815057e20920e4c01d00460f2c1f08d3901b636c436e81a705122d840e480770d42073e18880af0ce106f60118c86836f114461641b190ba217c3188860835b1eb427787aa80fb074403e836482eb18c43f3406580ca28ca0b4c31b0c5104060f88ae281db17845b640e983ca2b5a03ec319062e01f206dc3cb151d035e08c842080df0734713402184ca0082032c899159901261d683b90a65011e5698a3901f22a9a01ac3b109c638ac22f402180420a4c01a827306ba05d402380a1035a06c4049804900322e643a484190e8101260e78294808f0a4c010803504e60d740b7816902ea0d7c0748047009219240c180930d9600ec5cc801900ba0ecc3a6873108721042024c0470526008401a827306ba05bc0b4835f01d2012432c86cb00ca20841688a9d01b61f3a032c293004200d4139804906be196443740498092019407488230526008401a827306ba05d40748419103901960248293004200d4139835d02ea011c1af862f02d201bc2cd82d100ca1c8434a814d0202036c21a87cc80df0a4c010803504e60d740ba885f0afe0126050884d008e0a4c010803504e60d740b7816901d20284024891712d6036c16886cb153901260238293004200d4139835f0c5e0d740b480e901421644024806f09aa035c1688adf038a033c4f040d781421dcc0db896880df18bc2c8828b0e261c2c40d806585a217ca024c90d123e0c3406d82d10ba20aa42f94047808e008401a829304e60d740b78175014201bc3dd40478526008401a827306be0d740b786590f8100d602484cf052a012404e8093006a008402380d7075a0194678858480cb00d4049809d009200840238065037a0e1c21b4065852602840748035012613a404e8049067a008402380d7047a16cc0cc821310ce01940764213912e193c45f88ad045a2b7a023c4cf172a011c02581890eb2006206bc049013a00d406b8584837b06f426988fe837b06f444e84d1113d06f626a84d711f5035e18984e9013a0cf40508021037a12e402484cf012600d47408319120203a40cc80d706ce0de423f8385042618ec44a84d511aa241c16788b488ff06446ff43798eca1d843a943678b6611fc5be83870706150c67883b7103d035e2d98199004206f425c833d0092133c04e803501420de42df8bad16fa2f241b180cf01ad06f619e8049099e027401a823d01420a4c0de83670b6606440cc847f16fa1d8c69b80ed1bfe12cc433837886cf00d404e80490b52248c0de80a106fe0cf402484cf012608f4480802101420a4c27b886706cd16a6364874486cf09a46ff848507060e041b344f78cbe21ec1b1433d806a027419e87c081db133c4808191032e06f423f84cd0c162eb41ea80ed0ab637fc1d5838706f10cf60108049099e027401a865506c60cf428c857a867b02842678293019e07a421b839b1be215ea171c5d91765012614980490b5e0b8c32985c680fb00ac03e42e38042012419e82e3013a00d405087bb08321eda19ec1750cae0d8a171c035013a1f0a037c6110f6d0126024803500de0b8c06b80a1031a027407680311bfd035e04e80a1006a3a0414980d7068e1852024c29300de027401a85a9031a171c5ae80d700921cbc6ff404980921ed2171c09d006a008425c87c080df008457180e9006a13a404e8021120201bc171833d03da286219ec035013a1eaa171c48b01420cf427b88bb115e22f445488b90ba218c4171871b16b513de32e852d0cb613da32ecadf186a2bca32dc56d15e113de57b87c50f8e18c43e144ef845a1ea219ecadf09160a4c2d487ab186a2bcc29686590b8d01be274809d006a08f4480802101d201bc56f833d0b5213bc27284f7116d13be46088b3045a2bc447e84ef11390cf656f80a10f7a065c19e84f7986a2bcc2538af0867b22ec45788bd115222e4449859b0c620b8c388828a80df027401a8e8101d2028419e84f70cb605d41a3806f196e106431d465b8322) (q (ReplayFast.packedGroup 6 0x1224044810304aa0bd410c8125095a214468c403d807a15940fc8489050211dc1b6891712210db61ea81f903ae1ed4018877f00c20224315836d0d3d1ed62b282190f690db666a81d709120f54280856503f2068c2568cb3123603dc0308517091602241b6469f9876369c473436d818e0fe45c289011d2e045c490815f923a0f1c1ef86df0dca1b4434f836d02be2b3248ec91d123e057a490c32b12ae24ea48fc6990da20db4596491d941e262c567491b81122ca4055428180c20224315803d07aa15940fc8cd5121a246c1ea81f9121a3354140491b84c6337c67888e112270e6c426428187360a0240cc8110fe60b84163885f12e62072140c7ef101e0b84163884512e6206212ac08903f2244405580a507362e741c68011007219cc0cd403d807a2784577891304aa11dc140891780c20224315803103f215941ea850104c602740518cf1052a013c2068383064a387c470428180621dfc03080890c56075c1e383d50aca07e466a81a309160f7c36f86d105020fe461d8da701a6085413c87b59a320c6c127428186da2c8212ac061011218ac280856503f2122448880a513c20f540eb867b019609520dec39b0f6900f61ea81f9010600f44868cd515de244c03085650912022414080f7122e23840de89199d5633c2486c5650432346418d8252837b022448983c711c2122c1ef890d0dbe030c33e8c6d145606f44fc491781ee0f1c08b83df0dbe1b7433e8b6118da270c4fc491388d62b12426c3d50aca1a4c10c884c8d27387c2cbccdf18850a060448aef01b2244405580a508ee37541cd87b51076203c421846b0b2e0a0434949118112018413482631966273466b8cdf19e214b2487ce3715b5020e0fc8082921b0f1c1ef8bdf0112029407b8c6d1459242e3008532920f179c15a4905803a1b62481c6010b1924065e88ddd056923fe098862508b923f61cd8c4280e7042403948fb919a09dc205803e91f318bc23a48f79966332a47ac7e90fd60afc3f647438a961d0a1bfc3bd06fe14aa479c543197923be1cd873e91db158c23a48eb88ae0e4a21ec403087923a623c87da828b051403f46978d321a5c3478b61179503c621584e317a203c2219c4331c290ed61da8bcc914b04ac64d4849807e09e2406c41d10911d0e2a1839287b32fcc3a1434384320d0c12941bb88e60f642808563101a186c45281bb13e20882185c5990615041e0838e4a91cb0d4c23a45bf8ac617fc2df48e3840634ca470c52d1a5e348246cc0cf1802040c5de812511550b9e1ec842b1a322f446f7411d823a0b9a1d7c3af06f2156a1bfc8d906fd237e10188ad002e37a246ec1310e1923662ec87288fcf0ea429546ab888a1f9a255c3bd0a0212ac29785330ac61aaa46bc57f1711235610182651b05234e5f984751075191e04580890861161e2c383ba8c0b175c323860491a31dfc08a48cf8c8e34d2466ca850ab1230605488eb10ed1aae2ec860480e30f0403843db87ba0f6c35548bf83e62bb245ec9d303da2752456c265021e02922eec14d0bba22b407442af855e1ca47184569994a0ffc1fe8cc1077a12bc2b448bb821e161413280cf16e922e60f68af4916f1f6c119882c916b07b457648b398022a32458c8ed15e522be3278ade915b3a7471882af19cd22a62178728914b14042b18554914711142c6489990ae134442e48678c762b7a282c2031131140e282886689b3140c26c489f8b96313a44ecdf310b9226e2368dd69133158c6c7489788ea216a44acb5f1745224e2fa8660877314041dc4891811a30620e9c0cf03a63102446c105137d21de73a898c90eb0ea41d386250262118a222c3d90889219e21483ba90ab080c43b485181123a5c5e887971c620fb436a484f88f60d8c199882c909b0c9c68c402d802200b40dc819a904f2c4c5494825803a36c219bcb9116090cce19b8ae906662b7a40fc3d90bb21f9a40dc20714310cde19783368fcf0f645b683ba8fbf15940fe85f91a6d1f7630d84768ad3080c2b485328fa711543b147d1811a15023e7c1f9094e308c65a8d2f19ad1af65ec86bc886f075c21b47cb8bce0ae23e4c3f50a811e3e06580208b6b06740d181850b6a16323c3c7910146141a3b9c061085e3032306c3f107e6332c306476f8b62306a3b3c6330c6e21ca120cd29048116ee3658c7d085e16ea31ac81d104e18d441142c985960b243e24763985a2e6c31440f9958203e454d413d806e34f41eb8209027a0e4a3b0c2d704b51d7e5fe82388eb7007406d44f787c213dc6a3466f835e156212dc59d04b617c633785f08eb30a540cf475584e209dc0f44753829a2c92385c0870e150c4e18d8312872300c41c8474d85b62442260c01f06e1127e24f84c08e6312a46c5433b843a0cea2a1c3f10a8510e61ea84388c9b159c326460384e2180a002c14d00090b9e08f8a86851f0c5414782e706bd1c8618b878e8e370c5c110465394b6194c570471584de1c5212dc27d04b508fe14b823e8e2303fc33845ab8b5612ca1edc3db00be111621484448e17032c64d46d3831a0062364c27117a906d60da82bf05ae23622f4c6190bd11afe0478cda8d6702b473c80a48d630994101810f1d5914d614f8534811f023c2a046ab884e1502350c4290a810bb617688368d3b2bdc0f68ae88d2b29a405d8a748c8b0bdc64b438b872a) (ReplayFast.packedGroup 6 0x3324550465798ce28621dac3b514761c3c59741b997b206e2207c189032600641d6852e83730a540188051009a0e0c0508d72834b063428083d50856061c1318269007a12240d2840f0372022c049858d02ee195c4c4852a881f14041de8ca50a56028432b41b98912061c1ea8501031a10ac13480ef007a396c0d2857f064a1dd41c38389037205dc0508885106e20e42078842837309d40dc88d28eeb140413182690f821dd436983ad0a56195c43d873e8eeb098c13485010a5a195c061865910f622140be892308ca1dd451d801f048e10ec6498a6e8caf05e40bb86570c0a23120d2c18d0a020f54215818704d212240d280891185069607788c2831b061c2808263007a1d440c68781034a337c635478184c6337c13481891832064c0658c210a5e0eb40438c8f10991d461ea850109120ef4652837f0a560ff43c0866f97ba156a0c6c18704c60634043855984f20e6c21c418d807a061c131866f19be1d44131855907aa02c400a8183031a239c110852d1a322d5c18981808ea31d1c00c455987aa14043a8808704f233f426585588ea3017c315879511cd19be28083d5007a061c13181a50cd71d5433781e8834b061c13184890a1a14dc3a880870112026c13c8bd90f6e069426587bd0f7e167c33584968ea3098c66f8359031a244446143598efe00645ec872e85931ebc16487b0848b32ac3a88244817300c405c4245833e005c0c180a518ae33820c3c3d50a0200f41ac824504da10ac0c383c5019e05dc484c3471cda234e18d8d188ddb2bdc3c686ec918b39b42ad418787aa0914136827304ea00f41ac8007118a061c29681a1002e3994052825300960e420c3c3d5007a0d64122827504e609b40038031118a061c464c77f118506d63d787b10f8a1ecc0da85d104b504e609c8af6918f0f54215862504952316280842b033e39945c289010d96230e5ec87c088570c9c191855a800f07a40cf8017000d091601e835907aa09140d080170306029417a8c5d03790d661ea850109120ef4652837b06fe14ac1fe80150cb61e040cf86551729091621583d50a0202c405280ad001e005c043819f183209141ac817690331e3457b435987aa06045288254848b09141ac8b5d0cdf2d4c337478d948203f455747858cd22bdc23486108f0316b45d246ed836a231c46288c9060e230a215c3d50a021224215878d06fd10ae21586ed0ea300c460c80b9810e02e40658e3901811bb601e87c117b230e404480a50c562e52215c3d50a02338c0cf8017030639945c28901037a1b2c45580f30736150c62141bd97b210ac0de8356885738e413c81bd98ae06f21a1cbf3103102c643d80b084ef0f5421540ef996603ba0e5c65506ad00f61ea81f919aa09dc622803d095a1bb40e580970146065c04e82630f6a337c678839b0b921e143a8841d0f01072e13b856503f20d0c376803d04ee31141ea81f919aa122434581cb06aa05bc66f88d2839707e41ea85650d16335401e8277188a122412b81d50396337c62e88d3815222965c288a18ede0952426ce4301811bb62b2803d04ee1bb40c881f907aa065c3da868b04c6337c00c8dd919aa21341ad865917662e14053484d8aca00f413b86ed03f2065c12b47658a4a2edc2ec875d802a066a376cc450aca07e466a83430d131a2c052839b016310e462e403d84ee00f42b281f9193e14b41d68b9f016232e4376868b0c561a2413c46ed843204c456c468998ba2292333c61b08e6199a058c56503f209dc1a1868903f232e464f83ad0aca14b413b8c45007a020c66a84890d16337c3158d1304f2317405880c1080e0e6c1298c3b04d216342fa88d284a716b472140b187aa159462e8cdf01ee31140fc8cd5022e059c0b286c7109a095c129839303820624104855318760fe437686670eba2064058846914721c3c59640b1889a2cfc5578a41084a02c23a7c9a5134218dc4ba468983f2159429683d519aa0b9c3a786888ebb3ac4536474f8aca086468c861d17611a261ea8cd503f232e464f83ad04ee311434588e70c56244a1dac8a11d0a2422173cdf505cd092e1ea824b0aa909de01e83d5010610ac159811517b215940fc8cd5076a1a2c486868903f20f54215868b0e46219466f82770812180c0598e39109a0b4467886ed0eca1d7420b874e921b050c344468b801e005c04386730336098c13c821518b51a2639788e705c2098c12b829901490ed61ea8083085600f408a8bd90aca07e466a8c9f197214b469783ad0d1218ac4738279022e050c70f80b305a20fe45c28c970772323410484650d1628341da89fa8d171c3c34586e51ac629c2345c68b179a296a344c0870d11239e3158356885707e4486435784f2337c05c838d02b20e6a173c0a51a82068c05581d7173a09561cd838c807b00f4093803d05ce01842b280890c56095448c856500c200f417380890c560954170848919aa07e4215836d095a066c008835711c31a7c04f804c8e9b248449d874d12b60b1c4b143578112095c12883571af202a41cd86bf9c86310a1abc42b07aa186c1ab8675026a326a1b6c08912221afc5c280aa84ab02240fc8cb904a90b9e2b2821902760b9a12ac32d11c100f601e8c4504a90b860ea8cdf169d0a0614082e112be0b4c4bc42e185c20b6c4ac4281926a253416b893c84ab0f542b281f919aa))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc27780a501562f442d68bf3173a06ec427824315b90396078803d0122158c1b18501064e0c7c09a811501ca018409d8c5108f2148c28f81a3034a2e2c09cc1bb15ed04d6078831f064e00f4048856306c6122409a8bd902922e2c23d87c30f6611fc09c4149863e0c9c13685630a1a068c23d85cb0a4206ec0da4135863e0c9c1b1808901e604ec05585a708f22fcc0b0814881e3140401e8007006232ac048856306c6091407b811500c202243bf862b0d3e027c09a80f108f206e45a48c19109a2e142d682b51c5a342a0dcccab03462e145f981eb0a420ad416b8750826b02440038501007a091408a8061006203dc2b18363061a039462885230346306409a853a800f02442b1803d0912001c1348263175206e4006803b03d21a9c2918cdf199632cc3e58115057e0c8c12d41b98122158c0038ba904d200f41b18489037215fc0df825b022a025c051806110a23a5c36982b11c521634612825884b70d8c077825a837f00f40dc857f0122158c0038ba904d20d8c2448501064e0c7c19182bf022a039404b80610276314436984790a3e06fa15fc36301e62f643d987bd0f521f0c3d6833309ae08c456140f3811232cc07941b9800e098c01e80910ac60d8c24481b90eaa06240c981e90efe1af4040811502822f640bd87b30f620ccc1608ab2837302442b180071752098c134803d06c612240dc82bf022a025c04e806110a218ac74b86d304f225cc64d8258857f0d8c0bd86cb04b72f643d987bd0f521f0c19984d7157506e62b18ba904c600f41ea850103720454072809700c232f43158e1f04a906e613180d90ac60d8c24481b904b60acc0a08bd9010e1ecc3d8872f0da60b0435e425b84c609a41b18061011232cc31586d319ae03cc13c8bd1026a096623c81bf83762ba40dec90f08f223a441682330fe506e657b84e903722f6423d87ba83732bdc274826304d20d8c0308089196618ac079827917a204d423c89d081b30f5469e80810a963882003c03d0122158c1b183d5000e15fc06c800f001a350401d8523172a1df466588c1014a045423d8cd9085e039c3b18bf30f2a05264e88af681b300f4003857f0122158c244850101b21c940a4811500c202245a480f108f20d0c0dc41bb824620d20dcc47906c210043f940f188f603c45b4414986c605ec3658bd90f661ebc3d882bf029105ee15a82b30b0203be04480ee82932b7c1b186cb17b21ecc1998a4913962b246e78a0a81b300f400387550afe02442b183630a0203640a4814100c202245b4862b1692147c5ca8221198e11ec18681a515be2bdc27480eb905a200411787f281b30f54280805f1a7a152c1c988f30525001e01e80910ac60d8c28081a3033e338c2918521002e00540c18ccb01d60c14003811501ce03645b481a508f20d8456f8af7105a2074408885f066a09643578dde800f09b413a800681d7332c2b1848902f603ac23d81b9073632941ff87291966111408a8bd9037d06e623d803d06c60f542808ca9037604540738b69034a06e20ddc9330d9606f2075c0eb01ca38e4432417b87aa01fc3a18d3c812314040bd837f006217ec6358091012e103a048c37f006217ec635817b07aa00f42c580cf0a020c94048838308560b7412d88750376231c297852b179e10a4322886d0f4e1074425425b8bf614041ea858b08560dfc067803d04da24240bf803118d605ec07b84890a1a11d4317861d0ab60c7431188810b460694410881310de20bc43885d504b5188e311808b0e8e2d2438747c1964601145174623912632b433045fb87aa14042c5832502f60dfc04883830856122408a808909ba188c2c089011a16393c1d484770a56168c2fd89da81230f54280842b00621224381804f00a20454048806109ba2d242c08d2f1202342a3dfc46d16851e565f98c9705ad162e1bf803102f614042c58097013a103c026458b86fe00f4280858b0f2a1ede1ea84c7006231ac38181cd119a0e0c0ac8c188f2b0dfc2c5817b02060acc01880f7007a05946358c190f0b04ac29dc53b0e1f1c3c20087818f020b1c6b2478190160b4c40b440188022b7a387c8f50ea114ee0f58d170a761d422c5c37f006205ec08a806101121dfc315869f0f021c3a16bc2d70b1625ba16bc78505ae0b2c4b0478592aa0b144ac470f822a022465583d50a0212245c289010e1d1e060bd837f022a0184044862b00621dfc34f809f009a306409a877588ee031c42d475195de0f1c3388a2c86ff05ec1bf80a3013a329414a82ed87360bb226ec42b1d2e0ac4480437f807a137428083d50afe12240cf801506fe0f12311c1150a0210ac311855b063a1c3e74b8d0b0b5a1f9a311c5010c3a2f443118d0b192e1f9a302c6050caf195410d855a8c0b0c4c302817e89bb00f43a883c4880322d451643b58caa08842ad41e595de2bdc23489d083732bbc57b84691075069626e81e5058a0b5c405418d8f0a2bba0c3c6690c3232b20bdc3d50a0212240c38269031a0c9421581a502f6022404580930b1a188c2ad831702ee00c45ec81b9009e064c1c1852d1a5e118c2fa8477037d05ee0c383d50a0206940188cab031a10ac72d832504c609a401e848901de103c14a81b9019e014c05383f908020fb446383b5082224241e3842b02f6119423a83df0c3a1b7c36e855b0da22d84104865714e2) (ReplayFast.packedGroup 6 0xe1c0dac38910f1064e0c98ba90da61d1439987490e96135c3ab8b42831300c402681890326012400c41738076001c0b981670102028c65280970122158c5d4826304d200f42448501036a309464d839b087209e42c68625085206dc0df8c51033e148c3f741e5904621cc1628830838f06ec0dfc8350ece20cc41841bb833e2c543fc87d509ae1fd20dbc7490e821074396403b8102098c13480070122158c01e81bb007632ac01888d9036e11d201dc03d0122158c003808104c606ec01d81b4837705e416f81808077098c1348489024e06dc007800d0076029c0f486a70a46332c2228b70836f158c2448501026205dc073828f037216320dac8ed012105d63f281750fc505ee3d887c30f8a0c1c3d94137929a252c31e893c826b00c409a41318ed604c409581b904f21634202803e826b0f542a48b790725039e1ea8405084e0e4c2a484628103001c0488563010232ac06780e70a42360c5c28c9681cf04d4048856301022e2c01880070e0605ec0e080e7019e054c01e8cab036a360c5c282b9037627c42b183d50a0204dc5b281650abe00d41c181b6837711940b3817308ea18941948209034a2b7c57b83e7106a1b8c3b3875e836b020401880070e0604d40488563171605ec07380cf1956148c2b183d50a0206d44f8813716ca059418a855f070623fc0dbc24317e618e4577413782fe0c341938136836b054c0a684890a1a05cc23a81b501322e145a482b90e921cf439d83070e9506d605485b7184a004c451419f8d3a288a0bdc1350382039c0038081019e054c280803d098e32ac04885630cb60294056801707f206840f585230a4231443e58b850c8e04c40bb8179065611940b083a1163228947098a6682971e6c3e184170f7104d600382290101039e0038081019e054c01e80310122158c12282b301ee08a40ed8c1906be039c3c2817e81cf059c38584748103001c0488563007a039c040857f026a05bc6b585c3007a02042bf819f002a02440d185231996001c073813502de35ac1f68501062e0f5418d855f0ac62f4c29081030f9609d40a581b511fd04d601e808107aa15fc67180910ac6001c073819f0346148c2908103002a332c3e589cf01ee06940dd8adf026a027c0bf83270b8604da09ac19f002e068c0f58ca5015221ec0db8b8302f5020600380e7020603dc01e80910ac60f541598081026a2e3c39281bf02fe06ec6a081a11b0600542e184ab07360e3c621854904a6069457b88350ece20a20ddc56303d614840d281ba837f027c65280b0837700f456f84890a0211940db8ca50e5211d40dcc4291ccd06de1f386df0cfa01ac51789bb145624144fc413b88d2113451c8b1b16ee2ce209ac081000e039c08182b30a0200f4048856307aa068c0cf8ce30a46148400b80150306332c62e8d6b07da086c09a8bd306be09c414d813b0abe052c22e81b5870606d40bd81b0836b2bdc31c817b8f7e23c441e416397e606c20a5c40b17e6227209dc3d50a9206dc1c9413582fe170c1518279193611d2040c00701ce040c15980910ac600f40b3816502c604d43aa8081029637942b183d5027635040d08d83002a052409b851f0bb2325a0a4c3d50a9223aa09dc5630a02148c2908137034a115457b814718a10206073800702ca059c0488563007a0f5402f8037170202042a5854f0efa04ec25582928277148409bc1a5027104d60b1816502ce040c159856307aa068c0cf8d6b0a46148400a8ccb034a2bdc3e985c30375039e280803d000e02442b1848907aa1434073813504ea15fc0d1819f03d6148c2908017002a39940528ccb07da375409b87cb02760c6c25c83170abe052422e838302c221144218631108d058657b878d059105262058bf3048610443dd413b829a05f437681a508ca11d431284450c161ca43e04137824e16ec6ad413581ce140401e80070122158c24483d502f604d40d0819f0a422e3c60f8177172a02c426581af194a1ca423a855f0bc2399a09ac0170306381a073c0070122158c01e80e70afe0c9c18f83190262068c0cf8521002e39940d280a502d637540f240e79c7200f400380910ac6039415980e70342067c2918521171e379471c80e5029a158c28686ed026a052c5f78ccb08aa111c0dd413587aa00dc69e854b053a0e4c0568a510301039e00b8da281cb0184044862b1d45001e003803101ca039c08a809d0efe062402640f3826e0b72073c0e70122158c0728269007a0d8c24480f301de2f643d98333156d03ce5d4826906c60c9c18f832301e62f6409a819308f61eec3e187b10f661f1c3d686bd0c820a1c2ea82c1067104d618f8323057d039e003803101ca098c0738115013a1dfc0c48c8481e316bc26289a70c6625da073c3d5000e02442b180e51752098c1348cab007a122407380f117b2096c3978c19010e239a078ccab01ce2f64131803101b2050439786a50312323a073c26300c20224315827911563082072c007006200f4048856306c612241ea850101e209d413680e508f6172c09a811500c2022409d8b4902922f440738c5108be147c5f981bb05022bda0a4c11508f6342c727842f085a38b42058c9713b504ee03080310912068c02685230a42027c66585b7196504d623d8363026a2f643de87af0f661eec3e1827d0b42097432081c6826b11ec1b180890d96)) (q (ReplayFast.packedGroup 6 0xb9429c40c19cbe028a058c03d000e00ec05885190a3614742b184ad0912079408a80c104c6027404b8ba901c21cf439a874b0e9218f40cf40e1807a00ec2b18ba9000e053424484ad0a36079428c851d0a0214346658cf10f96337c0e3862508ea094a060c489000e12b401d851b03ca146428e850101821d340c487cb18a21dc439e40c1800e00ec28c851d0ac62bdc06080151772066c14f8748818300f40588115029a001c01d85190a3614742b184ad0912143466580c10022066c2bf829f0f96071c0768c2c8183001c01d851b199602c408a814d007a146428e8563095e14343e588cb07aa071c2a48e228163001c01d85190a3614742b184ad007a122428681e50182004c0458ccb0a82179c2f080e1175202c40a681c681c3397c14f81928183122400384ad0076146c0f285190a3a158c257803d01462ea4060824902fe2f440df878c818314642b18af717de14642b18af7037e065c28d851d095a122466580ed08ea04da058cbd902fe1f143d9823d0f85028e055839b014a10e45ca819b00221afa024c407018100ee01e803b014614041ea87210b4a0124003808101c20bac0b1819b0022005405840e18076012428083d5007a028c04080e30e42001c69b83ad123200ec024850107aa00f4051808101c61c842d28007095e122407040ef8ff61fa416587ea81c7025c72f40e1833602a400888a4814700ec0708263013a028c00384ad095e172417640e180920f542808007095a1224070852503ca024409c80e100761d1c2448007095a140429280f7007a207c07a40e1809200ec1ea850101c61d3407081030121038602480e30e9a34dc1d68e49007a00ec28080e10229038e0248d37075a392401e803b000e0f54280813b0192024469b83ad1c921404070c08901c61c9407740c981ee00f406489e301e9032607b803d1a160454070862b01ea1bf45e383b881630f5428084ad095e12242928517103e176432388a10151012601d80f707aa140400384ad095e00f4244818f033214a429381e5022a024405881650e421c9402480c919961aac12283d50e420064315803904422d741d740c98e761ce4165874a809303241db8048848b003c32385e10cad03264778c50816314041ea8489000e12b429481e50122149c0cc81a50a02122400384ad0a5200ec07b803d0e8e012635580f4807700ec1ea8501000e00f40588049019202440b1c2630a020f54390835d0cb22c2c66f84ad048a0c4c0b18604848b14041ea87211a6e39241d682630a02337c1af8cf1011617a42a040c9800e01240cb803b007a02c41228bc501920926124825905b20b3440b42598fd60b0c3f642498f621eac16087b2848b001c0248197007600f405883d50a02024406482e50f621ecc16287c48193032456f4049807600f41ea8501000e12bc24480490102066c00888a51cc902062bf82970cd50126003803b007a0f5425780810a4a05842a085f50bb2175c3b28ddb0091058604580ab07360fb439f85168103001c01d803d010204ec16a81890f660b4c3d7413b95be05f414f80c9905e1fdc11987e0810300ec00380b107aa14042868080816312b4257848919660db201dc489000e12b42808529095e00f412280b10e2a032466586ab00760ebc01b871a81930e6c3c1403b848a001c25680b1076200f438a81990a4e12241ea85010a5207ac0f280911186332c35583af06f2082418b821b02da00ec0b0813b13462574165896c8163091428083d50912001c256852903ca024429381990162003c05580a51baa06940be40b1800e06642938489095a0f5428085290a1a12bc0f28091048a230c0a68b7b0d660e6c37680b101920e341c7897d0d0e1834312840a848b14041ea8489000e12b4294850d095e0794048852703320654317824504920d1c05886b28493143400381990a4e122425683d50a0214a40f28081812218bc417882110260204437424597b21ebc3e287a90f6209fc2ce825d059617442f8403b95ee092401d89a10c6226920f2c06111ed03661ea807f139e03620e3c1bf15ee067c0f287ed0ff60c1c3f54193837e064a0ddc03107aa15242a28392836f20bc436863710e1064e57b819f03131fb438f87fa82ff1ecc3e282db0f5505f657b886f10da18f4417417b95ee09240d8413795be2bdc12488b7026d05ce290851f05c6068a0b1c655178e156a09cc78111e904c621c8692824b1994334861d181d03d6200875081df0f5431580f517a224042ad82b1044102465e88ddd056502062e88760807709244d14007807a0f540488563000e02041348263175200ec04e86590142033c652839b087231740f480ef0a42147c5d9819d002a1762077c14d0912140428680ef02fa0c9c18f8125037e04e43c6817a81df05ac23a80ef184a18942c681bf03722ba457b878d063a1eb43d982310f5100ee048856301022ea401e83d50076148428f8bb30bae176400a819d009232ac5c281b680932e3c39a8bc1033d00ee048856301022ea41318269000e00f424483d50a0200ec04b80a3020632940c4817303260124716862b03d21a9c12a813102ca0d7c18d870d02c606ea098c3d5161605fc09886c7064e071a0c9c0810076025c0c48173000e02442b18ba904c60f54280819319be27c4129831b0489094e4f883d502fe0c9c122c55f0453) (q (ReplayFast.packedGroup 6 0x2aa041c27707520eb41ea85650406095c0b7818b0ce602dc05f845a80730ea41ea85650406122401c852d1c7618042fc858d080a00fc22d88ff18c900e62928db68023001c10180830d6a11d40548039000e080c04186b507aa140400885330bf20bbc0b481390345004600380a90072080c04186b509120f5428084af095a028c2fc851905de05a4040819b0aaa163400880150c1a0952051c0070406020c35a8039095a12bc05483d50a0205840518ccb06f209940608139852e04e20b0c0070406020c35a8039095a0ec415e853705d20f64665837917e604ee430881d03621572051c01304ca028a054c039000e020c24483d519aa1f7c64f8d59095a0bcc17781610b1900e6003820301061ad423a808302ea05f400382030a0202a429985f9007203b62808c51002a1612054c175000e080c04186b502fa03b41ea8501095e12b40bf813b0bf214642188a8307ea0fb42658ae904ca028c054810f172a06f209dc0070406020c0be80ed02fe1ad40c4826505f6179c09d82ba8313099418182fb021e179c35c814308620fc41218b3e82ff001c10180830d6a05d4574850118a20f7400a873d0e6a36bc46b8bc282fb001c10184890a020184665842d085e32cc2a0890a81db05d4003820301061ad428080ed0a6618042fc816502fa332c01cc43107e20fb4652839b1886350401c86a704be15fc5ed417d802a1adc0ce857f1a6903b60ba80070406020c35a83d50a0212bc0bf85f90a3205f42a08ccb07e22a0c2108519040614040768ba704da04de6dc83b481db06dc69a85530afe03b409b885a82ff12bc1cd8845107618fc414417d9bb61de20a3c0150a6a051a0bdc47108d22b4a0bac083193e001c3ef85410116159466a820304ee095c0b78673001a101c47e416f8aca080c13b82e104ad05965d48bd70345058e4cd89a1082e222209dc31f1cb504e62bf875503d22d4c0d7855e826f11a458d41318c3218742a08cdf003202341f9884881db1f8407687f6820f0a5433040f5845e201a076c22d100d02461a782fb0642178c04840e187aa086410a8cdf017e0e32048c34f020d020e1de83a9075a001c10182650122020c2b2851b0a3e21546f487550afe060c13c8b95052e360c73b82fa8107001c041810f04ca0ef4101848901c218042fc852510aa35042c688fd07d6221c46a40e1877a0e6c00382030a5a0f542808083021e0eb41d483bd0122099421c80ab01c21c840408daf00220e340768c3b053202d413c40ed87aa001c1018501075a0ea41de80910106043c29680ab01c202046d78011071a12b472140e1800e020c08783ad07520ef404882030a5a02ac21c826507aa0bec07087550efa2e54076800f01162952076c3ad07aa14045a784770cd21ae40da855481c3001c132820305f6020c08783ad07520ef4048852d015610e41ea850101c636bc008838d01920a8405a814508ee19a435c8de70ab5032625683bd0782390c16840ab887212b41ea83bd07820eb410182770d160b846d78011071a095c1a4813104f202d442682d08107001c132820301560c0418183150106159428d88551bd21d5414b818304f1020e003820304ca02ac18083ad07520ef4048848907aa14042968083095a1954315808b0f2d02ae0038265077a080c1ea86010a4a37a417380170145020e1ea8501000e0994101852d060612b404180810181020e003820304ca0c0c180831507aa1a241a4808302860d5a048c265097a022408586d51c622734315839b1c722e740988c591af6166a003cb91000d00f601880190f92332a01dc03100a6310c0c580bf1831001e01d8031000e024401e878f032e013201ec03b01220f540188007095a12bc01e85010156158c2728363019e131c6358e6f0e061acc5df818b16ca0d7c5e9855f070623fc5f9840d01322e62055c3d5006212b425785010e4202ac0678e6f0d661a143db40ab86ba25c47194091807600c40038091032e06440268c6b013a024c1ac409187aa00ec0188007095a12bc01e8489015603b404885630a36146446581e5022a033c06480130152390c1c98549032503262b180e0812300ec0038031015603b46d484ad095e12241ea850101ea045406780910a4a03245db85d9170a004c05440c9807600c405585010912001c25680ed1b5203d408a803d18d602445cf84eb01ee199c3874091807600c405585010912001c25680ed1b5203d408a8c6b09d60f5469b8e49075a02443a680c902f903d61ea80310efe02240c584dd11c103b60ca818f18d62342055c03b000e12b4257803d091202ac2b1851d0a3614640f2867b0b8a03b45ec872f01c306ec0c940ab800e12bc01d80b907aa00c425680e116f61acc06780d308f603d409b8525176e17645c28013015504de6d485011c92246c13c809108561c34453818c81eb063c46440ed819e1aca070c03b000e12b425784890d66221406780b10a4a079446140b18cd21f74330403b807a00ec2b180b106c62e3c00384e50a32146c28e84ad095e12241ea850103ca03845e980e302de03b4131835f1cda0c6c2af80ef045233c2077c73515c61ccc116873681db12bc24483d5033602a400880151142332c2f384450bc205ec077819f0c6a0b1c167881481c32e3c0608263051e0d7c736831b01c22b7c57b81ad02ea07640e2843a81c3) (ReplayFast.packedGroup 6 0x146415e8537027612b465582e90d6502461a0820300421ac2045c2030a0204dc2984051800e080c01c86b508ea022c028408f9996179c01e408b8a32001c10182650121020e24484ad03ca099404140878eda1ddc3b48147017d020e101819b05f6005415d85e719950146003820300721ad40088bf30a0214c42fc805103161e2401e4051800e02a4008404d96f6021a01cc4ad07aa00440038501075a0ea428d85250072020c026841908f6186c32a808f0b9202c439083510cea00ec1258cf9178d013625683d50062080c244850100a21c84010816d009e01341258b4f183218843e84051806201440cb8b4f05f60c0c0b88167009e092c46388910f2d01460188051009a231c0b58b5f0496112401f408783b6097c1a580d50545020e00880390a4a146c256800707aa1404041808f0b92021c390808b17f20d92045c5010a36001c0088039011e0ea410181d70171021e01885250a360ea41d682030a0202e40cb8b4f05f6022c04380cb8a820ab460c40b987aa00c4028804d118e38742048d84811f001c00880310a4a32ac101826f04da076c6ba825f011e0a64026408f85f60c0c34f810b1ced020e1d483ad07aa16fc62288dd01062dec3108541080a00fc22d8b5f011e04ac60c827906960a8a01cc007007202e44728476817312b406980110b9214041ea851b00721c84195852507820ea41d6848b1956033406583650cbe04c430c8017030606442a08279080e0fdc1fc80b902b203dc08b80c702bd032e06680d30a020f5428d80390e42004401884ad1956001c10181d103ae09943458daf1b5209e434f80cb109a12f40a140cd800e146c01c835317e6216a010c0cd004236a45af40d38a3600e425680111956001c1018d7504be0a6c1a6834b053211e45f98c3b1c86058a01cc007007211d43278476807312b401c80070022172401885250a360eb41ea82030a0219a406981d7032e07345a782fb0d72156c0438cfd1bcd034e2568039000e00442e4851b0a4a19a41ea82030a02034c13280cb1b520bec13c86b91bb9034e0f080108153033c3584039802200c401c8e6f08ed00e600385250406097c17d826d04de09c428d80390022001c12f81db16f6020606982a28073199409285e3097a0aea008c007002202a401c8501040614cc2fc86010912163421380ec8073020400380a900720ef41cd843903d22152040c00701521414040847b000e02a401c826f11c62e5446f40a9802202a4257839b0e7e050466540bf84662ba2054c4af010200441ea85010a361494054872102c202fc0a44161800e02041a5834d08f502a61ea85010a3614941d484af0102004405480bf0192052666f8254819310ac3128462817f0f5428084af0892101405f855b0a820c740dc40a98a4a146c01c8011000e080c1ea850104da097c0a4861b0152386c39283b48153001c101825f007209bc29280a907aa00440a4861b0a3602c43be8e5f095e0e6c256888504da14040648d7b07690526054847b010103be3ce87f9082e1fc2060c82b1062105c3d040a9800e1494101825f0123043c18140818022001c10184890a020244040852f0a6618042fc858d001b0f54202842708b6314422c800d02910206003820301221ad401c80110152020406080ef06ca0c640a0870c81df001c0088039012202a4040816f01830f6c66c820307aa14041a582970e46050422f8c510a9e03ba040c4ad040612241ea8501010214c435582ef0eb902a60088091000e080c35a803902c202a428c83db095e14040a08c510182051c39a873d04e61c345748bc7178505be257814111ba0302054c48901510586244850104de09b41ed80a90a3204e40a0c4270d4104e662881470e6a1cf4070c22117862ba2054c4ad0a02028e3a386aa812300e400880070752024428280a9014602dc1b283190e1902de14b88e2814702a40488007007200441de83a90406028c28f80b7018215fc42a40b787aa09c4136825f1a82388c2a585491a7a138c70d8140814700e40038203012200441d4848907aa140429686010bf21634202845b0856028c3358854814700441ea80070122080c2968601091217e42c68405077a028a054c007012200441de83a90152147c46e80c1069602da060c3d519be02fc22d814908b102fe2048558816f053410182bd0a1a09ec471825f170e35040a4839b108e211441e830b105102ae5d48b8b034502a6003809100220ef41d4820309120f5429686010bf21634202803f08b623fc09582790147097c6a082548123146c1de83c4811f097c0c88c908107146c1d483d50a021954271855b193a2f1a01cc011000e12241ea850119aa00e43ef8c9f0a8212b420286ab001a095201cc0110072159466a80070406122404185050a5a38ec30085f90b1a101423d88750736165a041c3ad0072001c2928083011e0d4423d408f84ee080c345816e810733542b2820307aa0e6c0418d1904a2065c0484083869e1594101825703ea062c0704039800e00442808cd5091200e43ef8c9f0a8212b420286ab001a23f201cc007002209dc2b28cd50406122401c852d1c7618042fc8cdf0b1a101447e4039800e004413b83ad07aa14042b28203091212b404183490072028c310858d011e1014170865d0aa60942051c655065a138a01cc0110aca001c01c8cd50736)))) (q (q (ReplayFast.packedGroup 6 0x1a5c60440bf817e2c12070c24107cd02fe05f80e115f103b621f8403027903863ba810516020f1c07080ed01de29741e389d7003a164401186d71b62122c69c8b07038208c42338b090412130c27a864d0aae192c4ba40ef93ae0074077899914f103be2288b0281db2ae4088803115da30a4581849110c6065463540eb87aa2762073c30f1829038650c80e701c22c02073c0bf15f103861e3801f0be503060188099013e030206cca99157903563c88d1b0a0d02fe5828775191602fc5808a19078e0f8436f867d03e212344eb40d380620fbc1f58391003102161ca8731074e12a41be80b9010a35ea066c05110b5032e1e584fe8193302c2d440c1969e2b2a05fc397108102e61ca84c307aa24541c5408589520df41f5840b04e209d40948d01010902d639580b4816f07c44b340b5872a39f2058c5d90c1226d46294035877a0dec01a82b68157177c31385e1077502a60038a2081230f5c01b860f078e11a436e809108821ba410484b51826110c1c940a38cfa03f4636409187ae00dc23483cd0c1e1b8c36e84410e0a1ba425a887d07260e8c21e408f8c5e021a017c5a3005e0592046c49f0b19022e5f984750e9d021e5f988968107241c60282b28103170c652407d821e033c75a404b96f602aa024c509037100fe25084d8807b12440e4403983da127201ac3770ad500be65b8b6703ba068a010c09b1ad100460c1869e801b076c0178d16800f001c00683d5098615f42eb85610a020c9425384890022180c30d8c3f09ea32dc2d18ce309a61632008c56107aa140426183250afa129c63184891a6a233c1d986491ce2061c0ee8c3f080e1972006c0070ac21404253852b075a0f54261857d064a122400686030c36188461f84f5196e35a46718393080a18ac152400d800e158428084a70a560eb46cb83d5098615f461183250912003430c8011119a005601f878b0c55004626183d5006e0cec1c9878b169213d42e085bd04f2101c2c6400d87aa130c19286290b12160447d83d509860c9401b833b072624e43c5827116921c72003c48907aa14040038203002200c40068505007a005423d80ab004202dc42a81d706ca0c6c18c8721007200d407389028043141423d83d5091200843128039009216342028dc68093080c133860105f60c7c01a40218a0a11ec42a81db03ae080c03783d50062122413c84090c0600cc1c6804b004218042fc858d084e02340248459178e04d444e846d15d2030407a80ee804338b45b9852c802b00f4003800d0a0a004415e83d50a0214dc23c8051002a02dc03e885503ae08fc36483650a1e0c1418a831b103a157c43085d5054e1b04393861704860e0c41d4015800e0034282803d00a211e40088081002a09d4041885d010e012c6f9840b07d60082043c007001a141401e805108f220ea00ac081000e0034282803d00a211e4008820300de0f5401884890a02143429b808303ae076c60c8087071a0e4c02580150c0217e42c6808d00922eac0458c510a3e216a045c42d1a5e03640a140158a5a00542a580eb15d1021e01880b5017a013c1c1821b10b2217442b8801035613442c984968107001c00688548103001c101800d0a0a02aa01ec011000e003445d40398a0217e415681b88043217440687a4802b14b42a480f0801b0f540088007040600e435a8021002a11ec04581d7032e076c0e6800d06ca0c6c18c814108bd003610186b5095a122428083db0282028c28c800d05f602c409c4015800e080c01c86b500420144256803d076211e415e83d50a0214dc00a831506361c8428c813a80a305ec487404d809a29cc56781191545013608e8a4f0236291200ac0070406004401c86b5095a00f41d8802108f232ac02686c906ca35d414c8015199601442a083f107da1032028c589170a24c2026c007040600e435a8011095a00f4010848903ca0f5465585010aca07441a487df1ab2050c0b482f3039500f6003820300721ad40108479002200c4026819703160a7c0288081007a004c5cc873d0e92190448740818bf20ab417d40518406075c0c586b508f20f542808bf300a217e428c8db90cde00f2028c2030d6a0a7c0c581cd032e075c17d86b9011e1dec02f877701c21db2026c007040600e435a802108f22fcc026851910b501361ea80070406004401c80210d6a2dec02687b517e611e469b80871cae0f54003820300721ad466580111a6e06ec5bd802108f21224280831d055a157c2a0860d07da276a026c04d04060f540188501010617e428c8db90a8219542ad8279011a095c1da8bdd07ba33c41f68da6809b097c0404021802200e400382030d6a013402880a906820244280802102823064628812b0026326a054cc450152022c0e683d50062131c280814118a2004c05c85f90a32150420280c9112a113c1da40b98a0200c40a08c510026065c1018d3706060bec0b881671936039c06540b1855a1502054c203091212b41ea85010116065c0e680a90a3200340a082fb0a8223743cb833d081209e2054c489095a0794101808b0316140429885f9007a0edc46e82bb05f1022e10185010282314400a8dae80a3001c10180390d6a12b4008804d0b8a014423a83d5188a00c426383410116080c35a809103162fcc05481bb00262e62054c2030d6a2fcc0cb83d506823114263808b0042) (q (ReplayFast.packedGroup 6 0x28ec65284af07f204dc0658a0d08ee03141f386e1012219dc3738a410086108c2b884d7133d02061de83d7006e017c6c88503141a11bc06284a507ce1b9433c8043038201460fc8ca5095e27242da848509a500ae5838005156e00ac4b380dd117d00ae51f8005141a36446c98a3914021094392811714720f2409b83e50dc61b7438286e901d9002e52e800b005628645838b0500a201861418ab680a3049c2b48d3115262bb405186de808f1294582402b94ba2864583801b1a6237246d880db0dbe07ac0f981c1018619f463680f71d6a2bb2005c0471432006c005850d005629740288bf308ea0f8c71286dd01ee2d840308131019901861a7810e80a32864005802306a2006c0158d3901be079c10481c11b79002e0158a1900a229b40058a7c80a3008c00d83e103ce36c406d8d390dbe1b740a781f3034e0a2433e8b6115de31b44e18d61039e1a42023c051160a129450c801b03fa0ef401583e10dbe1b7433e8b6118da03dc0308477018e1dd42b880470b9a020443080891502048c0d8833f05de0bac34080a501661b2a040cb3f15b637ec53f406183fa00ac1a78061020e2fcc23a810f010229f453b8a79042e29fa030c6f30b9a17fc17f4051960a286400d802b00a2031c71283e30d9e1b745b08b011bf62ada028ca1900a212941de802b03f2329425783e10dbe1b8c33e86eb18da2cac20881d907fa0ffc03085eb024220643078bf30c8504860fc83bd0ae210d2030ccc10a650146015801b07c2079c36f81eb0cfa31b407b8060808f050c1de805108f238943e68baf008e2a0408e889b14fd043e01185b31b1101862578061011232943158cb905ea04842b8842f021d04e62338b3a826f119c51c40c981221ab204dc0cf012f33a425183ff01921ca2049c137012e024c04d80d4826f1b4c678878681e70f5c01b80f3026d04ce1c9854b10b504b63c5840b00320fac09c41259a020f5c01b805f044609bc739402180423a1a085c57f182103f601b83d702660ef41eb81f9095e10d41318e3e81bb34f401b8d1f1b2627146c8810a81a30344252826f04e20ef407e80dc820f07f42ff8571020e0c0a087cc971c59042e137827107ae00dc02f810f04c2317409280ad1af60e4c1b983950215049662e80fc8217176c2a8858681fb1e2c205801907fa098c61d40dd87261334241858681070ad42f28082819f0ff461240cd88f615d442d4009818a057434c869b0d1e19dc00480dc819707e41eb89c51c8e0d540ea80d104c6311c12b408784ca080c718810b010e22ac2c18cb305561804180408784ca246a03ec04b08f20332017c62f0ace04d2009cca7001b004c00380870019004e009800d0d9a2b82006ce9900262b84017801300fa28940258a670062003203ec07d00262b8203ec0cb005e012c3278013019e01f452b40cf80262c72065c01315be007c52b83cb133a351c36f83f90cfa019c07e88b280fb032c58f402b878e04ea009c013019e00ac0178b911cde330c03e8576819f297457c8ab9002600c4017804b001b0f2c02e80cf021a31ac036800d03a60d1c1fc812502ed004e009802f1a7a04b43928149000e021a0a4c3d70056017c1e185770a96151c1c9854318a1021e01583d7139e34f46088c2680272be4043810f019e22b41328013002e02b435985ad0b6237a46b4800d06820bf418f8a1a810f28640438007003e056453e814914d9056645a8e8a829307b46e4410384162882043ce990282052446c8103143237e4123808682932bcc5368a2d01962c9a0a0c71913de287a081c1411479021e00f806717be040a03ec02b019e3742025c57b000e15e2017cae3005e32ac03e402f80fa333c50c8af9010e01f4003808f02920f24317801f1d42385c0f5848b0a5a00bc02583991cfd012e317804b0b722c0a0a4c68d14fa28fc598801f0796351c0f3899d1c2e0fe436f848b0cfa351407b863b117104462348b3a80fb329c03e814915cd01f60a4808700fa044457983310c5e20bc55c8b410d76313a0a4c07d010e18bc088860710de17bc0188ab9164e39bc44f407d82922c7c0a48ae102922894366808702b2077c03e8ea082b3021c0ac846d003e29a4248815682b3054c0ef8e8b00fb07ac03e8ba082a7032c57241498292054c57e404b83d6012c43641538292287c366808714f6007c1e5846d07c6185471286df03d607b407b88b082932be450c808703e23a82043c0871611051e1058b06810f021c23980cf0f4e216c20f8415083621044368853109613cc1c28c6a8283007c7448a7a820737e44ce8a78810f04d4667813519563a640438a251cd6021c51c8135010e001c51f83e50dba2d844fd820b02063324500412d80560e6409640879cd6021a09dc3cb041d021e0438b1b010e2ba409a8b19078e119c00f8be907f230047128a9b01fa22ba043cb01026a050400383c708ce0f9436f86dd0cfa2d8404388d90c9e04ec5988e2500d600040f68b6b14d5050609a8087078e119c74683df03d61b7c36884c1091614b42ff88b48207033c0818c010112054c66282951c86353209dcb2101fa2a8209cc18f0a0d04de1df8dc500ba0424044888b1d0e22a45f34135817e2b8a098c3951075039e1e380e6825707bc57540e188d60382094c01f0bd9049608b84f681df0f3c21280fb01dd03d60ef84d481df) (ReplayFast.packedGroup 6 0x12c3628005001600cc1eb805f045604e400a80510afe07a43be829700ae04d43178475011634d43084051800a002c00e800f006e012c36280331622071409c83d70456014402bcb81162204e41f386e317fa071401b83d700be08ac104821f046a05042a583930f162fc2028c13511f224a2025c01d000a002c019804b045615dc09a805102220f8c58b80911619012e0078033000a002c115808480670014005801d001e00dc02b86c51b222c440e28005001608ac69e821d07ae00dc03f8cf9006604fc362805f00b2098c03484610efa0a5c03688830726112c22b80710a8e012c628866306ea0dcc6c1887705ee2302038c7a710da107c42d406d8a9621043d3886d082e0e0c4294069806e0f5c02f87e10fb2152c2a3839318a20dd41b98213054235aa02cc0cf075210a404b4057800a002c69e800f003a012601b83d70456273c73e8c11072a15dc3f081c51621007600e8005001608ac003803d806e0f5c69e89cf024900a66be8ab6803b0f5c02f800f077a140c0038005001608ac69e84af194a1cc4085803700be0084394400f800a2bf45c8800515fa0014005800f000e2bfc36b8a5a801f001457e8005000e2bfc00e8007052634f45bf800e803b001c0028aff094e003e0038005001608ac50b801b1b9207ac06240098056121a002c9d700ae00f4002805700460f2c00483e10dba2d8403c81470eb6030c75e8d9d07f20dac014810d014e003c3c5801c8053001402b80af1431007662180eb07350026002805700520f2c00e85ed004634e40a383e10dba2d8463081170eb6030c75e8d9d07f20024115836b143204345c98179015a05dc03683ab08e60a3c1788089009209a40344029803a001402b86d900122d040048029003a001402b8b451d7a36741b8859f0db2130c412875b0386125c41f886909da1074435404588de07c4022405780120014115810514b900a602b80590052023202bc08d001208ac02b888c80b300244ee8057800a08ac0048105011d00a61058a4d00b20f241b48d31152a39546aa86e3000200a43828e171a8e0f44249848f09760fa438440099722001c00489df00ae00244dc4057803e015c1e48d311c2e351c36f848b07f219f46a280f70c75015e0468009137208ac00f88bd1b91002600480ab017a07ac02b8071015102f602b80050dae07ac03889f48013015c0038009017a00141e48591091602ac0f5822b000e0312004c50d00b603241e48591091633340558ccf078200dc02f81eb00e6344c0c28aed003a0f246a383f90b22122c1eb805f03d6002455b8503184a1634134815b1af9032602b8a18818b00dc1eb89cf1a7a353c6088e268157011c055808f000902f61038a3e8157001c5838057103602ac5764009803a2adc5498009160102ae00280571a621b8c5fe80bd018a0f242c8848b01920f041eb805f0456001c1b580c708ee081442d8941073613c42b684ed06c602ac0b980f11611032669e8209046e0cbc50340c580ae333c50c40bd803a015c69886e10cee0f246a383f90b22122c01b83d700be309450c83c10a0633341028d13030a16341348d5e815f02bc60b4057800a015c0478046815f0f2c4ce88250dba08b40aa408f8dae297202bc047000a34f4104801d06d60f2469885911a8e1b7c37186e10e0a19b433b8057099e07146198293096a136a02bc59f00ae14341b483fb09fa0e9429f853d0ba611f436d408d800a275a044c04b078901a6612808c800b0014571405b960a011e0038b06800b011c19b8004808f01a46df800b000a01a4044808f06d21c1c64a83a702122c0402d8aad006e1c9402380bd0289023e0348005001607dc583801d079234c42c886e1091619dc65c8c370e2d0226545800480b7016c2128e55160d01a6002800b14ba2a2c01ec01d1b3e2ada015c3cb079229f2002c00b000a2864003824c800b00f4002800b14322c14583802b003a07e455b80691a62122c36f867d0da2351407b808106de03fc07b87530192022457b857105e9020607b836f17b101a600e8e0a80572c1c1b58d91010227146c883c90ade078c04781eb17ca11940158b08807b2c1c0058a191a621b7c33e8d45079200746a38e0b0916297407b83f907921b0c0f588250eb607046fe4005801600f40348a3f00d20da427d80051a621b745068d911b2628e473d8a00807b002c0348a3f001601a415484fb1a621b745b086df0dfe007470b848f0926351c1b489fb00b2008c412875b007a318403c8e550512145418880af041a173c13540b38a6e133c1ca838b09861cc425484bf080a20fc41e847d096e1bdc378849b0b1e164c2d0858d1086203c3108c07196d002e571800b13ad0026212800881471f2c7348c508137111404d400b8016380c57c4061800e2af2005c00b1b7e286400580a300c22972051c007160a006c52e80db1d1236c406181eb117e0704728408187360202004c46b023603ec0044081938a220c6bd827104de32ea015c35b0ae600dc6c889c51a3e1704316400b95f200ac005405187922d1a023cc03027900ae0158081008e01445828b3d018e0f7c36f867d18da15a407e8a8880a327146c9804707ae00dc02f80d11609011e040801b07ae00dc02f8d910e02011c02880a3168901461de850300a1028e1e48ad708de17747124081947e28f40408a39094a))) (q (ReplayFast.packedGroup 6 0x2ac2004c0030a9a000c0188397009e002400781f1000600c41cb8c750e7e1fbc0ca8b49012a0df2007c00f0006001401089fa8013002452b800f800600240098005003611bc63a81c1003a005c1ea86f90992003c1e5800707c600e457982af01d2035c54b402187aa1be42648031072e310c43f805d077e26c46c3876f01a611145ce8dd30075007600d846f002e001400183d50df21324018839718860024009887f001e001c00e805d077e26c46c3850b09621dbc0698af3088a1dcc59d8aab023a03ba00ec00f000a001c51e401b801e000c004801300c2001200bc009001e00140038b1e801f000c0078c750382005c1e5846f003607c42e383e300021b7c37186dd0cfa2ff45b0806b0476054403b401b80060024009800f000a0f5437c84c9002e0f2c00d82af01f200240808670803700245d0871115bd003e007850b1431003e002800307aa1be42648031072e310c00780170006002463a81c108de2894516832f03de0e8200bc003001200560098ab6801f01741df89b11b0e1dbc22280c10f162e7404980a48017226c57b40058016001458280350005002e6538002800b0014571800991b6000a002c005045614340018ac70aee01f43178134800b000c002800903e22862004c003072e00c41e986f90456143463f8c7513ca13841be80950e8e2d243fb4005872e00c41e986f900ba26c46c384df00a6027c6ae818f0f21000e4eb80050016002400181f10036317c33f867d0cee1b7c01181c51856373c5bb8bfb1a62010c1428309004a009c10840039432001457c8023000a002c0e2800307960f8437086770086030c36e8b611aa200841df805d0052043404d80d516020ff41ff811f012e1dcc549400394ba007401180050016071400480030256003c6c88d3d04122ffc1ce400f8046007400a80051569000e089801d0046001400581c50042003c004850d0402371413280030dc219dc0218e5301860a4c05284c9002e2e5c6f4401d803a008401b8b0f04e22e3469e8d9107aa0174007800500160024115850d009604b423689850726350c09a4023801e2c0a010c021000a002c01583e10dba2d845838c8114b90086002800b045600f46c8801d8052003c002800b038a2c0a00ac0051532002a007c01d0042005400783950172381200ec021001e00140598015800a002c010800f045600541ca801d044a1ffc08189f4802b0054010c6a9000a2be200ec063000a002c0048c5f0cfa1b7c00780030e610056002800b045602d4007c005142e0024002800b001e317c33e86df133a29c2007c005142e0054002800b0012317c0f8868317fa008469e8209046e003c3928d3d006e0f5c02f8c5f0d062ff40f88209046a070c33e86df0f26133c2438003073e184c2898599003a008c26180eb10d2114c5fa40238df62b42010c009000a002c62f867d0dbe07c41158021090e14341e38b35005e17dc59b4021802a0024002800b1a7a07c462f868317fa082411b867d0dbe121c1f386130c7e2cc4261812f1665007614584ba802b001450b8009000a02dc005400f98be19f436f850d04560f841f383c7166a184c017863f166d00264eb8009002a298400780198a6e016a007c023000a002c54a8b1680132e44002800b04560054003800f077a00242578ca519521cc400c801d0eaa26cc010807d08c211dc063862f10ae014442e84d110b20e0c6f94021801e0ef43988005001600540048007095e006400e8057001e0ef43988ca513660014005822b002a001c11288070af218bc002800b0456005400382250e6e003c1de87310afe1d546548ca5095e0394010803f172a02542ca402187020e1c0688b52803b001c115822500ae1f5a004c005001608ac00a8007044a003c1de8009095e3294398801900421d5423089b3006601642bc862f007e012400e8a99149100fe4018809100a00fc3cf8593051a11f424a405984560894403886310da21a4268804880670ef43988ca513660014005822b0eaa11846548007070606cc24189ed0ad204545ec814a80130f4c002800b0456005400783bd000e12bc6528ca90e62006401985790c5e11cc02880210c9e26cc002800b045615fc0198007044a020c004803f00af007452e403f90062024268880480130014005822b0afe1d540038579044a12140d98387169a2e541488b5d0302068404c81eb0a423a1c00481a50e6e040c4fc40218e660f4c1de8503195232942578729007e0e1c0104051800a002c11582250092200c3eb8801093226cc37888090e26265c20f87fd01421e7a024c01d14bd00ce002800b0456001c11287e1100e218c4d9886d003a37dc52f401d8796008c06f8102803308ac11281c1038a00644018807093215e437786f10c5e1bd438981a91bd6201440484850eb100660e2822d14be00240814015800a002c007801d003200cc02483bf0e6200dc1eb805f045604e400a804b08ee01440e280f31b8a2bcc04980a30fb607a414b80b105ad01460078019003a0efc3988b40809700dc1eb805f161e320c69e8b8d04e236940968132809308ac01e4033803a003c00c83bf0e623644002800b01b22c4200cc00f000a002c00e822b009600dc69e80490d8a087401983d700be01f431780bf0a960e4c3c58b11027211dc00c81c510b21f6c0c5877d1131012e007801d006e) (q (ReplayFast.packedGroup 5 0x36001822b0029001e00d8003000e2a7c50c4007800e2972005c3c900160034007846f0026007c69d848b17d2389407b80ff0021004e006800f000e000c0098a9f14cd004e0068a12801f005c006c0070006074452e400b801e0064003800303a22922003c0070013011c0004007801600340a6800900c6001c00f83cb1a62382c6a381e70dbe1b8c36e848b03d619f43688bfd16c2351407b80ff0102004410580e114ca045c0a88239038232d42778b0080230fe44338000801328640068d310dba2d840048a65023200041028073152500260058ae2800f002c003800d079600240318021003a2672003c0750002001c00286528013002c00683cb00ea000400380050022004c36e8b61001201cc329807b02322a42009c3e7029a00142fe4011800200141028a16801701d4009800b099e02ec0068003000207fc009800b004207e4253856f1a5e075c353806f0a221e8c611814d00ea00141138cb9073203d400884f91c2202743c786510f9e093c1b3861f08de0134447400b8026006c03a80bb0026006c00f800103f2000c0eb800d029a001c7058c49091603fc6f081a3090a0a54351857108f63a740054021829a0004002800301fe01940438b20803b1b7c36e867d16c22fdc0334013800207fc50c400d956e000c0028e9300190046001839900621e6467084d480032c1400980110002011400d401380062ae400080110036000c3668013003e00146e186948023000400d801d00061b340098011149637e455c8a52803b001400180410019004e00083cb002604a400d40138002000c0088ab902a6005c008c001049a006a000c00315720044000801b1602000c366801316050046000801b0022007400186cd1516008459c8003192a07dc55d8437091610cc52f40219516000c3668b01156e004e0738a5c8023000c00d86cd0002008451c8a1d000608ac00980108043000c00d86cd000200840098a27141228a407389f68043006451d8001003628e400186cd0023281c07389f48003000455c80028003004400d8105003a2864581849108de0f9c0ab86dd00022d8452e83cb00ee3494413401d802a000a008ca19000632540fb805d0022000c64a80f703ee0744545803118e2030c00e81fb157e2b145368021153a11bc3728119082500867068a6c802301540eb843701c6139c12b8251062e00b46388b5519e2027c008401d83ee2afc001800503ee325415e803118e21c1c54581d700ba10dc04e80e316aa027c2408da90d3e12cc2d5858105721d341a28319063611ec271401b800a2be200cce930005005e0028ae08013285c002c00500120062007c0030026) (ReplayFast.packedGroup 1 0x12000400280030016006c003801f001a34c46e486df0cfa35fc45a80871525))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22817 : (runProg 6 (evenMask 217) (s22817,get4 s22817 0) p22817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6427 := (m.poolC false [20, 45] [58] 0 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h46 h56 h72 h74 h82 h85 h99 h104 h108 h110
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6425 u21 21) u46 46) u85 85) u110 110)
  have u89 := (R (R (R (R Z6426 u21 21) u46 46) u85 85) u110 110)
  have u59 := (R (R (R (R Z6427 u21 21) u46 46) u85 85) u110 110)
  have u123 := (R (R (R (R Z6428 u21 21) u46 46) u85 85) u110 110)
  have u40 := (R (R (R (R (R Z7606 u21 21) u46 46) u85 85) u104 104) u110 110)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s22817 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4819 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z1138 82),(R (R Z6926 u46 46) u110 110),(R u82 Z1138 82),(R u82 Z1138 82)⟩,(R (R Z2164 u108 108) u110 110),Z3202⟩,⟨⟨(R Z349 u72 72),Z5022,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u27 Z1398 27),Z7165,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u121 Z2523 121),Z3376⟩,⟨⟨(R (R Z694 u10 10) u46 46),Z5181,(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨Z1551,(R (R (R (R Z7618 u21 21) u46 46) u85 85) u110 110),Z1551,Z1551⟩,(R u101 Z2729 101),Z3816⟩,⟨⟨(R Z829 u72 72),(R Z5749 u56 56),(R Z829 u72 72),(R Z829 u72 72)⟩,(R u99 Z1797 99),(R u121 Z2931 121),(R Z4554 u36 36)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4845 u8 8) u56 56) u72 72),Z88,Z88⟩,⟨(R Z1195 u85 85),(R (R Z6969 u21 21) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u44 (R Z2248 u36 36) 44),Z3251⟩,⟨⟨(R u74 Z501 74),(R Z5084 u56 56),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1430 91),(R (R Z7356 u46 46) u110 110),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u82 Z2574 82),Z3508⟩,⟨⟨Z751,Z5361,Z751,Z751⟩,⟨(R u91 Z1592 91),(R (R Z7691 u46 46) u110 110),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2794,Z3879⟩,⟨⟨(R u82 (R Z934 u66 66) 82),(R Z5847 u56 56),(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,(R u37 Z1881 37),(R u57 Z2955 57),(R (R Z4740 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1234,(R (R Z7026 u46 46) u110 110),Z1234,Z1234⟩,Z2406,Z3283⟩,⟨⟨Z560,Z5109,Z560,Z560⟩,⟨Z1502,(R (R Z7428 u46 46) u110 110),Z1502,Z1502⟩,(R u99 Z2623 99),Z3591⟩,⟨⟨Z771,(R Z5466 u36 36),Z771,Z771⟩,⟨Z1635,(R (R Z7837 u46 46) u110 110),Z1635,Z1635⟩,(R Z2831 u56 56),(R (R Z4014 u8 8) u72 72)⟩,⟨⟨Z989,(R (R Z6742 u46 46) u110 110),Z989,Z989⟩,(R u101 Z1941 101),Z3096,(R (R (R Z4764 u8 8) u56 56) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4888 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u74 Z1345 74),(R (R Z7104 u21 21) u85 85),(R u74 Z1345 74),(R u74 Z1345 74)⟩,Z2433,Z3312⟩,⟨⟨Z645,(R (R Z5153 u36 36) u56 56),Z645,Z645⟩,⟨Z1518,(R (R Z7568 u21 21) u85 85),Z1518,Z1518⟩,Z2680,Z3691⟩,⟨⟨(R Z802 u8 8),Z5656,(R Z802 u8 8),(R Z802 u8 8)⟩,Z1655,Z2886,Z4170⟩,⟨⟨Z1032,(R (R Z6833 u46 46) u110 110),Z1032,Z1032⟩,(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56),(R u121 Z3143 121),(R (R (R Z4795 u8 8) u56 56) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4823 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1148,Z6934,Z1148,Z1148⟩,(R u99 Z2214 99),(R Z3209 u110 110)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z5038 u56 56),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1402 27),(R (R Z7301 u46 46) u110 110),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R Z2537 u97 97),Z3384⟩,⟨⟨(R u74 Z702 74),(R Z5187 u56 56),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u27 Z1558 27),(R (R (R (R Z7622 u21 21) u46 46) u85 85) u110 110),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u101 Z2740 101),Z3835⟩,⟨⟨(R u82 Z911 82),(R (R Z5770 u36 36) u56 56),(R u82 Z911 82),(R u82 Z911 82)⟩,(R u99 Z1811 99),(R u121 Z2940 121),(R Z4658 u56 56)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1200 u85 85),Z6978,(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u101 Z2316 101),(R Z3260 u123 123)⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5090,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R Z1470 u25 25),(R (R Z7384 u46 46) u110 110),(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R u82 Z2583 82),Z3543⟩,⟨⟨Z755,(R Z5399 u56 56),Z755,Z755⟩,⟨Z1603,(R (R Z7720 u46 46) u110 110),Z1603,Z1603⟩,Z2798,Z3886⟩,⟨⟨(R u27 Z945 27),Z5851,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 Z1891 101),(R u121 Z2976 121),(R (R Z4752 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,(R (R Z4869 u8 8) u72 72),Z176,Z176⟩,⟨Z1242,(R (R Z7069 u21 21) u85 85),Z1242,Z1242⟩,Z2414,Z3294⟩,⟨⟨(R u74 Z592 74),Z5125,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1506,Z7440,Z1506,Z1506⟩,(R u99 Z2632 99),Z3615⟩,⟨⟨Z775,Z5487,Z775,Z775⟩,Z1643,Z2837,(R (R Z4038 u8 8) u72 72)⟩,⟨⟨(R Z1011 u18 18),(R (R Z6780 u21 21) u85 85),(R Z1011 u18 18),(R Z1011 u18 18)⟩,(R u40 (R u37 Z1961 37) 40),(R (R Z3102 u108 108) u123 123),(R (R Z4775 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R (R Z4894 u8 8) u56 56) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u82 (R u74 Z1353 74) 82),Z7114,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,(R u40 Z2443 40),Z3316⟩,⟨⟨Z656,Z5159,Z656,Z656⟩,⟨Z1529,(R (R Z7577 u21 21) u85 85),Z1529,Z1529⟩,Z2687,Z3750⟩,⟨⟨Z809,Z5675,Z809,Z809⟩,(R u37 (R u1 Z1666 1) 37),Z2892,Z4286⟩,⟨⟨Z1040,(R (R Z6869 u46 46) u110 110),Z1040,Z1040⟩,(R u57 Z2070 57),Z3155,(R (R Z4800 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4831 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1174 u21 21),Z6943,(R Z1174 u21 21),(R Z1174 u21 21)⟩,(R u44 Z2227 44),(R Z3233 u59 59)⟩,⟨⟨(R u74 Z486 74),Z5072,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1422 91),(R (R Z7322 u21 21) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2553,Z3451⟩,⟨⟨Z711,Z5215,Z711,Z711⟩,⟨(R u27 Z1570 27),(R (R Z7627 u21 21) u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R (R Z2774 u38 38) u56 56),Z3858⟩,⟨⟨(R u82 Z918 82),(R Z5786 u36 36),(R u82 Z918 82),(R u82 Z918 82)⟩,(R u99 (R Z1815 u97 97) 99),(R u57 Z2947 57),(R Z4710 u56 56)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z4856 u8 8) u72 72),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1206,Z6990,Z1206,Z1206⟩,(R Z2325 u110 110),Z3265⟩,⟨⟨(R u27 Z520 27),Z5095,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1489,(R (R Z7411 u21 21) u85 85),Z1489,Z1489⟩,(R u82 Z2587 82),Z3564⟩,⟨⟨Z760,Z5431,Z760,Z760⟩,⟨Z1621,(R (R Z7757 u46 46) u110 110),Z1621,Z1621⟩,Z2803,(R (R Z3982 u8 8) u72 72)⟩,⟨⟨(R u91 Z970 91),(R Z5863 u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u101 Z1896 101),(R u121 Z2980 121),(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),(R (R Z4876 u8 8) u72 72),(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨(R Z1250 u72 72),(R (R Z7076 u46 46) u110 110),(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2420,Z3302⟩,⟨⟨(R u74 Z603 74),Z5131,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1510,Z7451,Z1510,Z1510⟩,Z2649,Z3633⟩,⟨⟨Z780,(R Z5548 u36 36),Z780,Z780⟩,Z1647,Z2845,(R Z4082 u36 36)⟩,⟨⟨Z1021,Z6790,Z1021,Z1021⟩,(R u37 Z1974 37),(R u57 Z3112 57),(R (R Z4781 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),(R (R (R Z4900 u8 8) u56 56) u72 72),(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨(R u91 Z1381 91),(R (R Z7131 u46 46) u110 110),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u40 Z2455 40),Z3341⟩,⟨⟨Z668,Z5165,Z668,Z668⟩,⟨Z1541,(R (R Z7584 u21 21) u85 85),Z1541,Z1541⟩,Z2692,Z3776⟩,⟨⟨Z816,(R (R Z5713 u36 36) u56 56),Z816,Z816⟩,(R (R Z1735 u36 36) u38 38),Z2900,Z4462⟩,⟨⟨Z1111,Z6879,Z1111,Z1111⟩,(R u121 Z2102 121),Z3180,(R (R Z4805 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R Z4839 u8 8) u36 36) u72 72),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1183,(R (R (R (R Z6965 u21 21) u46 46) u85 85) u110 110),Z1183,Z1183⟩,(R u44 Z2235 44),Z3239⟩,⟨⟨(R u74 Z492 74),Z5079,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1426 91),(R (R Z7330 u21 21) u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R Z2564 u18 18),Z3470⟩,⟨⟨Z726,(R Z5317 u36 36),Z726,Z726⟩,⟨(R u91 Z1585 91),(R (R Z7646 u46 46) u110 110),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2790,Z3868⟩,⟨⟨(R u82 Z927 82),Z5799,(R u82 Z927 82),(R u82 Z927 82)⟩,(R u99 Z1854 99),(R u57 Z2951 57),Z4730⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z7022 u46 46) u110 110),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,Z2392,Z3274⟩,⟨⟨(R u91 Z554 91),Z5099,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z7418 u21 21) u85 85),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,(R Z2616 u59 59),Z3572⟩,⟨⟨Z765,Z5443,Z765,Z765⟩,⟨Z1628,(R (R Z7833 u46 46) u110 110),Z1628,Z1628⟩,Z2824,(R (R Z3998 u8 8) u72 72)⟩,⟨⟨(R u91 Z979 91),(R (R Z6718 u21 21) u85 85),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u101 Z1903 101),(R u44 Z3069 44),(R (R Z4760 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4884 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R (R Z1328 u10 10) u18 18) u25 25),(R (R Z7096 u21 21) u85 85),(R (R (R Z1328 u10 10) u18 18) u25 25),(R (R (R Z1328 u10 10) u18 18) u25 25)⟩,Z2429,Z3308⟩,⟨⟨Z618,Z5136,Z618,Z618⟩,⟨Z1514,(R (R Z7477 u46 46) u110 110),Z1514,Z1514⟩,(R (R Z2670 u36 36) u56 56),Z3661⟩,⟨⟨Z793,Z5601,Z793,Z793⟩,Z1651,Z2855,(R Z4150 u36 36)⟩,⟨⟨(R u82 Z1028 82),(R (R Z6813 u21 21) u85 85),(R u82 Z1028 82),(R u82 Z1028 82)⟩,(R u101 Z1998 101),(R u121 Z3136 121),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z5013 u36 36),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7159 u46 46) u110 110),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R (R Z2485 u104 104) u110 110),Z3359⟩,⟨⟨Z673,Z5177,Z673,Z673⟩,⟨Z1547,(R (R (R (R Z7591 u21 21) u46 46) u85 85) u110 110),Z1547,Z1547⟩,Z2699,Z3792⟩,⟨⟨(R Z825 u72 72),Z5736,(R Z825 u72 72),(R Z825 u72 72)⟩,(R (R Z1760 u66 66) u97 97),(R Z2910 u104 104),(R Z4538 u56 56)⟩,⟨⟨(R u82 Z1134 82),Z6890,(R u82 Z1134 82),(R u82 Z1134 82)⟩,Z2117,Z3193,(R (R Z4810 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4820 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z1139 82),Z6928,(R u82 Z1139 82),(R u82 Z1139 82)⟩,Z2170,(R Z3205 u110 110)⟩,⟨⟨(R Z350 u72 72),Z5026,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u27 Z1399 27),Z7167,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u121 Z2525 121),Z3378⟩,⟨⟨(R u74 Z698 74),(R Z5183 u56 56),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1552,(R (R (R (R Z7619 u21 21) u46 46) u85 85) u110 110),Z1552,Z1552⟩,(R u101 Z2732 101),Z3823⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z5758 u36 36),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u99 Z1799 99),(R u121 Z2932 121),(R (R Z4574 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4846 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1196 u85 85),(R (R Z6970 u21 21) u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u44 (R Z2249 u36 36) 44),Z3252⟩,⟨⟨(R u74 Z504 74),Z5085,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1446,Z7357,Z1446,Z1446⟩,(R u82 Z2577 82),Z3512⟩,⟨⟨Z752,(R (R Z5378 u36 36) u56 56),Z752,Z752⟩,⟨(R u91 Z1596 91),Z7693,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2795,Z3880⟩,⟨⟨(R u82 (R Z935 u66 66) 82),(R Z5848 u56 56),(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,(R u37 Z1885 37),(R u121 Z2973 121),(R (R (R Z4741 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R (R Z4865 u8 8) u36 36) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1236,Z7028,Z1236,Z1236⟩,Z2407,(R Z3285 u56 56)⟩,⟨⟨Z565,Z5115,Z565,Z565⟩,⟨Z1503,Z7430,Z1503,Z1503⟩,(R u99 Z2626 99),Z3596⟩,⟨⟨Z772,(R Z5468 u36 36),Z772,Z772⟩,⟨Z1640,(R (R Z7839 u46 46) u110 110),Z1640,Z1640⟩,Z2833,(R (R Z4022 u8 8) u72 72)⟩,⟨⟨Z995,Z6744,Z995,Z995⟩,(R (R Z1957 u104 104) u110 110),(R (R Z3099 u108 108) u123 123),(R (R Z4765 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4890 u8 8) u56 56) u72 72),Z247,Z247⟩,⟨(R u82 (R u74 Z1347 74) 82),(R (R Z7105 u21 21) u85 85),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,Z2434,Z3313⟩,⟨⟨Z647,(R Z5154 u36 36),Z647,Z647⟩,⟨Z1519,(R (R (R (R Z7572 u21 21) u46 46) u85 85) u110 110),Z1519,Z1519⟩,Z2681,Z3694⟩,⟨⟨Z804,Z5661,Z804,Z804⟩,Z1656,Z2887,(R Z4174 u56 56)⟩,⟨⟨Z1033,Z6836,Z1033,Z1033⟩,(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R u121 Z3144 121),(R (R Z4796 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4826 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1158,Z6935,Z1158,Z1158⟩,(R (R Z2219 u108 108) u123 123),(R Z3210 u110 110)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5039,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1403 27),Z7304,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2541,Z3390⟩,⟨⟨(R u74 Z703 74),Z5190,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u27 Z1560 27),(R (R Z7623 u21 21) u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2748 u85 85),Z3839⟩,⟨⟨(R u82 Z913 82),(R Z5771 u36 36),(R u82 Z913 82),(R u82 Z913 82)⟩,(R u99 (R Z1812 u97 97) 99),(R u121 Z2942 121),Z4662⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4851 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1201,Z6982,Z1201,Z1201⟩,(R u101 Z2317 101),(R Z3262 u123 123)⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z5091,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1476,(R (R Z7385 u46 46) u110 110),Z1476,Z1476⟩,Z2584,Z3546⟩,⟨⟨Z757,(R Z5404 u56 56),Z757,Z757⟩,⟨Z1606,(R (R Z7721 u46 46) u110 110),Z1606,Z1606⟩,Z2800,Z3891⟩,⟨⟨(R u27 Z954 27),Z5852,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u101 Z1892 101),(R u121 Z2977 121),(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,(R (R (R Z4872 u8 8) u56 56) u72 72),Z187,Z187⟩,⟨Z1245,Z7070,Z1245,Z1245⟩,Z2415,Z3296⟩,⟨⟨(R u74 Z593 74),Z5127,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1507,Z7441,Z1507,Z1507⟩,(R u99 Z2639 99),Z3619⟩,⟨⟨Z776,Z5491,Z776,Z776⟩,Z1644,Z2839,(R (R Z4042 u8 8) u72 72)⟩,⟨⟨(R u82 Z1016 82),Z6782,(R u82 Z1016 82),(R u82 Z1016 82)⟩,(R u40 (R u37 Z1962 37) 40),(R (R Z3103 u108 108) u123 123),(R (R Z4776 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4895 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z7118,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R u40 Z2444 40),Z3322⟩,⟨⟨Z660,Z5160,Z660,Z660⟩,⟨Z1530,(R (R Z7578 u21 21) u85 85),Z1530,Z1530⟩,Z2688,Z3756⟩,⟨⟨Z810,Z5677,Z810,Z810⟩,Z1712,Z2894,Z4322⟩,⟨⟨Z1095,(R (R Z6870 u46 46) u110 110),Z1095,Z1095⟩,(R u121 Z2093 121),Z3158,(R (R Z4801 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4834 u8 8) u56 56) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1180,(R (R Z6959 u21 21) u85 85),Z1180,Z1180⟩,(R u44 Z2229 44),Z3235⟩,⟨⟨(R u74 Z488 74),Z5073,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1423 91),(R (R (R (R Z7326 u21 21) u46 46) u85 85) u110 110),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2558,Z3456⟩,⟨⟨(R u74 Z714 74),Z5221,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1571 27),(R (R Z7628 u21 21) u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R (R Z2776 u38 38) u56 56),Z3859⟩,⟨⟨(R u82 Z920 82),(R Z5787 u36 36),(R u82 Z920 82),(R u82 Z920 82)⟩,(R u99 (R Z1817 u97 97) 99),(R u57 Z2948 57),(R Z4714 u56 56)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4857 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1212,(R (R Z6995 u46 46) u110 110),Z1212,Z1212⟩,Z2382,Z3268⟩,⟨⟨(R u91 Z544 91),Z5096,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z7412 u21 21) u85 85),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2588,Z3568⟩,⟨⟨Z761,Z5432,Z761,Z761⟩,⟨Z1622,(R (R Z7758 u46 46) u110 110),Z1622,Z1622⟩,Z2804,(R (R Z3986 u8 8) u72 72)⟩,⟨⟨(R u91 Z971 91),(R Z5869 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z1897 101),(R u121 Z2981 121),(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R (R Z4879 u8 8) u56 56) u72 72),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R Z1251 u72 72),Z7078,(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2421,Z3303⟩,⟨⟨(R u74 Z605 74),Z5132,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1511,(R (R Z7474 u46 46) u110 110),Z1511,Z1511⟩,Z2651,Z3635⟩,⟨⟨Z781,Z5587,Z781,Z781⟩,Z1648,Z2850,Z4126⟩,⟨⟨Z1025,(R (R Z6806 u21 21) u85 85),Z1025,Z1025⟩,(R u101 (R u99 Z1995 99) 101),(R u57 Z3117 57),(R (R Z4783 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4901 u8 8) u72 72),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u91 Z1387 91),Z7132,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2471,Z3351⟩,⟨⟨Z669,Z5171,Z669,Z669⟩,⟨Z1542,(R (R Z7585 u21 21) u85 85),Z1542,Z1542⟩,Z2693,Z3780⟩,⟨⟨Z819,(R Z5716 u36 36),Z819,Z819⟩,Z1749,Z2903,Z4478⟩,⟨⟨Z1115,Z6882,Z1115,Z1115⟩,(R u121 Z2106 121),(R Z3181 u46 46),(R (R Z4806 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4840 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1184,(R (R Z6966 u21 21) u85 85),Z1184,Z1184⟩,(R u44 Z2236 44),Z3245⟩,⟨⟨(R u74 Z495 74),Z5081,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1427 91),(R (R Z7337 u46 46) u110 110),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2565 u18 18),Z3471⟩,⟨⟨Z728,(R Z5330 u36 36),Z728,Z728⟩,⟨(R u91 Z1586 91),(R (R Z7673 u46 46) u110 110),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2791,Z3873⟩,⟨⟨(R u82 (R Z930 u66 66) 82),(R Z5819 u56 56),(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,(R (R Z1870 u104 104) u108 108),(R u57 Z2952 57),(R (R Z4733 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z7023 u46 46) u110 110),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2401,Z3276⟩,⟨⟨(R u91 Z555 91),Z5100,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z7419 u21 21) u85 85),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,(R (R Z2618 u35 35) u59 59),Z3575⟩,⟨⟨Z766,Z5452,Z766,Z766⟩,⟨Z1629,(R (R Z7834 u46 46) u110 110),Z1629,Z1629⟩,(R Z2827 u56 56),(R (R Z4002 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),Z6720,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 (R Z1904 u97 97) 101),(R Z3074 u59 59),(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R (R Z4885 u8 8) u56 56) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1330 u10 10) u25 25),(R (R Z7097 u21 21) u85 85),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,Z2430,Z3309⟩,⟨⟨Z621,Z5146,Z621,Z621⟩,⟨Z1515,(R (R Z7478 u46 46) u110 110),Z1515,Z1515⟩,(R (R Z2672 u36 36) u56 56),Z3663⟩,⟨⟨(R Z798 u8 8),Z5606,(R Z798 u8 8),(R Z798 u8 8)⟩,Z1652,Z2856,Z4154⟩,⟨⟨(R u82 Z1029 82),(R (R Z6814 u21 21) u85 85),(R u82 Z1029 82),(R u82 Z1029 82)⟩,(R u101 Z1999 101),(R u121 Z3137 121),(R (R Z4792 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z324 u8 8),(R Z5014 u36 36),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1394,(R (R Z7160 u46 46) u110 110),Z1394,Z1394⟩,(R (R (R Z2487 u104 104) u108 108) u110 110),Z3372⟩,⟨⟨Z674,Z5178,Z674,Z674⟩,⟨Z1548,(R (R Z7592 u21 21) u85 85),Z1548,Z1548⟩,(R u37 Z2703 37),Z3799⟩,⟨⟨Z826,Z5737,Z826,Z826⟩,(R (R Z1761 u66 66) u97 97),(R Z2911 u104 104),Z4542⟩,⟨⟨Z1135,(R (R Z6895 u46 46) u110 110),Z1135,Z1135⟩,(R u44 Z2119 44),Z3195,(R (R Z4811 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4821 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z1140 82),Z6929,(R u82 Z1140 82),(R u82 Z1140 82)⟩,(R u99 Z2207 99),(R Z3207 u110 110)⟩,⟨⟨Z352,Z5029,Z352,Z352⟩,⟨(R u27 Z1400 27),Z7170,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u121 Z2529 121),Z3380⟩,⟨⟨Z699,Z5184,Z699,Z699⟩,⟨Z1553,(R (R (R (R Z7620 u21 21) u46 46) u85 85) u110 110),Z1553,Z1553⟩,(R u101 Z2734 101),Z3824⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R Z5761 u36 36),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u99 Z1800 99),(R u121 Z2933 121),(R Z4578 u36 36)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4847 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1197 u85 85),(R (R Z6976 u46 46) u110 110),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u37 Z2291 37),Z3257⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z5086,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1450,Z7358,Z1450,Z1450⟩,Z2579,Z3536⟩,⟨⟨Z753,(R Z5380 u36 36),Z753,Z753⟩,⟨(R u91 Z1597 91),(R (R Z7718 u46 46) u110 110),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2796,Z3881⟩,⟨⟨Z936,(R Z5849 u56 56),Z936,Z936⟩,(R (R u37 Z1888 37) u38 38),(R u121 Z2974 121),(R (R Z4744 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R (R Z4866 u8 8) u36 36) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1238,Z7058,Z1238,Z1238⟩,Z2409,Z3291⟩,⟨⟨(R u44 Z583 44),Z5116,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1504,(R (R Z7438 u46 46) u110 110),Z1504,Z1504⟩,Z2627,Z3613⟩,⟨⟨Z773,(R Z5470 u36 36),Z773,Z773⟩,⟨Z1641,(R (R Z7840 u46 46) u110 110),Z1641,Z1641⟩,Z2834,(R (R Z4026 u8 8) u72 72)⟩,⟨⟨Z1008,(R (R Z6766 u21 21) u85 85),Z1008,Z1008⟩,Z1958,(R Z3100 u123 123),(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨Z264,(R (R Z4891 u8 8) u72 72),Z264,Z264⟩,⟨(R u82 (R u74 Z1350 74) 82),(R (R Z7106 u21 21) u85 85),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,Z2435,Z3314⟩,⟨⟨Z648,(R Z5155 u36 36),Z648,Z648⟩,⟨Z1520,(R (R Z7574 u21 21) u85 85),Z1520,Z1520⟩,Z2684,Z3696⟩,⟨⟨Z806,(R Z5667 u36 36),Z806,Z806⟩,Z1657,Z2889,Z4178⟩,⟨⟨Z1034,(R (R Z6842 u46 46) u110 110),Z1034,Z1034⟩,(R (R u40 (R (R Z2036 u8 8) u36 36) 40) u56 56),(R u121 Z3149 121),(R (R Z4797 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4827 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1167,(R (R Z6940 u46 46) u110 110),Z1167,Z1167⟩,(R u44 Z2224 44),Z3211⟩,⟨⟨(R u65 Z447 65),Z5065,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1404 27),(R (R Z7320 u21 21) u85 85),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2542,Z3441⟩,⟨⟨(R u74 Z708 74),Z5199,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u27 Z1565 27),(R (R Z7624 u21 21) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2753,Z3841⟩,⟨⟨(R u82 Z914 82),(R (R Z5775 u36 36) u56 56),(R u82 Z914 82),(R u82 Z914 82)⟩,(R u99 (R Z1813 u97 97) 99),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4666⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4852 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1202,(R (R Z6986 u46 46) u110 110),Z1202,Z1202⟩,(R u101 Z2320 101),(R Z3263 u123 123)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z5092 u36 36),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1477,(R (R Z7386 u46 46) u110 110),Z1477,Z1477⟩,(R u82 Z2585 82),Z3550⟩,⟨⟨Z758,(R Z5408 u56 56),Z758,Z758⟩,⟨Z1609,(R (R Z7754 u46 46) u110 110),Z1609,Z1609⟩,Z2801,(R (R Z3974 u8 8) u72 72)⟩,⟨⟨(R u91 Z964 91),(R Z5853 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u101 Z1893 101),(R u121 Z2978 121),(R (R Z4754 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),(R (R Z4874 u8 8) u72 72),(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨(R Z1248 u72 72),Z7071,(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2417,Z3297⟩,⟨⟨Z596,(R Z5128 u36 36),Z596,Z596⟩,⟨Z1508,(R (R Z7447 u46 46) u110 110),Z1508,Z1508⟩,(R Z2642 u123 123),Z3620⟩,⟨⟨Z777,Z5492,Z777,Z777⟩,Z1645,Z2840,(R (R Z4046 u8 8) u72 72)⟩,⟨⟨(R u82 Z1018 82),(R (R Z6787 u46 46) u110 110),(R u82 Z1018 82),(R u82 Z1018 82)⟩,(R u37 Z1972 37),(R u57 Z3106 57),(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),(R (R (R Z4898 u8 8) u56 56) u72 72),(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨(R u91 Z1379 91),(R (R Z7122 u46 46) u110 110),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u44 (R u40 Z2452 40) 44),Z3326⟩,⟨⟨Z665,Z5162,Z665,Z665⟩,⟨Z1533,(R (R (R (R Z7582 u21 21) u46 46) u85 85) u110 110),Z1533,Z1533⟩,Z2690,Z3763⟩,⟨⟨Z813,(R Z5689 u56 56),Z813,Z813⟩,(R (R Z1733 u36 36) u38 38),Z2896,Z4342⟩,⟨⟨Z1109,(R (R Z6873 u46 46) u110 110),Z1109,Z1109⟩,(R u121 Z2096 121),Z3167,(R (R Z4802 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4836 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1181,(R (R Z6960 u21 21) u85 85),Z1181,Z1181⟩,(R u44 Z2230 44),(R Z3236 u59 59)⟩,⟨⟨(R u74 Z489 74),Z5076,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1424 91),(R (R Z7328 u21 21) u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2562,Z3458⟩,⟨⟨(R Z721 u110 110),(R (R Z5273 u36 36) u56 56),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u91 Z1580 91),(R (R Z7629 u21 21) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R Z2777 u38 38) u56 56),Z3861⟩,⟨⟨(R u82 Z922 82),Z5789,(R u82 Z922 82),(R u82 Z922 82)⟩,(R u99 Z1847 99),(R u57 Z2949 57),Z4722⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4858 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z6996,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2388,Z3270⟩,⟨⟨(R u91 Z548 91),Z5097,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7413 u21 21) u85 85),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,Z2594,Z3569⟩,⟨⟨Z763,Z5436,Z763,Z763⟩,⟨Z1624,Z7761,Z1624,Z1624⟩,Z2805,(R (R Z3990 u8 8) u72 72)⟩,⟨⟨(R u91 Z973 91),(R Z5870 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u101 Z1901 101),(R u121 Z2982 121),(R (R (R Z4758 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),(R (R Z4882 u8 8) u72 72),(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨(R Z1252 u72 72),Z7079,(R Z1252 u72 72),(R Z1252 u72 72)⟩,Z2424,Z3305⟩,⟨⟨Z608,Z5133,Z608,Z608⟩,⟨Z1512,(R (R Z7475 u46 46) u110 110),Z1512,Z1512⟩,Z2656,Z3639⟩,⟨⟨Z784,Z5591,Z784,Z784⟩,Z1649,Z2853,Z4130⟩,⟨⟨(R u82 Z1026 82),(R (R Z6807 u21 21) u85 85),(R u82 Z1026 82),(R u82 Z1026 82)⟩,(R u101 (R u99 Z1996 99) 101),(R u57 Z3118 57),(R (R Z4784 u8 8) u72 72)⟩⟩,⟨⟨⟨Z300,(R (R Z4902 u8 8) u72 72),Z300,Z300⟩,⟨(R u91 Z1388 91),Z7133,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R (R Z2482 u104 104) u108 108) u110 110),Z3352⟩,⟨⟨Z670,Z5173,Z670,Z670⟩,⟨Z1545,(R (R Z7586 u21 21) u85 85),Z1545,Z1545⟩,Z2695,Z3784⟩,⟨⟨Z822,(R Z5734 u56 56),Z822,Z822⟩,Z1750,(R Z2906 u104 104),Z4506⟩,⟨⟨(R u82 Z1132 82),(R (R Z6888 u21 21) u85 85),(R u82 Z1132 82),(R u82 Z1132 82)⟩,(R u121 Z2109 121),Z3186,(R (R Z4807 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4842 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1193,(R (R Z6967 u21 21) u85 85),Z1193,Z1193⟩,(R u44 Z2239 44),Z3246⟩,⟨⟨(R u74 Z497 74),Z5082,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1428 91),(R (R Z7347 u46 46) u110 110),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z2567 u18 18),Z3472⟩,⟨⟨Z733,(R Z5353 u36 36),Z733,Z733⟩,⟨(R u91 Z1590 91),(R (R Z7674 u46 46) u110 110),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2792,Z3874⟩,⟨⟨(R u82 (R Z932 u66 66) 82),Z5820,(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,(R u37 Z1879 37),(R u57 Z2953 57),(R (R Z4736 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4862 u8 8) u36 36) u72 72),Z141,Z141⟩,⟨Z1229,(R (R Z7024 u46 46) u110 110),Z1229,Z1229⟩,Z2403,Z3277⟩,⟨⟨(R u91 Z557 91),Z5101,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1500,(R (R Z7420 u21 21) u85 85),Z1500,Z1500⟩,(R (R Z2620 u35 35) u59 59),Z3579⟩,⟨⟨Z768,Z5457,Z768,Z768⟩,⟨Z1631,(R (R Z7835 u46 46) u110 110),Z1631,Z1631⟩,(R Z2829 u56 56),(R (R Z4006 u8 8) u72 72)⟩,⟨⟨(R u91 Z982 91),(R (R Z6725 u46 46) u110 110),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u101 Z1937 101),Z3089,(R (R Z4762 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4886 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R (R Z1331 u10 10) u18 18) u25 25),(R (R (R (R Z7101 u21 21) u46 46) u85 85) u110 110),(R (R (R Z1331 u10 10) u18 18) u25 25),(R (R (R Z1331 u10 10) u18 18) u25 25)⟩,Z2431,Z3310⟩,⟨⟨Z640,(R Z5151 u36 36),Z640,Z640⟩,⟨Z1516,Z7482,Z1516,Z1516⟩,Z2674,Z3689⟩,⟨⟨(R Z799 u8 8),(R Z5634 u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,Z1653,Z2857,Z4158⟩,⟨⟨(R u82 Z1030 82),(R (R Z6815 u21 21) u85 85),(R u82 Z1030 82),(R u82 Z1030 82)⟩,(R u101 Z2000 101),(R u121 Z3138 121),(R (R Z4793 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z347 u72 72),(R Z5018 u36 36),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u27 Z1395 27),(R (R Z7161 u46 46) u110 110),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u57 Z2490 57),Z3373⟩,⟨⟨Z679,(R Z5179 u56 56),Z679,Z679⟩,⟨Z1549,(R (R Z7594 u21 21) u85 85),Z1549,Z1549⟩,(R u37 Z2712 37),Z3810⟩,⟨⟨(R Z827 u72 72),(R Z5747 u56 56),(R Z827 u72 72),(R Z827 u72 72)⟩,(R (R Z1762 u66 66) u97 97),(R u57 Z2916 57),Z4546⟩,⟨⟨Z1136,Z6899,Z1136,Z1136⟩,(R u74 Z2152 74),Z3197,(R (R Z4813 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4822 u8 8) u56 56) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1141,(R (R Z6933 u21 21) u85 85),Z1141,Z1141⟩,(R u99 Z2211 99),(R Z3208 u110 110)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5033,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1401 27),(R (R Z7294 u21 21) u85 85),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u121 Z2532 121),Z3382⟩,⟨⟨Z700,Z5185,Z700,Z700⟩,⟨(R u27 Z1554 27),(R (R (R (R Z7621 u21 21) u46 46) u85 85) u110 110),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u101 Z2738 101),Z3830⟩,⟨⟨(R u82 Z910 82),(R Z5765 u36 36),(R u82 Z910 82),(R u82 Z910 82)⟩,(R u99 Z1801 99),(R u121 Z2939 121),(R Z4582 u36 36)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4848 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1198 u85 85),Z6977,(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u101 Z2313 101),(R Z3258 u123 123)⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z5089,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z7383 u46 46) u110 110),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,(R u82 Z2580 82),Z3539⟩,⟨⟨Z754,(R Z5381 u36 36),Z754,Z754⟩,⟨(R u91 Z1598 91),(R (R Z7719 u46 46) u110 110),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2797,Z3882⟩,⟨⟨(R u27 Z941 27),Z5850,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u101 Z1889 101),(R u121 Z2975 121),(R (R (R Z4747 u8 8) u56 56) u72 72)⟩⟩,⟨⟨⟨Z175,(R (R (R Z4867 u8 8) u36 36) u72 72),Z175,Z175⟩,⟨Z1240,(R (R Z7062 u46 46) u110 110),Z1240,Z1240⟩,Z2412,Z3293⟩,⟨⟨(R u44 Z585 44),Z5124,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1505,Z7439,Z1505,Z1505⟩,(R u99 Z2630 99),Z3614⟩,⟨⟨Z774,Z5481,Z774,Z774⟩,⟨Z1642,Z7846,Z1642,Z1642⟩,Z2836,(R (R (R Z4034 u8 8) u56 56) u72 72)⟩,⟨⟨(R Z1010 u18 18),(R (R Z6773 u46 46) u110 110),(R Z1010 u18 18),(R Z1010 u18 18)⟩,(R u40 (R u37 Z1960 37) 40),(R (R Z3101 u108 108) u123 123),(R (R Z4767 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4893 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u82 Z1351 82),(R (R Z7112 u46 46) u110 110),(R u82 Z1351 82),(R u82 Z1351 82)⟩,(R u44 (R u40 Z2440 40) 44),Z3315⟩,⟨⟨Z654,(R Z5156 u36 36),Z654,Z654⟩,⟨Z1527,(R (R Z7575 u21 21) u85 85),Z1527,Z1527⟩,Z2685,Z3727⟩,⟨⟨Z807,(R (R Z5668 u36 36) u56 56),Z807,Z807⟩,Z1658,Z2890,Z4182⟩,⟨⟨Z1035,Z6844,Z1035,Z1035⟩,(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56),(R u121 Z3150 121),(R (R Z4798 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1169 u21 21),Z6941,(R Z1169 u21 21),(R Z1169 u21 21)⟩,(R u44 Z2226 44),Z3219⟩,⟨⟨(R u65 Z450 65),Z5066,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1421 91),(R (R Z7321 u21 21) u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2547,Z3443⟩,⟨⟨(R u74 Z709 74),Z5214,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u27 Z1566 27),(R (R Z7625 u21 21) u85 85),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2760,Z3854⟩,⟨⟨(R u82 Z916 82),(R (R Z5783 u36 36) u56 56),(R u82 Z916 82),(R u82 Z916 82)⟩,(R u99 (R Z1814 u97 97) 99),Z2946,Z4670⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4855 u8 8) u56 56) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1203,Z6988,Z1203,Z1203⟩,(R u101 Z2322 101),Z3264⟩,⟨⟨(R u27 Z518 27),Z5093,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1483,(R (R Z7387 u46 46) u110 110),Z1483,Z1483⟩,(R u82 Z2586 82),Z3563⟩,⟨⟨Z759,(R Z5412 u56 56),Z759,Z759⟩,⟨Z1620,(R (R Z7755 u46 46) u110 110),Z1620,Z1620⟩,Z2802,(R (R Z3978 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),(R Z5857 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z1895 101),(R u121 Z2979 121),(R (R Z4755 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),(R (R Z4875 u8 8) u72 72),(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨Z1249,Z7072,Z1249,Z1249⟩,Z2418,Z3299⟩,⟨⟨(R u74 Z602 74),Z5129,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1509,Z7448,Z1509,Z1509⟩,Z2647,Z3632⟩,⟨⟨Z778,Z5493,Z778,Z778⟩,Z1646,Z2841,Z4050⟩,⟨⟨(R u82 Z1019 82),Z6789,(R u82 Z1019 82),(R u82 Z1019 82)⟩,(R u37 Z1973 37),(R u57 Z3111 57),(R (R (R Z4780 u8 8) u56 56) u72 72)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),(R (R (R Z4899 u8 8) u56 56) u72 72),(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,⟨(R u91 Z1380 91),Z7124,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u44 (R u40 Z2453 40) 44),Z3339⟩,⟨⟨Z666,Z5163,Z666,Z666⟩,⟨Z1539,(R (R Z7583 u21 21) u85 85),Z1539,Z1539⟩,Z2691,Z3775⟩,⟨⟨Z815,Z5691,Z815,Z815⟩,(R (R Z1734 u36 36) u38 38),Z2898,Z4362⟩,⟨⟨Z1110,Z6878,Z1110,Z1110⟩,(R u121 Z2100 121),Z3173,(R (R (R Z4803 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4838 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1182,(R (R Z6961 u21 21) u85 85),Z1182,Z1182⟩,(R u44 Z2233 44),(R Z3237 u59 59)⟩,⟨⟨(R u74 Z491 74),(R Z5078 u36 36),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1425 91),(R (R Z7329 u21 21) u85 85),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R Z2563 u18 18),Z3469⟩,⟨⟨Z724,Z5282,Z724,Z724⟩,⟨(R u91 Z1584 91),(R (R Z7630 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2784,Z3866⟩,⟨⟨(R u82 Z924 82),Z5793,(R u82 Z924 82),(R u82 Z924 82)⟩,(R u99 Z1848 99),(R u57 Z2950 57),Z4726⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R (R Z1225 u8 8) u56 56),Z6997,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2389,Z3271⟩,⟨⟨(R u91 Z550 91),(R Z5098 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1496 u89 89),(R (R (R (R Z7417 u21 21) u46 46) u85 85) u110 110),(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R (R Z2615 u35 35) u59 59),Z3570⟩,⟨⟨Z764,Z5441,Z764,Z764⟩,⟨Z1626,Z7762,Z1626,Z1626⟩,Z2806,(R (R Z3994 u8 8) u72 72)⟩,⟨⟨(R u91 Z977 91),(R Z5871 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u101 Z1902 101),Z2998,(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4883 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1253 u72 72),(R (R Z7095 u21 21) u85 85),(R Z1253 u72 72),(R Z1253 u72 72)⟩,Z2427,Z3306⟩,⟨⟨(R Z616 u108 108),Z5135,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1513,(R (R Z7476 u46 46) u110 110),Z1513,Z1513⟩,Z2662,Z3641⟩,⟨⟨Z790,Z5596,Z790,Z790⟩,Z1650,Z2854,Z4142⟩,⟨⟨(R u82 Z1027 82),(R (R (R (R Z6812 u21 21) u46 46) u85 85) u110 110),(R u82 Z1027 82),(R u82 Z1027 82)⟩,(R u101 (R u99 Z1997 99) 101),(R u121 Z3132 121),(R (R Z4785 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z322 u8 8),(R (R Z4903 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1390 91),(R (R Z7158 u46 46) u110 110),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R (R (R Z2483 u104 104) u108 108) u110 110),Z3353⟩,⟨⟨Z671,Z5176,Z671,Z671⟩,⟨Z1546,(R (R Z7587 u21 21) u85 85),Z1546,Z1546⟩,Z2698,Z3786⟩,⟨⟨(R Z824 u72 72),Z5735,(R Z824 u72 72),(R Z824 u72 72)⟩,Z1752,(R Z2908 u104 104),Z4526⟩,⟨⟨(R u82 Z1133 82),Z6889,(R u82 Z1133 82),(R u82 Z1133 82)⟩,(R Z2112 u97 97),Z3188,(R (R (R Z4809 u8 8) u56 56) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4843 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1194,(R (R Z6968 u21 21) u85 85),Z1194,Z1194⟩,(R u44 Z2242 44),Z3247⟩,⟨⟨(R u74 Z498 74),Z5083,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1429 91),Z7350,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u82 Z2571 82),Z3475⟩,⟨⟨Z739,Z5354,Z739,Z739⟩,⟨(R u91 Z1591 91),(R (R Z7675 u46 46) u110 110),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2793,Z3875⟩,⟨⟨(R u82 (R Z933 u66 66) 82),(R Z5839 u56 56),(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,(R u37 Z1880 37),(R u57 Z2954 57),(R (R Z4737 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R (R Z4863 u8 8) u36 36) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1232,(R (R Z7025 u46 46) u110 110),Z1232,Z1232⟩,Z2404,Z3280⟩,⟨⟨(R u91 Z558 91),(R Z5105 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1501,(R (R Z7421 u21 21) u85 85),Z1501,Z1501⟩,Z2621,Z3589⟩,⟨⟨Z770,Z5462,Z770,Z770⟩,⟨Z1634,(R (R Z7836 u46 46) u110 110),Z1634,Z1634⟩,(R Z2830 u56 56),(R (R (R Z4010 u8 8) u36 36) u72 72)⟩,⟨⟨Z985,(R (R Z6735 u21 21) u85 85),Z985,Z985⟩,(R u101 Z1938 101),Z3093,(R (R Z4763 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4887 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u82 Z1344 82),(R (R Z7103 u21 21) u85 85),(R u82 Z1344 82),(R u82 Z1344 82)⟩,Z2432,Z3311⟩,⟨⟨Z642,(R Z5152 u36 36),Z642,Z642⟩,⟨Z1517,(R (R Z7567 u21 21) u85 85),Z1517,Z1517⟩,Z2677,Z3690⟩,⟨⟨(R Z801 u8 8),Z5636,(R Z801 u8 8),(R Z801 u8 8)⟩,Z1654,Z2858,Z4162⟩,⟨⟨(R u82 Z1031 82),(R (R Z6816 u21 21) u85 85),(R u82 Z1031 82),(R u82 Z1031 82)⟩,(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),(R u121 Z3142 121),(R (R Z4794 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z348 u72 72),Z5021,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u27 Z1396 27),(R (R Z7162 u46 46) u110 110),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u121 Z2516 121),Z3375⟩,⟨⟨Z685,Z5180,Z685,Z685⟩,⟨Z1550,(R (R Z7595 u21 21) u85 85),Z1550,Z1550⟩,(R u37 Z2714 37),Z3811⟩,⟨⟨(R Z828 u72 72),(R Z5748 u56 56),(R Z828 u72 72),(R Z828 u72 72)⟩,(R (R Z1763 u66 66) u97 97),(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4550⟩,⟨⟨Z1137,Z6921,Z1137,Z1137⟩,(R u74 Z2163 74),Z3199,(R (R (R Z4816 u8 8) u36 36) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22817 ok22817)
