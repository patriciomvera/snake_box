import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s24173 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424615) (lf 57349) (lf 57349)) (node (lf 6778363945) (lf 783712104586002460) (lf 6778363945) (lf 6778363945)) (node (lf 7449731143) (lf 120960238452816) (lf 7449731143) (lf 7449731143)) (lf 70926084186217)) (node (node (lf 1155211) (lf 15033524320) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 122054918258696) (lf 7449485359) (lf 7449485359)) (lf 14832853203) (lf 8255135803)) (node (node (lf 14429659287) (lf 1026927929504596020) (lf 14429659287) (lf 14429659287)) (node (lf 8120639529) (lf 114358739402766) (lf 8120639529) (lf 8120639529)) (lf 141302345490641) (lf 70926889590849)) (node (node (lf 10805813397) (lf 136349911810076) (lf 10805813397) (lf 10805813397)) (node (lf 11806492703664705568816) (lf 8117459189826991996954) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 128108608430249) (lf 3211553))) (node (node (node (lf 1204363) (lf 3359091) (lf 1204363) (lf 1204363)) (node (lf 15503581351) (lf 1008911877164236864) (lf 15503581351) (lf 15503581351)) (node (lf 1513271053890756686) (lf 140752253354076) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1666398940121808978)) (node (node (lf 1216014783430647814) (lf 878287699444989976) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1071953480082833550) (lf 81373255860236) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 12839492374438441861148) (lf 14020102025499227553884)) (node (node (lf 88520954912905) (lf 1135014321366990912) (lf 88520954912905) (lf 88520954912905)) (node (lf 16845856923) (lf 5903651739295679725588) (lf 16845856923) (lf 16845856923)) (lf 15772475619) (lf 141304224555201)) (node (node (lf 52231030448159) (lf 116559507521576) (lf 52231030448159) (lf 52231030448159)) (node (lf 141300197630113) (lf 120957017227296) (lf 141300197630113) (lf 141300197630113)) (lf 16846266603) (lf 3211569))) (node (node (node (lf 81373256810629) (lf 3391869) (lf 81373256810629) (lf 81373256810629)) (node (lf 128105521160329) (lf 1144052852273938544) (lf 128105521160329) (lf 128105521160329)) (node (lf 14698602707) (lf 130855843250256) (lf 14698602707) (lf 14698602707)) (lf 7852564533)) (node (node (lf 14161191059) (lf 1116999920441557020) (lf 14161191059) (lf 14161191059)) (node (lf 11216124835161333661736) (lf 108861046964236) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 105785658228184424664186958) (lf 16980484317)) (node (node (lf 10404369013426501156891) (lf 1117018065000661092) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16980025517) (lf 127553281785876) (lf 16980025517) (lf 16980025517)) (lf 61029942616135) (lf 3547567)) (node (node (lf 8191210140627843104918) (lf 11543642156) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7896134315035445444742) (lf 1441840) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 130307833233580) (lf 3375425))) (node (node (node (lf 13355901063) (lf 13087604776) (lf 13355901063) (lf 13355901063)) (node (lf 7315267629) (lf 96766150443016) (lf 7315267629) (lf 7315267629)) (node (lf 122609976631447) (lf 130857722298476) (lf 122609976631447) (lf 122609976631447)) (lf 1693423836756607032)) (node (node (lf 99516071190661) (lf 878307491996762156) (lf 99516071190661) (lf 99516071190661)) (node (lf 1396149973103722518) (lf 130851279847436) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 9371954918370892693662) (lf 1153061709118554302)) (node (node (lf 18143888187405) (lf 13423018008) (lf 18143888187405) (lf 18143888187405)) (node (lf 8523341871) (lf 87971265249306) (lf 8523341871) (lf 8523341871)) (lf 1908841) (lf 3326223)) (node (node (lf 10625756967207516225564) (lf 125359358771296) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1486246157188972610) (lf 140749300564016) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 140203773255855) (lf 3244369)))) (node (node (node (node (lf 548871) (lf 3195245) (lf 548871) (lf 548871)) (node (lf 1315106070263595048) (lf 783713204097630238) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 7449731087) (lf 130855843250256) (lf 7449731087) (lf 7449731087)) (lf 70926084186161)) (node (node (lf 147336437276676) (lf 15302418532) (lf 147336437276676) (lf 147336437276676)) (node (lf 7449600047) (lf 140746616209416) (lf 7449600047) (lf 7449600047)) (lf 16846151899) (lf 16980598971)) (node (node (lf 14429708439) (lf 1135014320561684532) (lf 14429708439) (lf 14429708439)) (node (lf 12416622745) (lf 129751902421006) (lf 12416622745) (lf 12416622745)) (lf 123709890896033) (lf 70926621089889)) (node (node (lf 14832378013) (lf 94568603549726) (lf 14832378013) (lf 14832378013)) (node (lf 106115691323553) (lf 129752707727386) (lf 106115691323553) (lf 106115691323553)) (lf 136904835670185) (lf 3227941))) (node (node (node (lf 1597603) (lf 3539315) (lf 1597603) (lf 1597603)) (node (lf 3288670217) (lf 126457259884646) (lf 3288670217) (lf 3288670217)) (node (lf 184725470445649) (lf 130857453863016) (lf 184725470445649) (lf 184725470445649)) (lf 2056419)) (node (node (lf 113811198828687) (lf 83570400452632) (lf 113811198828687) (lf 113811198828687)) (node (lf 26941189365801) (lf 84671790792716) (lf 26941189365801) (lf 26941189365801)) (lf 139103322218709) (lf 139105067180253)) (node (node (lf 6789122479188201341064) (lf 1008922877850550356) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16980123835) (lf 8117261028144852451348) (lf 16980123835) (lf 16980123835)) (lf 59930430972003) (lf 1157564759124213952)) (node (node (lf 122606352326811) (lf 136350717116456) (lf 122606352326811) (lf 122606352326811)) (node (lf 680003) (lf 130852622024736) (lf 680003) (lf 680003)) (lf 1941613) (lf 3391797))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962468488) (lf 8190984947447971807240) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 51132995624981) (lf 122060555403356) (lf 51132995624981) (lf 51132995624981)) (lf 16712114389)) (node (node (lf 1220629) (lf 107212987826206) (lf 1220629) (lf 1220629)) (node (lf 106114751766697) (lf 122055186694156) (lf 106114751766697) (lf 106114751766697)) (lf 123710025195679) (lf 69826438225983)) (node (node (lf 120407194837147) (lf 136352529055856) (lf 120407194837147) (lf 120407194837147)) (node (lf 1135012671697354908) (lf 8117459186528457113620) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 131407277777123) (lf 3227913)) (node (node (lf 1318945) (lf 105564793733166) (lf 1318945) (lf 1318945)) (node (lf 114912455614601) (lf 129754184122416) (lf 114912455614601) (lf 114912455614601)) (lf 1957999) (lf 3547567))) (node (node (node (lf 1188963496369373188) (lf 11678081070) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 3288702989) (lf 108860778528776) (lf 3288702989) (lf 3288702989)) (node (lf 118211594469526) (lf 9445804950002544263272) (lf 118211594469526) (lf 118211594469526)) (lf 140754200461544)) (node (node (lf 7822122132367603810436) (lf 107213927350316) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564839) (lf 81373390077966) (lf 1564839) (lf 1564839)) (lf 70925010329693) (lf 2105473)) (node (node (lf 10478164982626875817996) (lf 136349643374616) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 17114341567) (lf 8117360110635189665818) (lf 17114341567) (lf 17114341567)) (lf 62129454243881) (lf 3375385)) (node (node (lf 106113677910169) (lf 139653010145376) (lf 106113677910169) (lf 106113677910169)) (node (lf 1695883) (lf 8560289146082511536176) (lf 1695883) (lf 1695883)) (lf 1144045712696787118) (lf 3424599)))) (node (node (node (node (lf 1138821) (lf 3162479) (lf 1138821) (lf 1138821)) (node (lf 6912548903) (lf 1026913081534218280) (lf 6912548903) (lf 6912548903)) (node (lf 14027448463) (lf 1900648) (lf 14027448463) (lf 14027448463)) (lf 62129454063665)) (node (node (lf 774704907278172292) (lf 917571) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131403519221927) (lf 8781713103371979554824) (lf 131403519221927) (lf 131403519221927)) (lf 9224371956933029675162) (lf 16846250171)) (node (node (lf 18143619768329) (lf 954870336271843392) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711688377) (lf 8117459183229922230286) (lf 16711688377) (lf 16711688377)) (lf 1013431976714698912) (lf 141304359002361)) (node (node (lf 14832345229) (lf 125354929586206) (lf 14832345229) (lf 14832345229)) (node (lf 12953526433) (lf 7674638256163890004000) (lf 12953526433) (lf 12953526433)) (lf 1925227) (lf 3162411))) (node (node (node (lf 1409359877) (lf 3424633) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128457) (lf 8412724220483030745172) (lf 57727649128457) (lf 57727649128457)) (node (lf 15034097870) (lf 140753461313646) (lf 15034097870) (lf 15034097870)) (lf 2007157)) (node (node (lf 927837191354310794) (lf 878294296783290396) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 62126769446959) (lf 87970325725196) (lf 62126769446959) (lf 62126769446959)) (lf 1008927827197329564) (lf 141304224719069)) (node (node (lf 828750302635278472) (lf 1144030866671910996) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16980074669) (lf 8117288049742616723476) (lf 16980074669) (lf 16980074669)) (lf 130307766132963) (lf 3195139)) (node (node (lf 122606352326799) (lf 98967589650476) (lf 122606352326799) (lf 122606352326799)) (node (lf 1859779) (lf 122056528871456) (lf 1859779) (lf 1859779)) (lf 68727060930605) (lf 3408183))) (node (node (node (lf 4764852231) (lf 3473791) (lf 4764852231) (lf 4764852231)) (node (lf 7181131823) (lf 81372987424776) (lf 7181131823) (lf 7181131823)) (node (lf 134155184283858) (lf 140752253354076) (lf 134155184283858) (lf 134155184283858)) (lf 16980549813)) (node (node (lf 46732801187861) (lf 878307491728326696) (lf 46732801187861) (lf 46732801187861)) (node (lf 105564995961004) (lf 108861046964236) (lf 105564995961004) (lf 105564995961004)) (lf 140202833862815) (lf 141304358985951)) (node (node (lf 8043618172539877081226) (lf 1144050657881211000) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564735) (lf 129752305074196) (lf 1564735) (lf 1564735)) (lf 128108608413863) (lf 3244301)) (node (node (lf 35736342749209) (lf 123158187999296) (lf 35736342749209) (lf 35736342749209)) (node (lf 114362699792520) (lf 114361021104176) (lf 114362699792520) (lf 114362699792520)) (lf 62129856897071) (lf 3293511))) (node (node (node (lf 1188972293469052932) (lf 13087703092) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11879686285) (lf 122054918258696) (lf 11879686285) (lf 11879686285)) (lf 6241869907) (lf 140754200363192)) (node (node (lf 7822230220957885309060) (lf 1144021519279570988) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515577) (lf 84671925010446) (lf 1515577) (lf 1515577)) (lf 70925010329633) (lf 70927023841345)) (node (node (lf 121506840682651) (lf 94568469331996) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819226783) (lf 1261594) (lf 12819226783) (lf 12819226783)) (lf 66527500738601) (lf 3195163)) (node (node (lf 123708011454617) (lf 16643981424) (lf 123708011454617) (lf 123708011454617)) (node (lf 1794187) (lf 1622086) (lf 1794187) (lf 1794187)) (lf 62129856946257) (lf 3277149)))) (node (node (node (node (lf 1138823) (lf 3342703) (lf 1138823) (lf 1138823)) (node (lf 11342766215) (lf 9371810776238875213870) (lf 11342766215) (lf 11342766215)) (node (lf 16040845519) (lf 122060555403356) (lf 16040845519) (lf 16040845519)) (lf 111225898279995991730552880)) (node (node (lf 774704907278172292) (lf 16912572540) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131403384938639) (lf 8781289767206029213708) (lf 131403384938639) (lf 131403384938639)) (lf 53332555767837) (lf 68727732019293)) (node (node (lf 10330428896601853558792) (lf 1026927930309902400) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9150449853405299277976) (lf 122055320911886) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1153045214430625952) (lf 141304358969537)) (node (node (lf 52229017165851) (lf 95668786282536) (lf 52229017165851) (lf 52229017165851)) (node (lf 17248559265) (lf 8560081971703559094304) (lf 17248559265) (lf 17248559265)) (lf 909419) (lf 3309867))) (node (node (node (lf 172037) (lf 3539321) (lf 172037) (lf 172037)) (node (lf 128104447402121) (lf 1144037459111051360) (lf 128104447402121) (lf 128104447402121)) (node (lf 5839151123) (lf 129755660517446) (lf 5839151123) (lf 5839151123)) (lf 8121131061)) (node (node (lf 5570207763) (lf 954870333855924252) (lf 5570207763) (lf 5570207763)) (node (lf 62126769446953) (lf 96766418878476) (lf 62126769446953) (lf 62126769446953)) (lf 1826911) (lf 17249050845)) (node (node (lf 50031738724379) (lf 1117015865977405536) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953428125) (lf 114359142055956) (lf 12953428125) (lf 12953428125)) (lf 134155989721314) (lf 3318163)) (node (node (lf 122606218043535) (lf 116559775957036) (lf 122606218043535) (lf 122606218043535)) (node (lf 12027736546106338197510) (lf 140748226822176) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 139104127639781) (lf 3391803))) (node (node (node (lf 13355786375) (lf 10469531676) (lf 13355786375) (lf 13355786375)) (node (lf 163834346553390) (lf 84671522357256) (lf 163834346553390) (lf 163834346553390)) (node (lf 134155184283796) (lf 140752387571806) (lf 134155184283796) (lf 134155184283796)) (lf 9298276040562678857908)) (node (node (lf 117108525670547) (lf 1116999921246863400) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416622741) (lf 120955675049996) (lf 12416622741) (lf 12416622741)) (lf 9371954918371161194702) (lf 141304358756543)) (node (node (lf 51129505521691) (lf 92369177608216) (lf 51129505521691) (lf 51129505521691)) (node (lf 8523358271) (lf 8707854076080038838292) (lf 8523358271) (lf 8523358271)) (lf 1071984270166999206) (lf 3162383)) (node (node (lf 53328528777241) (lf 139650862661696) (lf 53328528777241) (lf 53328528777241)) (node (lf 745551) (lf 122057602613296) (lf 745551) (lf 745551)) (lf 110621361578709332567638062) (lf 3260747))) (node (node (node (lf 900803497552822404) (lf 13087801408) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 129754184654988) (lf 140746616209416) (lf 129754184654988) (lf 129754184654988)) (lf 6107586587) (lf 8389615675)) (node (node (lf 5838725143) (lf 1116999921649516590) (lf 5838725143) (lf 5838725143)) (node (lf 4362543145) (lf 96766553096206) (lf 4362543145) (lf 4362543145)) (lf 70925010214945) (lf 70927023743041)) (node (node (lf 10537361549) (lf 116558702215196) (lf 10537361549) (lf 10537361549)) (node (lf 35738356162593) (lf 129752707727386) (lf 35738356162593) (lf 35738356162593)) (lf 128108608659657) (lf 3490077)) (node (node (lf 1008911880453079196) (lf 139654620758136) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 6376005711) (lf 129755660517446) (lf 6376005711) (lf 6376005711)) (lf 62129856913457) (lf 3342687))))) (node (node (node (node (node (lf 155653) (lf 3539303) (lf 155653) (lf 155653)) (node (lf 6778429481) (lf 8412670146501176623132) (lf 6778429481) (lf 6778429481)) (node (lf 5302181903) (lf 122059750096976) (lf 5302181903) (lf 5302181903)) (lf 62129722695761)) (node (node (lf 1171595) (lf 15033172035) (lf 1171595) (lf 1171595)) (node (lf 61026184060943) (lf 127552476479496) (lf 61026184060943) (lf 61026184060943)) (lf 16846135515) (lf 17114833147)) (node (node (lf 10671546515) (lf 1035935128759353396) (lf 10671546515) (lf 10671546515)) (node (lf 8120639513) (lf 1163278) (lf 8120639513) (lf 8120639513)) (lf 123710025113761) (lf 70926889525345)) (node (node (lf 121506840682645) (lf 138548935098396) (lf 121506840682645) (lf 121506840682645)) (node (lf 96718788228421268019740704) (lf 120956614574106) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 136904835899593) (lf 3277089))) (node (node (node (lf 1335435) (lf 3391859) (lf 1335435) (lf 1335435)) (node (lf 8486285992611741450374) (lf 1116998268758130752) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 184724396580942) (lf 127558247841886) (lf 184724396580942) (lf 184724396580942)) (lf 2056437)) (node (node (lf 1216014783430770703) (lf 783709902542848024) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1071961176731410574) (lf 8117234002149041668108) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 12839492372788973043740) (lf 14020102025498824900700)) (node (node (lf 101715631349909) (lf 1144019867797536832) (lf 101715631349909) (lf 101715631349909)) (node (lf 137451705688218) (lf 6493947549655459119124) (lf 137451705688218) (lf 137451705688218)) (lf 15504007331) (lf 141303956119745)) (node (node (lf 52228882915343) (lf 125355600674856) (lf 52228882915343) (lf 52228882915343)) (node (lf 9445602264933327044768) (lf 122056528871456) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16040943843) (lf 3309873))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 828759099802173576) (lf 6493884492663606050824) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14430134419) (lf 140751448047696) (lf 14430134419) (lf 14430134419)) (lf 7852433461)) (node (node (lf 10403111059) (lf 1135014318951071772) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526761) (lf 114358605185036) (lf 97318524526761) (lf 97318524526761)) (lf 105784551419033653416149022) (lf 9445872513900345131228)) (node (node (lf 10404369013426366930962) (lf 1135032463510175844) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 16980025501) (lf 129752305074196) (lf 16980025501) (lf 16980025501)) (lf 61029808136231) (lf 3383707)) (node (node (lf 8191210140627843104910) (lf 136350985551916) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8486430125394151096454) (lf 120958090969136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 138554371817644) (lf 3408193))) (node (node (node (lf 13356032135) (lf 11543863340) (lf 13356032135) (lf 13356032135)) (node (lf 368653) (lf 7305703361494888349704) (lf 368653) (lf 368653)) (node (lf 122609976533143) (lf 140753327095916) (lf 122609976533143) (lf 122609976533143)) (lf 1693419988130267192)) (node (node (lf 117110136316053) (lf 1008913530458210348) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564857) (lf 8781650055176219508748) (lf 1564857) (lf 1564857)) (lf 9371950412022486253726) (lf 1153061709118423230)) (node (node (lf 51129505521685) (lf 116558433779736) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953575611) (lf 8117288053041151606810) (lf 12953575611) (lf 12953575611)) (lf 62129454243941) (lf 3391763)) (node (node (lf 10625756967207516209176) (lf 15033303136) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1695939) (lf 8191345257408394657840) (lf 1695939) (lf 1695939)) (lf 1144045712696983758) (lf 3293521)))) (node (node (node (node (lf 548883) (lf 3260781) (lf 548883) (lf 548883)) (node (lf 1315106069726691332) (lf 8264916056523206393896) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 14027448519) (lf 140751448047696) (lf 14027448519) (lf 14027448519)) (lf 62129722499121)) (node (node (lf 147337511018500) (lf 15436177510) (lf 147337511018500) (lf 147337511018500)) (node (lf 7449468943) (lf 8560280116893024223240) (lf 7449468943) (lf 7449468943)) (lf 14967070875) (lf 17114816747)) (node (node (lf 14429642887) (lf 1144021519816441908) (lf 14429642887) (lf 14429642887)) (node (lf 16711622837) (lf 130851414065166) (lf 16711622837) (lf 16711622837)) (lf 141302345474209) (lf 70926621089857)) (node (node (lf 10537312397) (lf 95668115193886) (lf 10537312397) (lf 10537312397)) (node (lf 141300197744817) (lf 8560289133987883630618) (lf 141300197744817) (lf 141300197744817)) (lf 1117020816129425608) (lf 3309861))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 1144040762612105318) (lf 7046832169) (lf 7046832169)) (node (lf 123159329751240) (lf 140753058660456) (lf 123159329751240) (lf 123159329751240)) (lf 2056403)) (node (node (lf 783713206178758790) (lf 107212585173016) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 62125695688749) (lf 8117261023746805940236) (lf 62125695688749) (lf 62125695688749)) (lf 123709890928797) (lf 16980599021)) (node (node (lf 720660063086346376) (lf 1035944475614822484) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12550840493) (lf 8559982885914686996500) (lf 12550840493) (lf 12550840493)) (lf 7315693667) (lf 1157564758855778496)) (node (node (lf 88521357582479) (lf 138549740404776) (lf 88521357582479) (lf 88521357582479)) (node (lf 811075) (lf 108862389141536) (lf 811075) (lf 811075)) (lf 68727060930667) (lf 3424565))) (node (node (node (lf 4764803079) (lf 3383707) (lf 4764803079) (lf 4764803079)) (node (lf 1044936280432255112) (lf 78074452492296) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 64327672045589) (lf 127558113624156) (lf 64327672045589) (lf 64327672045589)) (lf 16712114357)) (node (node (lf 29138736029715) (lf 1116979578335592478) (lf 29138736029715) (lf 29138736029715)) (node (lf 864788446912544936) (lf 127552744914956) (lf 864788446912544936) (lf 864788446912544936)) (lf 140202833862871) (lf 14093889002893577404478)) (node (node (lf 6862900449933387776138) (lf 138551552344176) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1135012671697289372) (lf 114359142055956) (lf 1135012671697289372) (lf 1135012671697289372)) (lf 128108608643271) (lf 3326217)) (node (node (lf 18144022470681) (lf 11677859886) (lf 18144022470681) (lf 18144022470681)) (node (lf 128106595147913) (lf 130853695766576) (lf 128106595147913) (lf 128106595147913)) (lf 62129856929895) (lf 3162439))) (node (node (node (lf 1188972292462395396) (lf 11677491246) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 7315267629) (lf 114358336749576) (lf 7315267629) (lf 7315267629)) (lf 122060220711062) (lf 1153058410180968632)) (node (node (lf 7822230220957885309074) (lf 1116999921515298860) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564823) (lf 81373390077966) (lf 1564823) (lf 1564823)) (lf 53332690051105) (lf 70927023841401)) (node (node (lf 88521223397525) (lf 138548666662936) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325103) (lf 8191147086930162090010) (lf 12819325103) (lf 12819325103)) (lf 66527500754985) (lf 3408153)) (node (node (lf 123708011454623) (lf 15301738596) (lf 123708011454623) (lf 123708011454623)) (node (lf 1794243) (lf 8781650074967428808752) (lf 1794243) (lf 1794243)) (lf 1144045712428351662) (lf 3539287)))) (node (node (node (node (lf 1204357) (lf 3211631) (lf 1204357) (lf 1204357)) (node (lf 6912598055) (lf 1035937877001551916) (lf 6912598055) (lf 6912598055)) (node (lf 14966972615) (lf 1933420) (lf 14966972615) (lf 14966972615)) (lf 70926083956785)) (node (node (lf 85771370446980) (lf 1597552) (lf 85771370446980) (lf 85771370446980)) (node (lf 105015240155279) (lf 6493893502061884063756) (lf 105015240155279) (lf 105015240155279)) (lf 1810525) (lf 16846119099)) (node (node (lf 18143619751945) (lf 963877535526600768) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416524441) (lf 8191246159524894654478) (lf 12416524441) (lf 12416524441)) (lf 1153045214564941984) (lf 141304359002337)) (node (node (lf 8117288054694580748428) (lf 10604118046) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 17248559289) (lf 96767761055776) (lf 17248559289) (lf 17248559289)) (lf 7449976939) (lf 3195179))) (node (node (node (lf 73733) (lf 3449251) (lf 73733) (lf 73733)) (node (lf 89464347826477860678582280) (lf 9298185950421209350228) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15034097864) (lf 114362497499206) (lf 15034097864) (lf 15034097864)) (lf 8389599349)) (node (node (lf 7600842271574514024582) (lf 878296495806578716) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 35737416605737) (lf 8117288045344570212364) (lf 35737416605737) (lf 35737416605737)) (lf 1135030266232520860) (lf 17249050869)) (node (node (lf 828750302635262088) (lf 1035945575126450262) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16980074653) (lf 96766955749396) (lf 16980074653) (lf 16980074653)) (lf 134706081112293) (lf 3227907)) (node (node (lf 87421577519247) (lf 102266124582956) (lf 87421577519247) (lf 87421577519247)) (node (lf 1630279) (lf 127554087092256) (lf 1630279) (lf 1630279)) (lf 68726792429613) (lf 3424567))) (node (node (node (lf 9597689991) (lf 10201686040) (lf 9597689991) (lf 9597689991)) (node (lf 163831125229612) (lf 81372987424776) (lf 163831125229612) (lf 163831125229612)) (node (lf 120960574963860) (lf 127558247841886) (lf 120960574963860) (lf 120960574963860)) (lf 16443547861)) (node (node (lf 83418980732527781374738436) (lf 1026927928699289640) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105564995961000) (lf 8191246158425383026700) (lf 105564995961000) (lf 105564995961000)) (lf 140202699612375) (lf 141304358985919)) (node (node (lf 1286173) (lf 1144052856904466556) (lf 1286173) (lf 1286173)) (node (lf 4362592315) (lf 130851816718356) (lf 4362592315) (lf 4362592315)) (lf 131407143526599) (lf 3260685)) (node (node (lf 53328528793625) (lf 12885819456) (lf 53328528793625) (lf 53328528793625)) (node (lf 1044949476249747592) (lf 8560226095687728234544) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 69826572574767) (lf 3162443))) (node (node (node (lf 110512261111941) (lf 12483387450) (lf 110512261111941) (lf 110512261111941)) (node (lf 15906250925) (lf 127552476479496) (lf 15906250925) (lf 15906250925)) (lf 8255152219) (lf 8523849851)) (node (node (lf 1677910035) (lf 878304193596047406) (lf 1677910035) (lf 1677910035)) (node (lf 4362543157) (lf 87970459942926) (lf 4362543157) (lf 4362543157)) (lf 70925010313297) (lf 70927023808625)) (node (node (lf 86322065875085) (lf 98966515908636) (lf 86322065875085) (lf 86322065875085)) (node (lf 17114325167) (lf 120956614574106) (lf 17114325167) (lf 17114325167)) (lf 66528037642281) (lf 3277083)) (node (node (lf 864779649745649816) (lf 16912449648) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1925259) (lf 120959567364166) (lf 1925259) (lf 1925259)) (lf 62129856946225) (lf 3342685)))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (node (lf 15503532199) (lf 1035937877135769646) (lf 15503532199) (lf 15503532199)) (node (lf 14966972559) (lf 127558113624156) (lf 14966972559) (lf 14966972559)) (lf 111225898279994892218925104)) (node (node (lf 1171471) (lf 16913031292) (lf 1171471) (lf 1171471)) (node (lf 131404458745999) (lf 5682263784414951669772) (lf 131404458745999) (lf 131404458745999)) (lf 68725987057693) (lf 70926889492573)) (node (node (lf 88520954929301) (lf 1035935129564659776) (lf 88520954929301) (lf 88520954929301)) (node (lf 1531963) (lf 127552879132686) (lf 1531963) (lf 1531963)) (lf 6913040483) (lf 141304358772929)) (node (node (lf 18144022421519) (lf 98967321215016) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115288670369) (lf 108862389141536) (lf 106115288670369) (lf 106115288670369)) (lf 876643) (lf 3326251))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 101716705222793) (lf 1144040757645934694) (lf 101716705222793) (lf 101716705222793)) (node (lf 14430150867) (lf 140750776959046) (lf 14430150867) (lf 14430150867)) (lf 8389566565)) (node (node (lf 10109185061857406386195) (lf 1008913529384468508) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 11215908654132681343016) (lf 8117360102938608271372) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 53332690001951) (lf 139104664527069)) (node (node (lf 50031738740763) (lf 1135030264486920288) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980123821) (lf 1212436) (lf 16980123821) (lf 16980123821)) (lf 134156258156770) (lf 3326211)) (node (node (lf 122608365592719) (lf 123156845821996) (lf 122608365592719) (lf 122608365592719)) (node (lf 127008023060679) (lf 9445732852826087604256) (lf 127008023060679) (lf 127008023060679)) (lf 139104127639725) (lf 3506491))) (node (node (node (lf 10134610055) (lf 13087506460) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 87970057289736) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 129757942218856) (lf 1761367) (lf 1761367)) (lf 2039929)) (node (node (lf 86321931657349) (lf 1135014319756378152) (lf 86321931657349) (lf 86321931657349)) (node (lf 16443154581) (lf 122055186694156) (lf 16443154581) (lf 16443154581)) (lf 8265145767599913156766) (lf 140204578824415)) (node (node (lf 15944730714125) (lf 94568200896536) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341807) (lf 8781641052375011262484) (lf 4228341807) (lf 4228341807)) (lf 1044962122311188646) (lf 3211535)) (node (node (lf 53330676293661) (lf 15034024032) (lf 53330676293661) (lf 53330676293661)) (node (lf 876623) (lf 127555160834096) (lf 876623) (lf 876623)) (lf 131407411994799) (lf 3342667))) (node (node (node (lf 900812293645844612) (lf 1638595) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1433647) (lf 108860778528776) (lf 1433647) (lf 1433647)) (lf 8255135771) (lf 8523833451)) (node (node (lf 10268893331) (lf 1135014320159031342) (lf 10268893331) (lf 10268893331)) (node (lf 4362543129) (lf 8191147080333092323342) (lf 4362543129) (lf 4362543129)) (lf 123710025212113) (lf 70927023611969)) (node (node (lf 121506572230797) (lf 123155772080156) (lf 121506572230797) (lf 121506572230797)) (node (lf 35737953509409) (lf 130852219371546) (lf 35737953509409) (lf 35737953509409)) (lf 128108608659625) (lf 3440927)) (node (node (lf 1008911880453062808) (lf 139654889193596) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 7449747535) (lf 130855172161606) (lf 7449747535) (lf 7449747535)) (lf 70926084202577) (lf 3514795))))) (node (node (node (node (node (lf 548869) (lf 3309929) (lf 548869) (lf 548869)) (node (lf 6778429485) (lf 8412724189696705167388) (lf 6778429485) (lf 6778429485)) (node (lf 7449862223) (lf 127557308317776) (lf 7449862223) (lf 7449862223)) (lf 62129722695729)) (node (node (lf 1269899) (lf 15033983072) (lf 1269899) (lf 1269899)) (node (lf 3154436111) (lf 129751499767816) (lf 3154436111) (lf 3154436111)) (lf 14832853147) (lf 16980599019)) (node (node (lf 14429642899) (lf 107214464221236) (lf 14429642899) (lf 14429642899)) (node (lf 12953526453) (lf 120955809267726) (lf 12953526453) (lf 12953526453)) (lf 141302345490593) (lf 70926889525313)) (node (node (lf 10805813389) (lf 139648446742556) (lf 10805813389) (lf 10805813389)) (node (lf 12953575585) (lf 122056126218266) (lf 12953575585) (lf 12953575585)) (lf 136904835899561) (lf 3326241))) (node (node (node (lf 1597579) (lf 3424627) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 9298276011418640646208) (lf 1384489) (lf 1384489)) (node (lf 184725470322766) (lf 130856782774366) (lf 184725470322766) (lf 184725470322766)) (lf 2007267)) (node (node (lf 9961593105864873598982) (lf 878307490654584856) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1071961176664227982) (lf 5903651734897633214476) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 139103322218715) (lf 141304224768237)) (node (node (lf 101715094446217) (lf 1144021520621748288) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953542829) (lf 84672327663636) (lf 12953542829) (lf 12953542829)) (lf 15772442787) (lf 1157564759124410592)) (node (node (lf 86441664369572614550798358) (lf 126455112319016) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1597507) (lf 127554087092256) (lf 1597507) (lf 1597507)) (lf 16846282987) (lf 3326257))) (node (node (node (lf 1006706695) (lf 3441021) (lf 1006706695) (lf 1006706695)) (node (lf 1044936280432255142) (lf 76974940848136) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 8043744303020015894674) (lf 8781641085360360095824) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980582645)) (node (node (lf 14161207443) (lf 864777999202385950) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783085) (lf 1146892) (lf 106114751783085) (lf 106114751783085)) (lf 105785658228184424664121374) (lf 2089087)) (node (node (lf 87421711769747) (lf 126456924340326) (lf 87421711769747) (lf 87421711769747)) (node (lf 16979959965) (lf 130851816718356) (lf 16979959965) (lf 16979959965)) (lf 13208364209916567371814) (lf 3178761)) (node (node (lf 8191210140627843072142) (lf 138550008840236) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8486466157489704943750) (lf 122057602613296) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1135037413930598572) (lf 3440961))) (node (node (node (lf 1122313) (lf 11543273516) (lf 1122313) (lf 1122313)) (node (lf 892973) (lf 96766150443016) (lf 892973) (lf 892973)) (node (lf 122060220809414) (lf 140753461313646) (lf 122060220809414) (lf 122060220809414)) (lf 141303956283625)) (node (node (lf 117108525670533) (lf 1026927928967725100) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515687) (lf 9445777877827245113356) (lf 1515687) (lf 1515687)) (lf 1843297) (lf 1153061708313116862)) (node (node (lf 51129505521677) (lf 125354526933016) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953575599) (lf 96767358402586) (lf 12953575599) (lf 12953575599)) (lf 66527500755045) (lf 3178773)) (node (node (lf 88521357631641) (lf 136354475212896) (lf 88521357631641) (lf 88521357631641)) (node (lf 1794255) (lf 8560280138883256778800) (lf 1794255) (lf 1794255)) (lf 1144045712696983726) (lf 3342673)))) (node (node (node (node (lf 1161964988953313284) (lf 3309933) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 1368103) (lf 1008916278968844328) (lf 1368103) (lf 1368103)) (node (lf 14966989007) (lf 1802332) (lf 14966989007) (lf 14966989007)) (lf 70926084153425)) (node (node (lf 147337511141389) (lf 15436636262) (lf 147337511141389) (lf 147337511141389)) (node (lf 91277957943850287122137102) (lf 8707863076682223829000) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 14698569883) (lf 17114816731)) (node (node (lf 7895918115861830975622) (lf 1008913531397734458) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526441) (lf 140747018862606) (lf 12953526441) (lf 12953526441)) (lf 141302345375905) (lf 70926620958785)) (node (node (lf 121506572181645) (lf 98966650126366) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197744801) (lf 9445777885523826507802) (lf 141300197744801) (lf 141300197744801)) (lf 1117020816129196200) (lf 3326245))) (node (node (node (lf 1089541) (lf 3375481) (lf 1089541) (lf 1089541)) (node (lf 3825541129) (lf 136352864600176) (lf 3825541129) (lf 3825541129)) (node (lf 123159329751240) (lf 130857722298476) (lf 123159329751240) (lf 123159329751240)) (lf 1859795)) (node (node (lf 927828394254614662) (lf 1135014318682636312) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 35737416622121) (lf 6493974566855176880140) (lf 35737416622121) (lf 35737416622121)) (lf 139103322218653) (lf 16980599005)) (node (node (lf 828750302635278484) (lf 116561319690324) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16980074677) (lf 87970862596116) (lf 16980074677) (lf 16980074677)) (lf 7315726437) (lf 1157563659344150720)) (node (node (lf 122606352326807) (lf 139649252048936) (lf 122606352326807) (lf 122606352326807)) (node (lf 1630403) (lf 114359947362336) (lf 1630403) (lf 1630403)) (lf 68727060930661) (lf 3522869))) (node (node (node (lf 1543626759) (lf 3408255) (lf 1543626759) (lf 1543626759)) (node (lf 3959808045) (lf 78074452492296) (lf 3959808045) (lf 3959808045)) (node (lf 121510330785941) (lf 129757136912476) (lf 121510330785941) (lf 121510330785941)) (lf 16980549861)) (node (node (lf 29139004497941) (lf 1134993976845107230) (lf 29139004497941) (lf 29139004497941)) (node (lf 864788446912544936) (lf 129751768203276) (lf 864788446912544936) (lf 864788446912544936)) (lf 123710025162911) (lf 14093889002893577273406)) (node (node (lf 8043492070650799079562) (lf 139651063988336) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1135009372759752860) (lf 120956211920916) (lf 1135009372759752860) (lf 1135009372759752860)) (lf 131407277777095) (lf 3178765)) (node (node (lf 35736342749213) (lf 123157382692916) (lf 35736342749213) (lf 35736342749213)) (node (lf 128107132035209) (lf 140749300564016) (lf 128107132035209) (lf 128107132035209)) (lf 69826572574827) (lf 3211591))) (node (node (node (lf 9740061028098481635332) (lf 13087653934) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926672416781) (lf 1114120) (lf 59926672416781) (lf 59926672416781)) (lf 1794139) (lf 140754200461496)) (node (node (lf 7822230218758660702340) (lf 1135014320024813612) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1368215) (lf 6493947546356924235790) (lf 1368215) (lf 1368215)) (lf 70925010329681) (lf 70927023841393)) (node (node (lf 88521223397517) (lf 139648178307096) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325087) (lf 108861986488346) (lf 12819325087) (lf 12819325087)) (lf 66528037642341) (lf 3490073)) (node (node (lf 123705863938201) (lf 136354743648356) (lf 123705863938201) (lf 123705863938201)) (node (lf 1925315) (lf 8707908134668730171440) (lf 1925315) (lf 1925315)) (lf 62129856946281) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 11342766243) (lf 837765195719196718) (lf 11342766243) (lf 11342766243)) (node (lf 16040714439) (lf 1949806) (lf 16040714439) (lf 16040714439)) (lf 111225898279995991999184976)) (node (node (lf 94567463469188) (lf 16644137080) (lf 94567463469188) (lf 94567463469188)) (node (lf 131404458762415) (lf 78074720927756) (lf 131404458762415) (lf 131404458762415)) (lf 68725718605909) (lf 9372081034554964132026)) (node (node (lf 31338296188937) (lf 1008911878976176192) (lf 31338296188937) (lf 31338296188937)) (node (lf 16711622825) (lf 114358739402766) (lf 16711622825) (lf 16711622825)) (lf 9445746397716005126304) (lf 141304359002305)) (node (node (lf 1302559) (lf 136350046027806) (lf 1302559) (lf 1302559)) (node (lf 12953460897) (lf 8117360113933724549152) (lf 12953460897) (lf 12953460897)) (lf 893035) (lf 3244331))) (node (node (node (lf 1409392645) (lf 3473785) (lf 1409392645) (lf 1409392645)) (node (lf 97318121824393) (lf 9298185957018279116896) (lf 97318121824393) (lf 97318121824393)) (node (lf 5839167571) (lf 120959567364166) (lf 5839167571) (lf 5839167571)) (lf 8121131109)) (node (node (lf 1204243) (lf 878297595318222876) (lf 1204243) (lf 1204243)) (node (lf 62125695672361) (lf 96766418878476) (lf 62125695672361) (lf 62125695672361)) (lf 1135028616763703452) (lf 141304224653533)) (node (node (lf 1269787) (lf 117660831318102) (lf 1269787) (lf 1269787)) (node (lf 12953493677) (lf 96766955749396) (lf 12953493677) (lf 12953493677)) (lf 1099008067021611234) (lf 3252619)) (node (node (lf 105014032031887) (lf 105564659515436) (lf 105014032031887) (lf 105014032031887)) (node (lf 12027736550504854511682) (lf 129753110380576) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 13429734148749317144620) (lf 3522871))) (node (node (node (lf 10134560903) (lf 13087473688) (lf 10134560903) (lf 10134560903)) (node (lf 163834346455084) (lf 8117233999950018412552) (lf 163834346455084) (lf 163834346455084)) (node (lf 134154714497172) (lf 129757271130206) (lf 134154714497172) (lf 134154714497172)) (lf 16443547829)) (node (node (lf 86321931657363) (lf 1035935127954047016) (lf 86321931657363) (lf 86321931657363)) (node (lf 105564995944616) (lf 9445624755439914237964) (lf 105564995944616) (lf 105564995944616)) (lf 122610245099679) (lf 141304358887647)) (node (node (lf 18143888236565) (lf 85772107743256) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592303) (lf 140747421515796) (lf 4362592303) (lf 4362592303)) (lf 131407143297191) (lf 3293453)) (node (node (lf 53330676293663) (lf 136352327729216) (lf 53330676293663) (lf 53330676293663)) (node (lf 127556839325832) (lf 8781587024572645507120) (lf 127556839325832) (lf 127556839325832)) (lf 110621361578709332567834702) (lf 3195211))) (node (node (node (lf 110512261243017) (lf 13087752250) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304007577741) (lf 129751499767816) (lf 130304007577741) (lf 130304007577741)) (lf 6241869851) (lf 8389615723)) (node (node (lf 2080579607) (lf 1035935128356700206) (lf 2080579607) (lf 2080579607)) (node (lf 3825639449) (lf 96766553096206) (lf 3825639449) (lf 3825639449)) (lf 53332555735073) (lf 70927023808609)) (node (node (lf 10537361557) (lf 105563585773596) (lf 10537361557) (lf 10537361557)) (node (lf 17114325151) (lf 122056126218266) (lf 17114325151) (lf 17114325151)) (lf 13282196226605860028456) (lf 3293467)) (node (node (lf 1008894837821505688) (lf 17046683760) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1053962173398139018) (lf 122059079008326) (lf 1053962173398139018) (lf 1053962173398139018)) (lf 70926084202601) (lf 3162463)))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 11745419427) (lf 1135002771931398190) (lf 11745419427) (lf 11745419427)) (node (lf 16040714383) (lf 129757136912476) (lf 16040714383) (lf 16040714383)) (lf 1007733)) (node (node (lf 1215997190170861574) (lf 17046790270) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 855780697969049742) (lf 5903624713299868942348) (lf 855780697969049742) (lf 855780697969049742)) (lf 68725718556701) (lf 14020102025499227619436)) (node (node (lf 84122774184073) (lf 107215269527616) (lf 84122774184073) (lf 84122774184073)) (node (lf 1414197357364863002) (lf 129751902421006) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 7181492323) (lf 141304224751841)) (node (node (lf 34636831121423) (lf 105564391079976) (lf 34636831121423) (lf 34636831121423)) (node (lf 141300197695665) (lf 114359947362336) (lf 141300197695665) (lf 141300197695665)) (lf 16040960235) (lf 3440943))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 128105521225897) (lf 1135043453861691504) (lf 128105521225897) (lf 128105521225897)) (node (lf 14698586323) (lf 120960238452816) (lf 14698586323) (lf 14698586323)) (lf 8389566549)) (node (node (lf 10134659219) (lf 1026927927893983260) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795126824) (lf 8191147079233580695564) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 69825364451415) (lf 16980549869)) (node (node (lf 50031738707987) (lf 1035953271707844708) (lf 50031738707987) (lf 50031738707987)) (node (lf 16980123805) (lf 120956211920916) (lf 16980123805) (lf 16980123805)) (lf 134156258181349) (lf 3416479)) (node (node (lf 7010483411371519295630) (lf 125355869110316) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 127008023044231) (lf 108863462883376) (lf 127008023044231) (lf 127008023044231)) (lf 139104127590573) (lf 3522875))) (node (node (node (lf 11208351879) (lf 10604339230) (lf 11208351879) (lf 11208351879)) (node (lf 401453) (lf 87970057289736) (lf 401453) (lf 401453)) (node (lf 1540282755446358038) (lf 130857453863016) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 1693423836756607080)) (node (node (lf 99516339658901) (lf 878300894926897196) (lf 99516339658901) (lf 99516339658901)) (node (lf 134152768102548) (lf 127552744914956) (lf 134152768102548) (lf 134152768102548)) (lf 9371954918371161194654) (lf 140203773386943)) (node (node (lf 51129237069845) (lf 98966247473176) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341791) (lf 8707908119275567382548) (lf 4228341791) (lf 4228341791)) (lf 1071984270166769830) (lf 3244303)) (node (node (lf 53330676293657) (lf 15302459492) (lf 53330676293657) (lf 53330676293657)) (node (lf 745539) (lf 129754184122416) (lf 745539) (lf 745539)) (lf 140203773485231) (lf 3178833))) (node (node (node (lf 900812294652502150) (lf 14228217940) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 4228259887) (lf 114358336749576) (lf 4228259887) (lf 4228259887)) (lf 104576584825608357357961242) (lf 8523833435)) (node (node (lf 10671562903) (lf 1144021519413788718) (lf 10671562903) (lf 10671562903)) (node (lf 8120705081) (lf 8781442890692871716878) (lf 8120705081) (lf 8120705081)) (lf 141302345490653) (lf 70926889590897)) (node (node (lf 14832345243) (lf 125354795368476) (lf 14832345243) (lf 14832345243)) (node (lf 70922862469153) (lf 140747824168986) (lf 70922862469153) (lf 70922862469153)) (lf 136904835915977) (lf 3490079)) (node (node (lf 15167963299) (lf 900812294920142876) (lf 15167963299) (lf 15167963299)) (node (lf 5436465167) (lf 140750776959046) (lf 5436465167) (lf 5436465167)) (lf 70926084202545) (lf 3359079))))) (node (node (node (node (node (lf 155655) (lf 3178861) (lf 155655) (lf 155655)) (node (lf 1315079681447624708) (lf 9298185919634883772444) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 6375989263) (lf 129756331606096) (lf 6375989263) (lf 6375989263)) (lf 70926084186193)) (node (node (lf 1155085) (lf 15301959780) (lf 1155085) (lf 1155085)) (node (lf 4228243471) (lf 130851011411976) (lf 4228243471) (lf 4228243471)) (lf 14967070931) (lf 16980599003)) (node (node (lf 10671546503) (lf 1116999922052169780) (lf 10671546503) (lf 10671546503)) (node (lf 12416622761) (lf 122055320911886) (lf 12416622761) (lf 12416622761)) (lf 141302345474257) (lf 70926889394241)) (node (node (lf 121506840682637) (lf 92369580261406) (lf 121506840682637) (lf 121506840682637)) (node (lf 17248559295) (lf 127553684439066) (lf 17248559295) (lf 17248559295)) (lf 128108474212521) (lf 3195173))) (node (node (node (lf 1597587) (lf 3506547) (lf 1597587) (lf 1597587)) (node (lf 2751782921) (lf 125357748256868) (lf 2751782921) (lf 2751782921)) (node (lf 1513271053890756686) (lf 129757942218856) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2007251)) (node (node (lf 96217938911367) (lf 1035935126880305176) (lf 96217938911367) (lf 96217938911367)) (node (lf 1450033) (lf 6493947545257412608012) (lf 1450033) (lf 1450033)) (lf 139103053766869) (lf 17249050875)) (node (node (lf 101715631349897) (lf 13423370352) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953542813) (lf 84672327663636) (lf 12953542813) (lf 12953542813)) (lf 1876069) (lf 1157564759124410560)) (node (node (lf 88521357615247) (lf 11275206696) (lf 88521357615247) (lf 88521357615247)) (node (lf 581699) (lf 129753110380576) (lf 581699) (lf 581699)) (lf 1126030764565946594) (lf 3375413))) (node (node (node (lf 1543577607) (lf 3539325) (lf 1543577607) (lf 1543577607)) (node (lf 1044931881915957384) (lf 76974940848136) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1744981) (lf 8781650092559614853200) (lf 1744981) (lf 1744981)) (lf 16712114405)) (node (node (lf 945840594210685075) (lf 1008913529518686238) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 106114751783081) (lf 120955675049996) (lf 106114751783081) (lf 106114751783081)) (lf 140202833862875) (lf 70927023726687)) (node (node (lf 102815008792731) (lf 1117019164512288870) (lf 102815008792731) (lf 102815008792731)) (node (lf 1135012671697354924) (lf 140747421515796) (lf 1135012671697354924) (lf 1135012671697354924)) (lf 13208364209916567142438) (lf 3211529)) (node (node (lf 8191210140077751713934) (lf 139649520484396) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128107132035271) (lf 127555160834096) (lf 128107132035271) (lf 128107132035271)) (lf 138554371768492) (lf 3522881))) (node (node (node (lf 9740061028098481635332) (lf 13087637548) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7315234829) (lf 8117360100739585015816) (lf 7315234829) (lf 7315234829)) (node (lf 122060220809366) (lf 8781650099156684619868) (lf 122060220809366) (lf 122060220809366)) (lf 141303956185273)) (node (node (lf 6641530511650192507012) (lf 94565516730412) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515671) (lf 9445804899425009385484) (lf 1515671) (lf 1515671)) (lf 53332690051153) (lf 1148555359906676926)) (node (node (lf 51129237020685) (lf 10201464856) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953575583) (lf 96767358402586) (lf 12953575583) (lf 12953575583)) (lf 66528037642343) (lf 3227925)) (node (node (lf 123705863954589) (lf 138553498501216) (lf 123705863954589) (lf 123705863954589)) (node (lf 1925327) (lf 8781641067768174051376) (lf 1925327) (lf 1925327)) (lf 1076488969238724782) (lf 3408215)))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 1106053) (lf 1106053)) (node (lf 3154452519) (lf 109962437984296) (lf 3154452519) (lf 3154452519)) (node (lf 16040730831) (lf 1818718) (lf 16040730831) (lf 16040730831)) (lf 70926084153393)) (node (node (lf 1206988891270258692) (lf 1138800) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 97318524477583) (lf 8781650052977196253192) (lf 97318524477583) (lf 97318524477583)) (lf 16846119067) (lf 17114816699)) (node (node (lf 1253401) (lf 107214866874426) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 108861181181966) (lf 12953526425) (lf 12953526425)) (lf 1153045214564942032) (lf 70926084087873)) (node (node (lf 14832345237) (lf 105563719991326) (lf 14832345237) (lf 14832345237)) (node (lf 12953526449) (lf 96767761055776) (lf 12953526449) (lf 12953526449)) (lf 1117020815994978472) (lf 3457321))) (node (node (node (lf 872488965) (lf 3408249) (lf 872488965) (lf 872488965)) (node (lf 7046766601) (lf 138551887888496) (lf 7046766601) (lf 7046766601)) (node (lf 14027440328) (lf 140753327095916) (lf 14027440328) (lf 14027440328)) (lf 137455329886418)) (node (node (lf 927837190347636870) (lf 711654512359882780) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 62125695688745) (lf 87970325725196) (lf 62125695688745) (lf 62125695688745)) (lf 1135030266232520916) (lf 141304224719085)) (node (node (lf 828746454143238280) (lf 1135023667417153620) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12550774941) (lf 87970862596116) (lf 12550774941) (lf 12550774941)) (lf 7852630117) (lf 3162371)) (node (node (lf 105014166282383) (lf 95669054717996) (lf 105014166282383) (lf 105014166282383)) (node (lf 1728707) (lf 120957017227296) (lf 1728707) (lf 1728707)) (lf 62129722662957) (lf 3359031))) (node (node (node (lf 2617368583) (lf 3441023) (lf 2617368583) (lf 2617368583)) (node (lf 7181131821) (lf 6493920521460625080328) (lf 7181131821) (lf 7181131821)) (node (lf 134705007206549) (lf 130856648556636) (lf 134705007206549) (lf 134705007206549)) (lf 16980549845)) (node (node (lf 46732801155093) (lf 878296496611885096) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318457409704) (lf 130851279847436) (lf 97318457409704) (lf 97318457409704)) (lf 140202833862863) (lf 141304358985967)) (node (node (lf 8043618171440365453450) (lf 1135043458626453624) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1135012671294636188) (lf 122055723565076) (lf 1135012671294636188) (lf 1135012671294636188)) (lf 131407277777063) (lf 3195149)) (node (node (lf 53328528793629) (lf 12080513076) (lf 53328528793629) (lf 53328528793629)) (node (lf 127557309112518) (lf 108863462883376) (lf 127557309112518) (lf 127557309112518)) (lf 69826572574823) (lf 3227975))) (node (node (node (lf 1188972293469052934) (lf 12080734260) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 7315234829) (lf 120955406614536) (lf 7315234829) (lf 7315234829)) (lf 6376104027) (lf 136905574121656)) (node (node (lf 7822230220957683957892) (lf 1144008871808360492) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 104465954029718) (lf 84671925010446) (lf 104465954029718) (lf 104465954029718)) (lf 53332689952801) (lf 70927023841377)) (node (node (lf 10805813403) (lf 92369446043676) (lf 10805813403) (lf 10805813403)) (node (lf 17114325179) (lf 114359544709146) (lf 17114325179) (lf 17114325179)) (lf 62129454227497) (lf 3162395)) (node (node (lf 123708011454621) (lf 139653412798566) (lf 123708011454621) (lf 123708011454621)) (node (lf 1925339) (lf 8781695110963702595632) (lf 1925339) (lf 1925339)) (lf 70926084202605) (lf 3195229)))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 1597573) (lf 1597573)) (node (lf 11745435815) (lf 9298023799943902789678) (lf 11745435815) (lf 11745435815)) (node (lf 13893165199) (lf 2097280) (lf 13893165199) (lf 13893165199)) (lf 111225898279995991999184944)) (node (node (lf 94568470126730) (lf 16644595832) (lf 94568470126730) (lf 94568470126730)) (node (lf 131403519221903) (lf 8190993956846249820172) (lf 131403519221903) (lf 131403519221903)) (lf 68725987057749) (lf 2072701)) (node (node (lf 10330428900450345598996) (lf 1008913531800387648) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16711622809) (lf 120955809267726) (lf 16711622809) (lf 16711622809)) (lf 1153045214564843680) (lf 141304358969569)) (node (node (lf 18144022454287) (lf 94569274638376) (lf 18144022454287) (lf 18144022454287)) (node (lf 17248559281) (lf 8191147090228696973344) (lf 17248559281) (lf 17248559281)) (lf 7449960547) (lf 3260715))) (node (node (node (lf 106501) (lf 3506553) (lf 106501) (lf 106501)) (node (lf 128104984289447) (lf 1135030259722092640) (lf 128104984289447) (lf 128104984289447)) (node (lf 6107619411) (lf 127556637229126) (lf 6107619411) (lf 6107619411)) (lf 8121131093)) (node (node (lf 1812111379) (lf 878300893853155356) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446957) (lf 7305703363693911605260) (lf 62126769446957) (lf 62126769446957)) (lf 1135030266232471708) (lf 17249050861)) (node (node (lf 32437673631771) (lf 123158389456992) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980123829) (lf 108861583835156) (lf 16980123829) (lf 16980123829)) (lf 129757943210210) (lf 3260675)) (node (node (lf 122606218076303) (lf 13423181868) (lf 122606218076303) (lf 122606218076303)) (node (lf 12027664488512300269574) (lf 130852622024736) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 13429788193594314407980) (lf 3359035))) (node (node (node (lf 11208302727) (lf 10470121500) (lf 11208302727) (lf 11208302727)) (node (lf 163834346553388) (lf 84671522357256) (lf 163834346553388) (lf 163834346553388)) (node (lf 1098999269653364884) (lf 130856782774366) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16443416757)) (node (node (lf 99516071190675) (lf 107213658914856) (lf 99516071190675) (lf 99516071190675)) (node (lf 1387172460663054356) (lf 114358605185036) (lf 1387172460663054356) (lf 1387172460663054356)) (lf 140202699579551) (lf 141304358887615)) (node (node (lf 18143888236557) (lf 86871619387416) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592287) (lf 8560280123490093989908) (lf 4362592287) (lf 4362592287)) (lf 1071984270166999238) (lf 3326221)) (node (node (lf 35736342732825) (lf 138551351017536) (lf 35736342732825) (lf 35736342732825)) (node (lf 127557309112456) (lf 120958090969136) (lf 127557309112456) (lf 127557309112456)) (lf 110620845065368920025317422) (lf 3244363))) (node (node (node (lf 756688309476966532) (lf 12886040640) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15906218125) (lf 130851011411976) (lf 15906218125) (lf 15906218125)) (lf 6376087579) (lf 8389615707)) (node (node (lf 5838675991) (lf 107214061568046) (lf 5838675991) (lf 5838675991)) (node (lf 8120639541) (lf 7674638246268285353998) (lf 8120639541) (lf 8120639541)) (lf 70925010313249) (lf 70927023808577)) (node (node (lf 121506572230805) (lf 13423050780) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581121) (lf 127553684439066) (lf 1581121) (lf 1581121)) (lf 136904835916005) (lf 3326235)) (node (node (lf 8265006124671624773784) (lf 138555109113976) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 5436465223) (lf 127556637229126) (lf 5436465223) (lf 5436465223)) (lf 62129856913489) (lf 3318163)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 109964048597056) (lf 15503515811) (lf 15503515811)) (node (lf 1712209) (lf 130856648556636) (lf 1712209) (lf 1712209)) (lf 811091)) (node (node (lf 1216014782356905990) (lf 17047249022) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1071961176731410598) (lf 81373255860236) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 12839366271999406669852) (lf 14020102025499227619420)) (node (node (lf 88520954929289) (lf 1116999922857476160) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819325083) (lf 9445777878926756741134) (lf 12819325083) (lf 12819325083)) (lf 15504023779) (lf 141304224751809)) (node (node (lf 52229017165839) (lf 13423149096) (lf 52229017165839) (lf 52229017165839)) (node (lf 141300197695649) (lf 1310752) (lf 141300197695649) (lf 141300197695649)) (lf 15906726115) (lf 3178801))) (node (node (node (lf 10000375941) (lf 3375485) (lf 10000375941) (lf 10000375941)) (node (lf 128104984289417) (lf 1144050653250650224) (lf 128104984289417) (lf 128104984289417)) (node (lf 14295916691) (lf 122059750096976) (lf 14295916691) (lf 14295916691)) (lf 8389566517)) (node (node (lf 10403094675) (lf 107212853608476) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333678124) (lf 8560081960708442816524) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 69825364451359) (lf 16980549853)) (node (node (lf 10404368998033204142098) (lf 125357412712548) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12148121757) (lf 122055723565076) (lf 12148121757) (lf 12148121757)) (lf 1892455) (lf 3514795)) (node (node (lf 8191075032088930599054) (lf 126455380754476) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8486466157489772093634) (lf 114361021104176) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 138554371817700) (lf 3350935))) (node (node (node (lf 13355835527) (lf 11275427880) (lf 13355835527) (lf 13355835527)) (node (lf 3288702989) (lf 8560009900915381501960) (lf 3288702989) (lf 3288702989)) (node (lf 122609976631495) (lf 140753058660456) (lf 122609976631495) (lf 122609976631495)) (lf 13872528070710125199416)) (node (node (lf 117108525703317) (lf 864785690951942188) (lf 117108525703317) (lf 117108525703317)) (node (lf 516135) (lf 129751768203276) (lf 516135) (lf 516135)) (lf 9371954918371161129118) (lf 1153061709118554334)) (node (node (lf 51129237069837) (lf 105563317338136) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228243487) (lf 87971265249306) (lf 4228243487) (lf 4228243487)) (lf 1071983720075411622) (lf 3260687)) (node (node (lf 10625756950164884652056) (lf 14227996756) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 876635) (lf 130853695766576) (lf 876635) (lf 876635)) (lf 140203773452463) (lf 3211601))) (node (node (node (lf 900812294652502148) (lf 14228676692) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3288719375) (lf 120955406614536) (lf 3288719375) (lf 3288719375)) (lf 14967087323) (lf 8255266875)) (node (node (lf 10268893319) (lf 878307492533633076) (lf 10268893319) (lf 10268893319)) (node (lf 3825541145) (lf 108861181181966) (lf 3825541145) (lf 3825541145)) (lf 123710025212065) (lf 70926889590881)) (node (node (lf 88521223348365) (lf 10469900316) (lf 88521223348365) (lf 88521223348365)) (node (lf 11806208975238511067168) (lf 108861986488346) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 136904835915945) (lf 3178785)) (node (node (lf 3557138473) (lf 774704905331245084) (lf 3557138473) (lf 3557138473)) (node (lf 6375989319) (lf 1704016) (lf 6375989319) (lf 6375989319)) (lf 62129856716849) (lf 3408231))))))
set_option maxRecDepth 524288 in
private def p24173 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37e04280831a41037600880dd10ee2f8407d889d0dee346444a89231131037600883f107d2214c43b8d190dd203ec0e480850102215c42e8d03113213f41ab81930e3a032406f80dd112a21f443782fd0c6e1f0a008c1db01f607241268cff0022226438981c2802307241268cff01f60044389850115da23320edc24d039233fc68c8876802307240088cff10c5070e0e48d130a31004636281c909ae23145f084f709e20724042808303aa076c3868bd917ae00443e0812d031e070c45747c1862e1f0446544d789ae2452491c31719512316491884d1189248e042808301fa0d440de83751245218e426885c9097020c425485389be215a425caf905162f7a179c08501060d9c08481bc849b135c43b40fb85e6220455380fb10960934429484b90ae03ec55382f30392212c55d48578392021404181bf15f5093604181c9010a074c42e8367037a0ce419382ed10c621cc14e824d10d1212e187801101be04b207dc2f30d2e00961f888570966212a008c0250046004400c83e9020203ea55dc2f311021a5c1f884af10fa125c5eb4aa785e6072444088770e0e135c68d81dd03b61f04429885701fa31b409642f385e62136042808315f2065c5b342f385e62172425c08501022aec553816516d1212609b831c85e70bcc0e483f3010a0fa40418cff113a21dc1b381bd111e0bb414e88690bd2174c5ef47c1810a020c17382e303790d4604280831a510bce0e4835117c21bc41798cff11390bce179885c86a31ba41798b6b03920214041885d19fe06fc25c889d0ce60d441ac86cd10a6212417d884b0f820e021a8c89d0ce602140e48083037e12e404080fd037a0b8c1a8836d025a21cc63686cd10ae213442187b9063a2aee0ab8159157531b6042808301fa06f41a881bf0972227463686730d9a1f04697c84b10910bce5b5837703920214040819506ae34bc3748d191a06064c06480dd01be21bc43e82f30c861f0e16b87c307012dae5b584fd1a5f2f84382888e96d734bc57dc85d15db02140418aed16d6065c57d4aed810a020c0cc819f15d934be0e48085010633fc0df84fd17c21bc444e4d2d88ee068c09f4d2b816e04fa636c085010603f406e81bd10de0d9c63688769a530d9c1d182e70379349e09f8d25991a1d32691c58908b134861b8829d05da06f268fc7cf10561d7268ec7f510761f723e3c7c70f92211a26bc1c9010a0094011801100320fa40418d1b037e135c1ba81bd01f622040ee88529a3721740ea88809a3321740e888528f5720cc3d54d17819e0b5a3dbc84b0f6d34561b8829c9a2712b4681c8571a062172688c15f16491ea610d855a8e7b1cf43d482d69a1f14c43174d0d99f60b5a685c31519e1045e08b82d69a1316143354d0786ce0e8a41bc3730bcd1eb61b788368e831d043d64d058d061b7a681c1cd10ed1cfe0ae8b5e82331cfc08c4d0191321c0443b4cff810a020c67ec4d1037d20de042868f064520c63e2881f906620c239fc73f106d1e3e3c7881f106933ee679882e83870dd40de41bf837e0bac0e14aa582ba2a9267cc74f107a1e02677c37519dd33de3a087c699df0214041810919dd20863238cf505ca19aa3b5c64b061619aa08bc76b022d1d0e3a188210c411dae679876a99eb147c2ad47c38f8633ce42187a899431a3c37147af8e861ebc17047fd90961ff23b4c11705c232843b44cf18c8a19aa40ec81f10392c860b28b209663195416e437f8f820dfa3b6c15f02ae2cc239fc73f0ed933be26b81c6947f1a3c3174a3d97921a6c5e142a384ce16542db42a185420ba4151453d830607ea29bc4850299148e10f85230ab104ce29b86250a7904ae09982e70255288e5118a3d0de228fa29ac6530a6920161b486e282ff05fc1cec081007e024a1c5c39d07160bba39cc739100933b601f818d01251e761888670851b0a34170879d10661eca1e1c3ad0785116618a867088a7114c313845899d7188c315845099d30404098424b84361572123c24705ca092a673c3150cdd03ee07e80fb09b60fc40154ce5862e19c2671c3170cdd338604180ae99bf088466ec51f0ab1336e323866899b300dc1348cd78116335615e8cd38e9e20f43d04cd1810602b4057807b00f204241b8831318f502560408094999f044c5aa4ccd8942332e3a987f1902a1fc2664c197198f0144201809e998b00cc117806a8f331ce43cc4cc38b3a0fd23c5c7f70f153306243862e997f1aec3174cbd8b3a170265dcc8904a932e641e8792996f014465ac283014132266448792996710442174cb189160fd239ac0370e6932be1148cad809601aa655c59905020952654c6450cd9005600e8015194f08fc03d4823861e0e8a3c4c45d0c421f9c42188228e6b082c3c487350ea2022a3e5c83b0f9532963c3883d0e8d328e2ca85b49943212c3d74c9f8226077a64ec79110761d3264dc05101413266207842e81b70dd434180da992f028464ac3db04a9324e3a68c9190761d62647c11f05dd323641d876e99171dc4644c83d0eb5321e1458254990b20343fb8754990720ac3c44c81882202ba63fc52d0b6910d621a845c81b7134438986e281ab035406d802a98fb10642f54c7b84360bba63cc41d016531de2ef8c758442157a639c21b0ab131c60808466846f08f411b82ee98df01841e24c6d85e60e02635c51b0a89) (q (ReplayFast.packedGroup 6 0x14c0f281af035620cc03b46af8d5e18ba6e5c6b50b7d372601b808f1b8f32746554dc58e5e370e3a6808e8d1f1cb439586830dcd0dbe1b7868f0dcd343e2998d0e9b8309fc3904c95992a34026dfc409051634026decc9d04a936ee056805b05dd36e621d84669b2f10246cb43e18ee60f82647c127191d36de231810c9b6b1d5c0444db38f961d126d8c43f018d365602c80788d671acc36a8d949b5f1e6412a4dad8daa13626d5c0b702ba04fa6d4cc91013d369e3b9875f013d029665d80a49b4b18b429d4da38a9a0efa658c4191961368634d86090b6d367e2ca827f04a936762ca873b8e7609326cdc00f0159366612a879b0499365e0228cb49b2b0fbc2f14d938dce1c9a6c8c23f05a5050623a81409b1f059c01a808e9b1b122c3594d8b823e20ca6c4cc8d08ea04fc0058762828711d40a14d878a820ee23e8c7f70fa1361605f814c9b0700bc0444d81852e33826bfc23705a5245620a8914904f11dc4134d4b808a027a69cc26d15d934a608d812305dd349e14b8d09883a02c2680c0450141335e20b805f0165088e2a7822299a30a0c3904843834634b4420c007013d20f62c982830bb120ee2a683c2906708d411d82ee9057105c02f80ac9053014c6684827806a349a412c3f7084920462078d288ff7106468047f5883234e2359c4190d651b7620c86dc8edb056c3b643b5874e0ed21dcc3a707710ede1d383b68fa7106c6a547c98832335a3dec7c90f791efe41987d285c320cc170473b8f7e1cea3cdc7bf0f351e363df878c8eef1efc3bb47618f7e1d823d8c83d0f611cc641e87308f0f20f43c3447d8ff611f23bcc7fb0ef102ee42180ba8fdb210c42047b990861ee2399c82b0e651f3e41587ce8ec720ec3b1472f90761cba3ecc83b10211f5e41d87f48c4320a431047d5904e18823e9c8250c4111f63f6847c87c31f641f047b38fae0f823d8c7d507c11d8e3e983e085c31ecc17047378f620b8205dc7630175003639b800c8e631cc4006473b8e760032399c73300191cbe397800c993705b404947218806326a1b0c3610e411d66221875890430c5468445778aee208229bc0850a6d052e042814a829f02140a74151810a05421e2c3ad07890efe1d683be8157020c0554c79810631e2059c083016531be1d68c6e829b02140a64445875e111204bc081012d0246040809087830eb41e040ad810602b2640c0831901024e0408092815f10740574d7d882231b2676c08119d9349e0ad80b71a4e023a6bdc41507e935962418d649aeb04846aa823b046a20346ba81f29af3020c0d3853703f2006c0618389073602ac40bc28f05dd1fde3fb88169aef1b1c2ec4853883611fc27f88529aeb20340418389058e0bbc02d80aa9ae71d1c3ad8069013e043c0ca81f49adf01546b74d7187120a541694d6f80ae0bba6b6c41908fe13fc26d4d358102061c69a474b8f7e1d2a6b5c7df0e9e022203fc23f00fb01f4007807e9ad3141c2184d678096232a057c08300ba0a640574d65890218ba120c24105dd1dd63cc87748f6b0b843e487b48ee320f43b84d638b1e163428f855e9a97020c24581b71a9535863a3874f907a1d3a6afc37d0d36275a6aec3af07e92da60428b689ab711fc2584d4b9a9605326acc68d0dc5355e01782310116334c1604d5580a600f403b4d5393b2274437a89d49aa313dc2504d418c5e35041d883f4900320cc40047a58f7e1e926a7c5050daa1ca26a6c43b0c5d352e00d80ac8efb1fec3be480981fa212a038c809107a1f7a037c071000201ba6a4c7530f06078a6a3c10908d11d9e4158766828702dc0a147e990661fa26a2c217053d1e8e04687a30ea91dbe3b7883b0efd0bce23f82f29a871f943c2c7bf0f0935062d285a30c5d02c604180b09a7f14242164d3d8a0610c269dc02707e91ace28286b28dbb1b7426f4d398daa17a269bc3b10c5d34d601d80928f271e8441e879304a934ce27484a09a630f646954d298a1a10c2690c12100f1346e28484309a3309ec12a4d1380a63382680c50108611d5e3df875699b313e4214481586fa07823c1c8150f051e8e3fb87a319b11e463c8883b0f3d1fbe41e87ee99ff020c57d800f0159336611482c099af11fc36a84fd09bd2dae0408b6a9943021405f853698db020c5b54aa7805e2a9a5b5c05301592da605f848b02992bee041818701252bb6017808a9577215c3f14aa787b6225248ac54d0bcd23360c481fa919700bc03548c582ae213405b8d268ee720543b948af89ea2e7a359c6d509bd1a9e35386b30c5d22761158cd8912b21dc045487d871a0e7c1774877990a16da437cc4909ea2ec2434c3fd1631218e017823119ad215e3fb87a290a706c426d40998042004c04c484d806a0584044484b80f601e4189812c901b06ac0d782ee8fb713d421447c38fee2032270c3130261137627083e509b91f061f383ef09b51d6608284668e930dbc65047218ce61bb42e986ca89af01a41f4c75910761d121a8cd0111290bce27f84b2849b1f6c1f041db8116108c0e1c7570f7e1f9207dc75100d600964158748802303ec44c8025067a0042012c84d0022072401281db049a00440e487150386215a012c025049b03ec44c884d0022072439081db86a221720e1c3f107d2137c17984d881bb20f4404401181ba072406f801107e60fa42f4884b10d1) (ReplayFast.packedGroup 6 0x3d4e1f783e50a92179a7a8c5530789195e32b82dc9e9f040c01546b18d62194c25b4f4d808a02727a5c3fd01453d261fe84249cdf18e47374f47903e206a7a2c7b7107d298e028804514c53d0e022806a9e8301841e14d2d991634b279fc57919e93cf630888249e77103c2154f398b260fec3b14f378c16109a6d4c0451b521d3279ac1b71af93cce13685f30b6d136e0ca84da9e63210409f4f2f82be11d409f4f2d88de0fe43d84f2b80a20ee2794c371053d394e0aa8e52820f041c07e80789e4f00ec72d4f25832209c404b4f238026024a790c313049121de43b808e9e3f0e541684f1d82e214da1dbc051076d36ae23a8daa9e3710746364f19879210b278bc123073607ea78ac1a701593c4e0d38d7c9e23070c2134f0f8b2a095a698c03502ce02223b2c04b076d034e0898155016e034c3b28c91191a34c2786c07900f603f44194f0b844a232a784c41d1a253c1e37286df05c6188c3364f0584421562343c02b043a0bba342c6850d0e0fd214dc29b1e0706bc0584f018796016441d4eff8e561ca43228ce69d3300dc2968e988e271a0c38986c28cc718e43314efd80be105c6704efb8ce61b2a77ccba10d362e9a68ec6230c4e132c23382eb0dc5130668e84c09def182c4124ef58b3a170a779c6830dc534ce2378d329de311fc20c83f49ddf00dc776c26f01153bae00080889dd30fec2fb84248f670e9c3d94ee79d5e1c8263ec6d518f93b966c385f71dc71f3c4124d6b82ca35ac7524ee186ea1b9a76fc4f30bf6108276ec4451bfd3b6e2c886970b851fa640087e90a8a187c22e4ed98b3a16fa1b6c36d1b0935e60b88d789daf0fbc2e04ed580b60e2a27ec4fd1b593b4e05a85369da300fc0c680909c2f00c470b4ecf82e63612766cecb03863a92765c02f1d9305940444ec78e96108a762c485029d36b620c8dac9d8736a43a2413999721d3c2ca82670f62023409c82569d8305ac0d48d849bff171c2e086851bfd37f62458dfc9b8b098c6e24ebf883606c40564ebd836207e275dc6b50a1612cc1f785be9d7318b42d34eb78fbe3ad63a78eb384c6022a758c3a105a93abe3b087e49d5b3a9423a87630fb93aae3ee8c911a953aa605b84751b393a8e1328ea29d4f065c04f4ea589ea108a751c6030b2a14b42da820b1d431e344074e9d8c063a723d9cd870b261eca74fc7dd08413a760198e1b104a1d2e3a587e49d2f098c39a4e038096376e0178dda9bdf1d543a6878b0f960ee42b4856304151f361fb802f1d2e380c3e647cf8f9e1f826b3c59d052e10740578def0b811f3602587470f9a359a74dc41b09b5359e1dc85691acd3a662da8c8501153a5e0178e95904a3a4e0e1808a9d2311d43d84e8f8362349a3cfcc910f3d3a366488cc69d17204c2eb4b69836e2da2744ce49058603f46aa435b8b2a3662146c35b05193a1e11282ce9be710046f94e85902e06e60dc80ac9d07147c3174e818b2a1d8a3d9c7cf0f6539fe2ca87b09cfb167436a85e29cf72dac1b88d129cf3130c22d83c09cef0a0c0514e758b2a098412a4e738b2a0952414c41700b20f0c41483c0996b102465a4e7182f6024a737c2f70cbd39b614587209cd70bb414f4e698ab20f12733cc8d027d399625984b10c9e1a143174e63816e38d2730c37705a50db61b6814e9cbf106c0db8b6a9cbb1fb434e4e5b84ea025272cc28b014938a60cf84eb1c51395e02580311b0e36cc70b4e55990e32243904d31808a34c2729c031008a385c3a387450ee232446984809901201e2728c1971a95393e05a831b029d00363b9800c9c93014c40b88331c9139360d981b51066392e1778e49824a3552120c10908d508e611c82409c8f11dc722c4050ec5205e056881719c1390e14c829b05dd39062268e009c7f06e40dd82ee902f0dc440b4443888611a271ec27b19c138ee0bb8e39817e053a3dec47f095d118623084448c430c743de86209c6f0b8c0e04e35833211dc09f4ddb82c2376c70b4e338b320952718c41d0159361e2008d86886b1ed43f5845d086a11c424f476f8ede077a717c475032e369c09f4e2d8b2a099c12b8c9d011938ae64480a29c270eb47094e299c461d7e0ef87830ebd389e03182ee9c47101c7114d31832e34c404f4e25816e034a711c19f013d38860288403032e055c70fc09f1926022270ec6bb089e12d2658c59d010a32c270dc22f1959386602280689c2f044c034483b882a20ea64bc27f192d385601d80929c2716746bd4e1184ea025a707c269011537a63258de89c0b38143904e0d81ce195c0744e0b8362106c6364e09883a02bc4068c6c9c0f142c2594d81883a36021dac4010a820ed2702c75b1c071d3c0454e018b4237fe2cf862e9bfb06a40a64dfb816e056c6964df9877209ec29f85e69bef098c643c599190d1d5e3ab824c997f0fd425985a1197d37d66b2862f0b420fd26f9c5990f6137c62ac862d08cd37be67a85e69bdb167448a4deb9b2e0fa40334dd7880e375a6f4c30b0cd9379e06084449bb309a41148dd91acd03c61dc8d1f0e4103ae078801301d537965768d611195378e6b0808a9bc3349c14b80af035e06ac406823707360b4a6efc5bf1abb1aec3548d651aba18ba6eec15b1a55376e6b080889bb335845764dd78346027a6eac74d1ba732446e04dd1883a2daa66accd5011d373e65c8caa9b9b))) (q (ReplayFast.packedGroup 6 0x2fc0a8508b868e05bc19150898c4618a429c4dbb901a36ea843c10905dd42161a38147069d420e16782d1061a0922840c6c103120bca6bbc4051aed28ee2a085f50d8e28ea7a7c053010620cc0398f4ea0ff193429c507d871e0b5283dc41120f30f342175077823a355283ac6c713e941ce81187dca0e303f40964dc5806e3712717c1591c5d325e12e8c96a01b34148064e2b851638aa7d2c15f1f4941be1fb8ea49d3309bc74c4edf87f63b7a6e4c25f1b911ace20c86b2907b17cc41e4ca7879a329a7ffc6fd1ffd034e01880d29b6f01846db4c6b8ac631aa795c4031e5541b62058f189ef710347bd4f51882a3d427acc50b1eb1198e17b86628537107414d4d8d835236320a1c15d028541ae38e89229043191c4104bb18d822ec2834c59904ad419e36085c6a0cb1394259506393f2276438089faa0c30e5416a505f8e5e1d14035505d875a0fd282dc4851af541561e39054a0b303f40e24d3d881a34f282bc48502e212ca82ac40b085d414e1be82bea0a31b04821504f881641361e4842ea097098c6cc4837906e178a824c51f0af631ca823c4f3084d32860bb8ca0a08b0fdc1dc5043890a05f425a4d8ba08601e46c5807aa087015c02a8c8f106601f2820c1a9091640fe0b7814c9a4309dc04a4cb7807a34823fcc05108061fe465b503d862e19b281dcfb103863f62773c6111dcd40e620583c0820300ec02c840b0792040281bc7df1ceb32e413f8e74a06b05341f280aca067320c3ca4d73808a35ca06bc0d70055129625283f4a0630fe427384229edb0fe47b6502f808a388a816c46f09411a7e3a1883f0d3d34de1d78d369cc705547314e2582260554712502b9cf22092751c0331d4540a63248668a04f0fec2f88424a04b09ec7435023874e11bc1ff8762a043179c2f283750b4a407e26886e29d4708bc7514ec189163b027d9c22f00663eca755c3fd1d563a9280ec22904ba01140198c9700d5130e0cf840709d611bc261501b87fa3a9280cc03f0121325e3a28c910e8e32e464b5017881a10c280ac46f1c89404e3018824a023014c6c045eb84d2023a216c40d085917962f583e70bc9366e04984111b35403e05f814aa01b1b943a48369069517862ee85e107e9402e33c869ea01318ec33c85ad0d39190632082d698d7084c2e88c6aa00f0c0432f4637860618da802c109038d400e64e8e72a0030dac14e4fff8c6615cc32f4ffd8c7e0b5a38fc71f062232a27b9c6391ee53fee32286689ff319e418e4ff786e61b927fac3491fe70dac1914ff187fa36a66d48d829d5300e47544e2b881238ac6434fef86e63bca7d2c4751f4a34940464fed8d7212ca418c19f17090e0e41883829fd70c1c5984fe9878e20ea027c64b1fd10136026804f05c132563a68c910eaa1e6464a4fe9861619ba6fcc4031bf13f9e13d82d29fcb3f945b0815f175d3f960ab816517053f8e7f1815702b62cba7f1cb2702c22d827f0c6b70b853f7e13181da9fbb01c42db4bb184e6170a58cc24f0e752bce5d88af303322c625d8c1a3032e2ec27edc6c10b853ace01b8eb2910b00dc044488184ce023a071c30901c520c6418866090132214440802a820f0dc403c807b020e2024092821705dd1fe668f8d8689871fe42614fd982ca0232773cee710493f5e15e82f9057d3f560bd80909fa700dc70746bf8d7e18ba023c04700cd1e7e6cb82830f3d3d962038f649fa309fc7e7cfa30f3f1e7c15e4fb189ea109a64fc163193d140e0258fb0885b140c2164fb19f62209267fc41b036233fa39ec7370c821cf27e6c1fd00553f2e2eb8fb904a93f2602c807a9f8f01446c341e580a638540f280aa9f8b0fb40154fc397f230b47e0c2971df93efe026819b013d3b0e76180689f7b065408781f6803b007429183c29f7700cc70d4fb98f3620627dbc40b07923ed602c83c28ff31fe43b0809e9b6736cc0364fb387fa01142128fb18e9601aa7d7c05319013eb601d8094995b012c6568db31b0d08d6029823b046a203405548cd872a23327d5c18504e202427d4c17b1c2902760cb81e10f021dfc3b88c91014602741ec8007027d3e9e02f883a96d305d45b44fa582be04fa7d1c27f01413e8620d80ac9f3f3c446984f9d83ce20aa7cdc4e71f330fe42134f978516135a7cac3fb07f230927c9c3d708160f527c8c35d0f693e3e0ce8d4a9f1b0fec2f884269f1718442144d3b810a123c1908d3a876f100c1db4f898b3a3bc46ac83f48d9b213c3664df980a232443e58df901413e1e13b80969f0b11d40ac813e9f07098430585951f03109c73cc0710b69136e23787d7192213ac711819f008639e21dbc7cb192201441db809f08b6136a1dcc04b07713dfe27d842c9efb0424233410180f20f04080884a8fe712846da87f29ef714042154f79836220aa7bbcd2501113dd635b85c6851b0a3412b4f7385ee1982713c0611c4d3b1e76380689af70eb46bd4f7180be105c1e04da3882a368a69dcd3b029d3dbe1fd85ff08493db627784229ed7100c1db4f6992aa25cc06789789ecf0ff42114f658346352a7b1c41101593d860c380968c6f18dc3304f5f8952193c3614f5d8322024232bc0451d8601aa071c0e30cad3d6e1fe80a089af0ff402284d701413d660c484b78d7212da508c22b1421210e6468c91080e210a7abc74f0fbe10927aac5311ac9) (q (ReplayFast.packedGroup 6 0x2b2c5a0916b1749237646e820311c90796647828f03c9459e1328c1280e701cc87ac03b214f09c404a507d904e2dc275bd16716e902a68b38b7080e72b1475b82cf225e01cc8ac8c1280e7304c562823f1c8e0b3c75b823f00e6163c054407380e63ade83d8bfe80e708fc0398e4784e641f2167c03700722a7a039c02d059e20ac1e5907100e50b3e56280a9a15202a475b8f6d181d02a62cc90a900a608fc5d18b2d1736098c1d38e4716be429c1f2827321ea02a416750ed84e243b28c0c265041508d601d8235058602528bfc271059d45f620d81b8a0ff0ec41f685c320fe17028bdc1ff1209108627c8420a2f317d46bb517784f638ca87ac27322ca0b5400980c3071e43d28bac053052602ac1b382d2a2e7104468d5085a10a064a77fc1a71dfd459e0ad9166a2e31b1c4f44e4ba0ee392a8a5c273229545be07e81c0a25b1f7c896503f834e02b41f2903ea2db18b42ac411d823a01e28b5cc9d109945a60b09167811e327664e8e328d7f1ae488646ad8d5a1afa8b2c151029a0c9c19782d4a2c718942d351619e22022a8afc501202d457632984510c5a14e27c2c33f01d921060cb88411f0940e602c83c92071417617682e502593e4e16682a585ca0a9265bc059079232da3b4cf9320ba0f52152c2e305490bfe17f80450ed1456e1ed8256a2b308fc13990609bff09cc2e386bd1bfd455e27d9016a2ab09cc7ba4edd87de12d23b4c2270142027c07a835f0ed13b0e2038ec29ab713ec6ad4ed79dae3b728a9c1971f093cbe1e583c0816b02d479741cf839e076476145c58d821712812cf43204a34028a8c4a106361a5c1a5514f833e331a8a6c317025943f629f90fca2930a448a44d8582ea36128a5c39705a942d611d90b4a2930a5417751478e4217447955145846e0b3a8a1c22f041545061ea842ea27f32a43368649096944f61c782d283a7022c3a787df0e9a32441fe8d611a96074c7b3513b8f961d3289cc397059944de1fe87df0fba1f843a78c91004a360c6a581cb1c3144d63038cd8a2671b146a986f70df627926c8c3a11b213bfe0b781f299cf1a3c77f8ce70c461b9a898c49107e944be1338f56a25b13b42104e398d3638e2895c189069144a631586c2a24f389c23183c49e93180c7a451258a1212ca761c0451d85448e2078d1aa2430f94217511f8a9e179271cc5ef1c71447608788cc9ac32bb46b08e1883f307ec07e81f88b6f164c2f885b6a237164c2f885b4a23336f404551178a1a10ca801d00301153f261e684328b1f0f2c7e4453d824214f22c6c58f0b1a147c29d4fe7844a3f9a88ac3e30861444e2838f3aa223017c1e0510f82ca354286ec157033243726a8c69b1aa14436242817d0965435e0bb90d68f7b13ec3de50e382b602227abc5f11ead414e2c383d6a05b438c232843b017b060405e4e4782b6391c6e146b389d640b20d8c1b10d653dde12f8bba896f063c25b487782ce1a6c43b4e3582ae3ddc71a50358c12414a71ac1571c6911f61fd910c817302e405b847c8e570e4c3954f2980be105c1e18efd04423ca264dd035193503060608450a21b164c2eb5035801e004c0d3816d2069442e09989eaa0cf105c1e1882b0aa206bc0d5823920cd10a62798428a213085c122510786ca0a7a80ac593202931c621d8c7101cd44162bc83c4a207044c5a551018b2610043b147d586d21b9223ec47d0fa943fe73f87dea1fb09ec2f250fb8b2a408a674c19908ee1312184c75901de03a41848ce88343068426250f98b2a09842db50f78a9a0f1271cc5930b6d1b6e36d869482e705cc71c50f5825a01da879c4751e7139ae1758e6a97c713d45f150f180063e12877c1911c2928a61258a28a1db062c04840bd807a047405e80e8a1d7184c82950e985d20702855c5952155439e0ba814ea1cb03f417750e3823a02f408650d18b2a099412a4f738fc61fdc8684cfb99f63dca870c4ef10dd0dae1b5829ea1a31664868509d883606dc84e8150994709846514d2b82aa34aa86fc27b1df943761be84f103c1436e23a8fb11e721f7286ccfb11b121f7286bc48509690f8623b83e11cc51e8606e87a0a1ab0c743dc8736a11b122c84650d39cca0fd2794c82b1e523bf2868c2810bad433e0bc81c09cf30df41604e3b9cf23e625b1c4851c752ca6029805f07a92c8614980b106ce0b423b6c76d164205840b38b6296431db45908b28a19b31d41e38558a197332c04741b980b606e2864c01b02a1431e1d683d310f543161ca834ea1870fbc2e150c180ba205a85fc293016142f602f882b0356205a85dc05f078942e621d8450a16f0a4c0d780aa80e701cc03e5067991e01f27a7c39b047a0b52749c1211aa931ee139906697773a4c212452389ce13cc5dd423b80e63bf4149841720ee3922039cefd052620ac20b80530476148c03983c30782042463d4523847608fc77e8293051e20ac20b83ad2022014c4149087078a148c7a750b580a600f4859c3cf00f542c61fd85f7084142be2008764a15b0fe4855c4770ec5391623785991c8942a620d80531d09429e05681b3102d42962f486c50989428e20d90a1836e02b284fc171034e14dc84ec01b0159426e0298cb69f3313bc7cc50998e9e1f7c7cd509789de0fe478850958f361f92849cf11011142461eb83c29eaf022c1fd8f56a11f106c0d880b0a11b) (ReplayFast.packedGroup 6 0x1fbc1fe84f502b211d47d887b10b561282716c7dd1f19255e08989569b9b3a343a645d3a03605942e94dc5805e0ff43a68751192200948124db38e9e1f7c7b64d8b852e10742ce85e69b0f122c84e4d7d8c7e402a6bac2770121354605b8e2e9a87017c20b83ad010644441e187590aa23f32656c5331be932760ac90d896bf0b2c5624b5780123ce2597c0bf0642439a595c05f082e42823abc15708ee38d4202808900161d5a52dc72d0e52199c36c82ee945708bc0374a279b7212d250dc5210ab1284e32a862e93ff00bc89749ef82c62b1a4dfc02f1ead258687987dc910b1f7c3a78eb28ba71f7c3a788848597409c3ef874f1ddd02ee05d82ca8a8714cc7aa43e180e629d205dc3e103d202ea1f0cbff158a00bc2cc82631d2a022c3aa874d0f321f2c82285d104a908ee1128e6083d300fc87640bb80e602ec52d80bb165a07a405d823b0066012c20083a707c2166404b8f2502f22e845af80b708ea1cea1f0c275174d08ee05d807314ba02ec0f48b2f009610041d382711e4a2e84754823b16bd02ee5ff81e900e602ec4b083e108020e9c0398a7314ea166413a8095001e3c9453784f521621f7c79687b114e211d48518a5687c3175420083a707c22d7413a8599012e3c940bc8b571d5a2caa1f0c1130ba502ee5ff81e900e626fc4b080bb14a201cc20083a70a8629d42cc8a13012a003c4f78a7107c205e452b49ef883645f44138b210341150e03989ee8177100402589ff00662cf475287df0fba1f843e587d7004a411485780690a8604540888401074e37cc3988475017527fe0258401074e00c470b8747004a1f847528731016e2dcc60e81791f0d258603981e917fe26fc4b08a510be210041d3804b104a1f743f087cb0fae009482290af0a8600cc2818069045a044459e90db01761cca4b0c0730be2286c4b08a6f02c6099413889fe92c317c450d8401074e01cc0bc8a6f12c213d474f4a1b809620943a58e169427025c4f7c275150926fe79281e892c329bc8798a56904f106c7424813891606dc74d47e79dbe01c471c47cf816e3712364c31b1c59079627781e488734344787827b0636432405941e985962b140f48b9e834308dc72340bb887202ec3f3873708ba1b24275846f03411ece24581b702991dd618d81b72119175601982ce8ba70ecc09583d112c1173605f90e68abb11d40ac8d50876b012c20087b2859f08bc65642cb80e629b2125c271047705e404b4235809608bc6d98d86843f104421841e99c062cea0dccd4303bd047613285950a5a180c7c0407380e6404460a407380e600f4876807303720474039823b17e1079623b819902ae101471a808900161d343a787d7215a1f7c26285cd1f3106e60dc803d0476014c85b8e931aea20cc6e6902c8373106c0dc90a905c6392208ecac500e600f411d8053202204747d78d7d0822329c13d828f05263924744855d1c9a45f40f285410595079620083a716ee412c611411d80e600f411d80532022047405581e50ac2150485a83cf04963c3450d83751456174c3e741e580e6014c08e8ce1083607940f4803704c62ffc10f823f22e9087e2ea8ba483d3014c08e8ce1083602ac01e823b1e1a07041e7823f20ed07960298073023a33841f1803d010602fc01580ab036a06cc4198e4b043e106c80880370b32098c88c8bff03ca174c2e882d313de0e5c37241e588022eea08ec03d0476014c14782931c9608fc41983cf023901ce02983b5216e01cc01d823503ca01da039c053076a42dc70580731f5e35f4789827b051e06540d58c8f106601f41e481e917ea2cdc5608b6d04c611dc6ee85990eea09520f4cac508020e9c0398faf04f60ed47898e0b03d22cfc8258b2483d30ed40398faf04f60b3c789841104c632740478d8f1a36056c5b94073967607a45628053076a382c0398efd015606540d38bf516da02a6131882680e709ec01c83b500e6204c41583cf04c6362c054481384f6382c0ca81a704c600e483e8eb68597098c4df41e980e60ed41d983cf1026014c5138ac5059607a405542cb8a820ecc02990b720220a3c647855d00fa0b0c1318a1283d3014c1da90b7035620cc03e8c8f03d20a3c60982730595289e2d485ed0a5a04cc5134d8b80a642dc6c58013207d41364158263032a209a825c4770b32412a514c7df19724342409c07318210ed640983b51e4e304a409c073076a304429685ed1e4e442a1dacac5076a3ebc13d841100e628a4826842f07922cdc2cc82631c661e6465c87551026363c5f98d6922ae2ff48bc8bf4a09b41345fb4a29973e0ed47d78073059e09ec2088a2904c615042008b3b1f9632746c785f5181a3a2e6b48c1694532d041319168876b2b1413183b48f9f28a403d45d581161d3c3ef8f6d18a512f603b82e520e10ed61da8ac5059e3bf413d8c9d01150ed65ff83fb00e61f3c5658ac10bee1504745805319c2106c5648ac10a820e9c2fb8aaf07f63e643ef87e30fba1fdc3e583b50b3237cc25e85d49d1709ec8bb8cb90b323a2a3e7cbff00e6014c8b58ce10836460c2fb87cf166e2e6c84b8bf4a307014c055819519c2106c5a08ba51846058442684ef104e1d4c5bb8783036a06cc0f088331cc145ae13d91830f9e2cdc8b58b9a8f9f17dc3e74fcb8b323f2a84bd09710991f3e1fd8bbb000220943e78d86a307)))) (q (q (ReplayFast.packedGroup 6 0xbfc6f2413d997239fc398813d1e1d2e5627984f717392e462f386e0957f27944f386eb13d128ce5cb8a3317292ace130826715692abe1d883ed1545173624585cc95570f340994aa58dd626b2551c5c30a752a6e76e8fda93df281c55789ef153d1db63b68a9b15562a8c0aa8ab2953b2aa4563815d153d1e862ca87a08e7f2a7439f8b2c953b05640b18b2495372a6c5528a9c9537058c0ac8a9a948700ec0484a07940e2cf40b08ba0940f05940b38b2c917b16cc609449b893622f21f9c3f31f8906f61b381bd00e60e8a502cba502c22d02501ca43045e2afa45eca071406125c502484986ba2122443c8bd110e00aa055c053015528d64c189850dd62602519c4eb09ce2e42518d0e1175d126e5188499093628ca518ca31093a28d2718c29d1c620a7a825c3670381310e621904a9ec707c40984ec38a4e3b0c2b8856d11ad3b0e46c89490ade25026b0c02f1ac1086602e8f6281c3017414780aa81af038406b42158432085217fc751004a1d34648802f05fd17761f784e30f8217741b985010dc134ce34d8d329927067c76145cb9926388a1dcc5cb0771467641b8ef29b17167405782971b163cfc05885e901b616fa078c051080603c28cdc66919b619142df4d499d9605946a4519987fa40dc79b45ab87fa065c717809f00161d6c64887dd0b5544fe7b584bb0845085610a802a998712a422946358c6a15b432f4af38d161b7a578c083083a330a235c82b015a016c235483195e62d844188af09cbb0c4489f4be58c7239bc72e882e951700cc0334a6794ce2f941148a8a94cf08ac1178a66a32f14b460d4e598b3239622ebc28b0bad46561d683d4a32714b460851918c5a18a424851438066450a898c4f709e23122292c02903fa18b431485252261463e316862508a12e2e0cf819717151f1e3e3865ea31b3d1c32f47ab8f561902428c57f0f510ef62e7885082171d6401583bd021611aa428c6cb0c322074428518b80ca04c2804c18b2011462617482e30485461e0d18656a30b46047508ca2a3070ff4420901a9c5b069c63644c388b6101c0b284c29bf73ce47164c8b9bf6322c7b24ec780963b1a1dbc3b707de37e23c4c0f70f1140660288ea8887f10fc21e814ea01309dc80c4f459002206a3e3cf470c311a8e38283810f8e4022350c6790d3a3d1418e461d8d4218743514cdf8bbe337a8bcc30705dd33762bc8cdca2ef18e46868e6e9edb3db47578e22a0bf0e9c025905ea2eb098c5764caf806632ba3b7c1990edd416e042905aa1c30724870452389ea148a866c221219937ce1d38df2907b102441e516b84ba32aa1b6c0bf06d945a60078e70a1c7192485c4fff86023ffa221c10921c504160828442a28b00e43974e6587de399289bc68b07e93bae114873489b7102c83c4235806608d2261c4db09861d34775512f834e20aa888c0510daa1064078c5e90bc609ec29f80f0a2170f1c219429b883a02bc14d8dba8edf398c277815502261dba23ec5f108f944061d3910090831f7c42087dca1e700cc114806a995b14c465650ed9b02016c14b8b212289359e6c0805f1acd074e01781d29dab36040578ed48a0708a42814ec787ee3b1a756c5f91d59439e20784309e670f3464c4e79906e0a7273bc5e3106e3562652c5931e650f063078e7880db01b465291428187102473b406180c2030c1e081090a6d3d061df8f411b71427e208909ea1c713346dc50d985d60a72406c307101943264e089b51f8f0ae44cb49bd938227142d689bc999b059c6668d8e979b2f346138c2f0c1e2f225e6cfc7178e18045e64fc78c12181461547d19bd2039a2ebcfc70fa217b42a085930802175a83ecb65178a068c57a50638026006c03d4e29a05a0a7a520cac5144b099c6094a23a0c628945118a4120f9289637986f90dda2892520c70b0dee1c045204ddd82c638a217fc2ff1c3112c624281770961176e2ed822114352cbe2478b2e9a4b00d46ee8d2521c5381e35a8e06a00709b413f900284b3322412c50bd84ee3d72420c7711922210285ac1790fa50e760c5839ca163428c0db8d8700ba0dac0584f7f881a3dfa78ec1a91e3942be324866ea15309dc850c6b71de942761368fd90eaa1d4c3e187f11b420f7c8874f3b8a023cea3d0c26104fe36843d09034a12f13ec23f86c1031e12ca846c5ff07f6109a838c02f011d03fe07e80ff0159310e8388c5109ce310a83ec6eb13ad41de89989e8a0e313a42768c3ca097316461f84f3189136c6081814501b236c281fc4111ad140b667083710159133e26784c707e9409620b90bc839f00bc0e7825b03a540461fb8ecc9ddb1924336499d934e267415889989dc7097c7ec41399dc64112002c74f1dda001409c500b8c0600dc1378e9907b62eea7e6c3e319c13ebe02f841707853e063b8813e801b00340a14dcf9ede373c3ef4f5787fa34027aac1851f0d3c7e2ce8ef09e2705b470a4f0d9bde3a52773c2631bc9082e115820a9dbf08a44cc4eb784e63c7a759c26322313ab665582810f231e4415e4e9f84f2270274dc27f13953a3637387249d132aec875489d8c222272742c0451f4539860c786c108fe12d2726c03b1a41392e114899c9c9309fc7d18e4799124342281c60b0a0538e630882310a05371613f8ee69b0700bc3018bba839f0ff401791371b8a108c0e78d828b57) (q (ReplayFast.packedGroup 6 0xfb42e1465b982e224c44b86f3113d183e00f8fcc8a83150460845bd87620eb448d87a911a115ae26584648a8315841f6919b182e150476e92168ad3251c2b6893c8a8315848fd8c171126183c2fa8bcb0ad618345df854107620eb42b482e5061a156c90689468ad70fb41d883e3075a39222b4d1fb182e0fac00b802707460c0c76e91c9156a1bfc19a83250672432c0f88509029e039c5c145418b7a15a432d8c170ac216f42b4856b0a7e47ec1f683e3123a183c2b38541123e179c1869108923b15842de85690ad614fc8fd893f129224741868edd182e0fb41f1894b0dd64224122894d05d2085c5c8456ba41e15ac4a445698ac2487483f8311123a15a446845bd8ac20fb48cd85bd0cb715942b189488b7b0ddc60b865b0b7941fe18a921c8b7b158490b85bd1281196e1bb8561182e196c3859217127e16f62de907ea4431a0c69b521f850247822a0c3ad179615045de520b8762482a469c8d3129225142b5c56b11ad23e647b88f90dfa23ea90ec3ed19e219ac32385be9803080c4824b95972a300427c8ba0a42f485c4a589490e02247290dc01f07c60b1467046ff8dfe24e449d86fd126d253e46188bf0dfa230237fc6ff12961c244a746ff8e061bfc4a4521991e223a437988ea92a3486437c870b12a1254e90d86f90e0a254a90dc94d0de2252a90cc9250de6247a90bd21712421bf448f52178e161c144a75215982e484e44b86fd1135432e86586fd0e0a23040f7891ea197230c4a781ef0e162482250d0cb094148460cf8e1e9913100c64451c987da47228f7c3b1075e1ab48214e9987d647ba6f7ceef0b2a00dc6f78e98a28f343c2df48d599221f2c8a348d38ac20ec446988d50ade15cc49e920b128d23661f1842e91a70ec42b385690ac6236490588d2a41f159c2b488d8a41b15cc46a520b8c8e14e2904c21b0abd481e44685cf113d481600b8094a40724fc46985731281480600b80950672024a8ffc8711112080c43051fd89ea21028fdc3ed04e647228fcc225021e01da8fbc22920bd47d61d683d110f547ce101888898d318442ff8c688cc300a400b801f004e2022181c1850125046607b830302321982797c0591e5d391e7238f5aa3e302142428e12a3df009c0a6832f02a147b62298444a3d7167420785e8818303ac06080e699a333447578f6ea3d3143410f4d118c1a2f825c1cb831a222cf28f3c557081e47968b08cf50bc5478e20c85e2a3c32f2c13f8b0a9f8f3f1c4e049af9382265c15789ae9c930ba42ad8836909b101c72445cb8b96213254dc3131535477e1bb82b9133901362f9804d0b6d2ab61308aac87c32f741f08b1c887b10f422851dd86ce0d94058435781ea0d5c3d751db86ca0b1c1d1411785ea033431f8116a3b30b1c8d751d78e4640f28eac70505720e028e9c5950ef93d161aa83808c3317446358f450c311eee23f84b28ef31de43dd4e279c4e0f128e8c229008a0ff47e84fe39fc62b128cbc3110cd93e4607a8f909a1b18e40668d0d0cc5088611082eea2c3178c11085e890830ff44208426a00716742f14d41889a113c6a04fa3a32e3072644c26d04fe400c2ca800104aa32247d14da387e22bc254dc21721c920ee3608a9a861320ec6d1800f06113876241868509692a6e7ed8e1d1535434e1fe91609fdb142c7f64f119e223f4a6a7c3991a9d35966b290d29dd709a477551cf82b62dc27decfbd013d2e0e0ad81671705473617382e30389472e06882d69f0b3e1407443f189020fc41f28caca3933b742e145b58b2a09942da517785ee45da7bec64f08a13b7635586bd1a6d1e4e3058edc8efb1e4c15e43e9845200cc1f444d589aa3df21aec35d063a06943be87baa38f0d9c0e251c58b3a466a8e1c3fd013e3abc80d4edb8fde1ec476d84a0a383122c0a651bf809601ac2b490448e6700e405b87329cab0a2c1328e549ce7164c133828b2232000480c8e729bc709bc6f14ee38e9e3b8a8dec4e71f3d3816134827f1c0946ee13f889c8f3f09ac114879ea37332e48b551b7a2d642547b751b58c260df451051b3998e3abc80951b18cf221228d7c30d042e090a8d6cd2d1ec93e067c0875aa35705f47624f41881a121c1fa46cb8a661b2c2e14e1d87de3874720483da05a0702031c0630aaa0f0a3c8c79122d50fa60228f4307d232d2407c54d1e811e7e2f9879e8fb30a0c3058807101e1f0c02687d90f4a1f8c41e82bf0df63e328d4c6031f6543b620e90eca34f16745d84de3806e378c7dd51a583820dd42f28d8b8bd214842ad496f881e087c65982971dfa362a3a1c25f1955041e08380ac8d971aac317467b92de25fc15c89748b2f34bc33d87430b2e1b2a388c7111de5468e18887231dd943961b890e48c97192481e42dd8c960c2c16e458f847e163a8d0c1911f0d467e34b87f2a1231664200824c9faf164c204824c9d670a2c01b8eb28e6709946ce813d0e661d6c3ca809f02763c3a6dfc581085d2d5e02f841721211b366fb8c891b7d19f614f80b0897f01447e7404d87f6201c3ec880f0f4a3244141883d196a028c15f8fd706b22d5c25f804d0cfa1b32870c7550f3245aa81bc3fb19220a0c41e8cb501460afc7eb867306b22d5c25f804d0d9940666448f5a80e3328c03890129f8b0e9c20190189dbb0ff481b8424972f09fc7238dc085ff01141fe808b03a6) (ReplayFast.packedGroup 6 0x27bc54f904104ce3bcc47843a582a6005c1c243379262034448540db87620ebc35683af1efa029460b8117013a247c19b815307d6005c013894912a21c4c06d8651029a03bc1d28695066202421d2c153002e009c077815307d6005c013814f070b024c34a4337866e24e21b3c0d116790cde387870d12910ca61d883af0d590816380889a822f045c0f1c09d10f1045e42d81e3040a0cfc08b82c9870a305a08bcc17014a1c1408b893f120a080c46b8d23124d093e1d783ad0ad5081660b8705014a081408b88e9117a24fa102cc170e0202948b388ea83c7216c44d80a5068a078c0ffca4110cd078e1a292048277192422841178762191c29d40ed982e0fac00b83af004e230c25a87011182192c6f486490a8102ce3278454813b02740528c1707d6009c1ca889301da0cd419c83250676053c059920107d6045c0f8813b096a468c909413b822e1a54461894f116e228451e91a30c1222e40678b42822f0fac259869511861c0c45d40ed813a48141ca80a5059102ce60b8017004e039c07781f10c961bfa04ec89301da02740528c1707d6005c013920106760ca419e8337029e290490c80b311661a0c7f18f5f01dd03b638f809c8167238c38488ea813b02746f49214813b305c909836702a602cc1bb80a5182e03b409d81bd0672078c6038ba709f2045c13d8297161205f404e8b78822f045c05283ed002e0f8c1d685e70afe15dc7ae88f283c7305c3038017012a2b0c1338866827703b418881170cda3bb431187bd100a04ec46c857d240e305209dc3ed07c6178c2be842e81db04ec1b380b3022e078c0ff831107da0fac00b83e3004e19b4776862301da23642c4857d0bc620149009115032613448b241ff814a305c60985ef1829078e60b8b950a3219820dec1bd0c0e17bc60441bd980e17ec616413b86ce054c0598117027606f40ff8339064e078a0ffc017003e329c09541e38c96043c1bb80a5182e0e941d68b950a3224ec494890d11c63be42d88bf9180e30741fb824f092a078a0dec13b06ce02cc08b80a5207a191c095823f06720644479826503fe233a09dc367031e0d9c1888175027603f40de813082770d9c0ba833903160c9c1b3815306ee0f8c09d8431003e02cc00b8117194e043c1bb80a5182e13948eb86470a6624244768205128514ce77c853304ca16ce2d688e48a672b3460e8d4914e904ee08780a5182e14645ca83a5075a24ec48688c711c63be42d88bf9180e2de41fb824f0276078e0f1878504990d9e00b80270b660d9c90a85330c9603ba1b3cc170b66005c013836701de192c909436781660d9c08b8c1707d6005c00f92151fc6192c46184b50e0622ec0958ca70a3116ce1b380a5182e0fac00b802701ce48542998fe3118622dc45087031176468c25a88b9019e2cf434d8b428a670d9c05283ed07d600a400b801f07c6009c0a78d3b064a34dc3238e5d13de230c45985b3110d0d9e00b80928167305c1f58017004e14cc19c8335064a0cec0a780b307460c44187894f01ce48047f140b387da007c1f1836506d20d9c2f480b30c1e23dc47e86ed11f514ce0528c1707da0ec400f83e3075a14cc1d182e906ca0da41b385e90166183c2af88f711fa23d42e78bcb0c1230b2299c0a5182e0c4418783050a6648043204533802e0cf40488a410a65190652088ed11d61bf447445338762005c1d78027067a1ab445980e713dd0b264688866822f224c01382c9067a0fac194814f022e48040528c17179a0e542998601159a2e9c5bc815710b514ce2998c2685931e7460b9213022e48040528133059114d626887488593246c47441178f3a48040528c1707d60ec400b8027066a0ce4192833b029e1bfc4a789010192039c077830f03e214d43208bcd0592237408b8aca8c83305c37f890512962524487893f0dd60bdc320894d0f4e0da43db83a32362486c67e88c8920348041f586951fc6449448088929237252c49f85b38b66098c5664901920218043038c049203309c3068c0691f324fc2d9894a91e72b340ff8263119d2376761920291a32acc609469597062a722a0c0e708a914ce565811704ce22ca08bcba5140a055c0b28b7718362cbc8f7844f1a6d0296052854081eb42cc86340a591a20fb405285bf0a66465c1f680a50b7e14cc46891fb075e237468783ed0b860c9419c8335182e1bfc1f5869506d20e8c0e481f103d6484c4a58905115622fc46480f5022d23761f685c311a2305c00b83e3004e0c3c1828d37067209dc1c88d3b01ce3f8c4a740a591ba029447988f9056a219a47cc8d1066e02948bd88e891bb0cec46844578c9e115a468c8d110f107fe46e81ff04022402479d1fb1781236e90b8583124d23468fd8bc1014a0ae444940a59dba02942a08c1711a222d490b48d1814a305c46888db0e0a235a45ac3ed0b0a16fa307d1e105160a0457a43858e02225a052c0270a82218476e891b064a0fac19c814f04b647ec1d68385177a2d9448e88f9179602943078af4814b10042cc8051051602944798137116924761868365042e476c14e91af1c12351247cc3ed07c6179c2bd85be870b15044308edd12360c9418691fb182e0fb41f583af070a0e8c1b48695228d0e161f6801f07c60e1447c85bf0b0a15ec37f85e703d6085c71848f9870a0fb46a2860f243e16fc2c288f89237))) (q (q (ReplayFast.packedGroup 6 0xeb422b402987c60fb401485e901b6226c44f886d1126223404e86ed06c2213c400881f18d622240528727112e159c73788710caa0cd455740a58b0a482a014c02906d2029436c81190e2e226c16f8878823300a41d883af06d20294369862f0dae226c1c1886c8053226c04e80290e320462158c28105162bda08cc09d0dd221b444988970c66046406d888d0ba2159c32e882d0ffa31ac444887b0b0e30a208cc3ed07620f8c1d685e70436156c2c0887a81b70ec41d692088053226c04e804f07da00a400b801f07c6009c43c886d11260ac408c845505be036c38b85e7111a445440485d117aa13bc5f542df90da224c1588355013a1ba41f683b107c60eb444b863305fa0e042f3821b0ab615842c0857b0cbe3d1c16f438185fa18cc04e86e906de21d4351838111121f14824881f111a159c32f4455813a043443d4119809e21b443c88930562226c04e83b1075e046436a86d10c5e0e0c2828b92870721e444982b1013a013c1f58029002e007c013872d1012036c324888d095e21fc2e8849717cd0466436887911260ac41aa809d07c6007c02783ed07d600a400b8027023208cc1c1872d1012036c2f3888d0ba22f545f584e7074a2f9a1c1c09d0dd21c5c44b863305fa0e0a08cc04f1725043622a801f004e0eb41e783d1023208e403a84d10996043222bc5810ab51156280911482330eb488a872d0b120f3a067c0cf02310ef603283d486b318fc31989068603195429c41ff812a07fa17cc3af075a351a163c2c711da16cc47442c791f216c42d789428467143488a404f809e226c119823f058e47d216fc5611126027437483b1075a22242c585ad0abe172430b42c78ac2027444986e9054e0f8c20f842f0b0e16242c08889112e22342d686190c3621b440d82c7103e21e417e863484670eb41d8804f0f52223444982330ace158c44b920b111108ce02783ad07621ea444d889307da08cc16188670b8616c46134233911a224c1f683e310da179c2e88c28840716b4444404f854e218444d804f0403225c44983e3075a3ffc2b9882d1a5e080c119806523ea10bc10083d48407027437483b1075a0b7c107821108aa21b4446889f18ea172477d42019ffe20e467b8835103a15cc3198301013a1ba41f1841f222a10bc3e3861b0a0217242d688890af2481c38d836f10f20ef443a404f813a1ba415383e3009e1584449820123ea107c88a842f0e461c5c2be8879113e0d64446420190c2005c00f807b0b062224100820310ce21c419a832b10f221d417c83530d45013e00b801f075a03d4027887110c2005c00f83e3075a10bc1ea807719c6191c8f9445587620eb4107821110da31dc4464441876218c431d86330a762502119c30104661e3c7ff43bd85f20d4c8ea43598ce60d641de4439918215cc45f43a583123fb21c2c3af1e810dfe1398fe086cf0bd468b4357874e424219bc30f1ec50ca62088f148593110426a4063882a018a127c40322210816132843883c717c486d4117806a21da076c2e7224d036e1d883ad10a1029643c889b182e081405282c901b603b460b8705022e24fa076cc170e0a0ddc1d883af075a20843238577207a254c49688d7115625141278a3f0c7a0be41088935121e03dc1a987af0f4e345c48288db0ed5036e1d7864901b603b4228413b86ae0dfa08bc9271a46235c6f48c0081b70ebc255813a814b305c1bb80a5242e054c00b802701b6192c6f480ee81b7054c00b80270fa102ce1ba901e814b305c1bb9217014a054c22a8453182e1c14059849d125902ce0a98455169902960528de9059102960a98c1706ee029422a9216814b305c3828453125a0344482409d982e0274052895303c5029619480b30c8a036c08b8153014a0fb400b83e30d8634ec1c240db81b602cc08b8153002e009c19b409d81b602cc08b8153002e009c04e833781de192c073409d813a0e9419b88ff124202cc08b815307620ebc22a8349147e1924488849d06cd0e96059864524410cde059811702a602941f58017004e036c19b864b096a03bc22b811702a6005c06d802701660cdc32580ef07d612d4484892f01a22cf424c893b092a0e9219bc337022e054c05980db002e009c0738455014a115e22b8c1288ab0fac1d784b50c92115222bcc170d36045c06d8153013a029427c834f13de2e84138837d14790cde08b815301b6005c01380e7013a22b448481d7019a2cb41a4874920820bcc1d24205840a252c387893a840b1c14383893681b737a4059c89701b6196c102845701661944910420581b6081460b40db813a305c90b809d123e196c06d92210c9a194448c83370ae215942de44578cb6045c0a98017004e115c077864f2441036e60b80db013a485a24ac3eb004e053c29a814c81b7158406d833708af029408b8153013a305c00b834108ae024452086f711c1115e3289221002e0d040488a4111e10cde08b8153013a305c00b8027066e03bc327845709521254386870b126d125648b86f52442249222bc11702a6005c01380ef0c9e0ebc2284337822e02741d780b311fe0bdc31c83290cc620bc67991cb08ae2442059cc17075e1bdc059811702a6005c1948495066e13e404989ee89f3045c0a983eb004e0e940a790410e91125608b8153002e0e140528b43022e054c1f58017004e053c18f83310122) (ReplayFast.packedGroup 6 0x14439944b59a5a375a255c051074e0ff439944a992c2409a24ece6d1d5e409a239c22b0c2201441fb8fd086bb16541fb83a708461f7c3ee8cb91cfe3cb464887cb04ae11cc6638f6b01f20d7224cc0390e61125e2ce824e892b3b6c3ad41419b4e0502232c0171ba22bc40a48e1488af46e43ef43f1847a44f2126c78d04990d8600b859d15e210740408f1f06c20fc42a485bf1b96467480140f7845a1e643e580250eca01a407b828c88ab09c4876444184e23d7221cc2630f990b86019804b07ee0e9c3ef87dd0fc232443e580250e42331c822876500d6084c1af80f9045a0b843da877b1006151428e87b11e5a11d40d243eb802e012c3ee87e11bf20fac01283e508321784341806b044a0b3438a880488531f743f087cb004a46fa1f6c3690e2a3bca1f5c04b19221f2c7ad90fd20890f8e23f84fc851b09942ca828d21a10a2665c82651c6641a46f982890d0243521d8c6d523c50ebe0198e38875b096c1ac43838e9640c21c0c6070d3613cc553842686cb181c2144361802e167420e80831b46377a1acc28b2032321a1a9c6a50d5d0cae140822904ba1e4218ec16b201d086e10d857b19e90bf6536807316050be63068cd885e3068c203815f1c3d0b7e3298d4c858f11d4462418d831a3b4424280bf007e05cc0a6836d038a03f419580e6846701442018e2f000638820b4c6c121ad04de09b81690ef22122101c0171ab244dc371420193d615c44f841ff8c061f6a0f8c229045e2fa20a7c229178d04661cc872c821b18146ab4107a08a44ec57640fb805e03ec83840f58c1e1c8206dc60f08f9033e0b29210814b125c606409d989a2f5c3058c3c80eb2a14027cbb502262d42014c2f51a19009e0bc8d74803f19e41a9831c802f027400b83b1075e1a9a00bc04f178200a443080170052029444982b5066a219a00bc01f11360274374807506b200a405280170ac20fac01388611126225c4389007056a20bc43387ed22ee0324900839906720c9442d814f10ea1db42498d7c819b07c4411401f80ea00a443082011135005e066807500520fb41f583b1002e0ebc1f18027075a0434052809d01ea007c469855b0aae0bb48b086d50d9e02bc900871b0c5e471c06d80cf0966194c74c810701de1db2067c33901b5007e0148017003e033c03d83ad079e00a408680a507da0ec41f183ad222a1c6c8f291e71126481c61440cf87c6033a07ac017003e0eb411980f4821b013c5ed8893021a01d444b410d805215cc4304107887222c206dc3ed0b8604ca067d195085e431a03ac0cd0c8e0ec41d7862f2112033401480cf07c6160c03a40cf8c8e005c00f807b00ee160c67140cd805247fa052c86111260ae443c4075885e47d2014c0750052476410b804f061a09141b28017003e02942c380db00f1029644d8361019901d6066889b00ea02941b04075820e0274396807500521c9c1b980cf042e013c00f834903ce38c203ac07505ce041c06783470052027439383730e5a03342d48217009e007c1f1829d015a13441c14107913603342d4804f05e2043444940758052226c04e872706e603342d48441019e085c027824504860bbc08382f100ea0d3a086c5b110cd041e04e80290e4e0dcc0678217009e0d2403ac29d00ca226c04e872d019e03343748029002e007c1f180ad020e03fc17c858700ea12ac10182fc819f0334067833f0b52013c00b82de819f0fb41d882c70caa2a8a03ac075013a00a4393872d06e6043428840cd8052226c04e811907da07fc2df80a50e4e0dcc1d683b118ee1cb42e186e9042e013c1d7801f1c62351417c86cf019e11541ac8349147e343c06d8653048e019417e889710e2215442d8381019a45da22ac3b1075e284a067c4d1075e0cbc0678d0f0489033e19f835903ce027437483b1075e0b9c18981c11a1e18bc09a82470ca60194067887505d70d4c35040cf914a23fc48f8913019e24420ffc119013a00a410b804f003e07fc17382e3062a0c1c393872d1c6213441758383809e0bc413c834902f206140e042eb8232013c43c889310ce0adc5e441ff802e07fc0148217009e090c1228119002e007c13c80930322062c0c283830b1201e442582eb01b50e0e04e80750052085c027801f0e4e1cb41b9829d1c6238fc28842f1802e0cbc16fc09304f104660148217009e0c3412285611136027437483ed1826170c45a8897066a21c41928be50cf221d206dc217003e2a6c718407591260f8c21783ad00ea0f542c488970052085c027807504860bc444d83e3085e02741d683d50b120fb42c385bf0882046439383730ac235a488a8501083e1ba432f8835103a036c67586e70b92080c30a40db8052085c027807504860c1c1f1842f013a0eb41ea85890b0e0464393837307620ebc32c862f0d9e0a7a03ac119075a0ebc88a889b013a14042328029042e0f8c21780db1ad2107c374804f00ca0f3403a824505c60bc418a83070e4e0d6416f8aab211245742d486e70b920bf444b8381231a18521c0c5671266240c49580cf114d0bf64a4893511562414067892c85bf00a410b804f07c610bc1e68245062a036c44d83ed0b7e0e0416f82fd12910e0662d8361911216b444942fd85be25142b2893e85bf15a42b185671281046688a809d0052085c1f1842f01b6013c1f683650e36178c14f40db8762)) (q (ReplayFast.packedGroup 6 0x187c7b745b38c6a0fdc52885b3084a184c65787450f96411429f863515d62d4c0d88b548c7318d45a7863520621f8401286390096294231cc63521e6294a1afc63507ee0d7c5cf8ea523061f746e98b2286bf18d45998793042718d47aa8b50834b18d459a40f9998e1c847958f6b06be084c07c81a50fd21dea25ac051096918ce5ac8f2714a915d62738bd8892f021c7aa836085ef3464847409981322c0a16bc16d1bf902660e483f7074e0b5c17b8e6d051616643ad8c911e5a3a4465c87dd1ede2f145b2825502da06a412d809923810bde24b863317950b5e02883a714a2298401c8dc1044e1d6c64885990e621f7453b80b72062295c2bb8a70841314b4308822b041215d4160863905ee0b5c1be8cfa8d07107c1d983d30cc3091c115899e875f2bd41d78a4a8c83109423a90fe8c6b18d480486410cc21a068048c128cc713d408e46618c0604cc29689ea8cbf37145e44635810e18d2127ce151f5a054c12d824e892f172417090311ece13cc24b901d1789125e2ce8419092e37e45f08745195d19765868d8d160d196e3c98bc08cb341cc8184631883218c2329c48907e919467058c188c9713645e14641810e158431ac17f06c118ce0258b0b192e32ba127c7e50f0a1f8c42b841d049d18c624485a507e918860288a7716f641bc7558f6d0fc2065461280250916385c7678b448c3f37cc3ef461b82262a821d6c59d0afe150c2c54361958a027604e8b9f075a187c1b080510b573db46074361973e187c1b08c110c3233b430d43618c3e2e7c1b08051181e304c8a7875d004a16ac6578e1717822cec13a8ed086c3304c58183611821187e310861f1e4a2e5c5e04227844e3702310c6211822115458146218c3e186426c8bc08c3f02042b88c128c371364019861f08aa2c1c30d8ae88c3f2ccc5e2861b822613bc763450396662d943b78bc4875b02741d68c151caa30542818619a1de29b2281c41f09b22c0c05d8bc089b300cc28143ad813a2e7c26c80510c32318430d8a8500a200cc1d68b5102263e5a1d6c3ad1da1186e01d83ad012918668d0809c8b5729b401d90bc89b313642d585bd8322385454245ab963a107c63080bb0bd22f7226cc2771f5a1364238c41f08e113665368b9f1da213643a38cb9182a15168b58bc089b3012c6578e17166911c658180bb182910de23f841b07e910d637889f487d71dbc5bd409d87d60274562435b8c0e1a6c7ee8fb084fb0654852413d84ca04f20f1d14d1ac502766088c13173e303404e81e304fa0d6c0e58bc086b72e7c0f180510b562dc213ecb9f09ea46620f1c27d03c605e470a41e387ee0e9c21a807306b62d9423781e305132f2c1448f08886b0fdc1d38af515de08fc23a82650b2a366413d917e86b70fdc1d3807316ca2f1423a841b1a260a2613d826506b509f627a83f71e6e1f7c30583f7074e09f2127c03b00a6344c5b5827b032a0af48fc81de844f097413f8cba839709c40bc8a42833b01cc5e1860b033a46dc60f419d9e1209ec8689095084902765cf809d033a072c0cd8a72839729cc5cf84f507ee0e9c025906f0b7a00cc3ef87e11d8e00940898115022201ac11381cb049e078c144424f99720a320e5cbed03d22d720cecc4b013b2e7c04e824f14da066e83787dd19221c843e5904504260fdc3b287e1004a1f7c3f78eab033606740288f6d09ea00cc7a18e19045a072c21a424f973e02741278a6c84fb32e406e826b0b2a328c87c90d11cfe3c3c748852b0a5e1a6413e84710c41093e025906f0fbe1f840128c130b7a00cc0358069045a089c0888cb9074e0a342548288813b2e7c04e8a7f00a20fdc6268f6d086e44d48138f6709ca313c624841918a21b5412783ef1b5a137c22d81950eca347c663445d89be421c26c443780a23db401983f70fba1f8464887cb004a1c847df8f8f208a1d947a18213045a1ed440187eb08ba187c21b91010a8914660898c92813b027458b841f08aa173a04eca7f083e146401287e1013a209228cccaf17ad0fae28c83eb0c2f3c9c56243eb8a3230345628617173e0fac5364617973e185c13a861b14d90fae13a8ef50c1a1674040804b20de1f840128e1700660fac30c461b89ea0fdc1d3804b20de1f7c3ee87e119221f2c01287651c2e00cc763806b022a0444113861923863db47c781cb0f6a3b6c3f5847108b918668048ae88c2f13d420f80bb1cb600b401f8a770ba22d1230ac1131699183613a90ed1acd173e05d8c1e8a33173c6068ac5173e183401d84f51782107c85482771aea146460b8ef5067a46d2306cb9f14da16f45e045cf981a2e7c27a8bc10b9e30522f4c5ff0655178620c8cc107e917460898ec68b9f115c84645bda0de16ce3a58cae8b63115c21340f581ea2c2a2d7c7df1972307c8b58bc28b171b042df458580a200dc1fb82631e1a022a1dbc41907ee022c0ed874d09ca0eda00bc0171c39160600b8d64894b005c2524215802e085206bc01701ad15fe00b8af08217005c0854577802e32c2267c017099d15c600b8f1e8ad7005c6564569802e37d22b2c0170bc1158e00b8f888abf005c3424557802e3bc22a0c0170d0d14ee00b8cbe87eb005c1fa40d5802e0352015c017005514d60af8b608a6709ac8e942239ade088a28ec60b177513f61318e9489f302c402d8375038113563018c7e8997) (ReplayFast.packedGroup 6 0x397c5cf85af01ea306208ec09d027a15841238a671786107c2b083b307a6184450740f589de3e2a04ec099001a0fdc20f809d054e04f407a8b9f09ea3a943f080251f76058c03980bb14ee183408e83e082c7072c52540f5813a026400681cb01e904f604c800d010e0d8464d8b0281eb00340b68e1119362c240068c9b149603d481383652062197458540f58066012c3f0802500d608941389060813b0264006809d01ea3c4c5cf84a90076009c60940f58ac2003431a83f7083e0ecc1e98247075e326c5cf8ea50fc200947dd8a5114c205e40b18208813b003404383611e26003404383611936026404e84971611027657a85a909b1026631a808701322e7c1b0809d01ea30740cd82131e4e04f460f8e5714dd084e5e187f9183d066e043809906c202745cf80f5183a014400685771eda306207ac051001a04d477280f5033618847938c2c833703d40288f6d001a066c60985771e4e29c207ac3f71d4a1f7464880511dca026c07a83f71d4a1f7464880511eda003432f85771b822f1209ecb5b0baa18ca04ec087013204f41b04099801a026404e813d0425027604e8099001a084e0b68e111825027604e849d18290276006816d0c6a027460685c90392003409a85950cb2084c17c87dc842700341b28f1314e2363453c409d981a00cc2e481c900a20fdc1d382e1084613946b98cb9167616541328e7f0932095c2368e4e8133027404c8213093a2f2a109c099178600340e4813504ca0d7427984e717c236345e2409d8f2602661288099013a084c2ea8bca85f332443e580f884a3026404e8c13001a18d42bb8213166600c47d98bc3178a10a481842138c223eca04ec099001a3c4c6e28a608133027480e8bc9013a2f0c032809b0c6a026204ec00d1e26125c53a400d801a2dc2038c0871d3a0272006c00d00e20724105c087013a04f680981398fbe037401cc59504ca1352006c139041600345cf8039027a2f1467f8af8827b04f40068b9f1a6a00e40388a610062012c05b847707ee0e9c6ce420b80e212ac09ec00d1e4a04f20d2c45b07c501c603881399e4a0032038c0391792084c09c807100722f2431a8039166600340408a611cae140c2b88bca80e304e40e48070827b00e40d24139973e00e40068f251eaa2f22038c08706c100e603883b3010e027409e841f028604e41fb860b084a1f7c3c3826b007214b4105413980e2021c04e83f7027a182c21287e30e72215c3ef878702722e7a0a1c561028504f609e807100ca107c1d98087013a15841e98231054e01942b08247133d04f609e8a5716f2084e01d90bd001904f6038800d027a16f41d98087013a15845cf8155054e107c85e819100760f4c1238209845627f209ec00d0c6a43bc5284071827a003469a8699027a003469a8635041201c41fb860b084a1f84012861e84130fdc09e800d030e34d41d3860b084a1f7c06e87dd0b2a43e4856869705e629c209ec13d1eaa2e220a1c3d3054e1584330413d842602dc0068d351eaa04f457d802d23ee29d209ec213001a1a1c05b8d35007247dc52641399f5a096c10440718062012c2ca83f7074e3bdc305864104c21f7c3ee87e1027240ac23b847b08f203743e580250a3643e43b280690c761e22006c00d0c6a021c59e8b73016e04f45cf836102aa050c53782512026180c3ef87e30fba03743b888571922398c6648c19160a106c0398b6b1a262f0c0ca827b027e11ec23c826100e243e481a863b0a521a7a128c00d0c6a2cf45b9813d173e021c1b0814314de00ec6908c1c8287012c3b78e531cae385c60c8b05183e1d14012841b0f961f84822901305f214fc60e8e7d184104f60068b730c6a2cf41fb83a7027a050c128807309962c12128c00d16e604f40a183f7074e2f0c320879308ee1944582414380761a8c60e413d801a2dcc31a8b3d14de050c128803100960fdc1d38e9d0e6604f460d8b050fbe37848138c1e84a300343258a6e828700347aa8c1c801b09440a18087001a2e7c1b0835f16f212a61fb866286bf0a9c8c1847507ee3a943ef8635074e18e41af8e7f07c100365b8814304a200340aec03b1f550036342815d083e0ecc006856107a606144bb400d89520e9c1fb8685009609c4018815d016e11d40c2897116320032254c685074e29d453984a914ee37847e28a4a8d0b18d459d4251828609447938635164a295c1af85d19eaa2e7a128c475028609d431a83f7074e3d545cf873f09ea3a9476d87de8287050c5b381430d42094423a83f7074e1a145e4435f806213d42e8425186be02dc0a186a100723934530822f20bd050e350835f0d5e050c3088b790a5a01c20a1cf3d0fbe1dc40a183a707ee3a443f188570c2208ac12e82508d5f1a8472686828d4b00ec351425184a20af2341c5610d051a863508bc08d4706146ba46a196e2125c1fb8475074e190460944d994961364584469989b2295a343c0b700a20e9c6e084990eb51a1673f87df2025190630590ff08490d7e043835f173e0d843428635164a0fdc5cf8ea50fbe18d423a8e4d0c811a161fb8ea50fc2009431a86851f76293a342c3f71d4a1f8401286350c3d19061fb83a70c7339fc5a1461f995e29421afc63506be2ccc726863507ee0e9c30f8b250c16190230fc635168516ce7058b0286bf18d459a835f0c7218d459384750b66))))) (q (q (q (ReplayFast.packedGroup 6 0x1e043bf877119223cc2010cb03071200ec85e83891e4e10a47808021173e11c460d8bc709ea009c5bb88410c2642a4615447180420e245cf8f272152009c0d68b7123fa3032232c4f510822dc21d7cabb1f610e265818429075e47c47808389158a11942b8847116ee065c0ab803704c6023c3a68c911e9609fc8d38bc688e3469c0088611111d1196562838907fa10a41d791f11e0211945c5803718462ddc71a8157000e387a232c02108520ebc8f881bf158a0e242ce91a707fa00dc232819702ae217470f80891af6001c3a6846d1ccd119601b8b7516ca13bc308845984d2434a1d7c3af160510e601b83f91ad50ebe60683890ba62b12011c0230a490e260108b9e85233a2409e422384c6097455b40278076009a010c6a5004102f611582690e6900865ff8b03085200847808059234e088c5628c112102303c0d682630179088e3608189210247c40cd850b07321ac4394872d0a72338c36b8f51200a07da05ec03721a613b460b402196062b142148f01004230448dd8bc080433c041398eb720c20e241488c8f106600841399061072a02f422c8c430a1e27944e889e30e16305a04cc099182d06b63088d1081db40c46074021882a167407681ad08c6154c2ef8db709c6008486186bd075d02f6139838920c23dd4111915d017a3faa214c35f17e110961af8c3288430fe41fe8b1287130a541c482d081532ad45998b6501522f12111c39504e6455435b90892116431210ad08904221b8c8f241278d6e353a08fc215048901fe242857e802b08fc00a807f1ae2047c0938c8f2292088a1f0c48707c10f8e25a88430006370a1f0c6311a1e32f21efc6c104ee3bd21dcc2771fb50ede293819a875f18c42f0436586fa13dc0f04361830a38421afc00d17fd0d763d5820686b309fc12e8fce85ff021405f802a85f339e42f342e1934e268c2b689a884fb09f453542cb8daa140426f427d845208bc5e942518452280a109c25d156908461748cf5106d082e7398c148413097c6e741cf8c2231720e1ce2919c106962278e4082c716843294069883a097415e827b04fa31e2006c0690019056e12e877c8287096c76d411d834e3c6a034c069087201a42c282fd00d216141fb8069006e04746b58b9f01f200dc5328af904c6382c2ba81da823b01a408e81c30286056c8d38c0c82b717dc53b80730b0a2c2a0a1c06907ee03e45e0411d80d2402c6094107832a11d469240f9806e18447bb40b99f02331a034c069001901c63a68fd880d3304405c807100d2073c07c406980e201a405c8263181a00dc1fb808b14da1d343a78c910fbe1c8413d810720362e7a083cd91182e13cc0ed40f78916361205cc06900e202e4606901105f902e65cf80f704222c0a034cc1104c601a45cf803700e2022c3a68c91017216a40838051229e04741ac8c14820f11c41d68b0281732e7c01b808b0e9e1f7c3a68c910eaa1f0c24983f7074e304c0b18c17020e0144710914f198e2dc4607819519421f2459d80b91829041e01b83f701161d3c3ef8c1302c6305c3a687cb020e082c17e8c0f034a1d92083cdb3011501a6608810700d103e613180f8820f00dc13183f703b6022c3a68c91198e1f2c7b584bb1776235460783b7182903e6028803707ee0e9c04581db17761d3446a8c910f96331c7b584bb05fe03e40ad87ce80d301c403480f79606098c20f83b300e60f4413989b680d301c408382090386378402583f701ee31842fd8c630a1635e45c480690f96050c3b2847708b6214c62a4069806e1d1488e806881ef012c01b82a707ee03da108cde10417304c1658c148413378415383e100e60b2c543410780e20bf40258037054e0fdc58e80f784de3bbc16581071bca1d543a68751042203da0e1c03709f9050e1d38142835302dc25a419d8a1e278a038c0711781050e3b187cb077102e679c911b0b6e19dc295852f01724512038c00d00e23f4c3aa87990a8901c60388c14812332e43a14071978200341fb8091006e050c60883ad00e2304a0a1c091001a37645368fd30e9e1f7c1fb8c0d0286303c7058ea5173d050e00681431fa502460488b02833716746e541638c0e10820a6c03704a6095433f83df0b361fcc24f863d08921efc422869c8287070c818413d8c26411a08ecc0f182600dc2bb8e2116e103d630384ed21a502460488bc0813b314c62f80998b3a1fd2048c091001b003456240919baa3f4a038c26d0a3900360068f250131003604c800d1f5201c404e800d0c6a021c07a8c9b173e0d845998a611cae2f2a038c00d01323ea404e809101320034242813d013a29845e480710122027408e800c827b15fc57c411d99362be204ec099001a3ea4043809d1eaa1a0c1b0409d801a021c20f83b3013a326c0a1836081eb0244581409d89b2024604c91a101ea2f7404c809d1a6a021c1b0800d02f600ec048825b08e503d604c809d1a6a082a04ecc13013a0264006817b090a46cc0ca814d002639c204ec6350cb62d0c5ee83b3010e0d840068099010240746688a91013a2a341fb8a85195e00c41148745004a195c3e587e1227d027678e855709fe06a408287c08133003407a81cb01ea04f42b0809d0132003420f83b3160a326c1e9811d0c1a173a08ec56102663e8c4ee40f5813a2f0c0068099013a04f4582811d07ee326c0ce8c1d08ca) (q (ReplayFast.packedGroup 6 0xd341a583051661008600880811c26008413b90a9029a03ca010c021023a29f408e80cb024e004408e80cb1eaa42a413b802104fa091c0ad801104ee020470980210c62121c5ab85530c5e1af4861415b8a2a2efc12e8a0b172a302a093cbbf203a2c02065c0110c1a047480480cb06c215dc0938b6f173a394c59c41279602047600883df00420d7c0938a69024e004413b811d029a42a41af815b17e640242e88bf7035a1f6c3f080251456076e0898b3682b7049c0088277023a05342ce8081083215dc804802106be0d843068cbd23ca2e7c1e984cf02b62d245c08e531621056e27a89da824f04740088277024e05362ce808108320f841fa412780221674040811d08320fd4318827700423bd435e85e10aa6178c26983d7077d0476010835f024e0474534412786be04745f9811d002242a41af814d024e056c2108bbd04522ff457f8613033701141ac415b86be09dc0938cbd2152167420e857f1eaa39dc28a8523043615e45e782291419053e08980451bb9053608e8011215200841af83d3024e091c5de82291eaa14542918a0c824f0d843068b9f17ea2bfc0cf8eaa823b032c00840f3882a16742a68e76819702047098415215209dc2ce8cbd1dea39dc35e854d0aa614e204ec86f09ce28c203fc3751de50066022803304c62bb43aa874d0ea232543c5872f004a09ec14382851d0e098c0198e97040e2a2c06582f501e61cf2008cbff00420d7c0088a7b003200440a64019882a004404e84930b5200841af859d0b9200642b083ad0a9a400c41b814f234e0be4445888f041a151c36087ff113229843f686130c3900660088021003201fc5308a4b237629ca03fd1a70139006604e80110042020c7e0857114e20fe453980f914c10046008807f002202742ce8415023a15846f683ad0a9a400c41b814f00321eb41e28cef234e09ec019835f0b3a172417c888b10ba21cc10682170a8e217c4018229045a3e4426b8a92823b049c08e809d00220fe48f88033159608bc54a91871551049e01080111f82094456e8247156a18441eb8a0e823b0474008809d0042469c123825110be15c455e901d152d0476008809d010615c456d4011885202742ce841523e2469c08e80110972049c6f6854d200620dc0a78019053a0f1410b8cef10be2174114907c824f0fe412991f104c60fe40198aed024e076c3a6819b09da324458f8f651719004604e91a7023a10541af859d0b9200442b08ded0a9a400c41b814f0032222c3d68873053a0f14106821719de151c42f885d100608a41168af51f22098c6b0414f8b3a0fd42b185430335004604e91a7004204741238011045e217c2b8826310d2056a008c14f10be08a40f8801121022e620a7c57118a5047604e91a7023a0fe40a7825384c6056e117803317761cd41db81ac829f098c1d6859d0b16049e293814f0e69047604e91a7075a020c2b88c5300be10545e28e3d11390276606802114da049c562809d045e056c08e822f004215841238af90c22269a0adc09d045e1584562803708521054010859d02b601147a18de50e8a096c6488f5704f6179c2aa908282b7049c581409d958a10a404e84e702b630420d8c22904d201146f2409d824e2b142148415036213cc04e854d20060e0c607409d806e2c6c1fe809d04f6340475a875a836310a40938ac502b62c6c01b83fd1fbd056e1118dec824f2b142148021024e056c0d88fc1071229920d8c46f09ce06c40108a8283630fe402f84150a9a400c1e286c508b61304211415b88522b1409384e704ad049e56284290042094c1608fc115023bf413d815b09ea13cc093854d14ba06c45444127824e297a0adc03714ca3f4c134815a8583094c2148415058213d42798c0f05d6153480183838daa305a175cbb3024f049c62f42c188522b1412bc2231df9094e2148ac51f823bf413d889d1781088e13d803704c62bb40adc1db0eaa0f6c6d7414d8042291a08ec0451dcd033e02280ce81330114662406987063312010cbff1c9a2b14034802108523c040548c111fa61d3c3ef875510ae09a444e8611045609ec7cc83c10132303a05ac83d015901a601080691c162e7a034cac508520084034814d1fa609a43aa8799016a3c045d28f0100a610740418c6d1c12338460d827b04a6384c18d82c90239053601080a980e62f02034cac5085201a401080a9016a3c0460840b5a1be2272054c03700a601cc20e80af015a40b45c78b65191e06540af82630152023c749803d0e9a20340c08c8d016a039a08ece13090216747a885691aba16fc32a8391225501fe1af8ad080d30474010807f00e60d7c2d48069036e342413d82231e02056c5658c1b178e3f4c13484f502ca1d543a988570f321fc4875814d04a61dd45a0415b97821844115825d113a056c15e8ac707b60eba111c07f0b522fcc1118ac1177a13d40b28fd90eaa1d4c42b87990fe243ac0a682530eea2cda034c11d004201fc029807308523c040348acb184610e460d406980fe04d42d484710c2208ac03480371fa609a43aa87530e9e215c3cc87f10fbe0b041e08f99183213d40b2903b07b20f6c3f9849f0c7a0bac12b406980fe11c411586110b3a2b1c56484f507f211bc7cd87e30fba215c3eb806888e32f145e1843915690476010811d173d0e2630890991fa500860108bfe804f) (ReplayFast.packedGroup 6 0x1adc05289f2839f310c2878c6913c500065e080e300222c0c0008c14835717fc0e740ef8a16048484d8d55030614f41e78e071d7607d41c6839f082e0b248248e268123014c01e8121213635541e784171dfa20ac8168217035645e443e8ce71f3a03ac077918f18e60f12000c2830b32097c04891190eb600020fbc00d17ea2fdc5f98b370c2246f20e3c34f1d1907166e6808c81c7038c5e0412f972629940898b3482333a043a640e398260be4607838306d2038c08c8bff182e182c1fc8493025e2e7c2778f990fbe1f7406e87d70b2a3e0c87c863b16e233a4856867307560ea434f413782262cea097c6b9001a182c1fc8081090a45a4886904309ca3cdc3ef8cb9173e04dc5f8841707ea1644130860b07f2139479b87e310ae1f7c65c8e3b0452182c0068bf1082e0af48c98281040a04bc60a413794d207e48b58417040a29dc097c44321ed04666768119173a0c1459c875b038a1dc41b841198c1607141ba40e385f20da41c18bff0c16038c08c8a79045200345fe8efd04f614ca08ccced025d038e5ff860b181e0fe417c836907120d640c381c9010e124c28583a51eb21ae41cc81190906120439486490c5e038c30782a11dc20dbc50e8a01142a282433c813681c73d6432483a509060e6435c850b030e1b5c191834901c60c2c0fb866f038e3d4c1768d1486b32df41ac8b0c87132ffc30582f9070612141d28a79161a09ac8e8435983460d621c1c2f921de0da61b48bfe86eb06fc418899286e3398c5b743698c162acc74f41c59ce205ec00980971d8a14dc8e681c505da090c192900104ad07160e291c723120dc412b42f985f2304a000c00119690be617c8c0c86cf466457f41f9848e04cc0fc42f9981e11bc5ff860b07f20be21b1c2071e022c2a0fcc1f914e50d7e0df898886b339d413f875b01450d3e39683690e490d360068ac08697239c6fd42f99f360be43ef432b880e033a182ca6b160240bc5ce40cf805e033a120c24108d50be64488e7e85d7337c39340ef8eb231c407741198a161ae408c41f98a5a2842097c50b03120e6435c81f903f61cb418b812e85c3440c53e42b1a3322c1a157c44f089a1602111c27b045214ca026c7e3009a1f72106c28308f9081e01d83cb1051013602688570fee0aba0b7c52d0456181401b918482b71024728414d95e61b7c34683f4827b004460a40ab82de300c09e816f02b600440a68f5505c21b045718abd0bf60cac52486e901562b8c2fd800d041a07c456983911e520f2c338414d82de00440a681af841230920a6c13d00220b840b78bd8827b05bc61f801102b605bc0a68c250bf6326c564820705f204f20a6c16f029a300a09ecf95027a30620a6c16f1eaa2b6c0b78011035e184c7ca814d18322dd47cf815f167e06044bf41af835e05bc103cbc504e6098c4e041af82de056c00885fb17d6319c0398eb709e6088c54741ada04a09cc7a7416f97fe06b40ad86e9002217ec0b786e50faa34147fb80ab035e335c78383d1145a28bc3808a1e82df05bc0d640ab8dca3fdc0d780aa835b06b4175419d8dd206720d6c1ad00223d541fc861309da3c4457041ad80223d543748bcb159e09cc1ca8eb71fee098c4da89c70df227020adc2071806081c0ad83050d8e10141a585fd056216640d6916a8697056c1038bbe860b081c17542f58542272a103cf55040e2b6c0ad82070022315c5e290e11fa5081e0ad801109da0fe417a82070bf616c2103c15b157200440ad82f50d8e0fe457a85fb040d0be604887de85eb0fe427682f509da2f7c3098ae1006e116217acafd1532184c788415b86c2056a175c0111881056e008815b05c31ba43608bb1031209cc1ca90c515e637a451142078b320a2c6fb81ad9f7217620b7c5fb20e9056e0b786e922b2056a0b7c16f002206b20b7c39500223e540a6816f084e1f746488207148a2a545678253808a0a2c7ad4207802205347ca816f110a109a0b7c27300221ba42fd8c25183e2c2c53b8acf006601141788b7b02de403400c826311be1be447741ad958629ac58086cd1811056e0ad81ad072a004468282ea835b0e54139815b00220c120adc2f50022081c0ad87d5035a0832103c79d00220bd40d682e104a6143c1034253835a0a840a682f905622874383825285eb004413983950b8e422436f8cdb144506b60d682f4860b342c7c98cf085f331142748c4685eb30142fa8c0885d7310c287907684af267417591df04ad0bae4e982ad139506b630981ad0bf62fba170c6e50dbe0b8c311866a84a31c1412842c187ca39da079c5a501e50ad63218366818b121c06242af8be640da155c5310d950aa60c7883a853b0bb486042878812396213ec3e70bb9095e15789c8818b03142304253942e1bbc50c4251856e2f820adc15b04a21c1438589f684a3275437e89d6845b354c89990770e1a27e2100c9af0402269c15489ca843728cc2778be2841b27c44fa86eb13e5081e51c8a370de22882100c2b5055626620f8c9d3086a27ca065c0cb03e21c2c37c89f883e327c437b89f482b727cc4f8870113a5053627984ed1831049e4d58aa5135104761ba820281e7122436d40cb93a6275437989d880430b8410085730ade27b2008c11d084a004401080811c26120c2ce905b201209dc0c886c10b8a032c19180cb05c60d8c598834e8197))) (q (q (ReplayFast.packedGroup 6 0x2e7a030c00d17e201847e0841f00c200446098099158a2c0c13381d3173d02660068bf1160600640308ac5181a107c0088c1301ea099c1fe809881eb04ec13383fd005e2bb43a68c911a96303c07a81a3182e2dc428583a102e2046209dc3fd04ca2bb43a68c911eae352c13d8195122a35b42d1845f03e9018600c8185158a30340ce80ef182a062420b841f07ae3ebc7b8801d035a04ec3608b9f037a12140be8061144d06f60178c0f03ca2dc209dc41700be020c23f845f07ea167c2ed8cd7099a04ec29d8db1034a01041f94189883e06241eb81de833b03bc60a8ac5181a06740d6841700be107c0de827318f61b045d882a9218614c42d080411a86414c2bc83c50eb20b7c1f984af03fa145c1479138837b31ec20b805f010615ac22f91051ee106b65af8c12833b003420f81891f2a07dc15e8bfb184a2dec0d6819d185a30c400281bd225907de0068bf1035a27fc60941dfa04a3ebc7b882e705ca37c20c4c189072a13fc75e419d8a160e8402f8f79204a42dc333868e830b305458186cd1589050617690e8827711fc22f84cd0ad21aec25741198ea200943a68c91008a3ef470c401980322f02071c41f0c0e038a08ac19d01c5041e6da835681ef1d3c3b890f11d9103b62cc8eb2819f1a440fc409f83fa00aa00cca6d0032027c05dc271030a025a04fc09f0032092c0678b9f09ea107c05d83fb03d21cfc5b880ed01ee396c00781070b320452083cb3702261dbc0838bf517ee106c8be8827205a068208ac4f507f620ac0ca8d890efe327c59d40f797f22d0c4158599022606540ef8d890efd03b61fd85930be232740ca882b17e1033e5cf8019013e092c06784f507f609c4076900903162c245bc804502b611d40cb81590eb6009c0f081410fde0ddc8a840ed849609c406784f507f61cfc581804501ee2d0c592815b08ea03b471740f7808a0fec07b41079dd21d2c51540f79aa22dc2067c4f504e23e343ee8c910be209941298aef08ea0d2a04fca6d182a033c00c80f7013e2c0c022839504e20b4413d8e4681ef03dc60a8b9f0032027c5818107008a16aa083c00d020e2fc41fe854d0b2a09941ad8c1718fa09ec514901a820f46a460840f7819e3052076c00b0929033e20f8114813f107c04f8a770022349c6c08fc114ea010c53483a707ee033c53881b714ae3aa40f48a50819f107c0088a7504ca3f0453485952046201c13884d521da29ca04fc41f019e003404f80f717f603b46938297015e3a8c71f83f117ed03de7e08c14813f003420f809f17f603b4751845517ed027e5cf84f51f82309407b8c2d04ea027c04b40f7984a11bc77e827b1f2a124c20f82650b2a36642888882819f033c07b8ebe819f107c0678107022b0044609410786c230b2076cbfb00223f0a067c0cf193603b46c080f7801e3eaa076cbfb1f2a2dec1d3804b1d5207a45a240cf99360ecc7e08efd10562dec13d819506c23f0c86887970ee607a46d58b44813f07a40bc83eb1689006600c8ac48133360c6084069863e34a200cca6d00d200643668b02803301a420f8019013e0044765874f0fbe003404c901b15fd026604c8a4118263b2c3a787df0eaa1e641c090d104f603b204fc0cf05e50266765874f0fbe03dc1024019801a2fc4034841f013200441398b0b17520e5402283fd0032098c46f8aed192a0d543a6875104f60a146488025059a027c1128a8b05f604ea04cca410132304c576874f0fbe1d543cc838121a209ec60a80ed982e153463e80ec81332bb43a88025020e2c2404c8c26820f3a8c608406980d20fec766810704e604545cf800d0b32098c57688650eaa1d34722879905ee2fd208ad1750e9e1f7c17a81ad173d041e52089bf182501a60fb8c15182603bc14b80691d961d3c3ef87530f061d543cc878b02ca13d404d802f03fe335c064819503c2077c08a8111226a09bc868828d1e8a083c3e2835d1d2d01a6006841f00d2004413981071752060415e8b7b02be098c4b84069973e00347e181191b023f047478de100862fd40348bf68233003415e810717f62dec0c08f791dde11d40af88591f2a04620ffc4f519ae065409b81de820f00345a28ba9057a041a07bcecb0e9e1f7c20f8011182207fc80d8b08819f3b2c3a68c9102ca2c2c1fe80cf1fe23944612819501ee2dea17acee918210bce53b8b45161613d40898d4906ee34c43a880250e9a324401a80451eae3f9c0334107801a2fec5bd810710550af689781a71a4e2fea102cc2d16163d2461441f98d260fd20fbc41f027907d60c486ad05e506be740874d110103a60068bf48157383421e80e880032f040008bff0c2606bc0558e0b00222c0c1508e9a8287050c3ad41af814a06ba0e7c60f05e906be5e08c13158a2ffc000826d0c263a7a0d5cb2f0d8500060008c1681f300345874001835e00440008e0b05422ffc21480f91782183c0d589ca835f06bc2d98000835f2f045ff8793182503e6209850507963cbc7da846308be152c2a8887d06a6296a000c001014b061470a4091806e17aa000cac517fe000404880a501df00345f840a580a60f2c83340919782038c048800117fe00447ca80ef014a06ba077c0f91855029600680ef0a161ad482b8bf116e2413459d409180022ffc0718bc10022073c04884531f2a06ac0fb89df082e38b401b86952126) (ReplayFast.packedGroup 6 0x33320d1c3c91b29067613f819f080e028c73a875a831b01140ce413d827a06320cec229192e2a2a0cdc993130e0ae44c74187878e061c184418d881e0214242817719422d8c1b6832120b23504075832d21ad061e20783c7101d04f627d840f010a04f20bdc52d04ca450a0b9c80b0fe215720b8c75f198d05762d68964827b18c409cc485010a35042584115881a13ec78c410b8daa140439440f99a1e37fa07ace910eb63a9a077c2831dbd03a6032819c81c70194097401d99ca007206dc3ef05810036006900281a70b9414e40c3a3d60042054c96f002102868738010813b326400840558556170201cc55f0d8500763b5902901d5003620780108003003456281c9003a000401c817b090a03d479281c90b920a84071812b02f610240978b3514ca011414580a08073007401c8ed104b60154804809d0f3e04645c4409d8232296202aced104b607a408c8b66807300040c88f250072294c1f48b348073015401c8a590033065c00c80c280ab29945b380b702aa034c8d684471ab62f6201cc11301f1000602a80a919da05ec04e800101f200e4220801301de14da02ac09d008a065c0ad875b02161dc404e803301b602dc69583dd0e61007600e81c90b92013426d83cd1c2a3ea402a8f7f02a620c40df8115050603a208acced166a2f645e781a916cd03be0ca80ee82173b4412d8e2a81eb3b440c6817309f60cc43dd40a181de0284451819501ea1d6a077c17b1c5603bc12d831b1faa004c76240f9806601141148dea81df10242cc828b04b2028a074c2a1131500765818f25003a03a454183e917b503a60de8bc0803b3c9404085c9007601347d6801d04b630442048bc1050617e411584bf0345037628386be80af13ec3dd401d881640e47db83c9003a3dfc085400d981a00345cf405583d200ec11f8ca700fa015c02a81e2803346e43ad400d80320034562804d16060374071c3e914d903760c391571e4a3d8412d80930026038c2848a6301d23b1419880dc81d341f414340e388160f1c69f400180020b8206dc001169502a60008b6e813b000453e405980022c52006c00d079a14242194019981a2e7c0268ac50032102c68d404d80022ffa01cc00117a100662848d3507aa10ca006c00115ae34d45d64001883e00040088c15001a082404e400d803200047268019007201cc1fd8059156a17fc140800d15820f2c7d7853f0099016602c809d041200640008e4d013a06f4565409d9782006403980399606016404e85ff00722f0204ec09d0136107c0008011039d0136109804c813b016401cc0ed0072006202cc41f027a0002026c41f000200447e58ace8073185c000cc13003203bc0268f01182a00041048039003202a4581404d8002402c6084039809a03bc00c800100723c041054039800200dc04587550f8600e4608404d944a000602c80db01c62b1404e804d022a107c00c8001173e03e400680e908ae3e6208ac1ff009a016406d841f00320004562809d02e2086c5e2801915ea2f0c103846f177a0e9c1448019040e2ef41d3846f1bf503e6006801906c603a45fd8aff09de07d2074c019160e081c5fa404d809a026c02c80db01c6027400680e909de067c7cc87dd19223d2c00c860f1e020d9c5de40e98032107c06d820c81bb12140fb404d80b2036c0718ac5013a0ff404d841f003200045e28ba304d600345fa8f01079630943ec828303aa16dc29f86971f6a0f9406e8c19052201347d840dd8322419415840db813a2b1406d80190076163c07c40db958a027402c801900e6036c06e81c9033e099413881cb06bd037600c803b1f562e7a06dc0190076163c074409d80b2036c562841f00320a9c000860b03f2027408a40db80b2006420f8ac501b604e4000821b01c605c421387df01ba00e45e3413981b6057420f8511013a04cc8c989e081b72f0400c8d3500e63ea409981bf1062464c4c84059840a07fc09c841f0032000460688af00b2014c20d8bc10c162e7c00680db0076081c73d8e5f16d62db48be819502b208e403b87db021e06e206dc00d0c1600645608f0107962b3c7d783fb1f1a14fc7b94059883e006400088af01b6182c0cd820f00b2104c1e583c30a7e46641b183fb1ee63e320cdc019152a0d341fe8f0104d63cdc0cd8ace81b7107c00c8001115e00345de805908263c041e583c3179614fc7c687e30fee036a107c00d06cd04e610281ff027108360008b9e82733034608841f003200044578bc102723e2a102cac5040a006401d858f01dd081656281ff181a057460880190c06072c00c8065173e119417e415d82ba00620ffcac503f343bc00c41f782f612ca0eac5f107f60a0c10688190fee1e943b087e3057e030c0ea8f3683eb093c7cc40f980e603e20f2cea10b69077e0298fa1083606ec6708d45097a0a7a0d1cbcf037a30da0cdc7e700990066536819b01de00640ef81a2833700640d1860b0452066c58141df9dfa182c11141d38bb60fd20dec22b04ba3ab20d1c1a314d9066e1fe819a835b1b543fa85e507de0eec6d6418983122d4a0d1cc130032107c00885e9182906761538229048e269a0c4c113176d01a6034831c830b060409182d91e2e110c075417187f22f1209dc2931e0500665e0801914d904660cb8e2a81eb3b4c24c40619ca62e7a00cc06100323c946064099826e)) (q (ReplayFast.packedGroup 6 0x29b477a802f233d00d68ab804c805b001400890091589009e5cf804d00061054607802d158a009c606832b14da0f242619038804f2e7c0168ac5181e067c203804d00061054008809b027a2dc40ab8477004e00d45e090dd1d1500d68d38004805b00148048010800b304c008804d000a05fc5628003196e29b40179055182200b4606804d102205c2016c117000b304c0268003173e00d40168ac500a229b4017806316e2055c0cb80891b521d343a983d919221fc47a6827b00e230348878005182d01c602691570069018e6098035005a2b145cf804d0022026c09e8c0d02ca018a016cc13009a000c0fa8a6d005a00440f48bc1182208c48c9803303ed00b6016804c806b2e7c609804d0022026c6078407033e00d4562805114da0cac6d48c0d02ae04f45b84051809a07d40014035981e101c0268003002207a40fa8bc114da011401a8c110c0a043a01ac003009a07d4008818b030d00c6218809d023500b682a8002800b14040d68f3a800700d40168005009a103c5f88b711a3634f46068003181d00b65f88011009a00140288031014601c405f816b010a103c6098bc10b3a0fd4702802d005e02ac0908a6c81470144002804d0022304c760859d081e02141fa848d091e06e2038c011009a00140bf805115be16742078ad101e21674207808507ea123c7608431102202cc3a4831c80a32fc40028403006a045c00883a71d82303c606846f1d021d347774035802200140bf8ac48063103c09c4005809a00d40188051000a2fc45cf801118262dc4119909718190016028803517e22e7c002819716e10146018857700a2304a031c6c90b9900c65cf8063006a01c45f880310022304c6078b7102ae0f8c12d82a880e3018c01a804d0022026c09e8bf10063304c60780311819018e04d8051106200d45f880058806331c3ad800516e101465cf8011009a026c09e8035181a2fc40b283a708060144236806184ce3a0403840518b52021c6c281951482071201acac500a2004456281e9006a2eac5cb8b92806b00d45628061002201346768b97186a1e848af8c3a80c300440f48bc0806b2b1401a80518d02004201ac035173e303c0ce8bc0806b00440f48ac48007057c02882f1000612d2018c4eb02ca014420183a7033e11bc7118143038900560b28534802300540088031006a15dc59d8b711a7a018201ac031002a1674008840f1676303c203803519162dc404281cf07ea3034246848f1a621d3464881b91d0a2f0201acc0f167600c400a8ac51eaa2e7c051814f181900c600a8011006234f400a80310aee2dc459d8a6d00222e7c0cb8063006a0b1c7108c0d022a2fc2031ca6d002a39345624031802a0044207859d14da2cec60781ff158a00c48278f331022028468d81cb09ca303465e85bf08de096c0d4403183fe2b146078b3b002a2e7c0cf806300623032031cb9f181e2cec00a8011081e167404d81cf16e206fc23b80b9037a018c5f841ff9c9a0052018c46f006234c20aac25b2141028e04d80150022103c2ce81cf106206fc032812b0772255c558403189d6028a00acc13167600c40c6801502aa01146ed8b9e82ab00c40aa818d9a7a01320aac155173e2f0400a81370319055600a8b9f158a394c1258b70821f08c41024031967600540188c0f021e2b1408b8c0d1a62059c3a987f11a66305c408804c822f448c026410f808a02ec4268bc0806300540188b9f0a32303a00ac01514d902e605b8155032e02e200acc13002a082c08b820b002a043c56280a5173d043e087811797e232245e0410f97e22cec562840300a238548778c0d1aa205e45b840159826082c026810f03fe083459d8c0d173e00544088c11022e305a106c10f03fe2fc459d8c0d158a2e7c7898fc516e107fe8918b9e821f0834107810f17e2304459d8c0d00a200d42e58c0f0ff605c60ff8c16822f16541338116821f0724503823f1f920f34831807d09ca44840878bf1181a05c4119819522ca2dc2107d0f5158908368ab8bf11676303c02890f50b962b12105ca6d009a304c780813307923c048c989dc8203068c08040c39a7a004204ec59d013a32f42df82c507da030a04ec09d04160f54008850d041a422440242098c9e10f208dc0111932082c1ea811b03e608240088c9904160f54286820d211202ca08dc0110b3a103c08d81232292179c16985551e41083600885090b3a103c06191610bc60a54694855322ba0c04075420b8022143465b820a801b0044207859d0afa160c00688370e2216fa105c011081e167410a820984e632f20d1c03b1c2a068c0f6906c840f189c894420584c23f420ffc59504ce1a6c300889480db14b4117826500d904e62848b2f027107e63138da4802b0f3400a41f784d646048198d9e83eb0f2464c41178c02045a0e7c085090a0fd2051c0a30e99037e008840f0b3a132426883f501be030a0e5c011081e167410a41bd8022103c2ce90791ad2413c0de80a10d5212b425281cf1a06072c65e41e38c9a147c29c41d58ff600420e7d1e504223bca0e5c805058a030a0dec011081e167410a85be80c7167400886c10b7e3c0481c83c91f6e018c83691130aa614e43138d1d08ce43640614169890a02141fa81a502d1028e2038c910fae028c262827b0d8a030a0dcc59d06fe09cc6ff80db1dea193474141a98d2e) (ReplayFast.packedGroup 6 0x2dc460b811b03022f0201dc0190026063401d807322be29b409581131826305460b81370bde259a01dc0190026303420d814f007629b48af804f012a003c670902d03863514172813c809f063401d812b14da0d1419c8069003232cc5e0818d0226013c080896b12ce161c0ae8c12809f04fc6af804e80d304ac536824700d2040407481890be6013a01dc019031a00ec0ef406980ca04ac5ed812f00d1053e00c841b012638540078a6d19c240b40e18d4505ca457c09ec18d182e0e8c5cf8bc106fa392a013c11700ea009a089c18d173d041640b80188203259c4af82b912b1038e85a8018804f009c00c4075803201340e281ad037a053c79a81010aee045c24581b7031a05ac09e81050f66054419983271b0a05e4197812b00ea256c4b5895f04a2259a03aca6d0226038c03a813f037e186a0dec01916d200640c681170aee072c04381d5020a1ecc02681bd036e122c0a8832f1e6a04ac199917d08d207e44ad89bd00e907560418019038a122c0db841b03a9072e00c8083038a122c0db841b039607562b284e2839700640c681050f6605e455841c5803206dc20d80b0837f42745a641bd976a099c556414f8106006427d85571026168c0be814e822f013408b80190362106c594842e83732b54572823515cd045e08b81b1a146006208bc0190836122c0db801b00b6045c11b9164835b2cac00c408d810618ac046418180323f0422a81808107020c00c41a9894a16fa0d1c3c914d9067e536852d03ca05ea088ca2306a2080a023c2ad06f61cdc0888046833b03c42154197a05a1504640418b8c46458a0c3c609112906068af841101a60a5c21880b1204213446c540cf819e0c8a0b9c5a102d505c606986b704e60dfc1cb914b1642168412483151b2505b65948cb282d7020c20883f482b7106c10f80d30836020c02f882b099a13241e28a1b0ed1053e6ad843b1cc9051632286c2828714b4617413f999e2ee209ec41101060fbc13e80a509c504e61c881811a52048428681fa82430e4420881811a520b6477f81fb01d601146758ce11ebe3fd208dc2610b2a05cc6d0411985da016c0e14117837642fa08ac385228d043e36385ef13e90406208848b036e0b2a038c6e1037601c207bcfd919961aca07ad0a1039632f2078c04d01df104400c40ed88de4402000c41b081a0002036c03300d90386032812a81b739ac05380b50386051410e802a81870dcc101401380261aac2d082770b8502e620d81628027468400940b38b3a15fc05780db094a02ca040cee10dce01c61b980b08027006402680710b3e16741f783e71eaa40247c38d2102f2004c0078c81015a020405a81091cd610bc86683c5017247b407c40b99c9a0f5204dcb41168e28ec59b408180e20f9c00c804d1a42003c0568c810b3e167404090551e0a0f1426684308103013400c8d21001e320403883e7015a3e1c0bc8ff30026393480483ef010210c421784cd08a60f5422280f881030f9c04080191a42003c0568013201209dc10f85c7099a1af46618ed6810300642ce83e71a42003c0e182e5015a40247aa82770b722cc48af8d07068d01c6026808100e20e1404d40b39e7e16fa04ec1c300b6070433e409b80323d5413b821f0b861adc289407181020064208807107e90216208914080e300642088f871a4205e40078491015a132480b40598a920ec202ac083086d002e00583dd027d00060008058808b006c00780e6807302bc20d829718fa3f0476a80b10fea14841698e3f047a156a01ac26d00e100660008b028007104402f902d1056034c1e38f710212119c84382370c4e199c2c640018032000c042809b000200d200cc0031819002601c855f22c5000e01a80b3000600246098493013a02cc00181c90032013420485c90102026c7268e1104ea01542c88a6d008a056c717875b00163a4202ac37f0b82170c19e82d105aa0a9410b824900aa161c1c285130865006600180b30812027400480b900322f7453280451aa2402459a40198166006400140b9813a3eb412d8003023202ce0598b711782092c04e40b387d21664536804d013a38541ce81790202089c5bf40a589121a2c1fa408d8c5a169c1c24003973e000c6098f550139000e01a809d173e0294046800301570c0c051c03b14d9000e14182a70b261024001809b1b2e1d6c3d882a110d50236052809d009a2e7c051847508de1e7c0558f13011a2a02055cb8714b22e141e6842c814b02745cf80bb1781028e05580b3173e00d405283b30006028c53640a5814a0272059c0ab173e2fc404e804d034602cc53680350f3e2f02059c0bb013902ae60985d10139028e2b0809d013602ec12382a101de175c5de409d810a2b12031c59300c50026051800908120274051c4750b26102407a8fd7000e1ddc8a9409d801638ba046c16d1e460b5a042c0ed006901c60468c85194901a62b0822f048e2562031c5ef1aed01460128cc4806b000c60a4031834e03840b5839500d207ca016c32f1b0e064a013c41b2161004612f802f1b8e383a002c37d0d39000e002802701860044026802702fe2b140018cb714da00bc0228005082a303c82a802d181a0bc45b8816b006206c45e0402d809a448c013c005009a000c5cf80270aee2dc40cb802d02ae075460b8035181a11d407b84f70f020d945e0904f04e6)))) (q (q (ReplayFast.packedGroup 6 0x29b4017850d01123e740f380b104f622040318c21003a30aa031c7550fee018c60a40899826002c02d8003170604cc8c9897c80b7006401c841101a602ec6dd814b0271014600c8f9d221500e600c8089207e303400c80030016022481f8fe50822304c0398a6d005e04145b0847500b60e9c01c80b1052e04ec5d4403980320414044800302862ea402880390061050e00c810500e629b460980030016022481f8fe516c211d402d83a7005e04ee20081ae80b700645cd805b1dfa164c088c27b0285041600c80030016022481f8fe5182604145f8810f9f823bf413d8c150b26050a082c01900e629b40058ecb0e9a02242088c1300062dc423a9101182a0a5c02887fb020902260058c13000602247f28c0d182e0064005807314da00bc44080030ea61fc45cf855d16e102260018b710032002c0398a6d005e2e7c60b815701121d343eb9157181e04ec60a829700a20fc4087405b80322e6c7e08ba880a3006420880d3052e045c7e080b11c7e016c08880511b7e17920a5c50903063c5a0a1c01900e629b4005802f04ce36f4440413d803202dc005847700e629b402583a7005e1cea09dc4050d8e13c4674401792f6005c4aa413180321044005807314da338402880431e15042600c841100be20ac77e80b500da0424637400b958a004c0058c1280db0064041841119ba286c0d4806c825747a400c40bb8032104409d400b801602ec562409f810618ac31480c7013d045e00c8d811bc205b2028c0190822000c028400b80162b12088c0190822000c27c8c8080b7006420880d300060a5c6c080b100b64692082c031016101b600c90cd0a4246440b5400b809a3c9400c81e90822000c853800f190202b413d819521a21e5c3b9800b16c22cb46d58ba08017429c007800b0032000c0f4803b082201cc5368c811b0202b413d819521a21e543cb879b19061dcc0bd806d16e62dd45bd8b7708de0d5c82a8bf080db36ac7318c188017006400181e9007609942ca8b3d164a2cfc0ac8475033209c404a800f1902360413d8b4521a210143cb8d990ee6002a028cc8105a602c402d904a80630b9c71b40038006013200ec01900e629b462c846f17fa0ed4618401783ba25d2001c13d1826006400b903f022e01cc5368003009600c400e805118920ffc0368ad904ce37ba036c01900e629b40f4861500d90146018800300a2092c0824051803200c400e807314da000c0258ecb00a21d42082c019074e045c0398a6d02222b6a018c01900060e9c00b903f022e04f40398a6d006204ac6298c4b07fe11bc2ca87630e9a3b2c082412b8032005c208804f0286034c0958297071635fa095c019002e40fc606801900060e9c08b807314da30546078e450e9a3b2c1258ac48007006400b81170822013c09e812b18222fc400c805f1fd20f1c001412b826204ac60a41318032007400b903f00e629b47e08c3502f61e2c3aa8ecb04962b42095c5ed003201cc0cf401d8032005c81f801c82230ffc2378595049a05ea001c0190822034c7b88faf08ce000c8b640178032005c2088297021e013c0a180d307e20bba087c0191f8202160398084820b092c56e40178286045c3728017020a305c00c81170822013c0a1807308620cdc08785130652069c0f6801b029608dc00c80d305aa0cc451183171b75043e00c80730822013c2188337022e050c84f812b09c204c45b182d5062e0cc40884105982e050c08b86e5027a041401881c92262144c0878c150bde278a087cc5522e23182082c019182e005c0828143022e1b9409e807314da427c7929055021e31545da8c6115be30e43638e0312da2d440bb898503ae0e3c4ec410f982a043c60741058032050c208804f01a60bba027c01900b606cc05640178032104403980171056450200ec13d0061005e00c8151034e06cc08b813d0822034c0398017029e00740828513086604cc1ea804f18a205c40ba849a82e306ac103862508ce39a20a7c019034e06cc08b813d0822034c039813f020a144a09fc019165210ca00ec019002e05440d381b30286045c372813d0822034c03981050a260bbc0ba801d071e08b2082c0190822073c5b190d7029e1a2475c8466802f00640a881a7036601cc0958017027e32cc0ae80190822073c09e8105031619a20aecb290031041600c841119c2041416182c506320d04821413f8032045c09f4017803201cc0d381510366045c20880d32106029c00b813f8a26087a00bc019010610440698143022e1b9409e81cf1e4a286c082818b0cd205f41c780170b4e18b423383c501960064039812b14da04fc0dc826312b5054600c81a70366045c20880d300e636e400c8411029e144c8c784330ab205c41ea414f803210440e79141143642ea09ec0190286104406980730152087c217813d022e05440d3815d029e144c0e78c7b20a2167c50d82df228205c659483c482bb0064247817282a300640a1813d082210bc039882b07a9053e00c80a900e605c20a1c01908220a4c0da80b0827b00642088143015a06cc09e41438032016c208813d81a60684177412f805e1282018cc13003230345cf81a70062349c60a40318032326c2c98ac5003244bc08b8c0f17e2408c13380310e9a363c59d411ba2ae00ea034cac51dd62f02027c143185500ee0c68b9f00761fec0098c0d1826) (q (ReplayFast.packedGroup 6 0x2560b8804c8127058c026408d81de022404f80a30126020c081815b029202d203dc16d017501960b680a480bb004c562403f8b7605aa01ccac5006701346098033007201ec02e803f02e201941ce811a80cb03e42898ced01c204dc4b38609182d00fe01f8105181a00e401f87fb020a01ec07c805d193202bc0198c1304520e740708453026e259c4b1895900de02b42c383070e8e25944ae87ef181e2cec2d680d10d65018e19291aa807f00fc02ec033173d00fe01c807b0066017401f80ef00b6003c04480d300ca052c0b980aa80bb00e403d80f901de018c054810700ba0254049803303220e740bc8339007600c4056825680c703bc02d8033007201ec069918b00c601740c2839d015a2e7c07c81370201018e069809301de016c019809f0106038c0468063073a031a03dc0ef00a604a405181a1029632640b9807a807300e430c803919da00cc04c40ab81f208a409b8958807300cc1ce803b0072026607c8229002a02640708958807303bc02980a3013e052c0498103219d00ce6098157007205fc08b818d015600cc6068c0f16e22cec5f8846f016e0e9c1ff804b1b3900e682a8111007209ec8688795190605ec60841ad80a6049403141ab860e02b208fc57b0029040e173810301fa047c03b41a9809e02bc17741a7861e462a069c2e505c6034a094c0ef00a6041a03cc053007a027c083807b153601e201cc1a3007101960328128815b0194056401580ca005203cc07914d901ee03d8a6c80ef01dc536407d80fa29b2092c12514d906861e68a6c807b00f4536405380a629b200cc019009902ce05980a08003000422e400987ce0022039c07301f103de0b280f681d303a407c414d90c603e2038c0710299048e00081228237038c08d419f84ba03e202bc057009904160828d6881bf063406f4199894e08220cbc0ef1ad1021e04386dc823b04142f1407980a601e203dc05300f501de0298076810b0474536405f80be02141e240a5861a02ea038c0a500e1048e26384d1024602a209cc3ef1bce380201dc0e30075015e0c786b900ad043e1e3810e824303bc0ad818a80b3168c02c40db930245dc4b9406982721372001c00300d100660908018813b000c04e80188107000c00c808301b5033e04180ce80e301c400c418b8006070c00c416b82d6006208ac0830229015602a80188173020c05c80188167006404180b2814b020c0524009810600220c4c241003100b6016801881bf000c06f41858006441a08fc0830006047a0a6c0830299060e04182ae83030a6c00c40b5816a00620bbc3ad0031033600180cc82e7000c6a24171843e00620b6d1dd0031058e659801881af020c06b415b8afe00620acc2190031055e8b9801882a3000c5e640ff81fe00620a7cfaf0031052e81680188287000c1b5413fa2fa006209ecb69003104ee77f8018827338fc00c41339ee20062098ce43003104be66b80188247020c2b2411da0f6006208ccd9b0031045e64d801882233bf400c410f9f4e0062057c0af003104263e98018820f338400c405d80ba0062082c41d003103e60018bc081ab020c06a40d380060a7a061c2990031029e05380188177000c1d140b180060912056c0030485014e02980188057020c01540a98162006204fc0ad003102266408018810f06ec00c4085882e006202fc05f003102062938eea80e709a44cb406d862e4392031c019010610440cb405b8032000c08c40418032017410b8c808047000c17282e9074500760418019023a030c05840158006091a005c2790007008c0c6804d22ae016c0058003175d002e00c801d009a104421780a900e641540ad40038006016c011818d16c211d4005801500320074054807314da002c0178bab020e2eda011c02300b62e7a011c019009a1044069801d0176008c1398f4f1b75008e00c8023010a0132011c0190106013420880d3003a000c8b98023085e10c4054800b010e01cc02f9055204a3bf4415806d078a1d6401581850081016e03180810032002c131801d0152000c0398a6d16e230540ab805b20e1020600c8083003a0134208816322ae002c13181c900e629b40018fe520e21d543a887530f3200943c1808104f609542c8838501f1020600c807314da002c02684110862139464080b100860654465823b03c1018e00c81c9009a1044069801d085e10c4054800300e60f540ad810880b7002c13181c9009a1d543a88799004a38cc13d813080a3006402a81a51cc100e600c8083082e3dc47d78efd10560b240e9401d809a00740018b70803b006401c801d0822034c05d8dbb02462cec00c8c130016000c8e7810f0032304c01c81170016014400191cf00e629b4017888100b61d340318bfa80b7304c01c805100b610142c9813d17e1016e00c85930016000c8e781111df9007601c818d003a303a028c18d181d007600c805b0072104406980bb1826002c6dd807314da00bc001801d1e9e346c12d8b83011e1d340318bf1078e01444bb406380060e9c1ff90ab16e1007601c801d0a12233200ec01900b600e420880d30176063408b800b1b760e6c1738087000601cc00e81fb00c6339c758813f068a0104394809f0101018e609800b00062e0c6068c17003211bc005807314da13a434d8267025d007600c8c13001600e402d80031706045c0c6841100e6) (ReplayFast.packedGroup 6 0x524090404384b6007c0b181a3010a005c02980ef01f20acc15b89a7008203d40c5401f833e03bc029809f0252007c54d800b0077265c04980f8803f008c00e81c9003e064c3b6800b12e1007e00480230076114c0778053013e007409a800b1372256c4e181d70c6e25c4416882f028e1edc67989b3003e0ad44e28343136100ee0778053013e04a4015801d039200ec01182dd003a07241bb819f0016256c02f81d70e3a42144b8403ba0ba01b2016c0530296062c0b9808100ed005e0118053005600740e483770076140409f81b103261db400b812d062619ec07c402b8012305a00ecb9f0037013400480950a1a305a00cc50108c6296a009c0850119003e00980328013067c0268009001e00640f781708033003c0048019009a04640f5817080332b140118c0d0012006400780f91676059c1c881811b92305200cc00f00aa0024374804d01de0cd404a816d03de07ac0668045013d003e0078009031a013407786e9003a288c004818d0dd20134077801d001e03e40b18d23003207c44d582b913ad006602686e9031a03bc00e81f10e0a1bb44ec400f809a002407c818d00aa1ba4007892319523fec18a80990032058c00680d304ad006601182e305ca03e400c834502761a5433d400f80121ba402680ef031a01fc065400980aa0264011804300aa00b4032813d001201c4007801b173e2b147f280f906fa1e8a00dc0f90c12006c1be8ba68037013437489d70dda01ac4ec400f80aa010c038804d005a019400480f9027e03bc374806300f6288c2728de90036462c776866d01d6003c3238153013e3b640ca8ac520e21d4c3c181f10bfa20545d4401b9bd204f407782e505c60c5c06783490056003c04f84c90241003e00d800f1f0900ae01180b901f2463c07280d921c640a40fe802b022a02ac053827c80e3008c016804d0dd20d141a08071124632a4075804505ca33ac0cc8121028901c6374804d00ca025c0654009809a1ba404b804d01de014c04f80090016037c05040098dd201340388009144501c601e80ef00e200fe0d08078801301340778053013e00f437483450682022411684c9007e008c004816a8113008c322892301810196016806500461ba4289804d01de08b403d8645124637a4654834506620b9c0758045016a10fc2284065809a03bc374801c805b013403286e901de0224016801c8113019402680ef0dd2007401181090eda022203fcfef00fe02a2044c97501f20df45cf40658046114c3748065068a0d04044851302122cec3b68f6912ea261483586f71301022637480f9173e0df4116897513a2248c0ec895e80cb008c37480650a2601ee03d89d913ae1bbc4e8407b80f627ec38389e880f71bc437d89e680cb008c01681090eda26144ba86f11305010e02a804d01de1ba403d833b062202240218064813309dc019406580461ba42898abf22622e7a021c0230dd2013402a808901de01ec188833b0672042451a804300761db2021c6e900aa01340778065067601ec188830f0112014402180f8811301ac044409780c6002a044c0ef003901c63388317062a01da037c02300f21db202ac06f00aa271a037c04d01de1ba400e806b81de01c4091817080c703bc0388123014101564e086ed0de61be44e289c30e3e26d2016c023031a00b2014c06b00de012c0ed40238046022456240238046304c031802f014603e4014804d04da34e43a68751191a1d9c0c7817d16e22cec7318e25181e111c02a87bd0b221a5c35c8187182d01ce136810c805301cc01480630132013407780ff23160c4c0d380f9033e4322049c2b9138101ce01480630132038467680928053026c04b802900c6013456280f9045201cc02081aa8053018c0268097013a2b1407c819f12e226c41148073008202b400a83150ac200a44e1409d833e256a04dc0890127008c0054089804600ca031c099009a018c02980ef029604a40d08c99031605cc03e807920b9020610e82ff20b9018e0b88507004600cc0058023033e05444e0405f9376256c0ee89b480af03f48c54051807a01da011c05d0126014402f80f90dd2013407786c122ae0074011859d1db205dc8e2811d023e010e114812680470144011804d22ae017c07c86e902ae03bc360805b00ae062c00d804302da01940c2809d00c60802021c0ef0316010c3749157003a288c0558de902860d241a3815304b608a407d4023809a03bc3749157003a055c36082e502b2008c0a08a231dda414202bc04d22ae1ba40ab86c100ad017e374804d02ae03bc36080850252455c0b181a3011202cc011818480af02bc011808880a303e402680ef00a2015c02f915702c6068c0598c3080bf014402b8c650d82020476c405180a2015c052804c80af065c02640518b92013407786c1016e026c028850701ba067405d8057096e063c0d2844d0306372c314851f0a62071c02f90ae817701340ab80131fc63722028c0b7018e2df405d8c5900a22d1a063c04d01de05a45aa40bb816e026c01785990ead026e2e4804d02ae03bc02980850252027c0a5915702c6065c038805b01a607041108c59034605a404d40b782c23722057c0ef02ba02d4242812080bf0b9c233805f077902ae0b1858904ad02260778163003a05745118089238a034c33840a582ae2ee2051c04d02ae2e7a04cc1570099))) (q (q (ReplayFast.packedGroup 5 0xac00380c9000a00948bb8567004226940f182ea800b0064006801501f2001c1ce800b003203e40068229002a00741bd802b000e03242d486b702e226ac38b863f1ffa26b43a08673108e0012006c009003200ac00380c90ac2004401686b7006200a48bb80250cca0032018c0190022007c01d80f9000e00740e48377005f0b6419f867b039a075c0cd80570201003607790550056457c0c4837702c6007407c8257000e0724333800d0b06016c2df918b027204040eb81d10cf6066c0728082805300a407c40118012158400e80190056001c06481c9008202b433382d9062600c48bb895d03ba075c0e8801101b600bc4c64031803201040568313000e0b6400e802b019207244b481dd03ae07440088981132a00be2808175006100b607c8007073a002a00fc0f905660adc4d3400b833e002c7e34019800e004c0778053013e052c003803d025200ac00e81c9003200b40ba801f00ee00bc06a401f81de014c04f814b025201040b9801f0161006609480ef05b2006401a8051008202c201ac0ef00a6027c0a5812901ae00be8b7821d0ff6062a016c023005a03bc029809f0296001c01e8129005600740e480c1024a00648af916e803300f400c402d800e00f407782db005a02fc0ba804f035a039a016c007005603bc029809f007a00740e4810322be02d2014c99b0572273a012c0f913520ae44f8401f8ff600c200cc053029606a4016401381de00fa008c9e5139a00248bb85610029001e0098017000e000e015800f01f2304c35b80030022149c76c8c14800f008c00e80130056001c00b80f904da00bc045801f004a043c1e3814f00aa1544099874d0392003c4f7837701c2305401a85f30d2e22a400c9015181d009600980f9002e09b400e802f01161d440128029045203e200fc013026e007200bc00f1589001e0078ac50046004c608801d0392003c4f7802b005e001c00b8ec90ea2009470d8bf0802f008c017822f17e6012c6f182cf183a03ec0aa8c1e800f0154009802f1822007407c802b1d921d543cc800718261adc12f8cab182a005c05e400781f209b460880130c0a053413d812f032a08bc017801d1d921d440128007026e019a003c26d005e00747648751004a1d543cc87c306f2001c0248fa5008e1ee41518ff91e1d005e2938ed8802700740e48053002e007c0098032803f005c0778053013e065400f85a902c605c40d184e5008601145628009003a03e41bc80551fb21d343eb8c0f16762fc423780f72046112422583ff0cea13140028597107d01560118c0c808b008c00e801f01f2114c0778053013e07244ef82b913de26844bc80410326) (ReplayFast.packedGroup 4 0x33e400a401d80aa006400e809509ca059400a8ee30f0100660ca8006800b09ec00240098006007a003c00300110016000803a8007014c000c02b0002000c2d48039000a03e2000c0030b52010c0198ac500aa01140b2801901f234e43a987f10eaa1e641368bf1074e011c60780750daa2dc423a806122b60c6c00080230a9e030c2f24001800e1b54020805900aa1a5c35384a3090e111c04380c5000204c488f40418cce1caa011c6d5000e0164020872501e60e1c1c9866500d20bbc01180c50c5d011e00c8bf1074e000c2d48033158a01541ff846f00c1011600c80f9000616a40198ac51a721d3402a811317e243ec60740438042010c562801901f2000c69c874d00aa30545f880ed181d006607c8019000616a401c8005800600146084043800616a4019400b99a6002a001cc1300060172020c10b0099004e009804c807f03c40374005800a01ca01ec08d009900ee094804c806b06840264031a22e0132017c085009900b67bd804c8047008c85c402982560132012c023140d00868af804c803f03c40a54019a0aa013200ac00503c100460118c1c801b008c60d400b800a0aea004c0f1013d001e280804c800b013400c800d002a03e4003801d03920ddc00f803b000a00bc014400580120064006801506ee03e412b80e90452)) (q (ReplayFast.packedGroup 2 0x1407c8055181e2e7c2758015012100160138009000e00ac0008003000a003c00b801d006a00c4016916f00fa089401b803f01f22904005808e801b005c07c816f0019007600280171822067c00e80f900aa2dc430280370456057c66a401d9826000e001802b000200bc0108029007a2b1400e80f8802b) (ReplayFast.packedGroup 1 0x2801b0006005c0008025000e0044009800c800f006c00b8165173d001600c80170036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24173 : (runProg 6 (evenMask 217) (s24173,get4 s24173 0) p24173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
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
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h34 h36 h38 h44 h72 h82 h85 h94 h98 h102 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6541 u34 34) u44 44) u98 98) u108 108)
  have u89 := (R (R (R (R Z6542 u34 34) u44 44) u98 98) u108 108)
  have u59 := (R (R (R (R Z6543 u34 34) u44 44) u98 98) u108 108)
  have u123 := (R (R (R (R Z6544 u34 34) u44 44) u98 98) u108 108)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s24173 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3787,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u18 Z896 18),(R Z5111 u120 120),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u37 Z1970 37),(R (R Z7742 u34 34) u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2870⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4022 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1152 21),(R (R Z6864 u44 44) u108 108),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u101 Z2307 101),(R u57 Z3124 57)⟩,⟨⟨(R u91 Z548 91),Z4448,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1403 27),(R (R Z7129 u34 34) u98 98),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2469,Z3277⟩,⟨⟨(R u94 Z709 94),(R (R Z4765 u8 8) u72 72),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1628 u30 30),Z7364,(R Z1628 u30 30),(R Z1628 u30 30)⟩,Z2683,Z3470⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z980 91),(R Z5734 u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z7758 u34 34) u98 98),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4052,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1197 u85 85),(R (R Z6910 u44 44) u108 108),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R Z2353 u38 38),(R Z3182 u30 30)⟩,⟨⟨Z602,Z4548,Z602,Z602⟩,⟨(R u94 Z1483 94),Z7173,(R u94 Z1483 94),(R u94 Z1483 94)⟩,(R u121 Z2525 121),Z3306⟩,⟨⟨Z734,(R (R Z4790 u8 8) u72 72),Z734,Z734⟩,⟨Z1652,(R (R Z7447 u34 34) u98 98),Z1652,Z1652⟩,(R u101 Z2734 101),Z3546⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3874,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨Z1035,(R Z5871 u120 120),Z1035,Z1035⟩,⟨(R u121 Z2102 121),(R (R Z7801 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z441 65),Z4180,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1227 u8 8),(R (R Z6992 u34 34) u98 98),(R Z1227 u8 8),(R Z1227 u8 8)⟩,Z2403,(R u94 Z3204 94)⟩,⟨⟨(R Z642 u5 5),Z4684,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u94 Z1544 94),(R (R Z7253 u34 34) u98 98),(R u94 Z1544 94),(R u94 Z1544 94)⟩,Z2600,Z3339⟩,⟨⟨Z773,(R (R (R Z4809 u8 8) u72 72) u120 120),Z773,Z773⟩,⟨Z1813,(R (R (R (R Z7645 u34 34) u44 44) u98 98) u108 108),Z1813,Z1813⟩,(R (R Z2802 u102 102) u120 120),Z3614⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3988 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1099 21),(R (R Z6819 u34 34) u98 98),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2209,(R (R Z7830 u44 44) u108 108),Z2209,Z2209⟩,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨Z499,Z4328,Z499,Z499⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7020 u44 44) u108 108),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2433,(R Z3259 u123 123)⟩,⟨⟨Z682,(R (R (R Z4741 u8 8) u36 36) u72 72),Z682,Z682⟩,⟨(R u27 Z1571 27),(R (R Z7300 u44 44) u108 108),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2647,Z3390⟩,⟨⟨(R Z801 u8 8),(R (R Z4883 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7672 u44 44) u108 108),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2852,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3811,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u18 (R Z905 u17 17) 18),(R Z5231 u120 120),(R u18 (R Z905 u17 17) 18),(R u18 (R Z905 u17 17) 18)⟩,⟨(R u37 Z1974 37),(R (R Z7746 u34 34) u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2874⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4028 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1163 21),(R (R Z6868 u44 44) u108 108),(R u21 Z1163 21),(R u21 Z1163 21)⟩,(R u101 Z2316 101),(R u121 Z3138 121)⟩,⟨⟨(R u91 Z557 91),Z4464,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1423 91),(R (R Z7134 u34 34) u98 98),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2476,Z3281⟩,⟨⟨(R u94 Z713 94),(R (R Z4769 u8 8) u72 72),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1640,(R (R Z7380 u44 44) u108 108),Z1640,Z1640⟩,Z2693,Z3491⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3841,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u18 Z1001 18),(R (R Z5779 u36 36) u120 120),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R Z7764 u34 34) u98 98),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u121 Z2939 121)⟩,⟨⟨Z346,(R Z4107 u120 120),Z346,Z346⟩,⟨Z1202,(R (R Z6922 u34 34) u98 98),Z1202,Z1202⟩,Z2367,Z3192⟩,⟨⟨Z612,Z4596,Z612,Z612⟩,⟨(R u94 Z1530 94),Z7182,(R u94 Z1530 94),(R u94 Z1530 94)⟩,Z2542,(R Z3314 u120 120)⟩,⟨⟨Z754,(R (R Z4796 u8 8) u72 72),Z754,Z754⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7451 u34 34) u98 98),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2753,Z3564⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1039 u82 82),Z6726,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z2124,(R (R Z7818 u44 44) u108 108),Z2124,Z2124⟩,(R u121 Z2975 121)⟩,⟨⟨Z459,(R Z4240 u120 120),Z459,Z459⟩,⟨Z1238,(R (R Z6996 u34 34) u98 98),Z1238,Z1238⟩,Z2412,Z3231⟩,⟨⟨Z648,(R Z4712 u120 120),Z648,Z648⟩,⟨(R u94 Z1549 94),Z7259,(R u94 Z1549 94),(R u94 Z1549 94)⟩,Z2621,Z3353⟩,⟨⟨Z777,(R (R Z4815 u8 8) u72 72),Z777,Z777⟩,⟨Z1851,(R (R Z7649 u34 34) u98 98),Z1851,Z1851⟩,Z2806,Z3620⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z3994 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u18 Z1107 18),(R (R Z6839 u34 34) u98 98),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R (R Z2220 u108 108) u123 123),Z7851,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z507,(R Z4356 u120 120),Z507,Z507⟩,⟨(R u91 Z1387 91),(R (R Z7043 u34 34) u98 98),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2438,Z3264⟩,⟨⟨(R Z695 u30 30),(R (R Z4748 u8 8) u72 72),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u91 Z1586 91),Z7337,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2654,Z3432⟩,⟨⟨Z809,(R (R Z4888 u8 8) u72 72),Z809,Z809⟩,⟨(R u101 Z1897 101),Z7678,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R Z2856 u120 120),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3818,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z945 27),(R Z5404 u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1988 101),(R (R (R (R Z7750 u34 34) u44 44) u98 98) u108 108),(R u101 Z1988 101),(R u101 Z1988 101)⟩,Z2878⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4035 u8 8) u72 72) u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1181,Z6881,Z1181,Z1181⟩,Z2325,(R u121 Z3149 121)⟩,⟨⟨Z570,Z4520,Z570,Z570⟩,⟨(R u91 Z1427 91),Z7139,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2483 u108 108),Z3291⟩,⟨⟨(R u94 Z717 94),(R (R Z4778 u8 8) u72 72),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 Z1644 94),Z7426,(R u94 Z1644 94),(R u94 Z1644 94)⟩,Z2700,Z3517⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1008,Z5796,Z1008,Z1008⟩,⟨(R (R (R Z2061 u72 72) u102 102) u120 120),(R (R Z7768 u34 34) u98 98),(R (R (R Z2061 u72 72) u102 102) u120 120),(R (R (R Z2061 u72 72) u102 102) u120 120)⟩,Z2946⟩,⟨⟨(R Z350 u72 72),Z4128,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1210,(R (R Z6939 u44 44) u108 108),Z1210,Z1210⟩,(R Z2377 u102 102),Z3196⟩,⟨⟨(R Z616 u108 108),Z4620,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u94 Z1535 94),Z7196,(R u94 Z1535 94),(R u94 Z1535 94)⟩,Z2568,Z3319⟩,⟨⟨Z759,(R (R Z4800 u8 8) u72 72),Z759,Z759⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7469 u44 44) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2768,Z3574⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3884,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1057 21),(R (R Z6754 u34 34) u98 98),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z7822 u44 44) u108 108),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u121 Z2979 121)⟩,⟨⟨Z478,Z4272,Z478,Z478⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z7002 u44 44) u108 108),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,Z2418,Z3240⟩,⟨⟨Z670,Z4728,Z670,Z670⟩,⟨Z1553,(R (R Z7275 u44 44) u108 108),Z1553,Z1553⟩,Z2630,Z3375⟩,⟨⟨Z783,(R (R Z4852 u8 8) u72 72),Z783,Z783⟩,⟨(R (R Z1866 u98 98) u108 108),(R (R Z7660 u44 44) u108 108),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,Z2813,Z3649⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4000 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u94 Z1135 94),(R (R Z6843 u34 34) u98 98),(R u94 Z1135 94),(R u94 Z1135 94)⟩,(R u37 Z2281 37),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z511,Z4368,Z511,Z511⟩,⟨Z1394,(R (R Z7061 u44 44) u108 108),Z1394,Z1394⟩,Z2445,Z3268⟩,⟨⟨Z701,(R (R Z4753 u8 8) u72 72),Z701,Z701⟩,⟨(R u91 Z1596 91),(R (R (R (R Z7355 u34 34) u44 44) u98 98) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2662,Z3443⟩,⟨⟨Z822,(R (R (R Z4898 u8 8) u72 72) u120 120),Z822,Z822⟩,⟨(R u101 Z1902 101),(R (R (R (R Z7734 u34 34) u44 44) u98 98) u108 108),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2862,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3825,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z970 91),Z5541,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1998 101),(R (R Z7754 u34 34) u98 98),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2884⟩,⟨⟨(R Z298 u102 102),(R (R Z4042 u8 8) u72 72),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1193,Z6899,Z1193,Z1193⟩,Z2342,Z3166⟩,⟨⟨(R Z589 u44 44),Z4532,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1446,(R (R Z7153 u44 44) u108 108),Z1446,Z1446⟩,(R Z2487 u108 108),Z3297⟩,⟨⟨Z728,(R (R Z4785 u8 8) u72 72),Z728,Z728⟩,⟨(R u94 Z1648 94),Z7430,(R u94 Z1648 94),(R u94 Z1648 94)⟩,(R u37 (R u21 Z2716 21) 37),Z3524⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3864,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1025,(R Z5849 u120 120),Z1025,Z1025⟩,⟨(R u57 Z2080 57),(R (R Z7779 u44 44) u108 108),(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u1 Z415 1),Z4156,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1219,(R (R Z6975 u44 44) u108 108),Z1219,Z1219⟩,Z2382,(R u94 Z3200 94)⟩,⟨⟨Z628,Z4664,Z628,Z628⟩,⟨(R u94 Z1540 94),(R (R Z7249 u34 34) u98 98),(R u94 Z1540 94),(R u94 Z1540 94)⟩,(R (R Z2591 u82 82) u98 98),Z3326⟩,⟨⟨Z768,(R (R Z4804 u8 8) u72 72),Z768,Z768⟩,⟨(R Z1788 u36 36),(R (R Z7473 u44 44) u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2784,Z3591⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3979 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R (R Z6772 u44 44) u108 108),(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z7826 u44 44) u108 108),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,Z2998⟩,⟨⟨Z492,Z4304,Z492,Z492⟩,⟨(R u94 Z1345 94),(R (R Z7016 u44 44) u108 108),(R u94 Z1345 94),(R u94 Z1345 94)⟩,Z2429,Z3247⟩,⟨⟨Z675,(R (R Z4735 u8 8) u72 72),Z675,Z675⟩,⟨(R u27 Z1560 27),Z7280,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2642 u123 123),Z3382⟩,⟨⟨Z790,(R (R Z4858 u8 8) u72 72),Z790,Z790⟩,⟨(R u37 Z1879 37),(R (R Z7668 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2830,Z3666⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4008 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R Z6847 u34 34) u98 98),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,(R u37 Z2294 37),(R u57 Z3112 57)⟩,⟨⟨(R u27 Z531 27),Z4412,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1399 27),(R (R Z7111 u44 44) u108 108),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2455,Z3273⟩,⟨⟨(R u94 Z705 94),(R (R Z4759 u8 8) u72 72),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1614,(R (R Z7359 u34 34) u98 98),Z1614,Z1614⟩,Z2676,Z3456⟩,⟨⟨(R Z827 u72 72),(R (R Z4902 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u37 Z1960 37),(R (R Z7738 u34 34) u98 98),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2866,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3792,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u18 Z898 18),Z5159,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u37 Z1971 37),(R (R Z7743 u34 34) u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2871⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4023 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1158,(R (R Z6865 u44 44) u108 108),Z1158,Z1158⟩,(R u101 Z2310 101),(R u121 Z3132 121)⟩,⟨⟨(R u91 Z550 91),Z4452,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1404 27),(R (R (R (R Z7130 u34 34) u44 44) u98 98) u108 108),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2470,Z3278⟩,⟨⟨Z710,(R (R Z4766 u8 8) u72 72),Z710,Z710⟩,⟨Z1631,(R (R Z7377 u44 44) u108 108),Z1631,Z1631⟩,Z2687,Z3472⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z985,(R Z5747 u120 120),Z985,Z985⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7759 u34 34) u98 98),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2931 121)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4067,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1198 u85 85),Z6911,(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R Z2354 u38 38),(R Z3184 u30 30)⟩,⟨⟨Z603,Z4550,Z603,Z603⟩,⟨(R (R Z1499 u85 85) u89 89),Z7176,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,(R u121 Z2529 121),Z3309⟩,⟨⟨Z739,(R (R Z4793 u8 8) u72 72),Z739,Z739⟩,⟨Z1657,(R (R Z7448 u34 34) u98 98),Z1657,Z1657⟩,(R u101 Z2738 101),Z3550⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨(R Z1036 u82 82),Z6719,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u121 Z2106 121),(R (R Z7802 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u65 Z443 65),Z4184,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1228,(R (R Z6993 u34 34) u98 98),Z1228,Z1228⟩,Z2404,Z3205⟩,⟨⟨(R Z643 u5 5),Z4688,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u94 Z1545 94),(R (R Z7254 u34 34) u98 98),(R u94 Z1545 94),(R u94 Z1545 94)⟩,Z2613,Z3341⟩,⟨⟨Z774,(R (R Z4810 u8 8) u72 72),Z774,Z774⟩,⟨Z1814,(R (R Z7646 u34 34) u98 98),Z1814,Z1814⟩,(R (R Z2803 u102 102) u120 120),Z3615⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3990 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 (R u18 Z1101 18) 21),Z6820,(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨Z2214,(R (R Z7831 u44 44) u108 108),Z2214,Z2214⟩,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨Z501,Z4344,Z501,Z501⟩,⟨(R u91 Z1379 91),Z7029,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2434,(R Z3260 u123 123)⟩,⟨⟨Z684,(R (R Z4742 u8 8) u72 72),Z684,Z684⟩,⟨(R u91 Z1580 91),Z7301,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2648,Z3403⟩,⟨⟨(R Z803 u8 8),(R (R (R Z4885 u8 8) u72 72) u120 120),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 Z1894 101),Z7673,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R Z2853 u120 120),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3814,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u18 (R Z906 u17 17) 18),Z5320,(R u18 (R Z906 u17 17) 18),(R u18 (R Z906 u17 17) 18)⟩,⟨(R u101 Z1985 101),(R (R Z7747 u34 34) u98 98),(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z2875⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4030 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1164 21),Z6870,(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u101 Z2317 101),(R u121 Z3142 121)⟩,⟨⟨(R u91 Z558 91),Z4468,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1424 91),(R (R Z7135 u34 34) u98 98),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2477,Z3282⟩,⟨⟨(R u94 Z714 94),(R (R Z4770 u8 8) u72 72),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1641,Z7388,Z1641,Z1641⟩,(R Z2694 u120 120),Z3495⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u18 Z1002 18),(R Z5782 u36 36),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R (R Z2058 u102 102) u120 120),(R (R Z7765 u34 34) u98 98),(R (R Z2058 u102 102) u120 120),(R (R Z2058 u102 102) u120 120)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z347 u72 72),(R Z4108 u120 120),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1205,Z6926,Z1205,Z1205⟩,Z2368,(R u94 Z3193 94)⟩,⟨⟨(R Z613 u108 108),Z4604,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u94 Z1531 94),Z7184,(R u94 Z1531 94),(R u94 Z1531 94)⟩,(R u18 Z2548 18),(R Z3315 u120 120)⟩,⟨⟨Z755,(R (R Z4797 u8 8) u72 72),Z755,Z755⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7454 u44 44) u108 108),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2755,Z3566⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1041 u82 82),(R (R Z6738 u34 34) u98 98),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z2136,(R (R Z7819 u44 44) u108 108),Z2136,Z2136⟩,(R u121 Z2976 121)⟩,⟨⟨Z462,Z4242,Z462,Z462⟩,⟨(R Z1248 u72 72),(R (R Z6997 u34 34) u98 98),(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2414,(R Z3233 u59 59)⟩,⟨⟨Z665,(R Z4716 u120 120),Z665,Z665⟩,⟨(R u94 Z1550 94),(R (R Z7265 u44 44) u108 108),(R u94 Z1550 94),(R u94 Z1550 94)⟩,Z2623,Z3359⟩,⟨⟨Z778,(R (R (R Z4822 u8 8) u72 72) u120 120),Z778,Z778⟩,⟨Z1854,(R (R Z7650 u34 34) u98 98),Z1854,Z1854⟩,Z2807,Z3642⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z3995 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u18 Z1108 18),(R (R Z6840 u34 34) u98 98),(R u18 Z1108 18),(R u18 Z1108 18)⟩,(R (R Z2221 u108 108) u123 123),(R Z3100 u123 123)⟩,⟨⟨Z508,Z4360,Z508,Z508⟩,⟨(R u91 Z1388 91),(R (R Z7046 u44 44) u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2439,Z3265⟩,⟨⟨Z698,(R (R Z4749 u8 8) u72 72),Z698,Z698⟩,⟨(R u91 Z1590 91),Z7338,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2656,Z3433⟩,⟨⟨Z813,(R (R (R Z4890 u8 8) u72 72) u120 120),Z813,Z813⟩,⟨(R u101 Z1898 101),Z7680,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z2857 u120 120),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3820,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z954 27),(R Z5468 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1995 101),(R (R (R (R Z7751 u34 34) u44 44) u98 98) u108 108),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2879⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R (R Z4036 u8 8) u72 72) u120 120),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1182,Z6889,Z1182,Z1182⟩,Z2329,(R u121 Z3150 121)⟩,⟨⟨Z576,Z4524,Z576,Z576⟩,⟨(R u91 Z1428 91),Z7140,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z2484 u108 108),Z3293⟩,⟨⟨Z719,(R (R (R Z4780 u8 8) u72 72) u120 120),Z719,Z719⟩,⟨(R u94 Z1645 94),(R (R Z7427 u44 44) u108 108),(R u94 Z1645 94),(R u94 Z1645 94)⟩,(R u37 Z2703 37),Z3519⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3861,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1014,Z5805,Z1014,Z1014⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R Z7769 u44 44) u108 108),(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,(R u57 Z2947 57)⟩,⟨⟨Z352,Z4132,Z352,Z352⟩,⟨Z1212,Z6940,Z1212,Z1212⟩,(R Z2379 u102 102),(R u94 Z3197 94)⟩,⟨⟨(R Z617 u108 108),Z4632,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u94 Z1536 94),(R (R Z7228 u34 34) u98 98),(R u94 Z1536 94),(R u94 Z1536 94)⟩,Z2578,Z3321⟩,⟨⟨Z761,(R (R Z4801 u8 8) u72 72),Z761,Z761⟩,⟨Z1765,(R (R Z7470 u44 44) u108 108),Z1765,Z1765⟩,Z2771,Z3575⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3974 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R (R Z6757 u44 44) u108 108),(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z7823 u44 44) u108 108),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,(R u121 Z2980 121)⟩,⟨⟨Z481,Z4292,Z481,Z481⟩,⟨(R (R Z1252 u72 72) u120 120),Z7004,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,Z2420,Z3241⟩,⟨⟨Z671,Z4732,Z671,Z671⟩,⟨(R u27 Z1554 27),(R (R Z7276 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2632,Z3376⟩,⟨⟨Z784,(R (R (R Z4855 u8 8) u72 72) u120 120),Z784,Z784⟩,⟨(R Z1867 u98 98),Z7663,(R Z1867 u98 98),(R Z1867 u98 98)⟩,Z2815,Z3661⟩⟩,⟨⟨⟨Z183,(R (R Z4002 u8 8) u72 72),Z183,Z183⟩,⟨(R u94 Z1136 94),(R (R Z6844 u34 34) u98 98),(R u94 Z1136 94),(R u94 Z1136 94)⟩,(R u37 Z2284 37),(R u57 Z3106 57)⟩,⟨⟨(R u27 Z515 27),Z4376,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1395 27),(R (R Z7075 u44 44) u108 108),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2449,Z3269⟩,⟨⟨Z702,(R (R Z4755 u8 8) u72 72),Z702,Z702⟩,⟨(R u91 Z1597 91),(R (R Z7356 u34 34) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2665,Z3446⟩,⟨⟨(R Z824 u72 72),(R (R (R Z4899 u8 8) u72 72) u120 120),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 Z1903 101),(R (R Z7735 u34 34) u98 98),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2863,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z971 91),(R Z5546 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1999 101),(R (R Z7755 u34 34) u98 98),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2885⟩,⟨⟨Z300,(R (R Z4044 u8 8) u72 72),Z300,Z300⟩,⟨Z1194,Z6901,Z1194,Z1194⟩,Z2345,Z3172⟩,⟨⟨Z592,Z4536,Z592,Z592⟩,⟨Z1447,(R (R Z7154 u44 44) u108 108),Z1447,Z1447⟩,(R u57 Z2490 57),Z3300⟩,⟨⟨Z729,(R (R Z4786 u8 8) u72 72),Z729,Z729⟩,⟨Z1649,(R (R Z7444 u34 34) u98 98),Z1649,Z1649⟩,(R u37 (R u21 Z2719 21) 37),Z3525⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,(R Z5865 u120 120),Z1032,Z1032⟩,⟨(R u121 Z2093 121),(R (R Z7781 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z429 u25 25),Z4164,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨(R Z1222 u8 8),Z6976,(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2389,Z3201⟩,⟨⟨Z634,Z4668,Z634,Z634⟩,⟨(R u94 Z1541 94),(R (R (R (R Z7250 u34 34) u44 44) u98 98) u108 108),(R u94 Z1541 94),(R u94 Z1541 94)⟩,(R (R Z2592 u82 82) u98 98),Z3327⟩,⟨⟨Z770,(R (R Z4806 u8 8) u72 72),Z770,Z770⟩,⟨Z1799,Z7482,Z1799,Z1799⟩,Z2788,Z3595⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3980 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,(R (R Z6783 u34 34) u98 98),Z1095,Z1095⟩,⟨Z2170,(R (R Z7827 u44 44) u108 108),Z2170,Z2170⟩,Z3052⟩,⟨⟨Z496,Z4308,Z496,Z496⟩,⟨(R u94 Z1352 94),(R (R Z7017 u44 44) u108 108),(R u94 Z1352 94),(R u94 Z1352 94)⟩,Z2430,Z3251⟩,⟨⟨Z676,(R (R Z4736 u8 8) u72 72),Z676,Z676⟩,⟨(R u27 Z1564 27),Z7281,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R Z2644 u123 123),Z3384⟩,⟨⟨Z793,(R (R (R Z4861 u8 8) u36 36) u72 72),Z793,Z793⟩,⟨(R u37 Z1880 37),(R (R Z7669 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2845,Z3670⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (R Z4012 u8 8) u36 36) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1148,(R (R Z6849 u44 44) u108 108),Z1148,Z1148⟩,(R u37 Z2296 37),(R u57 Z3116 57)⟩,⟨⟨(R u91 Z541 91),Z4416,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1400 27),Z7113,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2463,Z3274⟩,⟨⟨Z706,(R (R Z4761 u8 8) u72 72),Z706,Z706⟩,⟨Z1623,(R (R Z7360 u34 34) u98 98),Z1623,Z1623⟩,Z2677,Z3463⟩,⟨⟨(R Z829 u72 72),(R (R Z4903 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u37 Z1961 37),(R (R Z7739 u34 34) u98 98),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2867,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3799,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u18 Z901 18),Z5172,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u37 Z1972 37),(R (R Z7744 u34 34) u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2872⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4024 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1160 21),(R (R Z6866 u44 44) u108 108),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u101 Z2311 101),(R u121 Z3136 121)⟩,⟨⟨(R u91 Z554 91),(R Z4456 u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1421 91),(R (R Z7131 u34 34) u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2471,Z3279⟩,⟨⟨(R u94 Z711 94),(R (R Z4767 u8 8) u72 72),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 Z1635 94),(R (R Z7378 u44 44) u108 108),(R u94 Z1635 94),(R u94 Z1635 94)⟩,Z2688,Z3475⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z989,Z5750,Z989,Z989⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z7761 u34 34) u98 98),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z326 u5 5),Z4080,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1200 u85 85),Z6917,(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2358,Z3186⟩,⟨⟨Z605,Z4552,Z605,Z605⟩,⟨(R u94 Z1528 94),(R (R Z7178 u34 34) u98 98),(R u94 Z1528 94),(R u94 Z1528 94)⟩,(R u121 Z2532 121),(R Z3311 u120 120)⟩,⟨⟨Z747,(R (R Z4794 u8 8) u72 72),Z747,Z747⟩,⟨Z1659,(R (R Z7449 u34 34) u98 98),Z1659,Z1659⟩,(R u101 Z2740 101),Z3551⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1037 u82 82),(R (R Z6721 u34 34) u98 98),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z2112,Z7806,Z2112,Z2112⟩,(R u121 Z2973 121)⟩,⟨⟨(R u65 Z447 65),Z4210,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1229,(R (R (R (R Z6994 u34 34) u44 44) u98 98) u108 108),Z1229,Z1229⟩,Z2406,Z3211⟩,⟨⟨Z645,(R Z4696 u120 120),Z645,Z645⟩,⟨(R u94 Z1546 94),(R (R Z7255 u34 34) u98 98),(R u94 Z1546 94),(R u94 Z1546 94)⟩,(R Z2616 u59 59),Z3351⟩,⟨⟨Z775,(R (R Z4811 u8 8) u72 72),Z775,Z775⟩,⟨Z1817,(R (R Z7647 u34 34) u98 98),Z1817,Z1817⟩,(R Z2804 u102 102),Z3616⟩⟩,⟨⟨⟨Z141,(R (R Z3991 u8 8) u72 72),Z141,Z141⟩,⟨(R u21 (R u18 Z1102 18) 21),(R (R Z6822 u44 44) u108 108),(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7832 u44 44) u108 108),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,Z3089⟩,⟨⟨Z503,Z4348,Z503,Z503⟩,⟨(R u91 Z1380 91),Z7033,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2435,(R Z3262 u123 123)⟩,⟨⟨Z686,(R (R Z4745 u8 8) u72 72),Z686,Z686⟩,⟨(R u91 Z1584 91),(R (R Z7333 u34 34) u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2649,Z3412⟩,⟨⟨Z804,(R (R Z4886 u8 8) u72 72),Z804,Z804⟩,⟨(R u101 Z1895 101),Z7674,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z2854 u120 120),Z3696⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3816,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z936,(R Z5375 u36 36),Z936,Z936⟩,⟨(R u101 Z1986 101),(R (R (R (R Z7748 u34 34) u44 44) u98 98) u108 108),(R u101 Z1986 101),(R u101 Z1986 101)⟩,Z2876⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4032 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1173,Z6875,Z1173,Z1173⟩,(R u101 Z2320 101),(R u121 Z3143 121)⟩,⟨⟨Z560,Z4488,Z560,Z560⟩,⟨(R u91 Z1425 91),(R (R Z7136 u34 34) u98 98),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2481,Z3283⟩,⟨⟨Z715,(R (R Z4771 u8 8) u72 72),Z715,Z715⟩,⟨Z1642,Z7394,Z1642,Z1642⟩,(R Z2698 u120 120),Z3496⟩⟩,⟨⟨⟨Z35,Z3858,Z35,Z35⟩,⟨(R u18 Z1003 18),(R (R Z5783 u36 36) u120 120),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R (R Z2059 u72 72) u102 102),(R (R Z7766 u34 34) u98 98),(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z348 u72 72),Z4116,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1206,Z6934,Z1206,Z1206⟩,Z2371,(R u94 Z3194 94)⟩,⟨⟨(R Z614 u108 108),(R Z4608 u120 120),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u94 Z1533 94),(R (R Z7192 u34 34) u98 98),(R u94 Z1533 94),(R u94 Z1533 94)⟩,(R u18 Z2554 18),(R Z3316 u120 120)⟩,⟨⟨Z757,(R (R Z4798 u8 8) u72 72),Z757,Z757⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7461 u44 44) u108 108),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2764,Z3570⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3882,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1044 21),(R (R Z6741 u44 44) u108 108),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2150,(R (R Z7820 u44 44) u108 108),Z2150,Z2150⟩,(R u121 Z2977 121)⟩,⟨⟨Z471,Z4246,Z471,Z471⟩,⟨(R Z1249 u120 120),(R (R Z6998 u34 34) u98 98),(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2415,(R Z3234 u59 59)⟩,⟨⟨Z666,(R Z4720 u120 120),Z666,Z666⟩,⟨(R u94 Z1551 94),(R (R Z7272 u44 44) u108 108),(R u94 Z1551 94),(R u94 Z1551 94)⟩,Z2626,Z3372⟩,⟨⟨Z780,(R (R Z4831 u8 8) u72 72),Z780,Z780⟩,⟨Z1863,(R (R Z7651 u34 34) u98 98),Z1863,Z1863⟩,Z2808,Z3644⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z3996 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1111,(R (R (R (R Z6841 u34 34) u44 44) u98 98) u108 108),Z1111,Z1111⟩,Z2276,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨Z509,Z4364,Z509,Z509⟩,⟨(R u91 Z1390 91),Z7056,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2443,Z3266⟩,⟨⟨Z699,(R (R Z4750 u8 8) u72 72),Z699,Z699⟩,⟨(R u91 Z1591 91),(R (R Z7353 u34 34) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2658,Z3437⟩,⟨⟨Z816,(R (R Z4891 u8 8) u72 72),Z816,Z816⟩,⟨(R u101 Z1899 101),Z7682,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2860,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z964 91),(R Z5528 u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1996 101),(R (R (R (R Z7752 u34 34) u44 44) u98 98) u108 108),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2880⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4038 u8 8) u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1183,(R (R Z6891 u34 34) u98 98),Z1183,Z1183⟩,Z2335,Z3155⟩,⟨⟨Z582,Z4526,Z582,Z582⟩,⟨(R u91 Z1429 91),(R (R Z7145 u44 44) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2485,Z3294⟩,⟨⟨Z724,(R (R Z4781 u8 8) u72 72),Z724,Z724⟩,⟨(R u94 Z1646 94),Z7428,(R u94 Z1646 94),(R u94 Z1646 94)⟩,(R u37 (R u21 Z2710 21) 37),Z3521⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1021,Z5841,Z1021,Z1021⟩,⟨(R u57 Z2067 57),(R (R Z7776 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2948 57)⟩,⟨⟨Z406,Z4136,Z406,Z406⟩,⟨Z1214,(R (R Z6972 u34 34) u98 98),Z1214,Z1214⟩,(R Z2380 u102 102),Z3198⟩,⟨⟨Z618,(R Z4636 u120 120),Z618,Z618⟩,⟨(R u94 Z1537 94),(R (R Z7231 u44 44) u108 108),(R u94 Z1537 94),(R u94 Z1537 94)⟩,(R Z2588 u98 98),Z3322⟩,⟨⟨Z764,(R (R Z4802 u8 8) u72 72),Z764,Z764⟩,⟨(R Z1786 u36 36),(R (R Z7471 u44 44) u108 108),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R Z2776 u38 38),Z3579⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3976 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z6758,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z7824 u44 44) u108 108),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,(R u121 Z2981 121)⟩,⟨⟨Z486,Z4296,Z486,Z486⟩,⟨(R (R Z1253 u72 72) u120 120),Z7008,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,Z2421,Z3245⟩,⟨⟨Z672,(R (R Z4733 u8 8) u72 72),Z672,Z672⟩,⟨(R u27 Z1558 27),(R (R Z7277 u44 44) u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2639,Z3378⟩,⟨⟨Z787,(R (R Z4856 u8 8) u72 72),Z787,Z787⟩,⟨(R (R Z1868 u98 98) u108 108),Z7665,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,Z2827,Z3663⟩⟩,⟨⟨⟨Z187,(R (R Z4004 u8 8) u72 72),Z187,Z187⟩,⟨Z1137,(R (R Z6845 u34 34) u98 98),Z1137,Z1137⟩,(R u37 Z2285 37),(R u57 Z3110 57)⟩,⟨⟨(R u27 Z518 27),Z4404,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1397 27),(R (R Z7108 u34 34) u98 98),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2450,Z3270⟩,⟨⟨(R u94 Z703 94),(R (R Z4757 u8 8) u72 72),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u91 Z1598 91),(R (R Z7357 u34 34) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2673 u36 36),Z3447⟩,⟨⟨(R Z825 u72 72),(R (R (R Z4900 u8 8) u72 72) u120 120),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R (R u101 Z1904 101) u102 102),(R (R Z7736 u34 34) u98 98),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,Z2864,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z973 91),(R Z5582 u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z2000 101),(R (R Z7756 u34 34) u98 98),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z2915 57)⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4046 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1195 u85 85),Z6902,(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2348,(R Z3180 u30 30)⟩,⟨⟨Z593,(R Z4540 u120 120),Z593,Z593⟩,⟨(R (R Z1470 u25 25) u30 30),(R (R Z7155 u44 44) u108 108),(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,(R u57 Z2499 57),Z3302⟩,⟨⟨Z732,(R (R Z4788 u8 8) u72 72),Z732,Z732⟩,⟨Z1650,(R (R Z7445 u34 34) u98 98),Z1650,Z1650⟩,(R u101 Z2729 101),Z3539⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1033,(R Z5869 u120 120),Z1033,Z1033⟩,⟨(R u121 Z2096 121),(R (R Z7797 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u65 Z434 65),Z4168,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1224 u8 8),Z6977,(R Z1224 u8 8),(R Z1224 u8 8)⟩,Z2394,(R u94 Z3202 94)⟩,⟨⟨Z637,Z4676,Z637,Z637⟩,⟨(R u94 Z1542 94),(R (R Z7251 u34 34) u98 98),(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R (R Z2593 u82 82) u98 98),Z3331⟩,⟨⟨Z771,(R (R Z4807 u8 8) u72 72),Z771,Z771⟩,⟨Z1811,(R (R Z7643 u34 34) u98 98),Z1811,Z1811⟩,Z2797,Z3596⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3982 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 (R u18 Z1096 18) 21),(R (R Z6786 u44 44) u108 108),(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7828 u44 44) u108 108),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R (R Z3073 u44 44) u59 59)⟩,⟨⟨Z497,Z4320,Z497,Z497⟩,⟨(R (R Z1357 u82 82) u89 89),(R (R Z7018 u44 44) u108 108),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,Z2431,Z3257⟩,⟨⟨Z678,(R (R Z4738 u8 8) u72 72),Z678,Z678⟩,⟨(R u27 Z1565 27),Z7287,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R Z2645 u123 123),Z3385⟩,⟨⟨Z796,(R (R (R Z4862 u8 8) u36 36) u72 72),Z796,Z796⟩,⟨(R u37 Z1882 37),(R (R Z7670 u44 44) u108 108),(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2847,Z3689⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4014 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u21 Z1150 21),(R (R Z6856 u44 44) u108 108),(R u21 Z1150 21),(R u21 Z1150 21)⟩,Z2299,(R u57 Z3117 57)⟩,⟨⟨(R u91 Z544 91),Z4420,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1401 27),Z7116,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2464,Z3275⟩,⟨⟨(R u94 Z707 94),(R (R Z4762 u8 8) u72 72),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1626,(R (R Z7361 u34 34) u98 98),Z1626,Z1626⟩,Z2681,Z3465⟩,⟨⟨(R (R (R Z878 u82 82) u85 85) u89 89),(R Z5078 u36 36),(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,⟨(R u37 Z1962 37),(R (R Z7740 u34 34) u98 98),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2868,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3810,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u18 (R Z904 u17 17) 18),Z5181,(R u18 (R Z904 u17 17) 18),(R u18 (R Z904 u17 17) 18)⟩,⟨(R u37 Z1973 37),(R (R Z7745 u34 34) u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2873⟩,⟨⟨Z247,(R (R Z4026 u8 8) u72 72),Z247,Z247⟩,⟨(R u21 Z1162 21),(R (R Z6867 u44 44) u108 108),(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R u101 Z2313 101),(R u121 Z3137 121)⟩,⟨⟨(R u91 Z555 91),Z4460,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1422 91),(R (R Z7132 u34 34) u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2475,Z3280⟩,⟨⟨Z712,(R (R Z4768 u8 8) u72 72),Z712,Z712⟩,⟨(R u94 Z1636 94),(R (R Z7379 u44 44) u108 108),(R u94 Z1636 94),(R u94 Z1636 94)⟩,Z2689,Z3489⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3840,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u18 Z992 18),(R (R Z5775 u36 36) u120 120),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7763 u34 34) u98 98),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2933 121)⟩,⟨⟨Z343,Z4104,Z343,Z343⟩,⟨Z1201,Z6920,Z1201,Z1201⟩,Z2361,(R u94 Z3188 94)⟩,⟨⟨Z608,(R (R Z4576 u36 36) u120 120),Z608,Z608⟩,⟨(R u94 Z1529 94),(R (R Z7181 u44 44) u108 108),(R u94 Z1529 94),(R u94 Z1529 94)⟩,Z2541,(R Z3312 u120 120)⟩,⟨⟨Z752,(R (R (R Z4795 u8 8) u72 72) u120 120),Z752,Z752⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7450 u34 34) u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R Z2748 u85 85),Z3563⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3879,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1038 u82 82),(R (R Z6724 u44 44) u108 108),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z2117,Z7810,Z2117,Z2117⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z455 u89 89),Z4228,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1232,(R (R Z6995 u34 34) u98 98),Z1232,Z1232⟩,Z2411,Z3219⟩,⟨⟨Z647,Z4700,Z647,Z647⟩,⟨(R u94 Z1548 94),(R (R Z7256 u34 34) u98 98),(R u94 Z1548 94),(R u94 Z1548 94)⟩,(R Z2619 u59 59),Z3352⟩,⟨⟨Z776,(R (R Z4812 u8 8) u72 72),Z776,Z776⟩,⟨Z1850,(R (R Z7648 u34 34) u98 98),Z1850,Z1850⟩,(R (R Z2805 u102 102) u120 120),Z3619⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z3992 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1105 21),Z6823,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R Z2219 u108 108) u123 123),Z7835,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,Z3096⟩,⟨⟨Z506,(R Z4355 u120 120),Z506,Z506⟩,⟨(R u91 Z1381 91),Z7036,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2437,(R Z3263 u123 123)⟩,⟨⟨Z689,(R (R (R Z4747 u8 8) u72 72) u120 120),Z689,Z689⟩,⟨(R u91 Z1585 91),(R (R Z7336 u44 44) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2652,Z3415⟩,⟨⟨Z807,(R (R Z4887 u8 8) u72 72),Z807,Z807⟩,⟨(R u101 Z1896 101),Z7676,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2855 u120 120),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z941 27),(R (R Z5378 u36 36) u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1987 101),(R (R (R (R Z7749 u34 34) u44 44) u98 98) u108 108),(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z2877⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R (R Z4034 u8 8) u72 72) u120 120),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1180,Z6876,Z1180,Z1180⟩,(R u101 Z2322 101),(R u121 Z3144 121)⟩,⟨⟨Z565,(R Z4500 u120 120),Z565,Z565⟩,⟨(R u91 Z1426 91),(R (R Z7138 u44 44) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R Z2482 u108 108),Z3284⟩,⟨⟨(R u94 Z716 94),(R (R Z4773 u8 8) u72 72),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 Z1643 94),(R (R Z7424 u34 34) u98 98),(R u94 Z1643 94),(R u94 Z1643 94)⟩,(R Z2699 u120 120),Z3512⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u18 Z1005 18),(R (R Z5784 u36 36) u120 120),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R (R (R Z2060 u72 72) u102 102) u120 120),(R (R Z7767 u34 34) u98 98),(R (R (R Z2060 u72 72) u102 102) u120 120),(R (R (R Z2060 u72 72) u102 102) u120 120)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R Z349 u72 72),Z4122,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1208,(R (R Z6936 u34 34) u98 98),Z1208,Z1208⟩,(R Z2376 u102 102),Z3195⟩,⟨⟨(R Z615 u108 108),Z4616,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u94 Z1534 94),(R (R Z7195 u44 44) u108 108),(R u94 Z1534 94),(R u94 Z1534 94)⟩,(R u18 Z2559 18),Z3317⟩,⟨⟨Z758,(R (R Z4799 u8 8) u72 72),Z758,Z758⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7468 u44 44) u108 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2766,Z3572⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3883,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1051 21),Z6752,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z2162,(R (R Z7821 u44 44) u108 108),Z2162,Z2162⟩,(R u121 Z2978 121)⟩,⟨⟨Z475,Z4256,Z475,Z475⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z6999 u34 34) u98 98),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,Z2416,Z3239⟩,⟨⟨Z669,Z4724,Z669,Z669⟩,⟨(R u94 Z1552 94),(R (R Z7273 u44 44) u108 108),(R u94 Z1552 94),(R u94 Z1552 94)⟩,Z2627,Z3373⟩,⟨⟨Z781,(R (R (R Z4834 u8 8) u72 72) u120 120),Z781,Z781⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R Z7653 u44 44) u108 108),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,Z2811,Z3645⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z3998 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u18 Z1114 18),(R (R Z6842 u34 34) u98 98),(R u18 Z1114 18),(R u18 Z1114 18)⟩,(R u37 Z2278 37),(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z510,Z4367,Z510,Z510⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7058 u34 34) u98 98),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2444,Z3267⟩,⟨⟨(R u94 Z700 94),(R (R Z4752 u8 8) u72 72),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u91 Z1592 91),(R (R Z7354 u34 34) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2660,Z3441⟩,⟨⟨Z819,(R (R Z4897 u8 8) u72 72),Z819,Z819⟩,⟨(R u101 Z1901 101),Z7683,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2861,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z967 91),Z5540,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1997 101),(R (R (R (R Z7753 u34 34) u44 44) u98 98) u108 108),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2881⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z4040 u8 8) u72 72),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1184,Z6896,Z1184,Z1184⟩,Z2341,Z3158⟩,⟨⟨(R Z588 u44 44),Z4528,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1430 91),(R (R Z7152 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2486 u108 108),Z3296⟩,⟨⟨Z726,(R (R Z4784 u8 8) u72 72),Z726,Z726⟩,⟨(R u94 Z1647 94),Z7429,(R u94 Z1647 94),(R u94 Z1647 94)⟩,(R u37 Z2712 37),Z3522⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3863,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1022,(R Z5848 u120 120),Z1022,Z1022⟩,⟨(R u57 Z2076 57),(R (R Z7778 u44 44) u108 108),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u1 Z411 1),Z4140,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1216,Z6973,Z1216,Z1216⟩,(R Z2381 u102 102),(R u94 Z3199 94)⟩,⟨⟨Z621,(R Z4660 u120 120),Z621,Z621⟩,⟨(R u94 Z1539 94),(R (R Z7248 u34 34) u98 98),(R u94 Z1539 94),(R u94 Z1539 94)⟩,(R (R Z2590 u82 82) u98 98),Z3323⟩,⟨⟨Z765,(R (R (R Z4803 u8 8) u36 36) u72 72),Z765,Z765⟩,⟨(R Z1787 u36 36),(R (R Z7472 u44 44) u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z2777 u38 38),Z3589⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3978 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),(R (R Z6769 u34 34) u98 98),(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R Z2168 u98 98),(R (R Z7825 u44 44) u108 108),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u121 Z2982 121)⟩,⟨⟨Z488,(R Z4300 u120 120),Z488,Z488⟩,⟨(R (R Z1330 u25 25) u30 30),(R (R Z7009 u44 44) u108 108),(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,Z2427,Z3246⟩,⟨⟨Z673,(R (R Z4734 u8 8) u72 72),Z673,Z673⟩,⟨(R u27 Z1559 27),Z7279,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2641 u123 123),Z3380⟩,⟨⟨Z789,(R (R Z4857 u8 8) u72 72),Z789,Z789⟩,⟨(R (R Z1870 u98 98) u108 108),(R (R Z7667 u44 44) u108 108),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,Z2829,Z3665⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4006 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u94 Z1141 94),(R (R Z6846 u34 34) u98 98),(R u94 Z1141 94),(R u94 Z1141 94)⟩,(R u37 Z2291 37),(R u57 Z3111 57)⟩,⟨⟨(R u27 Z522 27),(R Z4408 u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1398 27),Z7110,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2451,Z3271⟩,⟨⟨Z704,(R (R (R Z4758 u8 8) u36 36) u72 72),Z704,Z704⟩,⟨Z1606,(R (R Z7358 u34 34) u98 98),Z1606,Z1606⟩,Z2675,Z3449⟩,⟨⟨Z826,(R (R Z4901 u8 8) u72 72),Z826,Z826⟩,⟨(R u37 Z1959 37),(R (R Z7737 u34 34) u98 98),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2865,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z977 91),(R (R Z5713 u36 36) u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2011,(R (R Z7757 u34 34) u98 98),Z2011,Z2011⟩,(R u57 Z2926 57)⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4048 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1196 u85 85),(R (R Z6907 u34 34) u98 98),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R Z2351 u38 38),(R Z3181 u30 30)⟩,⟨⟨Z596,Z4544,Z596,Z596⟩,⟨(R u94 Z1476 94),Z7169,(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R u121 Z2516 121),Z3303⟩,⟨⟨Z733,(R (R (R Z4789 u8 8) u36 36) u72 72),Z733,Z733⟩,⟨Z1651,(R (R (R (R Z7446 u34 34) u44 44) u98 98) u108 108),Z1651,Z1651⟩,(R u101 Z2732 101),Z3545⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1034,(R Z5870 u120 120),Z1034,Z1034⟩,⟨(R u121 Z2100 121),(R (R Z7798 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z437 65),(R Z4176 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1225 u8 8),Z6978,(R Z1225 u8 8),(R Z1225 u8 8)⟩,Z2398,(R u94 Z3203 94)⟩,⟨⟨(R Z640 u5 5),(R Z4680 u120 120),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u94 Z1543 94),(R (R Z7252 u34 34) u98 98),(R u94 Z1543 94),(R u94 Z1543 94)⟩,Z2594,Z3337⟩,⟨⟨Z772,(R (R Z4808 u8 8) u72 72),Z772,Z772⟩,⟨Z1812,(R (R Z7644 u34 34) u98 98),Z1812,Z1812⟩,(R (R Z2800 u102 102) u120 120),Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3986 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1098 21),Z6789,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2207,(R (R Z7829 u44 44) u108 108),Z2207,Z2207⟩,(R Z3074 u59 59)⟩,⟨⟨Z498,Z4327,Z498,Z498⟩,⟨(R u27 Z1371 27),(R (R Z7019 u44 44) u108 108),(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2432,(R Z3258 u123 123)⟩,⟨⟨Z680,(R (R Z4740 u8 8) u72 72),Z680,Z680⟩,⟨(R u27 Z1570 27),(R (R Z7297 u34 34) u98 98),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R Z2646 u123 123),Z3386⟩,⟨⟨(R Z799 u8 8),(R (R (R Z4872 u8 8) u72 72) u120 120),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u37 Z1885 37),(R (R Z7671 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2850,Z3690⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4016 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u21 Z1151 21),(R (R Z6863 u44 44) u108 108),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u101 Z2304 101),(R u57 Z3123 57)⟩,⟨⟨(R u91 Z546 91),Z4428,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1402 27),(R (R Z7128 u34 34) u98 98),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2465,Z3276⟩,⟨⟨Z708,(R (R (R Z4764 u8 8) u72 72) u120 120),Z708,Z708⟩,⟨(R Z1627 u30 30),(R (R Z7363 u44 44) u108 108),(R Z1627 u30 30),(R Z1627 u30 30)⟩,Z2682,Z3469⟩,⟨⟨(R u18 Z894 18),(R Z5098 u120 120),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u37 Z1969 37),(R (R (R (R Z7741 u34 34) u44 44) u98 98) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2869,Z3786⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24173 ok24173)
