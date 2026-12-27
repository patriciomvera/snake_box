import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s38109 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342685) (lf 57349) (lf 57349)) (node (lf 123705863938193) (lf 123158725263432) (lf 123705863938193) (lf 123705863938193)) (node (lf 7822338331541218279556) (lf 13154312260) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9298240007367613317292) (lf 107761669537806) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 122891) (lf 109960827043851) (lf 122891) (lf 122891)) (node (lf 61026184060943) (lf 9298194926834138529820) (lf 61026184060943) (lf 61026184060943)) (node (lf 8043744303020015894674) (lf 122057803939920) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549861) (lf 999883785980477466) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910023) (lf 123158389948460) (lf 1677910023) (lf 1677910023)) (node (lf 1387172460663054386) (lf 139654084690046) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 8389304349) (lf 9127460872) (lf 8389304349) (lf 8389304349)) (node (lf 140204578693311) (lf 130855037943876) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 10805813403) (lf 1144030866671910996) (lf 10805813403) (lf 10805813403)) (node (lf 68723839311901) (lf 1062926485121556492) (lf 68723839311901) (lf 68723839311901)) (node (lf 131407143526599) (lf 8707583855704349605900) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408169) (lf 122054381387856) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1335443) (lf 3506535) (lf 1335443) (lf 1335443)) (node (lf 3154452519) (lf 6641530511643681980440) (lf 3154452519) (lf 3154452519)) (node (lf 1646665) (lf 15972884590) (lf 1646665) (lf 1646665)) (node (lf 140203773452463) (lf 1071934784022216718) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1215988393071165446) (lf 900827138058944536) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 12819226767) (lf 9297996775047603634216) (lf 12819226767) (lf 12819226767)) (node (lf 12618104419007622332438) (lf 5239505895649074839560) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13872528070710259515448) (lf 7231916398394055458848) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1261038683667218440) (lf 954870335466537012) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 2023609) (lf 12013600776) (lf 2023609) (lf 2023609)) (node (lf 140202833862871) (lf 7305793433487435923464) (lf 140202833862871) (lf 140202833862871)) (node (lf 3195139) (lf 15972958318) (lf 3195139) (lf 3195139))) (node (node (lf 52228882882575) (lf 1035953271707844708) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341883) (lf 1062927584633184270) (lf 8523341883) (lf 8523341883)) (node (lf 16711983273) (lf 8707655913298387664908) (lf 16711983273) (lf 16711983273)) (lf 3408183))) (node (node (node (lf 4764803079) (lf 3359091) (lf 4764803079) (lf 4764803079)) (node (lf 1333096278779019272) (lf 1144046256949018648) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1486246157188874250) (lf 999895882286219312) (lf 1486246157188874250) (lf 1486246157188874250)) (node (lf 974947) (lf 1062927585975828494) (lf 974947) (lf 974947))) (node (node (lf 97317584773263) (lf 1135014318951071772) (lf 97317584773263) (lf 97317584773263)) (node (lf 97318524526737) (lf 8486340042399976734772) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430052505) (lf 639585917903945736) (lf 14430052505) (lf 14430052505)) (node (lf 16980598971) (lf 891800692518862880) (lf 16980598971) (lf 16980598971))) (node (node (lf 10805780617) (lf 1116999922454822970) (lf 10805780617) (lf 10805780617)) (node (lf 3825541145) (lf 999897532694511624) (lf 3825541145) (lf 3825541145)) (node (lf 7181492323) (lf 8781650052977196253192) (lf 7181492323) (lf 7181492323)) (node (lf 3244301) (lf 8781713125362212110384) (lf 3244301) (lf 3244301))) (node (node (lf 122608365592731) (lf 711654512695427100) (lf 122608365592731) (lf 122608365592731)) (node (lf 70922862583841) (lf 84670985691162) (lf 70922862583841) (lf 70922862583841)) (node (lf 8255299691) (lf 8781541968785162420236) (lf 8255299691) (lf 8255299691)) (lf 3547567))) (node (node (node (lf 40134926082057) (lf 3359103) (lf 40134926082057) (lf 40134926082057)) (node (lf 128655344124066) (lf 8486313007608072929308) (lf 128655344124066) (lf 128655344124066)) (node (lf 14966972615) (lf 1071964475467087940) (lf 14966972615) (lf 14966972615)) (node (lf 9224480056518695862450) (lf 7305703371390492999706) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1728659) (lf 954870334661230632) (lf 1728659) (lf 1728659)) (node (lf 8855301943827497320616) (lf 131956429357128) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1794139) (lf 8781343808202534502408) (lf 1794139) (lf 1794139)) (node (lf 16980590836) (lf 11811815472) (lf 16980590836) (lf 16980590836))) (node (node (lf 981871590655615122) (lf 123158725681224) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819325083) (lf 16577036300) (lf 12819325083) (lf 12819325083)) (node (lf 15906676933) (lf 6493947545257412608012) (lf 15906676933) (lf 15906676933)) (node (lf 3522841) (lf 107760730112068) (lf 3522841) (lf 3522841))) (node (node (lf 1297071879269629976) (lf 123156577779752) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 106115221553312) (lf 87968916832288) (lf 106115221553312) (lf 106115221553312)) (node (lf 1639378441399517284) (lf 7305604285601620901902) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3211601)))) (node (node (node (node (lf 90119) (lf 3293535) (lf 90119) (lf 90119)) (node (lf 123708011454617) (lf 1144024266179592264) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630279) (lf 655411) (lf 1630279) (lf 1630279)) (node (lf 69826438324271) (lf 129751902421006) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1206988890263601156) (lf 15033983120) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11142328850567662002214) (lf 1008900885134540830) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1531287650685304900) (lf 135805524607056) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16443547829) (lf 8707863086577828479002) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671562903) (lf 1135014320024813612) (lf 10671562903) (lf 10671562903)) (node (lf 466995) (lf 1144052859924365436) (lf 466995) (lf 466995)) (node (lf 1567320846086340636) (lf 9127854088) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 1148555360443547838) (lf 129755660517446) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 87971467575436) (lf 1117010368419266646) (lf 87971467575436) (lf 87971467575436)) (node (lf 95507501207548606221221916) (lf 98415686975500) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16711999717) (lf 9395732492) (lf 16711999717) (lf 16711999717)) (node (lf 3440943) (lf 8781713150650979549278) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1089541) (lf 3178861) (lf 1089541) (lf 1089541)) (node (lf 15503532199) (lf 1008893188150378520) (lf 15503532199) (lf 15503532199)) (node (lf 44535120437257) (lf 2023552) (lf 44535120437257) (lf 44535120437257)) (node (lf 9372026984762365821102) (lf 8781532962685419290638) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 96216999387271) (lf 131954482806808) (lf 96216999387271) (lf 96216999387271)) (node (lf 131404458745999) (lf 7379562415175108132908) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967038151) (lf 630578718649188360) (lf 14967038151) (lf 14967038151)) (node (lf 16712114361) (lf 8707655924293503942688) (lf 16712114361) (lf 16712114361))) (node (node (lf 10268893321) (lf 131954483036212) (lf 10268893321) (lf 10268893321)) (node (lf 1564839) (lf 98415417982984) (lf 1564839) (lf 1564839)) (node (lf 140202699579551) (lf 8781532959386884407304) (lf 140202699579551) (lf 140202699579551)) (node (lf 3416479) (lf 7305793455477668479024) (lf 3416479) (lf 3416479))) (node (node (lf 86441664369572064459407374) (lf 1144039662764933220) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575599) (lf 10335182874) (lf 12953575599) (lf 12953575599)) (node (lf 16711753897) (lf 891789696731414540) (lf 16711753897) (lf 16711753897)) (lf 3522871))) (node (node (node (lf 79187223900077411688054791) (lf 3506547) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 11342766217) (lf 9150296715071022415900) (lf 11342766217) (lf 11342766217)) (node (lf 1925325) (lf 107764152565820) (lf 1925325) (lf 1925325)) (node (lf 2023669) (lf 720660608143589402) (lf 2023669) (lf 2023669))) (node (node (lf 97317584773257) (lf 954870333990141982) (lf 97317584773257) (lf 97317584773257)) (node (lf 106114751783057) (lf 131956429242426) (lf 106114751783057) (lf 106114751783057)) (node (lf 15101239449) (lf 8190993954647226564616) (lf 15101239449) (lf 15101239449)) (node (lf 16846119099) (lf 999887084515360800) (lf 16846119099) (lf 16846119099))) (node (node (lf 32437673631771) (lf 954870336271843392) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622761) (lf 1112519958971924488) (lf 12416622761) (lf 12416622761)) (node (lf 1876069) (lf 78074720927756) (lf 1876069) (lf 1876069)) (node (lf 3162383) (lf 107760730013756) (lf 3162383) (lf 3162383))) (node (node (lf 8191075032088930599054) (lf 864776900026302492) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 70922862567457) (lf 16577200160) (lf 70922862567457) (lf 70922862567457)) (node (lf 16846266603) (lf 1071933684510752780) (lf 16846266603) (lf 16846266603)) (lf 3260741))) (node (node (node (lf 110510650499207) (lf 3211649) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926672416781) (lf 9297996768450533867548) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966972559) (lf 108863664291910) (lf 14966972559) (lf 14966972559)) (node (lf 8121131093) (lf 8781442897289941483546) (lf 8121131093) (lf 8121131093))) (node (node (lf 12147990681) (lf 1035935127954047016) (lf 12147990681) (lf 12147990681)) (node (lf 8855301943827363070096) (lf 1135039060915486792) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 745499) (lf 720650711196762120) (lf 745499) (lf 745499)) (node (lf 2089087) (lf 11812208688) (lf 2089087) (lf 2089087))) (node (node (lf 1286173) (lf 131954818703432) (lf 1286173) (lf 1286173)) (node (lf 35738222026797) (lf 882803942651101196) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892455) (lf 693631313797922828) (lf 1892455) (lf 1892455)) (node (lf 3326235) (lf 1062957272789778500) (lf 3326235) (lf 3326235))) (node (node (lf 106113677910173) (lf 131952939237420) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630403) (lf 1112519960582537248) (lf 1630403) (lf 1630403)) (node (lf 1639378441399468076) (lf 87970459942926) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3342673)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8265006124671624773784) (lf 126458870759526) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12027736542807803314182) (lf 14899634270) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1648386740300103726) (lf 7305703364793423233038) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 112711552868493) (lf 16107307075) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040468655) (lf 8486340030305348829214) (lf 16040468655) (lf 16040468655)) (node (lf 1745093) (lf 135805658841168) (lf 1745093) (lf 1745093)) (node (lf 974951) (lf 10737909792) (lf 974951) (lf 974951))) (node (node (lf 10671546503) (lf 123158389964846) (lf 10671546503) (lf 10671546503)) (node (lf 417831) (lf 806222407751811080) (lf 417831) (lf 417831)) (node (lf 69825364451359) (lf 8191147077034557440008) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023841345) (lf 15838576720) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 52229017165851) (lf 126458871177318) (lf 52229017165851) (lf 52229017165851)) (node (lf 95509714830349899516968988) (lf 12013649934) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16175128777) (lf 122055186694156) (lf 16175128777) (lf 16175128777)) (lf 3211569))) (node (node (node (lf 9463472261) (lf 3342701) (lf 9463472261) (lf 9463472261)) (node (lf 15503581351) (lf 1008908581313396760) (lf 15503581351) (lf 15503581351)) (node (lf 1646791) (lf 891811144321777712) (lf 1646791) (lf 1646791)) (node (lf 132507192107185) (lf 891790800135438350) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 927837190414786694) (lf 878307490923020316) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 35737416622125) (lf 1080981569856520236) (lf 35737416622125) (lf 35737416622125)) (node (lf 9076798001593970114710) (lf 8190984947447971807240) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615723) (lf 1062937480237908000) (lf 8389615723) (lf 8389615723))) (node (node (lf 10268893321) (lf 878307492936286266) (lf 10268893321) (lf 10268893321)) (node (lf 1515577) (lf 891787497708085256) (lf 1515577) (lf 1515577)) (node (lf 9371954918371161129118) (lf 8707754990291166740488) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3383707) (lf 8781532981377116962864) (lf 3383707) (lf 3383707))) (node (node (lf 122606352326807) (lf 1144040762276560998) (lf 122606352326807) (lf 122606352326807)) (node (lf 12819325087) (lf 882803943590625306) (lf 12819325087) (lf 12819325087)) (node (lf 1117019166727536808) (lf 882782498147827724) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3473723))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 828759099802173576) (lf 9297915703657241051164) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1794243) (lf 130849870561340) (lf 1794243) (lf 1794243)) (node (lf 2007219) (lf 107762474844186) (lf 2007219) (lf 2007219))) (node (node (lf 792721505079378056) (lf 131954482855966) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 106114751766673) (lf 1035951072483262528) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101141145) (lf 84671522357256) (lf 15101141145) (lf 15101141145)) (node (lf 8658067565) (lf 8707863089876363362336) (lf 8658067565) (lf 8658067565))) (node (node (lf 85232590957988797898440714) (lf 1035935129564659776) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953526425) (lf 1112467182681440268) (lf 12953526425) (lf 12953526425)) (node (lf 1603345246266892386) (lf 7305550241306580729868) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3293455) (lf 891820483728162884) (lf 3293455) (lf 3293455))) (node (node (lf 1318945) (lf 1026906486611935260) (lf 1318945) (lf 1318945)) (node (lf 96716463925156082222497824) (lf 87964957171744) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1958123) (lf 999876091680899084) (lf 1958123) (lf 1958123)) (lf 3211591))) (node (node (node (lf 110511187435657) (lf 107212988088350) (lf 110511187435657) (lf 110511187435657)) (node (lf 15906218125) (lf 9298023790048298139676) (lf 15906218125) (lf 15906218125)) (node (lf 22549241928) (lf 1062958375723958342) (lf 22549241928) (lf 22549241928)) (node (lf 8389566517) (lf 882790194729222170) (lf 8389566517) (lf 8389566517))) (node (node (lf 14295670941) (lf 1144021519011135528) (lf 14295670941) (lf 14295670941)) (node (lf 417811) (lf 1135030265761988694) (lf 417811) (lf 417811)) (node (lf 14967070931) (lf 8191075019440519381000) (lf 14967070931) (lf 14967070931)) (node (lf 70927023595583) (lf 14898937916) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 33537051025421) (lf 1144024269602144328) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064504349) (lf 76971183071244) (lf 33539064504349) (lf 33539064504349)) (node (lf 13208400242012121219110) (lf 693631317019148300) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490079) (lf 1071965570347958342) (lf 3490079) (lf 3490079))) (node (node (lf 123705863954585) (lf 864790094165835828) (lf 123705863954585) (lf 123705863954585)) (node (lf 55531042054213) (lf 11812134960) (lf 55531042054213) (lf 55531042054213)) (node (lf 132507057627309) (lf 7305631307199385174030) (lf 132507057627309) (lf 132507057627309)) (lf 3424599)))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 131956831551590) (lf 1368227) (lf 1368227)) (node (lf 7896134315035445444742) (lf 15838666860) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132507192058031) (lf 8781442890692871716878) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 918828891648401540) (lf 138551552508028) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 131404458762415) (lf 131956429013022) (lf 131404458762415) (lf 131404458762415)) (node (lf 52232641470535) (lf 1062971565098647603) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023655) (lf 122056528871456) (lf 2023655) (lf 2023655))) (node (node (lf 18143619768329) (lf 1116999921649516590) (lf 18143619768329) (lf 18143619768329)) (node (lf 1515699) (lf 720650710592782344) (lf 1515699) (lf 1515699)) (node (lf 1576329145188302878) (lf 891787497708158984) (lf 1576329145188302878) (lf 1576329145188302878)) (node (lf 1729453183866994752) (lf 130856782774366) (lf 1729453183866994752) (lf 1729453183866994752))) (node (node (lf 52229017165839) (lf 136354475827320) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362592287) (lf 98415820636174) (lf 4362592287) (lf 4362592287)) (node (lf 16712081637) (lf 7231916387398939181068) (lf 16712081637) (lf 16712081637)) (lf 3391797))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663433) (lf 9150485864056349065240) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490495625) (lf 96765009854512) (lf 13490495625) (lf 13490495625)) (node (lf 1007733) (lf 78073916162062) (lf 1007733) (lf 1007733))) (node (node (lf 88520417992845) (lf 1026927927893983260) (lf 88520417992845) (lf 88520417992845)) (node (lf 1369129474381430828) (lf 8486313017503677579310) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15101255881) (lf 5682236760618164142088) (lf 15101255881) (lf 15101255881)) (node (lf 8523833435) (lf 8191237162221244547104) (lf 8523833435) (lf 8523833435))) (node (node (lf 12416393353) (lf 123158390063162) (lf 12416393353) (lf 12416393353)) (node (lf 8120639541) (lf 98415418146824) (lf 8120639541) (lf 8120639541)) (node (lf 15101313184) (lf 1062924286098538504) (lf 15101313184) (lf 15101313184)) (node (lf 3227913) (lf 999895880608383024) (lf 3227913) (lf 3227913))) (node (node (lf 87421577519247) (lf 139654084452478) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325151) (lf 135800021450778) (lf 17114325151) (lf 17114325151)) (node (lf 7449976939) (lf 882782501369053196) (lf 7449976939) (lf 7449976939)) (lf 3309885))) (node (node (node (lf 13355901063) (lf 3187075) (lf 13355901063) (lf 13355901063)) (node (lf 102266259734690) (lf 9297933718055750565916) (lf 102266259734690) (lf 102266259734690)) (node (lf 15906480325) (lf 999906881429028932) (lf 15906480325) (lf 15906480325)) (node (lf 2056403) (lf 129752707727386) (lf 2056403) (lf 2056403))) (node (node (lf 5570256915) (lf 878300894658461736) (lf 5570256915) (lf 5570256915)) (node (lf 132504104607913) (lf 1117024661869101120) (lf 132504104607913) (lf 132504104607913)) (node (lf 1117015867253227672) (lf 7305604282303086018568) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8389500989) (lf 1071944680835235872) (lf 8389500989) (lf 8389500989))) (node (node (lf 120409073885339) (lf 1144021520621748288) (lf 120409073885339) (lf 120409073885339)) (node (lf 1531963) (lf 1112477078286237708) (lf 1531963) (lf 1531963)) (node (lf 15906676963) (lf 8781289767206029213708) (lf 15906676963) (lf 15906676963)) (node (lf 3408153) (lf 891820486949388356) (lf 3408153) (lf 3408153))) (node (node (lf 35736342732825) (lf 864777999537930270) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115624272048) (lf 1112496870838009888) (lf 106115624272048) (lf 106115624272048)) (node (lf 68726792478821) (lf 84671925010446) (lf 68726792478821) (lf 68726792478821)) (lf 3260747))) (node (node (node (lf 7379454317793297612932) (lf 107214061830190) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941189316623) (lf 1117015863360159772) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 108860241657907) (lf 5839167571) (lf 5839167571)) (node (lf 16980582645) (lf 882790197950447642) (lf 16980582645) (lf 16980582645))) (node (node (lf 954862087250788484) (lf 878307491996762156) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1466515) (lf 131956832206950) (lf 1466515) (lf 1466515)) (node (lf 16846119067) (lf 96766150443016) (lf 16846119067) (lf 16846119067)) (node (lf 115457138711704186634616894) (lf 108864805060676) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 2214830093) (lf 1035944475614822484) (lf 2214830093) (lf 2214830093)) (node (lf 68723570860061) (lf 999876089398845452) (lf 68723570860061) (lf 68723570860061)) (node (lf 15504007367) (lf 7231844329804901122060) (lf 15504007367) (lf 15504007367)) (node (lf 3326241) (lf 8781713137456840015942) (lf 3326241) (lf 3326241))) (node (node (lf 88521223381137) (lf 1135009370343440442) (lf 88521223381137) (lf 88521223381137)) (node (lf 11953940559313576148996) (lf 974908) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9298240007368016167084) (lf 8781370833098833657870) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3178845))))) (node (node (node (node (node (lf 90117) (lf 3162463) (lf 90117) (lf 90117)) (node (lf 123708011454621) (lf 1035937875122503752) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412634141899923931268) (lf 16577495108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1957999) (lf 108861181181966) (lf 1957999) (lf 1957999))) (node (node (lf 221195) (lf 109964250185800) (lf 221195) (lf 221195)) (node (lf 61026049777679) (lf 1135039057962696732) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 129749620490291) (lf 1744981) (lf 1744981)) (node (lf 16980549845) (lf 1062934181703188506) (lf 16980549845) (lf 16980549845))) (node (node (lf 5838675991) (lf 1026927928967725100) (lf 5838675991) (lf 5838675991)) (node (lf 1387172460931489842) (lf 1144046262183510118) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 191323345469524) (lf 122054918258696) (lf 191323345469524) (lf 191323345469524)) (node (lf 140203773386943) (lf 13154385988) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88521223397517) (lf 123159665205334) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723570810925) (lf 1062947927746248716) (lf 68723570810925) (lf 68723570810925)) (node (lf 131407143297191) (lf 8781370831999322030092) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457321) (lf 1071986461069115472) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597587) (lf 3539303) (lf 1597587) (lf 1597587)) (node (lf 6912548903) (lf 7084252369413516525592) (lf 6912548903) (lf 6912548903)) (node (lf 44535120453701) (lf 1048627) (lf 44535120453701) (lf 44535120453701)) (node (lf 9372026984762366017742) (lf 882783597659455502) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1215997189164187654) (lf 954870333587488792) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 16040583343) (lf 9298023796645367906344) (lf 16040583343) (lf 16040583343)) (node (lf 12618104422856248573974) (lf 5682227753418909384712) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1693419988264583224) (lf 7305703374689027883040) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10330428900450345598984) (lf 123158390014004) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564851) (lf 9127780360) (lf 1564851) (lf 1564851)) (node (lf 123710025162911) (lf 882780299124572168) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227907) (lf 882802288551755824) (lf 3227907) (lf 3227907))) (node (node (lf 52231030431759) (lf 131956697751652) (lf 52231030431759) (lf 52231030431759)) (node (lf 4228243487) (lf 1062927585371848718) (lf 4228243487) (lf 4228243487)) (node (lf 16712081609) (lf 8781442889593360089100) (lf 16712081609) (lf 16712081609)) (lf 3424567))) (node (node (node (lf 1543626759) (lf 3391859) (lf 1543626759) (lf 1543626759)) (node (lf 10920724719606218145800) (lf 6346391615862070296604) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1695949) (lf 1062946276330856496) (lf 1695949) (lf 1695949)) (node (lf 1007667) (lf 87971265249306) (lf 1007667) (lf 1007667))) (node (node (lf 88520417976457) (lf 878294296917508126) (lf 88520417976457) (lf 88520417976457)) (node (lf 132503030849709) (lf 7379562419573154644020) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711868569) (lf 7231763262812585050120) (lf 16711868569) (lf 16711868569)) (node (lf 17114816747) (lf 8707755003485306273824) (lf 17114816747) (lf 17114816747))) (node (node (lf 12416458905) (lf 1135014320964337722) (lf 12416458905) (lf 12416458905)) (node (lf 8120639529) (lf 1062947927477813256) (lf 8120639529) (lf 8120639529)) (node (lf 15504023779) (lf 999873892657643528) (lf 15504023779) (lf 15504023779)) (node (lf 3260685) (lf 1062946277673500720) (lf 3260685) (lf 3260685))) (node (node (lf 122606218043535) (lf 774704907478728732) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738222010401) (lf 10737836064) (lf 35738222010401) (lf 35738222010401)) (node (lf 13355992209000642732130) (lf 891789700623810572) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3178821))) (node (node (node (lf 9740205143286557491204) (lf 3383707) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1417261) (lf 9150395794262824747036) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 1112519962998456388) (lf 16040714439) (lf 16040714439)) (node (lf 2007157) (lf 792718202181648410) (lf 2007157) (lf 2007157))) (node (node (lf 10403111059) (lf 963877533915988008) (lf 10403111059) (lf 10403111059)) (node (lf 8855234388183685070992) (lf 1135030264822464584) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 778331) (lf 693629117995892744) (lf 778331) (lf 778331)) (node (lf 16980590828) (lf 122057602613296) (lf 16980590828) (lf 16980590828))) (node (node (lf 981886983952629915) (lf 1026930679290298440) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16845856923) (lf 1112485874379390988) (lf 16845856923) (lf 16845856923)) (node (lf 16443547845) (lf 693631312455745548) (lf 16443547845) (lf 16443547845)) (node (lf 3162395) (lf 8781650085962545086532) (lf 3162395) (lf 3162395))) (node (node (lf 1297071879269613592) (lf 131952670801960) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 565315) (lf 135800424103968) (lf 565315) (lf 565315)) (node (lf 1639370194860933164) (lf 693632413309550606) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3244369)))) (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (node (lf 123708011454609) (lf 123159530569812) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630687899719) (lf 1466448) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438291503) (lf 130851414065166) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1206988891270258698) (lf 125357412974692) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11879702695) (lf 6862999530218191224862) (lf 11879702695) (lf 11879702695)) (node (lf 14295916741) (lf 130849266335795) (lf 14295916741) (lf 14295916741)) (node (lf 16443416757) (lf 8781650062872800903194) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268893319) (lf 878307492130979886) (lf 10268893319) (lf 10268893319)) (node (lf 466983) (lf 630578718045208584) (lf 466983) (lf 466983)) (node (lf 191323345420316) (lf 7231916385199915925512) (lf 191323345420316) (lf 191323345420316)) (node (lf 1148553160883421374) (lf 130855172161606) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1302559) (lf 1135024766928781398) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899919687708) (lf 135799082319884) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 15504023753) (lf 107761535320076) (lf 15504023753) (lf 15504023753)) (node (lf 3457327) (lf 1071978765695696990) (lf 3457327) (lf 3457327)))) (node (node (node (lf 872488965) (lf 3195245) (lf 872488965) (lf 872488965)) (node (lf 11745419427) (lf 7379508360984463310872) (lf 11745419427) (lf 11745419427)) (node (lf 13490512069) (lf 96761050193968) (lf 13490512069) (lf 13490512069)) (node (lf 9372026984762097385646) (lf 882783600880680974) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 96217938927759) (lf 1116999920173121560) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959783715618958) (lf 9298023798844391161900) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14967038103) (lf 7231754255613330292744) (lf 14967038103) (lf 14967038103)) (node (lf 2039993) (lf 8781442900588476366880) (lf 2039993) (lf 2039993))) (node (node (lf 1253527) (lf 1116999922052169780) (lf 1253527) (lf 1253527)) (node (lf 1564823) (lf 135798813327368) (lf 1564823) (lf 1564823)) (node (lf 9371954918371161194702) (lf 882780302345797640) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3514795) (lf 882802289357127728) (lf 3514795) (lf 3514795))) (node (node (lf 88521357615247) (lf 131956831969382) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953575583) (lf 12013748250) (lf 12953575583) (lf 12953575583)) (node (lf 1117024664420122824) (lf 1062926485121630220) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3359035))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 12416589993) (lf 6346436651858344083484) (lf 12416589993) (lf 12416589993)) (node (lf 1695939) (lf 108863664209980) (lf 1695939) (lf 1695939)) (node (lf 2056437) (lf 8707583863400931000346) (lf 2056437) (lf 2056437))) (node (node (lf 720655664502898824) (lf 123158389833758) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 132504104607919) (lf 1117015865373425722) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711852233) (lf 8707502788712033533960) (lf 16711852233) (lf 16711852233)) (node (lf 9372081034554964132026) (lf 1062937480238071840) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 50029859676187) (lf 963877535526600768) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416622745) (lf 74775381041160) (lf 12416622745) (lf 12416622745)) (node (lf 59930162520133) (lf 6493893502061884063756) (lf 59930162520133) (lf 59930162520133)) (node (lf 3211535) (lf 1062958370958917692) (lf 3211535) (lf 3211535))) (node (node (lf 8191210140627843104918) (lf 900805697045331996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 70922862534705) (lf 792721498770374688) (lf 70922862534705) (lf 70922862534705)) (node (lf 1941739) (lf 76974404534284) (lf 1941739) (lf 1941739)) (lf 3293509))) (node (node (node (lf 110511187370119) (lf 3309953) (lf 110511187370119) (lf 110511187370119)) (node (lf 59927477723149) (lf 7379562406379015110684) (lf 59927477723149) (lf 59927477723149)) (node (lf 16040714383) (lf 108859637760070) (lf 16040714383) (lf 16040714383)) (node (lf 8121131061) (lf 882790193923850266) (lf 8121131061) (lf 8121131061))) (node (node (lf 14295474329) (lf 131954482937896) (lf 14295474329) (lf 14295474329)) (node (lf 434227) (lf 1144046260170244168) (lf 434227) (lf 434227)) (node (lf 6376087635) (lf 7231844327605877866504) (lf 6376087635) (lf 6376087635)) (node (lf 70927023825007) (lf 13153894460) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 18143888236557) (lf 1117002671837872200) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738222026781) (lf 1112496869495832588) (lf 35738222026781) (lf 35738222026781)) (node (lf 61029808365639) (lf 8191048000041778364428) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391773) (lf 1071964472044535876) (lf 3391773) (lf 3391773))) (node (node (lf 123705863954589) (lf 1135001673762045996) (lf 123705863954589) (lf 123705863954589)) (node (lf 1728707) (lf 98417029152800) (lf 1728707) (lf 1728707)) (node (lf 139104396091621) (lf 6493974567954688507918) (lf 139104396091621) (lf 139104396091621)) (lf 3391829)))) (node (node (node (node (lf 1106053) (lf 3391845) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624773776) (lf 16107962512) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12027736550504384708614) (lf 14899142750) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1648386740300070958) (lf 792711605111881742) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 112711552966797) (lf 16107724944) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318524477583) (lf 9150422816960100646942) (lf 97318524477583) (lf 97318524477583)) (node (lf 2007253) (lf 8590590003) (lf 2007253) (lf 2007253)) (node (lf 974935) (lf 107762877497376) (lf 974935) (lf 974935))) (node (node (lf 14429708439) (lf 1026927929101942830) (lf 14429708439) (lf 14429708439)) (node (lf 417815) (lf 693629112828510216) (lf 417815) (lf 417815)) (node (lf 69825364418591) (lf 8707655911099364409352) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023808577) (lf 15972810832) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 18144022421519) (lf 16107962379) (lf 18144022421519) (lf 18144022421519)) (node (lf 1564735) (lf 9530433550) (lf 1564735) (lf 1564735)) (node (lf 16175128745) (lf 129751768203276) (lf 16175128745) (lf 16175128745)) (lf 3309873))) (node (node (node (lf 1122437) (lf 3162479) (lf 1122437) (lf 1122437)) (node (lf 15503515783) (lf 8486340027006813945880) (lf 15503515783) (lf 15503515783)) (node (lf 13490512009) (lf 891809491229130800) (lf 13490512009) (lf 13490512009)) (node (lf 16175194289) (lf 999877188910710798) (lf 16175194289) (lf 16175194289))) (node (node (lf 927837191354318991) (lf 900827138327379996) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 35737416622121) (lf 1144037462198173740) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101255893) (lf 8707493781512778776584) (lf 15101255893) (lf 15101255893)) (node (lf 8389615707) (lf 1071944679626866720) (lf 8389615707) (lf 8389615707))) (node (node (lf 10805780617) (lf 900827140340645946) (lf 10805780617) (lf 10805780617)) (node (lf 4362543157) (lf 891811141637423112) (lf 4362543157) (lf 4362543157)) (node (lf 9371954918370892693662) (lf 8781541966586139164680) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3424519) (lf 891809488611885104) (lf 3424519) (lf 3424519))) (node (node (lf 105014166282383) (lf 136355549569144) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114325179) (lf 891811142845382682) (lf 17114325179) (lf 17114325179)) (node (lf 1117024664419893416) (lf 8191237151226128269324) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3506491))) (node (node (node (lf 10134610055) (lf 3473785) (lf 10134610055) (lf 10134610055)) (node (lf 12550791341) (lf 7379472334386467536924) (lf 12550791341) (lf 12550791341)) (node (lf 1925315) (lf 891820490371940420) (lf 1925315) (lf 1925315)) (node (lf 2056439) (lf 108861986488346) (lf 2056439) (lf 2056439))) (node (node (lf 792721505079361672) (lf 1116999920575774750) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 132504104607917) (lf 131956429291584) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711950489) (lf 6493947543058389352456) (lf 16711950489) (lf 16711950489)) (node (lf 70926889492541) (lf 8781650066171335786528) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 85232590957989897410068490) (lf 131954483134528) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711688377) (lf 806229005090111500) (lf 16711688377) (lf 16711688377)) (node (lf 1603340847750594628) (lf 639588118269378572) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3326223) (lf 8191246189211708604484) (lf 3326223) (lf 3326223))) (node (node (lf 18144022470681) (lf 131951865495580) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115691323553) (lf 98417028595744) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925347) (lf 8781713105571002810380) (lf 1925347) (lf 1925347)) (lf 3227975))) (node (node (node (lf 6198790635083801870468) (lf 107213659177000) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130304007577741) (lf 9298059818845317169180) (lf 130304007577741) (lf 130304007577741)) (node (lf 22549241928) (lf 1112518863621029958) (lf 22549241928) (lf 22549241928)) (node (lf 7852564565) (lf 8191237158922709663770) (lf 7852564565) (lf 7852564565))) (node (node (lf 810733705035399300) (lf 878297596391964716) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1482931) (lf 9150621006130030886998) (lf 1482931) (lf 1482931)) (node (lf 16846151899) (lf 8707583853505326350344) (lf 16846151899) (lf 16846151899)) (node (lf 69827243663455) (lf 15838576700) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1946378253) (lf 963886881576763476) (lf 1946378253) (lf 1946378253)) (node (lf 68723570860085) (lf 98415686582284) (lf 68723570860085) (lf 68723570860085)) (node (lf 13208400238163494748198) (lf 87970325725196) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3178785) (lf 108860241739846) (lf 3178785) (lf 3178785))) (node (node (lf 106113677910161) (lf 1135006071808557108) (lf 106113677910161) (lf 106113677910161)) (node (lf 55531042021381) (lf 16577331248) (lf 55531042021381) (lf 55531042021381)) (node (lf 139104127590573) (lf 720654011073822734) (lf 139104127590573) (lf 139104127590573)) (lf 3473751)))) (node (node (node (node (lf 1204359) (lf 3408231) (lf 1204359) (lf 1204359)) (node (lf 1859747) (lf 136355549151352) (lf 1859747) (lf 1859747)) (node (lf 8486430125394151096454) (lf 16577822828) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203907735759) (lf 882783596854083598) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 918828892453732493) (lf 139651064135806) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 131403519221903) (lf 1117015863494377502) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232641372183) (lf 1062971565836959838) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023639) (lf 129753110380576) (lf 2023639) (lf 2023639))) (node (node (lf 31338296188937) (lf 1135014320159031342) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564857) (lf 806232303356608520) (lf 1564857) (lf 1564857)) (node (lf 1576329145188270110) (lf 999873890375663624) (lf 1576329145188270110) (lf 1576329145188270110)) (node (lf 1729453183866961984) (lf 14899216478) (lf 1729453183866961984) (lf 1729453183866961984))) (node (node (lf 17044242358287) (lf 138553499082876) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523358271) (lf 135799215980558) (lf 8523358271) (lf 8523358271)) (node (lf 16175112393) (lf 7305703363693911605260) (lf 16175112393) (lf 16175112393)) (lf 3473717))) (node (node (node (lf 1613957) (lf 3309935) (lf 1613957) (lf 1613957)) (node (lf 31339370061833) (lf 131956428963864) (lf 31339370061833) (lf 31339370061833)) (node (lf 13490495625) (lf 135801497845808) (lf 13490495625) (lf 13490495625)) (node (lf 958563) (lf 8707863079980758712334) (lf 958563) (lf 958563))) (node (node (lf 97316511015053) (lf 1035935127148740636) (lf 97316511015053) (lf 97316511015053)) (node (lf 1369129474381430824) (lf 131956429144110) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16711950551) (lf 5903597689503081414664) (lf 16711950551) (lf 16711950551)) (node (lf 17114833147) (lf 8707745996286051516448) (lf 17114833147) (lf 17114833147))) (node (node (lf 1253513) (lf 1026927929907249210) (lf 1253513) (lf 1253513)) (node (lf 4362543145) (lf 74774777298952) (lf 4362543145) (lf 4362543145)) (node (lf 6913040483) (lf 1071931485487497224) (lf 6913040483) (lf 6913040483)) (node (lf 3326217) (lf 1062946276331094064) (lf 3326217) (lf 3326217))) (node (node (lf 122606218076311) (lf 1135043458626453624) (lf 122606218076311) (lf 122606218076311)) (node (lf 9371810785588751483038) (lf 1062947928685772826) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7315742819) (lf 891789697402585100) (lf 7315742819) (lf 7315742819)) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 128654538801314) (lf 1008901984511967260) (lf 128654538801314) (lf 128654538801314)) (node (lf 13758931085) (lf 1112511166905303108) (lf 13758931085) (lf 13758931085)) (node (lf 2056371) (lf 130852219371546) (lf 2056371) (lf 2056371))) (node (node (lf 10109185075051814371347) (lf 878304193193394216) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 132503030800529) (lf 1135039060378615872) (lf 132503030800529) (lf 132503030800529)) (node (lf 1117010369560772760) (lf 693629114774667272) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 114852675792889672658419772) (lf 11811651632) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 102815008776339) (lf 954873085252239432) (lf 102815008776339) (lf 102815008776339)) (node (lf 67624059232283) (lf 9395658764) (lf 67624059232283) (lf 67624059232283)) (node (lf 15369789637) (lf 639588121490604044) (lf 15369789637) (lf 15369789637)) (node (lf 3424537) (lf 999906875724660804) (lf 3424537) (lf 3424537))) (node (node (lf 10625612834976808796184) (lf 123155906691102) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115624272032) (lf 891811143248035872) (lf 106115624272032) (lf 106115624272032)) (node (lf 59930565189677) (lf 6493947546356924235790) (lf 59930565189677) (lf 59930565189677)) (lf 3293515))) (node (node (node (lf 7379454317793767399558) (lf 107214464483380) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 61026184060967) (lf 1135030261869674524) (lf 61026184060967) (lf 61026184060967)) (node (lf 6107603027) (lf 108863664685126) (lf 6107603027) (lf 6107603027)) (node (lf 16712114405) (lf 891797393983979546) (lf 16712114405) (lf 16712114405))) (node (node (lf 954862087519223940) (lf 900827139401121836) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1482805) (lf 1135033564967960678) (lf 1482805) (lf 1482805)) (node (lf 1126021967331868826) (lf 9127297032) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 115457101795695841518534718) (lf 13153992772) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 4093911069) (lf 131955624009812) (lf 4093911069) (lf 4093911069)) (node (lf 35738221977645) (lf 999897532962947084) (lf 35738221977645) (lf 35738221977645)) (node (lf 16040911047) (lf 7305631306099873546252) (lf 16040911047) (lf 16040911047)) (node (lf 3359011) (lf 1062958372301406278) (lf 3359011) (lf 3359011))) (node (node (lf 106113677893785) (lf 131954281414720) (lf 106113677893785) (lf 106113677893785)) (node (lf 11953940565910645915652) (lf 2023484) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8855504637150434525356) (lf 720654014295048206) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3195229))))) (node (node (node (node (node (lf 155653) (lf 3211615) (lf 155653) (lf 155653)) (node (lf 106113677861009) (lf 131954818285640) (lf 106113677861009) (lf 106113677861009)) (node (lf 8412670170696942895236) (lf 13288128563) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438324327) (lf 9530114062) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1155085) (lf 116561319952468) (lf 1155085) (lf 1155085)) (node (lf 61027123585039) (lf 1144046257217454108) (lf 61027123585039) (lf 61027123585039)) (node (lf 5704933445) (lf 129754385449040) (lf 5704933445) (lf 5704933445)) (node (lf 16980549813) (lf 1071941381092147226) (lf 16980549813) (lf 16980549813))) (node (node (lf 2080563207) (lf 131954482970668) (lf 2080563207) (lf 2080563207)) (node (lf 16443187381) (lf 1135043461646352504) (lf 16443187381) (lf 16443187381)) (node (lf 191321063718940) (lf 129751499767816) (lf 191321063718940) (lf 191321063718940)) (node (lf 1148555360443678942) (lf 13288210502) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10537361549) (lf 1026938375871692886) (lf 10537361549) (lf 10537361549)) (node (lf 68723570810909) (lf 1112518859728715788) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076870067985174806694) (lf 720652914783420428) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522857) (lf 129750962896976) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597603) (lf 3359083) (lf 1597603) (lf 1597603)) (node (lf 6912598055) (lf 9150287705672744402968) (lf 6912598055) (lf 6912598055)) (node (lf 40136939708425) (lf 1466496) (lf 40136939708425) (lf 40136939708425)) (node (lf 9372026984762366017710) (lf 8191237152325639897102) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1215997190170861578) (lf 123158389784600) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 16040452239) (lf 131956429094952) (lf 16040452239) (lf 16040452239)) (node (lf 14967038163) (lf 5903588682303826657288) (lf 14967038163) (lf 14967038163)) (node (lf 1693423836756623416) (lf 792721500716531744) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1261038684137005064) (lf 1026927929504596020) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 1466535) (lf 16577003528) (lf 1466535) (lf 1466535)) (node (lf 140202833862815) (lf 8191237149027105013768) (lf 140202833862815) (lf 140202833862815)) (node (lf 3252619) (lf 1062946276330930224) (lf 3252619) (lf 3252619))) (node (node (lf 86441664369572614550798358) (lf 1117018065000661092) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341871) (lf 1112518859862933518) (lf 8523341871) (lf 8523341871)) (node (lf 16712081577) (lf 792710508821479436) (lf 16712081577) (lf 16712081577)) (lf 3473719))) (node (node (node (lf 2617368583) (lf 3424627) (lf 2617368583) (lf 2617368583)) (node (lf 1333096279248805896) (lf 6862900449926877265948) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 1679555) (lf 1062946277069520944) (lf 1679555) (lf 1679555)) (node (lf 811091) (lf 720660606801412122) (lf 811091) (lf 811091))) (node (node (lf 97316510998665) (lf 878296495940796446) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751783081) (lf 9150620987438333214772) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101239497) (lf 7305550239107557474312) (lf 15101239497) (lf 15101239497)) (node (lf 17114816731) (lf 8781541979780278698016) (lf 17114816731) (lf 17114816731))) (node (node (lf 12416393353) (lf 1144021520219095098) (lf 12416393353) (lf 12416393353)) (node (lf 8120639513) (lf 1112518859460280328) (lf 8120639513) (lf 8120639513)) (node (lf 15504007331) (lf 8781713103371979554824) (lf 15504007331) (lf 15504007331)) (node (lf 3293453) (lf 891820483057057852) (lf 3293453) (lf 3293453))) (node (node (lf 122608365592719) (lf 810733704497758236) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738221944865) (lf 12013797408) (lf 35738221944865) (lf 35738221944865)) (node (lf 16040960235) (lf 999876089399083020) (lf 16040960235) (lf 16040960235)) (lf 3195205))) (node (node (node (lf 9740205152082650513412) (lf 3441023) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 33538393350157) (lf 9297969746852769595420) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893165199) (lf 107764153057348) (lf 13893165199) (lf 13893165199)) (node (lf 8389599349) (lf 8191147086930162090010) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161240211) (lf 123158389915688) (lf 14161240211) (lf 14161240211)) (node (lf 8855301943827497320592) (lf 1144037464077221960) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 745555) (lf 87970057289736) (lf 745555) (lf 745555)) (node (lf 139105000128748) (lf 129754184122416) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 981886983818403986) (lf 1035937878545055816) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1126004372998078618) (lf 98415686418444) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 134706081079493) (lf 7231817308207136849932) (lf 134706081079493) (lf 134706081079493)) (node (lf 3195163) (lf 999906878006476868) (lf 3195163) (lf 3195163))) (node (node (lf 88521357631641) (lf 864785696119324716) (lf 88521357631641) (lf 88521357631641)) (node (lf 581699) (lf 1062947929088426016) (lf 581699) (lf 581699)) (node (lf 1639378441399517228) (lf 8707556835206096961550) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3260753)))) (node (node (node (node (lf 548871) (lf 3342687) (lf 548871) (lf 548871)) (node (lf 7084274890716363292816) (lf 131955757809750) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12027736550504451858498) (lf 974928) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1648386740300103782) (lf 9530507278) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 9887652997285959254020) (lf 126456924602470) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12819243183) (lf 1008905283181117470) (lf 12819243183) (lf 12819243183)) (node (lf 1745107) (lf 130853897093200) (lf 1745107) (lf 1745107)) (node (lf 991351) (lf 8781713113267584204826) (lf 991351) (lf 991351))) (node (node (lf 14429659287) (lf 900827139535339566) (lf 14429659287) (lf 14429659287)) (node (lf 466967) (lf 806221308240166920) (lf 466967) (lf 466967)) (node (lf 1826911) (lf 7305703361494888349704) (lf 1826911) (lf 1826911)) (node (lf 9408965512754617893054) (lf 13288603718) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 18144022454295) (lf 1144031966183538774) (lf 18144022454295) (lf 18144022454295)) (node (lf 95509714830349899919622172) (lf 806229005224329230) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15504023721) (lf 108861046964236) (lf 15504023721) (lf 15504023721)) (lf 3522863))) (node (node (node (lf 4630585349) (lf 3260781) (lf 4630585349) (lf 4630585349)) (node (lf 15503515811) (lf 8486313005409049673752) (lf 15503515811) (lf 15503515811)) (node (lf 13490512069) (lf 1112496871911751728) (lf 13490512069) (lf 13490512069)) (node (lf 9372022478413690945710) (lf 8707754993589701623822) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 783713206245908614) (lf 1135014318682636312) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1450033) (lf 1080973873275011116) (lf 1450033) (lf 1450033)) (node (lf 14430036119) (lf 7305541231908302716936) (lf 14430036119) (lf 14430036119)) (node (lf 2056315) (lf 882793492458733600) (lf 2056315) (lf 2056315))) (node (node (lf 88520954929289) (lf 1135014320561684532) (lf 88520954929289) (lf 88520954929289)) (node (lf 2023615) (lf 882803942382665736) (lf 2023615) (lf 2023615)) (node (lf 8265145767599913156766) (lf 891787498379329544) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3547567) (lf 8191237171017337569328) (lf 3547567) (lf 3547567))) (node (node (lf 122606352326811) (lf 1117019164512288870) (lf 122606352326811) (lf 122606352326811)) (node (lf 17114341567) (lf 84666422288410) (lf 17114341567) (lf 17114341567)) (node (lf 1117024664420122792) (lf 1071933684510588940) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3391803))) (node (node (node (lf 10134560903) (lf 3375481) (lf 10134560903) (lf 10134560903)) (node (lf 11879653513) (lf 6862945485923151052828) (lf 11879653513) (lf 11879653513)) (node (lf 1794255) (lf 5369200691) (lf 1794255) (lf 1794255)) (node (lf 2007267) (lf 96767358402586) (lf 2007267) (lf 2007267))) (node (node (lf 792713258540826760) (lf 1026927928028200990) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 132503030849681) (lf 9150620990736868098106) (lf 132503030849681) (lf 132503030849681)) (node (lf 16711852185) (lf 8781289765007005958152) (lf 16711852185) (lf 16711852185)) (node (lf 2072701) (lf 1071944679627030560) (lf 2072701) (lf 2072701))) (node (node (lf 85232590831888008332066826) (lf 123158390112320) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622837) (lf 98415418540040) (lf 16711622837) (lf 16711622837)) (node (lf 64328745918533) (lf 639588116927201292) (lf 64328745918533) (lf 64328745918533)) (node (lf 3244303) (lf 1071965570347876412) (lf 3244303) (lf 3244303))) (node (node (lf 8191210140627843104910) (lf 954848892573876252) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 70922862534689) (lf 792721503333777440) (lf 70922862534689) (lf 70922862534689)) (node (lf 16040943843) (lf 8707863078881247084556) (lf 16040943843) (lf 16040943843)) (lf 3342661))) (node (node (node (lf 110510650499205) (lf 107212585435160) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879686285) (lf 7822284264148849655836) (lf 11879686285) (lf 11879686285)) (node (lf 1071978770998018190) (lf 135802974240838) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389566565) (lf 1071941381091983386) (lf 8389566565) (lf 8389566565))) (node (node (lf 12147957893) (lf 1116999921246863400) (lf 12147957893) (lf 12147957893)) (node (lf 483379) (lf 131956429455444) (lf 483379) (lf 483379)) (node (lf 8255168603) (lf 7305631303900850290696) (lf 8255168603) (lf 8255168603)) (node (lf 70927023726687) (lf 13288128572) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 33537319477275) (lf 1135017065582231563) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723839311931) (lf 891811141905858572) (lf 68723839311931) (lf 68723839311931)) (node (lf 61029808136231) (lf 8707556834106585333772) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359007) (lf 999907975236288582) (lf 3359007) (lf 3359007))) (node (node (lf 88521357598865) (lf 963865987433283630) (lf 88521357598865) (lf 88521357598865)) (node (lf 1859779) (lf 11811577904) (lf 1859779) (lf 1859779)) (node (lf 132507057823917) (lf 720654009731645454) (lf 132507057823917) (lf 132507057823917)) (lf 3359063)))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624741008) (lf 136354475409528) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 127008023060679) (lf 15838576691) (lf 127008023060679) (lf 127008023060679)) (node (lf 140203907735787) (lf 8191147080333092323342) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 774704907479523460) (lf 136349106503691) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 131403519221927) (lf 9297996769550045495326) (lf 131403519221927) (lf 131403519221927)) (node (lf 16443416773) (lf 12013535312) (lf 16443416773) (lf 16443416773)) (node (lf 2040055) (lf 108862389141536) (lf 2040055) (lf 2040055))) (node (node (lf 7895918115861830975622) (lf 1035935128356700206) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 319511) (lf 806229004821676040) (lf 319511) (lf 319511)) (node (lf 1576329145188302934) (lf 8781442887394336833544) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 70926889590849) (lf 1048656) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 52229017165847) (lf 16107962435) (lf 52229017165847) (lf 52229017165847)) (node (lf 4362592315) (lf 16577052686) (lf 4362592315) (lf 4362592315)) (node (lf 16711999689) (lf 130851279847436) (lf 16711999689) (lf 16711999689)) (lf 3326257))) (node (node (node (lf 13221568645) (lf 3211631) (lf 13221568645) (lf 13221568645)) (node (lf 8486285992611741450374) (lf 9298023787849274884120) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512009) (lf 96762392371248) (lf 13490512009) (lf 13490512009)) (node (lf 16175177905) (lf 1062927584633421838) (lf 16175177905) (lf 16175177905))) (node (node (lf 927837191354310790) (lf 954870333855924252) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 35737416605737) (lf 1117024660526923820) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711868629) (lf 8781280757807751200776) (lf 16711868629) (lf 16711868629)) (node (lf 8389615675) (lf 7305793446681575456800) (lf 8389615675) (lf 8389615675))) (node (node (lf 12416458905) (lf 954870335869190202) (lf 12416458905) (lf 12416458905)) (node (lf 3825639465) (lf 1112497968739041288) (lf 3825639465) (lf 3825639465)) (node (lf 9371950412022486253726) (lf 891787501600555016) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3178761) (lf 8707755012281399296048) (lf 3178761) (lf 3178761))) (node (node (lf 122606352326799) (lf 138554572824700) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819226783) (lf 84667764465690) (lf 12819226783) (lf 12819226783)) (node (lf 1117024664285675688) (lf 8707745985290935238668) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3178813))) (node (node (node (lf 11208351879) (lf 3506553) (lf 11208351879) (lf 11208351879)) (node (lf 12550774947) (lf 1008900885000323100) (lf 12550774947) (lf 12550774947)) (node (lf 1925339) (lf 1112497972765573188) (lf 1925339) (lf 1925339)) (node (lf 2023651) (lf 10335420442) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 1135014319085289502) (lf 1204243) (lf 1204243)) (node (lf 132503030833297) (lf 1135030264285593664) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711753881) (lf 693629113432489992) (lf 16711753881) (lf 16711753881)) (node (lf 8658067517) (lf 8781713116566119088160) (lf 8658067517) (lf 8658067517))) (node (node (lf 102815008792731) (lf 1116999922857476160) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416524441) (lf 1112473779751305228) (lf 12416524441) (lf 12416524441)) (node (lf 1603345245797105732) (lf 8190993956846249820172) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3358995) (lf 8707755023276515573828) (lf 3358995) (lf 3358995))) (node (node (lf 35736342749213) (lf 1134992877669023772) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115288670369) (lf 135800423940128) (lf 106115288670369) (lf 106115288670369)) (node (lf 2056427) (lf 1062926486464200716) (lf 2056427) (lf 2056427)) (lf 3162443))) (node (node (node (lf 7379382255801213173892) (lf 107213927612460) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129754184654988) (lf 1008923974744850460) (lf 129754184654988) (lf 129754184654988)) (node (lf 2752593) (lf 1071965574978715718) (lf 2752593) (lf 2752593)) (node (lf 7852564533) (lf 8707745992987516633114) (lf 7852564533) (lf 7852564533))) (node (node (lf 954848893111255172) (lf 878300894926897196) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1532083) (lf 1144046261109768278) (lf 1532083) (lf 1532083)) (node (lf 14967070875) (lf 8781370829800298774536) (lf 14967070875) (lf 14967070875)) (node (lf 69827243532351) (lf 15972810812) (lf 69827243532351) (lf 69827243532351))) (node (node (lf 4093878299) (lf 123159530987604) (lf 4093878299) (lf 4093878299)) (node (lf 33539064438813) (lf 76973800554508) (lf 33539064438813) (lf 33539064438813)) (node (lf 13208400242012120989734) (lf 6493974566855176880140) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3211553) (lf 8707863110767084290118) (lf 3211553) (lf 3211553))) (node (node (lf 123705863954577) (lf 864793392700719162) (lf 123705863954577) (lf 123705863954577)) (node (lf 11953940565910847266882) (lf 491571) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 139104127393965) (lf 8191075022739054264334) (lf 139104127393965) (lf 139104127393965)) (lf 3490135)))) (node (node (node (node (lf 1335431) (lf 3424615) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 138554572406908) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 15972810803) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140203907735727) (lf 891790796243042318) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 918828892453707908) (lf 878296495538143256) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11745419407) (lf 6641611585233067819048) (lf 11745419407) (lf 11745419407)) (node (lf 12618104422856248672326) (lf 1071978769118249054) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2039929) (lf 130852622024736) (lf 2039929) (lf 2039929))) (node (node (lf 1261025489527685128) (lf 878307492533633076) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1515687) (lf 1112477078017802248) (lf 1515687) (lf 1515687)) (node (lf 12913288357382577635358) (lf 1062924286098374664) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 1729453183732744256) (lf 130857722298476) (lf 1729453183732744256) (lf 1729453183732744256))) (node (node (lf 34636696870927) (lf 139653010145347) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341807) (lf 882803942785318926) (lf 4228341807) (lf 4228341807)) (node (lf 16175112361) (lf 792710505600253964) (lf 16175112361) (lf 16175112361)) (lf 3522869))) (node (node (node (lf 1105927) (lf 3342703) (lf 1105927) (lf 1105927)) (node (lf 1333096279248805926) (lf 1117015863091724312) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1646729) (lf 999895880608145456) (lf 1646729) (lf 1646729)) (node (lf 958547) (lf 999877191192526862) (lf 958547) (lf 958547))) (node (node (lf 88520417992841) (lf 131951864545291) (lf 88520417992841) (lf 88520417992841)) (node (lf 1369129474381414440) (lf 1135030263077634094) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 15101255833) (lf 78074452492296) (lf 15101255833) (lf 15101255833)) (node (lf 16980599019) (lf 8781532972581023940640) (lf 16980599019) (lf 16980599019))) (node (node (lf 1515673) (lf 1035935129162006586) (lf 1515673) (lf 1515673)) (node (lf 4362543129) (lf 135798813491208) (lf 4362543129) (lf 4362543129)) (node (lf 7181475939) (lf 74775381278728) (lf 7181475939) (lf 7181475939)) (node (lf 3178765) (lf 8707863098672456384560) (lf 3178765) (lf 3178765))) (node (node (lf 105014032031887) (lf 1144050657881211000) (lf 105014032031887) (lf 105014032031887)) (node (lf 1581121) (lf 1071955127940530202) (lf 1581121) (lf 1581121)) (node (lf 8255283307) (lf 8191246158425383026700) (lf 8255283307) (lf 8255283307)) (lf 3375425))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128655344124076) (lf 9297942725255005323292) (lf 128655344124076) (lf 128655344124076)) (node (lf 15906480269) (lf 1062957276212330564) (lf 15906480269) (lf 15906480269)) (node (lf 1859795) (lf 10335813658) (lf 1859795) (lf 1859795))) (node (node (lf 1237139) (lf 878307491728326696) (lf 1237139) (lf 1237139)) (node (lf 132504104607889) (lf 1144046259633373248) (lf 132504104607889) (lf 132504104607889)) (node (lf 1117015867253129368) (lf 8191047997842755108872) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 139105000128748) (lf 107763951239216) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 120409073901723) (lf 963880284506996808) (lf 120409073901723) (lf 120409073901723)) (node (lf 11585104751533025091634) (lf 12013633548) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 130307497681093) (lf 5903651734897633214476) (lf 130307497681093) (lf 130307497681093)) (node (lf 3473689) (lf 1062957271447371844) (lf 3473689) (lf 3473689))) (node (node (lf 1297054836638056472) (lf 131951999713310) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 106115624206496) (lf 87966299349024) (lf 106115624206496) (lf 106115624206496)) (node (lf 68726792478765) (lf 693632411967373326) (lf 68726792478765) (lf 68726792478765)) (lf 3342667))) (node (node (node (lf 7379454317793767399556) (lf 107214867136570) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 34637904994319) (lf 1144037461124431900) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430150867) (lf 108860242059334) (lf 14430150867) (lf 14430150867)) (node (lf 16712114389) (lf 8707755000186771390490) (lf 16712114389) (lf 16712114389))) (node (node (lf 954862087519273092) (lf 954870334929666092) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 11363716799950966136882) (lf 136355549806712) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8389353557) (lf 107761266884616) (lf 8389353557) (lf 8389353557)) (node (lf 140204578824415) (lf 122058944790596) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 4093878285) (lf 1117009268907638868) (lf 4093878285) (lf 4093878285)) (node (lf 35738221912093) (lf 999876091076919308) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040911015) (lf 720652911562194956) (lf 16040911015) (lf 16040911015)) (node (lf 3391779) (lf 1062971565098647632) (lf 3391779) (lf 3391779))) (node (node (lf 123705863938201) (lf 1135012668878323776) (lf 123705863938201) (lf 123705863938201)) (node (lf 125908377247941) (lf 13153894451) (lf 125908377247941) (lf 125908377247941)) (node (lf 9298240007368015970476) (lf 96766553096206) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3277149))))) (node (node (node (node (node (lf 548869) (lf 3277151) (lf 548869) (lf 548869)) (node (lf 123705863905425) (lf 1135017066924834888) (lf 123705863905425) (lf 123705863905425)) (node (lf 8412670172895966150788) (lf 13289021510) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076833839) (lf 122055320911886) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1206980094170578948) (lf 117660831580246) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11142112670088899641358) (lf 9298275991627431346204) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7852433477) (lf 129750358917200) (lf 7852433477) (lf 7852433477)) (node (lf 16443547861) (lf 84670985928730) (lf 16443547861) (lf 16443547861))) (node (node (lf 5838725143) (lf 1116999921515298860) (lf 5838725143) (lf 5838725143)) (node (lf 134152768102578) (lf 1144050660901109880) (lf 134152768102578) (lf 134152768102578)) (node (lf 191323345469468) (lf 130851011411976) (lf 191323345469468) (lf 191323345469468)) (node (lf 1148555360443678910) (lf 122059079008326) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10805813389) (lf 131955758227542) (lf 10805813389) (lf 10805813389)) (node (lf 68723570745373) (lf 1071955127001006092) (lf 68723570745373) (lf 68723570745373)) (node (lf 16175128805) (lf 96766418878476) (lf 16175128805) (lf 16175128805)) (node (lf 3408175) (lf 130850474541136) (lf 3408175) (lf 3408175)))) (node (node (node (lf 873787397950718084) (lf 3441003) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745435815) (lf 9297861658262689251352) (lf 11745435815) (lf 11745435815)) (node (lf 44535120453641) (lf 1048695) (lf 44535120453641) (lf 44535120453641)) (node (lf 8855513644349823500462) (lf 8707745986390446866446) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9961448981879698046982) (lf 1026927927625547800) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 131403384938639) (lf 1135030262674980904) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134471) (lf 76974940848136) (lf 14430134471) (lf 14430134471)) (node (lf 2040053) (lf 8191147090228696973344) (lf 2040053) (lf 2040053))) (node (node (lf 10805780631) (lf 1035935128759353396) (lf 10805780631) (lf 10805780631)) (node (lf 1466519) (lf 74770817638408) (lf 1466519) (lf 1466519)) (node (lf 140202699579599) (lf 8707745983091911983112) (lf 140202699579599) (lf 140202699579599)) (node (lf 3326211) (lf 1071953475719888944) (lf 3326211) (lf 3326211))) (node (node (lf 86441664369572614550765582) (lf 1135032463510175844) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12953575611) (lf 98415821193230) (lf 12953575611) (lf 12953575611)) (node (lf 16174882985) (lf 882782497342455820) (lf 16174882985) (lf 16174882985)) (lf 3506487))) (node (node (node (lf 4764852231) (lf 3473779) (lf 4764852231) (lf 4764852231)) (node (lf 11879653543) (lf 1008893188418813980) (lf 11879653543) (lf 11879653543)) (node (lf 1794253) (lf 1071953476324278320) (lf 1794253) (lf 1794253)) (node (lf 111830139851395718072385586) (lf 7231844337501482516506) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 97317584773261) (lf 878307491057238046) (lf 97317584773261) (lf 97317584773261)) (node (lf 132503030849705) (lf 9298276004821570879540) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711950549) (lf 639585919246123016) (lf 16711950549) (lf 16711950549)) (node (lf 17114816699) (lf 891800695740088352) (lf 17114816699) (lf 17114816699))) (node (node (lf 1269787) (lf 900827140743299136) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 1071955126732570632) (lf 12953526453) (lf 12953526453)) (node (lf 8634112179769926238370) (lf 1062924287440945160) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326221) (lf 1071964470836232252) (lf 3326221) (lf 3326221))) (node (node (lf 7010483411371519295630) (lf 837755302262030364) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 70922862567473) (lf 10738393120) (lf 70922862567473) (lf 70922862567473)) (node (lf 15906726115) (lf 1062926485121794060) (lf 15906726115) (lf 15906726115)) (lf 3227973))) (node (node (node (lf 84122371432583) (lf 3473791) (lf 84122371432583) (lf 84122371432583)) (node (lf 59927477755949) (lf 1008908581581832220) (lf 59927477755949) (lf 59927477755949)) (node (lf 16040845519) (lf 108857020432435) (lf 16040845519) (lf 16040845519)) (node (lf 8121131109) (lf 8707655920994969059354) (lf 8121131109) (lf 8121131109))) (node (node (lf 12147957907) (lf 1026927928699289640) (lf 12147957907) (lf 12147957907)) (node (lf 8855301943827497287824) (lf 1080989268317077576) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1007707) (lf 6493974564656153624584) (lf 1007707) (lf 1007707)) (node (lf 16980541676) (lf 130853695766576) (lf 16980541676) (lf 16980541676))) (node (node (lf 981886983952621714) (lf 131954817695755) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738222026805) (lf 135799081762828) (lf 35738222026805) (lf 35738222026805)) (node (lf 1099008066820260036) (lf 7305604284502109274124) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3277083) (lf 8781713136357328388164) (lf 3277083) (lf 3277083))) (node (node (lf 88521357631633) (lf 900814493138354220) (lf 88521357631633) (lf 88521357631633)) (node (lf 1614019) (lf 1112518861070893088) (lf 1614019) (lf 1614019)) (node (lf 13429788191944845590572) (lf 8781343811501069385742) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3293521)))) (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (node (lf 8264866511433774596240) (lf 125359359131748) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12027664485213765386246) (lf 2023504) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1648378493627318318) (lf 7231916388498450808846) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 95118293082253) (lf 16107307019) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702671) (lf 8486313008707584557086) (lf 11879702671) (lf 11879702671)) (node (lf 16443416773) (lf 130849870561360) (lf 16443416773) (lf 16443416773)) (node (lf 1040503) (lf 96767761055776) (lf 1040503) (lf 1040503))) (node (node (lf 10671546515) (lf 954870335063883822) (lf 10671546515) (lf 10671546515)) (node (lf 516147) (lf 630578722608611336) (lf 516147) (lf 516147)) (node (lf 52232909938719) (lf 792708306576998408) (lf 52232909938719) (lf 52232909938719)) (node (lf 70927023841401) (lf 14898937936) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 18144022454287) (lf 125359359549540) (lf 18144022454287) (lf 18144022454287)) (node (lf 95509714816837451367415836) (lf 9529876494) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16712081639) (lf 9395896332) (lf 16712081639) (lf 16712081639)) (lf 3178801))) (node (node (node (lf 4630618117) (lf 3309933) (lf 4630618117) (lf 4630618117)) (node (lf 11745419399) (lf 9297969744653746339864) (lf 11745419399) (lf 11745419399)) (node (lf 110514274869385) (lf 891809487940640816) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194349) (lf 8781541969884674048014) (lf 16175194349) (lf 16175194349))) (node (node (lf 927828394321764486) (lf 1144021517937393688) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 26941189365801) (lf 1008923975818592300) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609976533143) (lf 630578719991365640) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523849851) (lf 891800691847692320) (lf 8523849851) (lf 8523849851))) (node (node (lf 10805780631) (lf 1144021519816441908) (lf 10805780631) (lf 10805780631)) (node (lf 9076653869361316282518) (lf 1112496869227397128) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371954918371161194654) (lf 8191246156226359771144) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3358983) (lf 8707746005082144538672) (lf 3358983) (lf 3358983))) (node (node (lf 88521357582479) (lf 1135033563021803622) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819325103) (lf 98416625942554) (lf 12819325103) (lf 12819325103)) (node (lf 1080990369708572840) (lf 7305793435686459179020) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3440955))) (node (node (node (lf 11208302727) (lf 3408249) (lf 11208302727) (lf 11208302727)) (node (lf 12416524425) (lf 9150341751067296202780) (lf 12416524425) (lf 12416524425)) (node (lf 1925327) (lf 135805524607036) (lf 1925327) (lf 1925327)) (node (lf 2007251) (lf 10335256602) (lf 2007251) (lf 2007251))) (node (node (lf 792721505079378060) (lf 1035935127282958366) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 106114751766697) (lf 1080973874617188416) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711950537) (lf 639585922467348488) (lf 16711950537) (lf 16711950537)) (node (lf 70926889607277) (lf 87969520812064) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 85232590957989897477251082) (lf 1026927930309902400) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526441) (lf 806222408020246540) (lf 12953526441) (lf 12953526441)) (node (lf 13134604257418382426180) (lf 7231763265011608305676) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3260687) (lf 1062971565098647612) (lf 3260687) (lf 3260687))) (node (node (lf 8191210140627843072142) (lf 123155772473372) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 70922862469153) (lf 1112485875721568288) (lf 70922862469153) (lf 70922862469153)) (node (lf 16846282987) (lf 8781650055176219508748) (lf 16846282987) (lf 16846282987)) (lf 3162439))) (node (node (node (lf 92919001391241) (lf 107212853870620) (lf 92919001391241) (lf 92919001391241)) (node (lf 15906250925) (lf 9150449837458353291292) (lf 15906250925) (lf 15906250925)) (node (lf 22549241928) (lf 999907980940656710) (lf 22549241928) (lf 22549241928)) (node (lf 8389566549) (lf 7305793443383040573466) (lf 8389566549) (lf 8389566549))) (node (node (lf 14295670937) (lf 1135014319756378152) (lf 14295670937) (lf 14295670937)) (node (lf 417827) (lf 131956429471830) (lf 417827) (lf 417827)) (node (lf 6376087579) (lf 720650712538939400) (lf 6376087579) (lf 6376087579)) (node (lf 70927023726655) (lf 655420) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 2214830107) (lf 1135017070347386952) (lf 2214830107) (lf 2214830107)) (node (lf 33539064504365) (lf 1112497969007476748) (lf 33539064504365) (lf 33539064504365)) (node (lf 13208400242012121219142) (lf 8781343810401557757964) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3440927) (lf 1062958370958999622) (lf 3440927) (lf 3440927))) (node (node (lf 106113677910169) (lf 131953073455150) (lf 106113677910169) (lf 106113677910169)) (node (lf 1613893) (lf 12013928496) (lf 1613893) (lf 1613893)) (node (lf 139104396091565) (lf 7231844330904412749838) (lf 139104396091565) (lf 139104396091565)) (lf 3408215)))) (node (node (node (node (lf 1335429) (lf 3539301) (lf 1335429) (lf 1335429)) (node (lf 1306097771362959395) (lf 138553498665084) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 8486466157489772093634) (lf 15839158380) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 140203907735783) (lf 8707655914397899292686) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 918820095555379332) (lf 136352529252472) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 105015240155279) (lf 1008923974879068190) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761367) (lf 16576938064) (lf 1761367) (lf 1761367)) (node (lf 2089207) (lf 10738073632) (lf 2089207) (lf 2089207))) (node (node (lf 1253401) (lf 131954482987054) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123072213014) (lf 693629117391912968) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1576312102422495262) (lf 882780298319200264) (lf 1576312102422495262) (lf 1576312102422495262)) (node (lf 1729453183866994808) (lf 129757271130206) (lf 1729453183866994808) (lf 1729453183866994808))) (node (node (lf 34636831121423) (lf 16107962563) (lf 34636831121423) (lf 34636831121423)) (node (lf 4362592303) (lf 806241099852414990) (lf 4362592303) (lf 4362592303)) (node (lf 16711999657) (lf 9396289548) (lf 16711999657) (lf 16711999657)) (lf 3375413))) (node (node (node (lf 1155205) (lf 3260783) (lf 1155205) (lf 1155205)) (node (lf 1384489) (lf 1080973871932833816) (lf 1384489) (lf 1384489)) (node (lf 1646789) (lf 98418102501424) (lf 1646789) (lf 1646789)) (node (lf 132507124990128) (lf 1071934784022380558) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 79724190736521) (lf 123158389817372) (lf 79724190736521) (lf 79724190736521)) (node (lf 1369121227842879528) (lf 1135039059036438572) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14430150809) (lf 630578723212591112) (lf 14430150809) (lf 14430150809)) (node (lf 8523833451) (lf 882793493264105504) (lf 8523833451) (lf 8523833451))) (node (node (lf 1319065) (lf 963877535123947578) (lf 1319065) (lf 1319065)) (node (lf 3825639449) (lf 74772159815688) (lf 3825639449) (lf 3825639449)) (node (lf 15101321377) (lf 999873890375827464) (lf 15101321377) (lf 15101321377)) (node (lf 3211529) (lf 8781541988576371720240) (lf 3211529) (lf 3211529))) (node (node (lf 122608365609119) (lf 139654083887115) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325167) (lf 98416626106394) (lf 17114325167) (lf 17114325167)) (node (lf 1925227) (lf 8781532961585907662860) (lf 1925227) (lf 1925227)) (lf 3277117))) (node (node (node (lf 13355835527) (lf 3539321) (lf 13355835527) (lf 13355835527)) (node (lf 12550791331) (lf 1080958479038251036) (lf 12550791331) (lf 12550791331)) (node (lf 1053962173398220994) (lf 107764152664132) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 2056419) (lf 122056126218266) (lf 2056419) (lf 2056419))) (node (node (lf 1812127763) (lf 878296496611885096) (lf 1812127763) (lf 1812127763)) (node (lf 106114751733905) (lf 1144037463540351040) (lf 106114751733905) (lf 106114751733905)) (node (lf 1008923978503880856) (lf 7231817306008113594376) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8389566573) (lf 1062937481580478496) (lf 8389566573) (lf 8389566573))) (node (node (lf 120407194837147) (lf 1135014321366990912) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622825) (lf 806232303625043980) (lf 16711622825) (lf 16711622825)) (node (lf 1603345246266892356) (lf 8707502790911056789516) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3375385) (lf 8781541999571487998020) (lf 3375385) (lf 3375385))) (node (node (lf 35736342749209) (lf 774706006990356510) (lf 35736342749209) (lf 35736342749209)) (node (lf 869299194036617376) (lf 882803943993278496) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1941613) (lf 1071933685718958092) (lf 1941613) (lf 1941613)) (lf 3195211))) (node (node (node (lf 7379454313395251101828) (lf 95667175669771) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1433647) (lf 131956428996636) (lf 1433647) (lf 1433647)) (node (lf 22549241928) (lf 1112519963132674118) (lf 22549241928) (lf 22549241928)) (node (lf 7852433461) (lf 8781532969282489057306) (lf 7852433461) (lf 7852433461))) (node (node (lf 954862087519273106) (lf 878304193461829676) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1466531) (lf 131956697989220) (lf 1466531) (lf 1466531)) (node (lf 14698569883) (lf 720650715760164872) (lf 14698569883) (lf 14698569883)) (node (lf 115457138711704186634747966) (lf 1048636) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 33537319477261) (lf 1026937276360065108) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860077) (lf 135799081926668) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040911075) (lf 720652910220017676) (lf 16040911075) (lf 16040911075)) (node (lf 3277089) (lf 8781650087062056714310) (lf 3277089) (lf 3277089))) (node (node (lf 123708011454623) (lf 131953878761530) (lf 123708011454623) (lf 123708011454623)) (node (lf 11953868501719538221060) (lf 1466428) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9298240007368016167116) (lf 8707583856803861233678) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3539287)))) (node (node (node (node (lf 1597575) (lf 3457383) (lf 1597575) (lf 1597575)) (node (lf 2751782947) (lf 139654084034686) (lf 2751782947) (lf 2751782947)) (node (lf 8486466157489704943750) (lf 15973376110) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140203773485287) (lf 1062927584633257998) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1171471) (lf 878307490654584856) (lf 1171471) (lf 1171471)) (node (lf 16040452263) (lf 8486313014205142695976) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856248672278) (lf 1112519965682810988) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1693423836756623476) (lf 10738466848) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1261038684137005078) (lf 900827139937992756) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1515671) (lf 9127223304) (lf 1515671) (lf 1515671)) (node (lf 123710025195735) (lf 1071931485487333384) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162371) (lf 15838740588) (lf 3162371) (lf 3162371))) (node (node (lf 52228882915343) (lf 139653010710654) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341791) (lf 98415820800014) (lf 4228341791) (lf 4228341791)) (node (lf 16711983305) (lf 8191147079233580695564) (lf 16711983305) (lf 16711983305)) (lf 3359031))) (node (node (node (lf 1006706695) (lf 3482023) (lf 1006706695) (lf 1006706695)) (node (lf 1333091880732508168) (lf 9150620972045170425880) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 876635) (lf 999897535378866224) (lf 876635) (lf 876635)) (node (lf 958515) (lf 8781713106670514438158) (lf 958515) (lf 958515))) (node (node (lf 97316511015049) (lf 1116999920441557020) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751783085) (lf 1008908583192444980) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711868617) (lf 6493893499862860808200) (lf 16711868617) (lf 16711868617)) (node (lf 16980599003) (lf 882793496485330976) (lf 16980599003) (lf 16980599003))) (node (node (lf 101715631349897) (lf 131954483085370) (lf 101715631349897) (lf 101715631349897)) (node (lf 8120705081) (lf 999873890375589896) (lf 8120705081) (lf 8120705081)) (node (lf 6778806307) (lf 8707863076682223829000) (lf 6778806307) (lf 6778806307)) (node (lf 3195149) (lf 8781650074967428808752) (lf 3195149) (lf 3195149))) (node (node (lf 122606218076303) (lf 1144052856904466556) (lf 122606218076303) (lf 122606218076303)) (node (lf 70922862583857) (lf 1112519960179884058) (lf 70922862583857) (lf 70922862583857)) (node (lf 7449960547) (lf 8707754992490189996044) (lf 7449960547) (lf 7449960547)) (lf 3408193))) (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (node (lf 128655344107682) (lf 1008905283046899740) (lf 128655344107682) (lf 128655344107682)) (node (lf 129756131000460) (lf 1112518863486812228) (lf 129756131000460) (lf 129756131000460)) (node (lf 1728691) (lf 7231916395095520575514) (lf 1728691) (lf 1728691))) (node (node (lf 1269907) (lf 900827139132686376) (lf 1269907) (lf 1269907)) (node (lf 7084346957107568115856) (lf 1035951073020133448) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1117015867118911640) (lf 8707556831907562078216) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 139105000128748) (lf 108863462883376) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 837756402579759250) (lf 123158724673547) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 94905178124558541550665754) (lf 9396215820) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443613413) (lf 84671790792716) (lf 16443613413) (lf 16443613413)) (node (lf 3490073) (lf 1071964470836330564) (lf 3490073) (lf 3490073))) (node (node (lf 1297071879269629980) (lf 900812294115098664) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 869299194036617376) (lf 98417028759584) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 68726792429613) (lf 7231817309306648477710) (lf 68726792429613) (lf 68726792429613)) (lf 3178833))) (node (node (node (lf 106507) (lf 107215269789760) (lf 106507) (lf 106507)) (node (lf 61027123601455) (lf 9150611967044938924060) (lf 61027123601455) (lf 61027123601455)) (node (lf 14698602707) (lf 122052099571763) (lf 14698602707) (lf 14698602707)) (node (lf 16712114357) (lf 8781541976481743814682) (lf 16712114357) (lf 16712114357))) (node (node (lf 2080579607) (lf 963877534184423468) (lf 2080579607) (lf 2080579607)) (node (lf 11363716799950966136882) (lf 138554573062268) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6107602973) (lf 108860778528776) (lf 6107602973) (lf 6107602973)) (node (lf 140204578824383) (lf 129755526299716) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10478020867438799962124) (lf 1135023667417153620) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 68723839311917) (lf 1112511163147206668) (lf 68723839311917) (lf 68723839311917)) (node (lf 15503777959) (lf 8191075021639542636556) (lf 15503777959) (lf 15503777959)) (node (lf 3375401) (lf 1071978764487606352) (lf 3375401) (lf 3375401))) (node (node (lf 106113677893777) (lf 963880281084444744) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412670172896167502018) (lf 13154803780) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9298226494919463764140) (lf 9529950222) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3293533))))))
set_option maxRecDepth 524288 in
private def p38109 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44862da85b30a86161288bc4f5037e445a88fce451aee05bc6b14e4582f205cc722511d8e6e1cfe42d873ea2370f3c36889fc9e931b447a4511984c23e6617a8f988ffb1ff441c87c8a22f058400d80aea22b05f40ba8d6aa2271b1438451118db21792887cfd505714436150832ea217012c019807286cb0bd41d883649abb05ec6ae5109854a3e5a6aec17d02ea3572479c8d711f20acc479510785ea0d92882c3c50571440e2ea8660a1b7061c86d481d90a22072880c5d104b91e563dd8794a1ff11f433048439086191a555caab14e143f601b818501be03ea87dc01b02cd43e615285d121b920ae1e38ece8ee3203c3b847919056216c3c850f78a0a43d685f87e0a14b06fc85250f39056216c3f050f184ee0ae2877c117042943b63a1877703c51fc642887f0a1d70fb42e98456a1d317542e98660a1cf012c05b80b0a1cb0a9485e50e3809600c405b8076a1c31fa43bcc7bb0ef117362e785cd0cc1437e1e281dea1bb098400e80b4a1b704dc107501787ce00d421c84028fd7405c3f550d989e6173c22b50d7822e03d286ac4f502c5434e10d8260a1a31c0c29850cf87da1982866c183012e111c0b050cb803a429a864c45504c1431e2418508a18b13d40b347b790721eda3a3c7bb0e8d430e08b80628eef20e43bb47918f220ae2860c5d104ea097285fc85b0ff542f62e88628a1771744130802508ad42e615280b2a16f3f3c28350b58ba2115a859c0b3216302d4857c04b01a542b602580b7015d42ae0bd8506a153012c05e80aea14f174413050a581be428e27a816095572aac04789fca14300ac044509f8f261f9a84ec69b0d2e14d284dc69b0d2e14aa84cc1c5076e02d284bc0c1212b0a6c0585079836a41e2849c4370d56137c1fe85aaa12300ac032476790721d9a847c03500f14236028842f0835422e83e8088a113124407a4fa38db23e8a843c137210b124406f803b01e93e8e135817d0bca3e8c04550838bca20bc3ff5081888a41fe17c82f7004d41f67d185e4a0f715ec216841aa0f30a9405a5077854a02c23c9c80b0f25411e0179046a0eb117404e5073a0e209241975071849e04e403c506f835e06cc1974f8d84463e32417c80b105d14ce22d809c8a5f14cc226852ea0db113c22a852ca0d7186c30a8456a01f1a5c1d9900e8e131a5c3845069806a10e420247498e92216439a47dd8fba1102833c7c50fc14196017906381124186238905f8e8e1eec3f4505d875a0f6239cc84b0e71416e42d882aa0b3169426e435f85da05241af505785da0d7a82ac31f0636071a430c86310c1414e277819f0299414619583dea09f080c1ee504d83fe0f72825d04501111f1642d87c4a0931d8c39e5047810e0fdc822c7470f761f32821c80310b21f7a820c6911f191eae09d80748f33218c3d547298e521e6417f45598ab2198281fc10708f212820e6c1cd05fd40f634b85210e120cac258503b828201d23cec2ed073e0524346834501fe1e7281cc4a90a590bf6346833905f940de09b80f2a06b1964370502d876e189a7edc34f075a0b641ec47ed8d1a19a47cf86a3205a1fb27d8c23d062e3ec43bf479d834a0c5c7ed876e8e5b1cb43ce42ff85d60bfa819c6970d761c12818c85d0fd540be81381208f3f0c5c351879f205b218c426502586861a348124783907e1e0a815c5ef0dc540a634086e0a04f1cac42a502584861a8c811c783107e214a810c343203f1a34175866b05fb1a8c17e81cda022213a0e4c1c90656073280ec85b0ee9406e1d683de8eb721443ad50198fe6207e41f881ea02f21743ac48418eae047a398c7311082191a80acfed0ead404e3ac901190ba1e62807c6c70e114036398879f062d20664318818a017047c804c3171f621d5a803c65b065d40161a0824302461e0c41f875ca0071aec33047bd8f7a0f42800c697076e1c24385865b052a0cba7ffc14100f13ff62118b328ebf1aec370472b8e561d7a7fdcd01084633f27fcc2f50d2e1b1c330430785e60c1a7fbc13b00f13fd635a835d85da0d727f9c43d00f13fc67f782409a43102c6904fef9032218c3bf4fed90c61fb2582c6bb0e0d1b9e6578cab084632b2371c6e70c961b8a1f0c3171f621ef21eec3e106360f7256ccad9160a1c445834feb835a3fa606f81609fcf00e404b4fe5875a1c227f1c1871fc300dc04b4fdf895210623e3c84b0f8d3f7619483d889471a4c2514f9580723e527edc8510f45106e1f4841a9fb300e422d80988f1720fc3c54fd7856e3f5639f885b0f213e6e05780b100ee01d408983b506aa3e6a7e9c2910c4d1c9604487410e4a1f1c1fc4fd18e863f3e41c87fc9f9b171422b4fcb84e217ea7e4c13301e53f1e27886609f8b011c7e1c2811f7d3f0627a8456811301fc0444fbf8102028a7dec28f01613eee00e80171f73093403b4fb786a20f7a7dac49f0c8e1fbc7d9c85d10851f3e42c87ce9f63218c3cf4faf804a00742bd841a9f5b011c0514fab87721aec7ce4fa98e7a3e9e42c8748825b04b4197476390b21d8a7d2c76510b61d2a7d1c82f10161d127d0c39505da0da41ae4f9f88f2127a7cec6970a4a1c227cdc69904520cba7ccc3b30d8e0d927cbc46b01693e5622d84028c431a5c3108f93846216127c8c33305d60dec17e42478496091c1974f8f8d221a4c5794f8d8a7615c234fc68d0d3d) (ReplayFast.packedGroup 6 0x48560cf80a0a427117401880c3242309c404c520f88d642b27c6c4631f194836137824d0c6a0b8a905c5cb04de477a8eec03523b9482639f808aa40f1b342fb470d87661b1c38645598abe15623d3c55110261e9a902c443089e17ea901c277056d48062b091ff89220ffa8fec0af00a60cba8fdd1070d8247e631a85fca3ef171431785faa3eb11a429851f38916123c330415189d2054209fc4e30a0904b609f812ca3e31f348f7c747010d47b6210903aa3d71f3c20851e9875e441a8f3c035092246e28f2c7d123c71cfc04351e18d061b828efc4590c6a15842fd51dd885e014403a49eb8dc627aa8edc6c906c904460878111004d47667d380a08ecf1d9c3a780a0a3af08dc15b51d58da217a28e9c0c704da473400b8094a3a3006c03a51cf81863f8a8e6c26d2269472e807862ca39315ec20b51c7885a3e528e2c2fb21f9470e20184012383122c343855b0cc13f062338fc0a37f3efc3a88793056d46f62488400a37709dc7df51b9887210028dbc051004d46d636885e4a36712a420b50ef877a43ba8d8c443012d46be21283f6a357031c8d551ad84da02527f3c45b1fcd46ae1368fd8a353061c04a51a7807e3f0a8d2c1730115468e1488628a34310f426f519f9016206a8cec1811fd1466e316852f233315a424b841290b7138c42d5197889a0a3c059519589c61f728c9c46500ae09dc05a519189d2053a8c7c57d0c4d463624180f4a31717948c4c43f0a0d461e0c09070a30b005c12d518383421ea28c0c5771ff145fe21b83fea2fb20ec307517b89c61e8a432c75510c945e63458306a2ef138c3be51758ec613a40a8800f0ef945ce21d807aa2a30f4c8a851718056021a8b7c24705cd45b6231916b8af6189a8b4c03f0141450e13490a0a22f0a6c0594127824e04d419750f988c61062872c0c1053611ac05950d1807e3efa83dc44f04b541ce2328057016941c606f80f4a0a715f411a483d906a20f439f8753208f02240008fbea07f067c4198fdf801602827cfc5b9050218427cdc43108353e362bd841a90d7015c3e0486388ca015c057485d807e1cf47d38fbe90b70f943be485988d643e2428c02b2285212e01990729093012c7cd484780fe411a392c02f0e491e760e9879c85fb19ac17e4845806641c2421c46721a120fe349903e9067020c82948278d223e32412c4611fbd15ce34885728aeb1a442ba456f8d2215ba2b8c6910ae10fde1f183f687f70f8c1fd43f587c60fd21fcc3e307f11276349849c893f1a4c24f48158d263e7a352c68d0d491a8634686a08d471a3435144a18d26128237cc68f0df11bee34786fa8def1a3c37b441387ca104a0a9c08302a505460418150829f020c0a7440d87ca1032208c3e508210536041814c814b0204052430385d60c0a180c2eb0601029e04080a681430204050440f87ca103a043c07f010d022e03f808a811b01fc046480f88d643923eac469222d1f06231907a8f1b1f043c647858f821e123b0c7c10ec11eee42887d48eab21443aa472190a21c82393c7bb0e4d1da63dd87688ea71eec3a947a390b61e8a008c85b00211fd640787f4902720fc40a480b90ba210a397c85d0e5d200e42e88128f5b21743d6476b90ba1daa2e1c8630b85085e431821681b7218c06d404990c601223b6c8630ed91f6e405886a8f73202c3dc472390961c8a3e9c84b0fa51df642c877c8e3f216438f47d990b220ca3ebc8591005191e42486468fab211432347a7908e191a2e1c8250b851e9641385c288831f6422047a38fae11023d0c7db08811df63ea8440862f1e9c18b477b8f4a0c5a3aac7a3062d1cce3d08316842f1dec10b472f8efa085a06dc75501b5012639780488e431ccc02440118e420042393c72700211c8e39180108e3f1c7c0084fad81023eb28b3c035080541a61f39068960b1a5c5824fe58d2e3f9220fc3e9083d105e1f484168e0b1a5c382470d8d2e1c32383c6970e0d12061f5848088030f9c200470b8d2e1c2a7c9c6991f25161634c85849f2319d47c8441d87d2107220cc3e90831151e1f6854687ff0f9c1ff440787ce101a202c3e70809100e1f384029f5f118c7d744b18d3612c2897c46b225d3e3e3468f8e9f2b0f9c7ca51658182458e02b84651f7920e63088519106f20dc403c839100d0956010825502c945862bc8660a2bf118c22b5137819210cc89b503988c240e28aec293065d20ee405883aa2b7156c2b18660a2b31bb4308515788d6455614d8626a12b11ac84a515384ee183a8a0c133228145461ea9144a29f03248a6c43d226d028e023808107ca1cdc3a587d100c6019405080a3081e040c1d182212285452e360825ea28b01348a2514987a60a6417351478ad216ba89ec07f22794516027832ea283450407a5143a122018c1a08fb08f130c5c3d188510f120a228a0c01b00e53fbe7f7823ca27f00c404b513b884600bc89d8472a27b00ac89e473b8f761cea89ed13922771f8439f8086a273109c2395137828201f6126807b80f6004c03e51358ba20a4412d51338db2141a898c04121213ece18b86471f661e82897c055054e02c2896c3d722570d1c1a880f2a2530d24079512783720cba892c43d00e9270e0c489c2a247093c19747a9862e1f043d4476590b61d92724c17502f63922869c5d321a540761978055053a02d23fdd01d0ff5)) (q (ReplayFast.packedGroup 6 0x2329ddc047081d212601a842f10914ee613893b78b96097a9dac76910014ece1fb87fd0a094ec622e8fe0a75f417c23a53ad805600fc86880a12122018c1d180ff055e088442853ab800202829d4c5d90a0d4e9e020840e833b00b41f184e901061f843ef87e30f8a1e8c7d3873907ee16ec2de80a100c6019424384851016066c0ce834104421cca9d2c173274700bc04351b1806246c487352e188ba4b829d0c46b21cd404e180901302411a7e11182408c03199c34f45f98bf21124300463d82060cdc08f87570eb23fb4808849f0c7a0bfa115c02720fe08ac19746bd8d7a1afc22b539f80764a6e215929a8def0e9437b539d855206cc059539b886a01447c65399884611c29cbc6bb0db94e5633586a2a20f0e9c883539384060f6a9c8c05708ca02c29c7c051083212f403a538d876e1874582538b8d0a1b04883831b060d4e2630b870aa70f05541b2538588de410c28a538388e64d147df53818b8a17f29bfc6bb0e114df627185068fbb02040cf84ef0fba0282950c7410e7e1f1c95083f8a6f7000404353798c6211ac3135377a10e393a9bad33b22714dce0bc9339a67211da9b8c5b70d9a17f29b7c77d10521792322c81d0fe215c4322849ea6db113c836852b07721c1a950c0410e6e1f44031806508220d04950536b8e72435a97ec04109c64bf29b4c7830f354b8e9718fe8a6cf14ec08d8781847a1e042a85365818206d410a52218c6648829b1c4550bf51e064018780a6c305a4283535f89ea4d760c28fe8a6b741849acc02b26af05e40435355a67a11c29a9c4ab0229110622093519f9e140a7f5c1811fd54d3e34a85ac8e471c8c3a0534d8ac247da9a5c469036a02ba9a4d1d90fbd4d1e0c79341a68211c29a2c7530fd14d0e3be87dea6831f7c7d39168a67f063c050533d8e761fa299dc7d30fc54ce682f8086a66f1f9c239533589d21e8a872c1b521c94cce3f1846ea3eb06d48fa478f9f4e1e3a998c19901494cbe2bf832ea65b3e9c981532b803601e2994c4f5039d4c9e22d91e6a64b1f141fb53238b8a18a23eec7530fb94c863448306a46f174491b517d827a03d23d0d17d0f41076e0c581daa63f161c2fe531da46a145a892c13b22494c6e36685fea6331b048835317822e03e298ac561086e3e52989c45d24214c468918072a61702ec136930aa61f070c057530d803603e2985c28f013202c4224801d04b54b5e27992d6a61300dc22d92f8a60f13cc22b5305839e0c7c0849178a607011c0505301895a106286bc02d07ee435c03152fd89ce13940168425081e018c08192fca1af120c86b52ff8f320d7297ec3f707f2103c20884870a763ed297dc43d00f54b2e0c292caa5f310dc8de52cd89224b32856d0ad076a439a97bc517092e106297ac28101494bce2198848a5df4bbc1fb484988ca014420d884908314bc602883e908662092962c03125894bbe3fe813ea5db1b4428552eb88623e32974c05725cf0fa4218882487671b1c1d98706a5cb059c9478534a5c70ec40b252e1818a4b7e1398098a5bb17548f9528783324a1a2aec55d0aca198288bc0bb222d4b6e09f927725b31d4c40052d78baa115a96ac18b01494b4e30792d190761d42967c18f22d14b362158400a597116c964c26d01394b1e01c845b258b0314961c26d0131480e11b9202a583045c03c51238492448a93ec14524f94afe21e804b00ea01dc0a281310492443419781bd01594af605f828f24194576057915d01614aee1f8894e854f0a9c154832ea21b0a7488652b983860714197515d876a457295bc5b90fb94ad6241813ea567037c0b252b18e6e1cfc8b852af89c6145a956c305065d4aae08b81dca5530cbc35585b48bc716e42f152a7832213bc0a652a5855242ca951c05300aa0cba893c1bd224d4a861118fef104d4a7e22c91e6a53b01d494a8078a53711648de52999fbe053294bc4e9031e1d9c0a65295849a033a09cc13922894a4e806877f04854a462e68fc0a51f0d841b18706a51b18a42c3862ca51704f4095832ea513046c3d487f6a50f49dc942c1dd25071ddc3a752818ac20ffa838c13b20e149fe1268ff780663fda93ec129065d49ee02d832ea4f3062c05052778332028293ac033027603d2939c6350bf549c62528480a4df011c936c18f02d649ae0508fa9010d49a62e28fc0a4cf00fc0315045a08a021a932c5d11f81498e12d825f044e49861d782aaa4b7117492d525f81723f8a92ec57b0b5d496e138809ca4b3117406382730135495e2bf841ca4ab086c2a35253a4823eb203ec0c900f94946145825aa49f067c052524d81e61a2c07a524b8d820d92924c3a907b1491e0da84692151491605e846b225e41bc8545243809641de2359076a12f11ac84b5045a08a0fe2920c74b0e7e022291fc5c90b8e19828bcc0f322f203d291ec41104ee15a4313523b8d9a140a91cc5c90b8e47ca91bc2a504c148d63d18804a4670f9c22c8456a46319e4370522f89f20d8c0b2508980764222916c26f0bf548ae2af86e0a4031164900516b84ee03f62e284630c5e45aa07bc0fd002a03da914c277244f172c137825aa44b06ac05a522389ee1982910c0c121ca0a6c89781b3035e41bc12383d505cd487e29d82230ae219cc90ec81b1006154290dc1ab2339485e90b8086a433154408f8761102d485e3a0873900c5) (q (ReplayFast.packedGroup 6 0x211a8dec03b237954ce01a9467096e01e2a98c3e301020bc4177803f085200b4a97c4730e4e1fa2299c0390a6554b62179166aa570bb41758177078a0e22a94c0412811549e213944ca07700cc81d5525a4fa01e2a91c2692a4311d482f94baaa3f012c05e903aaa3b06cc8914fb9806a10ec7dc551b803603d2a8cc0472a2f52a4050551588c2115aa89c03104da031404a551182c21134057550f81ce009aa86c4a908624722a85c05725d5542601f9276a19f0fac86755078d0a54161a58306aa07061406f90d6a637141c2db931aaa0302ec84a54ff830a429296ec057288943ae1f3845721d64b72a7ec5d10c663f4aa7dc0890e7e1f8489c54f98ac212448bf4feb89ea3faa8bfc45922fd53de28294279f9e509aa7ac45908564a02a79c5cb04b553c601a842f0801476e0ae91daa9df098c12d54858332138ca4254ed81be059aa75c4a909ad46ee8dd825a8c5707bca0e46258c56113c3125455a7b21fe4a2a54e981be057aa73c4ab0a59539633a82fea23f357488f46a18cce0d0c35054e387060bfaa70c103023d537e0308242a9bb19c417f54db868e53663428306a9af1ad482b46f9876e1c2a357c7110d5e1be2a6ad3d722e1534e9a2924ea9a31084825547389d251cc824808aa56300ac01f92b100c9533e239905f0115532e1d583da82030404a6554cd869a19fc183438f811a0e3c3dbc7b70e85532e07f80a0a99309dc173486190c21dfaa63c889004d53161a9905ca19b06ac0c190cd012e006c22180aea98700cc3d54fd5857a3f5404548378c2620dc28a5485a90a145aa60c75310190d561aa832e8f1f1e3c15c509fa13e0ae2a5fc3c70daa1c62a5ec141296152ee0bc808aa7430a949d054b9a8663eb2a5bc2b706760ae2a5ac265296705f404554b180ea169c039414d81ae03fc0a6541ba836153aa57c84f0d4552b602b8026a95706147f051cba396429aa54cfa727fd529e229862ca8f70f1ca3d533d8082109c99e54a588ca015c43184190316125c28b533da67a44e2a51c5d10c595286127807aa8df015c3f3946f107610fc30651b388c246ca972c4a909ea006c972549f80a201daa4ec36104b1526e24b841ea93302ec9c85497822e078aa4ac44904bd524e36a949188de523e87a8506a86f4344110803f014200ac03180ff074650daa46c453004d4d0e9a1846ea0f709b483d53cd87d24f32949c22106760e5c949548b8086064c0505489827601eaa43c0510835521640687530141520e01f8473267b4cf403254818fc211d2a3fc42722724cf4898547d89d2063c0a7547b8daa0e32a3cc18f03be1dcc7d380a4a8ef05ec86f547580ae3e32a39c173029951c67e8808a907302bc058818b04ee20e2a37c4650fce1f7c41d87d70a3214540c58497016a107c13b85690c2551b610081eb10c551ae05a81f5016151a60da84a9016a107c29782770ad21ba43095363888e4d8aa33c0350809519619c8300a8c71b642dc907ca8c30bb41cf87a8a8bf088c2b9c53b0ae5517622384f923854c2e2dc85c10f4d48f60238fa70f9e48f47df507b81760a3c98580990026005c83d80b0a6170a3c2218449230a4c2a8fdc25b04be0a348fd545b878a0af2a2cc4e902de05328dcc03108b646e2a2bc17b28ab138c8995453805a10a41fb53bfa1ce42b49df5451805e0fdaa27c53b0b7a467c82052f789c61f5c7d39277033200f497b53cf8f9e3e9c02393bb0142125c9e7544d80821042a25c26901111ff61fb87fd0a0547be28391ef100151260728480a88f02e40da8862a88b0fa42158824861b0cdc08f4125820e205208ec125061a0472a21c02b2869495e02d9256a4f7016493d544188b61002a1fc3b902cd50f681f873ca877215c3515439885200fc39e87411f4e1ce47df80a100ca502407f83a3044250de1a0900a82e305c481f44078072101aa1ac03f26ab4d540315433a68a11d2a18c13b09bd50be020842500c550b6010801701f1408e11e90230d4550ae1f88476a8534da418054278fca11c28afc3e922bd509611c879e8e9300fc8b4874928113ece29d8fb2a84705ac9d1542180ae119420c51c988c64722a0fc2d70b6950761a883daa8371a8c401884ea83310a4238541785a20f724e8c19f22d127364e589cd07e22742a0ac52528270ee438554118d1a0d1407f8754a81f2d4c5bd819f169d50360a080cca8173e64314478d8f1a208aa04c429005a018aa03c02f011150165c8803f1641500e9c18b1085470a7c151832ea803156c2bb9254a7ff1f7c23953fd8fbe11d281fc7631f4e40fa9fdc7e108e54e1e9c3910704294bfe35a839f25fe21329fcc69b0d2a1362822c02f20894fde1358edaa7eb3b941328ef2a7e700fc05353f1876a0ec485353ef806600dc06653eda0ce11ca9f5c26904ce3622825c02f20960fda9f4c455089a4f9e34c86970c454f9601f8064a7c7016420d53e1807e4e0a392c3e30e494f7e228832700ba41fa9eec2b90f264cda7d2cfa71f5920ce7d28832a7b7451403c44158962105426f53d98b721df29ebc03f23b21cf29eac4210a9210129e9c18b092e146a9e8c2690bc94f3e0c5852ca79b015c41253cb82e613a40a653c9808e10429e3d3ad21414f1639f8fa72756021a9e1c44904c14f060179356a77f01d403b822724f94b8601892e0a77b1bb428c507da0fa) (ReplayFast.packedGroup 6 0x2d748938d5f10be4ae46c855838b72557aabdc04b2aad4a969528d8ca20b099c8825525887a5492aabc43d1fed056e3e387e32731045609480dd0229043e087815a9ff706447fd52c1846e4b02952c435254a555aabac48307e94cbe21a8845265e106a8c9c18b23253fee0b690de8f573fec3d5903b166a2cf42128c6c966b10a42118b34a077119481d47ab9ff6108402595750f562ddaabac69b0d321084025841d08462dbc05b9124a223099c888414584ea0512aadc4e92af53fee7fd955b16e655d459c842518d20fa402b803720fd55d6210804b0f5702dc01887aaaab710a42118b21180e4a9602583e920fe00c45ae4ffbaab64a94aba8ffaab031094782557f905e47529b7c5b926dd55f641785e89ff70fbc78284251ff555ee0b78504aaeb55b4aba5579855207147cb50538432414aabbc3cf03bd55d69528d8e828b012c23582a50ba23e5c12d81b9037a005c10c9123028a01e2ab9c08309d255c623a956fa7b21f7a071c0e302cd4a9621184292ab633fc952956d816e55ae0259124aacf557c3ef52a58846556c6c64145828a49f489392a4aab7015caad92e71e223b84ab38f0eaacb020cab25569832213bc28b5567884251d47898eef1d2e099c2dc9083a8ae1b6484147338f5a1ccaab2c4ef0f41558e06f818501e94c76271931caabf020c42f54ed89ea53b2aadd55b08521084aaf55618dda351aaafc05725ce51d402b84650836341c2b48d0308ea51bc3768d08aab71084aabc05725ce11949df8d912aae11949df8057083615a423a946f2ab31bb46cb555788ca4efca3a8d94aaab2114886415b8762056c0e553bf809602dc01893beaa5f0614a74552b82f6515c3fd90dea85705dc0ef53798b8a4de2987c3c903bd4af614b80b307560b92722c0851aba3912916d4ed03113f467e8808ca3d3014c987515d89d205cc28350fb837e43ec7cb510b888e11542fe504980aa457281dc6990d36015c20f4c9382fa3aca615c4e909c633725e8c13322152f062e5922c975b014c0e184ab01ba04ac08a4ba98d32107a5a5c179027d2c66221952e90bf13bc3be47b789d2138c740472389de06440a747218b960a3c12e46dba856142a1c7c2f905ea0592187cb19171e0e3c36d87211dde0c3c36a8c928e432ea40248263005e022439f87e117ea0c3c36a872128322d2a390c1ab2152113490d46db871e556402482630c8700bc31fd3af01110e3e5f6826f00910e260c586e90a31012658c8049171d0c4e04687b7071101260248c08862313e49114049975a15240179067084210a40248b1f0613012c0d4c0bd207501265d692bd2ab6152458c802f071e55543a287410f721f1c1fd850117da0124a958bc280932f442a4904500fe0f8c3918b1906260c442eb842908461c84024885f0eae00bc04387430eee0c4c18486430c7e04840d481e3079e1b6a5dac25f23d2096a5d6d2bd2aae2eb461a8eef061e41243668bb52a9e486a5d6d557257a30ac824955f175a0c3c36a8bc0aabf486c22384550bfe1b341878bf4985700bc615955d82fa5532aabd2bd2aae556e61a95599dde2f749e087b72a55555e95e8b19071e4ebcaaac02f0112021c9e0838717a1554e9f683f6aaa300840af4ba9a0922ea2aa7c44708aa17fa187c2ed05d600bc187438f85da0bac01781a917962f44187c26502fa0e3a0d4d54120920c4c1848311061e0f8c03f93c102f21d0c39f87230eee3f3c3f085072732138c39080490ede1d5c0d4812103b94af658c92bd171d55369d78086aa97129c330554988d206d405955478886113c2ff51fda0de47f2aa2c69b02260cba9a7c699269d550e1a394caa6f315ec9bc52bd8b960a3c12d801d04ba18d495e80ad01620b8c17283ab0886092c2fe86c1220e06ac1ed52bda57a030458f8c0917865506214935aaa7f16341705539805e108c83352bda57a2c645c7553790b61f7aa31c26b28c5404e19b9012a38710dc8e1529782de4a5a8bac08322e951ce0b99472a71f10cc9c74fa380fe3e8aa71c66d29c551f60b7947ca8cb199c35153f784d24fda9efc32527bd4e4e1a39392a6f30a6c9bc40db85e2036a10bc2ef042d1cbe177872e85fb0bac17e462b875618aa866c0b921991abe1cd86aea80319aca3245d38ba650028d8c0b723614be601d92f8a72b0ce49ca539d88d64e72938c4f124e1445e2359116a59b00ec966509988d24262a20c0392881101e22d8406a4ab174c92a552f889e17f241ac8350c21419e239906707f14a760289536a52b0f3c15c52738a9249ca633c5b90c1d30163048518964f138c30484752086146258ccc0516320f8c040809f252a319c0238b26a52b04ec8248bb5006602140288433167e4a72602cb192a5e4124602805108663fdc09d803300ea021404f929517522cfe0288433027600cc06f8181166f49340798845060d2c6659f8b37163231369d793c0967f0f8c040803f2a722c9e391817d18992c668248b1316323fac59f84e3164e05f49d187431f9e141c36a8b4aa24b00cc892552b84ca54aaa9ec263226920961f48824aa5f00bc1f1808105e20bbc02384232a5d54e601783e301020bc4177803f0e3e1f7ca0c504982e64e948249538a0e300cc838553b806604cc8c3553985e20bb40a8472385e20bbc0178723274540b68168622aa6f10cc7fb553587c6)))) (q (q (ReplayFast.packedGroup 6 0x264aad9c02d2b560fe2ad8d0792b5a542c6c655ad8c0600b423987e10f8a0fe43f187390fbe1f3c0e88041267a4e9c20895290476126cad5c8272b532084395811ea0f311cc3f3883b20f256a4ad595ad1b2256be232853728d156b63ef83e31b7a56347f58d66ab5737049748dceab5311cc3f087c528a61f8c39c87df0f9e00b40e8933d274e54a4977823b2b4f040c3fbc7f72b3f1d8408f5079805a11cc3f087c507f2514c3f187390fbe1f3c30195a520f2567aad2c0412031486601687e10f8a0fe4a2986730fc61ce43ef87cf00824e9c208952900ca040c29d823b2431568e02084730fc21f7c3f187c50f9e1ce4a2983f9082219cc977853b0fe6204c2a85019805a4062acfd50b1b793e6e2328f9aa6171aac19752efa74e54a40818814a0334cf49d384112a52040c80c51c58b7e4c2a83cc46920f11eae3d58ca6a0df17448e54c4f849210f4891954516ff1a5426e47ff96fe2dec83747ab82520d6e05e956a84ff536407b41298f5604a413f8c4f1dc20d6c74b43918b7245da1adcd0106b600b47888f0f1dde099c1e2945702f61b64a9587ff25de06443dc84831caa47141c847cdaa163c121adce9706b653fc72a473b87c61f3c97e877c86b73404788850d010605bc27495a30f961f0c3e487cd0f723f3c39d8eef04ce0f1436c838d0a120d6c97487cf181a302401683e31e0a01043be840f00c616ecacf55a389d205bc6068c090106143401683e307ee0fe42418487090a152c9748f050082568c39b87352b3a1f3c3d195a1081e16f418a8fb4ab473c140208c0d181200b41f1806500c608e408b8eef04ce0f1436c936f1e26174415295a10f6a0e441c682fb06b250b413055a187c61f3c3be944f0821567e08c8fb4ab3b16e43d14fb5890e12147da559784ce564e36c936eab1310c4a5246f5875a1c2a0a2c4310289038624680e084ff04a43d58c4f04fe1bd4ac495931d1e11cc3f090bf1dc6515c76d559387c63b9cab994ff1c99562613f95892a163a3c30194191dbe00b43f087c507f21f8c39c87df0f9e0104a26952900ca3fbe413822302363fbaac4c27f19f14d9e2528660a43f06442778518a14b15b49b346f584fe3b921dfc041005a1f843ef87e30f8a1f3c39c945307f2513490f806484ff0f8cac4827f2b2e0efc74e85b908e61f843ef87e30f8a563439c8e43030a037c01b90a521ae564c74c43bf877e542c74a43bf8c062f0c5e3802d22724cf43f087e70fbe1f8c11d82390f8a1f6c3e7873928a60fe49d3944d2a5215342a584790206209c40d88211046206440587f50f52213424f86f50d463a7c1df871aab334b9c769559784fe3a6a070c0e124e109feac4827f2b2e11cc3f087e70fbe42fc82d883b0fae4c5cacc85b908ca015c97384310832106c24b85690c1e09dc839818b255e3bc2accd0bf20b64c5c02b92eb1de9565e23b958904fe56643f087c50fc61ce482d90bf2b2e56741f18041262e55cc01b95031c9d565e3f090bf2b2e567678394571dd9565e01687e10f8a0fe4a2986730fbe1f3c3f387db217e4cf4a2695970476209ca2b8819109a1a8cace559984fe1f8482d90bf2b321f843f387e30e7200b43e294530a1a1f7c3e787db20b642fc99e9529274e08ec08c87ed262e567677b959b879e1b4438e5599a62e3bb2acbc02d0fc21f141fc94530fc61ce43ef87cf267a54a49d3944d0232406640a9019104d09fe239827f25d23c5c271803708ca015c1f487df0fae10c420c84972ad2145c72c818b030a037ca74907304ae009a1c4c46b054a203c1c480b4ab2b062c28c55918dda3c7a13fc02d0fc21f141fc94530ce61f8c39c87df0f9e305460c8f0904fe5642ac9c00922ed5646020944d00ca563e11c921cab13562467253bfa77e14c2ac6c0832b09562668284770fc242fc82d931719f5561e13386d9294716e42f253bf8dd209dc308531784ce1b648c5c17b23154ace0c292b2a43b14ec90e8570989f361c6c9812901a6313c13a93eb0c6e27a2350c6a1103e214a627c12901a611ac15285d101622fee00e8bf384ea096a5f3c80b1036209a379c819109a1a8a13fc02d08e61f843e283f907ee19cc3f187390fbe1f3c3f3883b2a5251349d3856b0ada154408d811908f2204440b87a926163fb4398827f0c221bcc24f4bc983ba035498b41298252303c09487ab277e2fcc5e48be708e61f9c3f487930ef2313c13b910517f5313e05b804b015a062ca3b8bfa97cf02dc8418be7065a0c8462783d7078a18dc4fd53bf96c204a2841c46b0d2e1a6415294a2825304a4ac395892742420c21e93bea1073a5c01880b7088611a404c82631dde3c4c2dc90831e1d4efe60593beab171ba431655898252363aac3c1292ada371aac2c4e927b155beab7846ea8ab138ca2a55679dce393423885b92acd4a9617c885f85e603e2094d56d0251051631b8a04825305146c940dd806604a406e80f482a7012c88441459b0e35cc95293990fce1e4c0a28277220a36220a2d2a527321f840a290bf02a642cc2348d9128ae36220a9c43d273236542dc87df00960f8c7fb884504922d7442f91270106357a0a2c04b1f2e062c3d592a527321f843e285d116ba1f7c3f387930eca0f8c21e81451abe020c7fb8845046e092442f843f2b0a0af413185db04ba0fe41ac800502a556161e78d9690bf) (ReplayFast.packedGroup 6 0x4a428e8f271dc9345668a84729e9701fc020953908e640642ed95369e8715a43074f27805e01fc1f1847320ca34563f0873f0f8a021ca2883f90bb6202627f87a28a3b04a4017883710123454793846500ae3d0c78e84730fce1f7c41d87d72b5e3c5c7cd84310ad2106424b95910c26183413b843f20e6062c28e4f43aa163c9e0e88d051e1248642394d1b868e0cba404c35b1012346c978950b08661194025841b0ad23b9c771847128de3c963768ee89a3704a401788371a2b04a423987e10e7e4f0474d48098252202468a93f720c934567548cd382f200bc99c4809825200bc4048837a0c2512a404cf09025201fc89d87ff82f23a6a3e4c2f505ee429a323c6ab09b905fe9f4909c825304a43238c9902fe395441b81290f92191c0bf880908421ffc680842501720f8c782805708ca511c20d93910ad209dc78985b92aca3c3a41bc17f0f9204a432380b9054a4e44ac088369933326486647c982fe04a432387c919a6326472a4cd38f9204a4323817f219a39523e4c083101205fc1f187c909d23b8477786d904ce334a3e4c1290c8e02e43e4846b21711f26094817f0f9206ac72a47c98c8e00dc09488090c8e05fc3e484e9010602e41f181871dde1b6404a826319a74dbc78947c9901204a4323817f054a334c01684e9017244bc23581b30162006c68a8d1b024e061c07a84830f920fda68dc6990d2e18b42248fe29a2b0bcc09b8d11830e03ca669c2a5106f11ac8738d008f933bbc3e481750db242da404c17f1e211e8623481b50169191e6c7817f82520f8c0bf8647084210a42118809017220dc009803119324d2c6868d1319a634447cd950b2722020c27787a0906f02e4866951f19a63434689808300ae1194a8594472722106c61587a19a2a09dc2b485b90f41202601b8f25084610a421080b907c64334a8f88371e4e33fc02b846510c64e4420c841b031609dc24b85691a3630ac28b8805101220ec7a18c6719c13d0e85f80830f4616e43b58d1e9e4f547c86694471a6633642dc958d1a3220a4888483788523c94210951f219a108c05c8d4519be34c4274805708ca511c9c88f9b083234fc13b8569092e558441b4f258852108c21080b92942547c05c95928fff00c4a8f4647825205fc3ff80370c8d395e24194528c8f395c32391a907c64334ab390cd1cae191c8d48f271e4a11ba793cf3f1e4e14dc36c86370dc62bfa792c0b907c61f7cac68e65036a14dc86d4e57806e191c8d4802d01720f8c72b84730fc21f7c3e283f90a96138c79293d90c6e223a792c47309c61f7c3eb80b903a24c44ac48f0a9caf11cc8668e570fc61ce43f38793017206d429b934b2a9256cc01e827704c6502487782b88c8f46a43238f4b1e7a00dc8668e6709de4fec7928175217e141c36a8f429e9714dc7928f430c6e1b8c36a8afe9937125c0c592ae8c8f00dc3234c998026005405c81ab03065442323d1a901720744866864708e61f7c3eb84e32432562473e8f4b02ea061c31b89d28c8f46a41f1802d017243348618f89193632647448f4f08e6020c27481750fc21f7c3f1877d0f8a1f3c39c85bf0b82514c24384850c8e061c3fa89cb25de10c47ba50c3817206d429b934b2a9256cc01e827704c611cc9ee87e3077a085439c90c2a35302e4a50802d26c2006c01e846f2aa61f8c241873923514c4623787df0f9e4e9c23787e30e721f7c3e7802d267a549ca94849b047608e4ad48570a03300b489c87e10fbe1f8c3e287cf0e72514c80c83f8a48702bc00d80f3068e08328d4c063022e061c07a4d1d825a4c423ffc12902fe34743ff924323520f8c01890cd2a3e10cc23787df1e16563472952438172490c698944710c634fc0d58cdf09de11bc3ef87d72b111ffe68e80b90ffe564e152939119fd347668e92432b6246a601b80b9219a56d48d44d1b9a36350466e82672b2556ce05c8099088643340da853726960074ad955b587c6098c6838cd119f6564e04184e92b2556ce04c8447089214c412f86c7176956c605c846b054a174483b80b3003a00f40d590a71f3218b42b4841126671f4c99955ad8d361a5c29755a784ce1b642f44e579cae0f8c78c85b92b1a20a48888ef0a6c302e483b4d1da6c2490c271846f0fc242fc01b90cd19be34740ba85070daa351aa50c01320ed4d8605c924316862d1469f81b50a6e552423491e926c2050c8865361830e083a83cc0b920f1490e01890a9887a547a83cc2a52a911ffe05c924282ff04a43ff817e917b448c096807a8fff10a421188bd08420fbc3ff907900ae119420d8569215232d423a946f0dda32da854c057035141e61f7842106121b9a3ffc42120f2015c232841b104a32c405e8141215215fc03d824f0ffd22f621083ef28ea10843738b6f16da02f40a088bca0f31b9c9238dbc92cf0a94313417f82fe361a45ed4a1248905fe45e805702fe36323d5c6d926c105fe09487ab1b2622f402b803d08e61f8c39c9409005a019411d89672b5a05fa4b3cd8d08e61f843e294530fc61ce43ef87cf03a24e9cad392ee917b1eac0948d9307c611cc3ef90792b6205fc6ca85b922ee3634218863712cd1dae36c81750a0d05fe01684730fc21f143f187390fbe1f3c82d81d107c6010499e93a7082254a411d849b2b6616e4aaf811f10b644443ac876b02fe18dc45e888f0402)) (q (ReplayFast.packedGroup 6 0x41f609391fd07aa4d927a5cc6710764cda3eac85101823d2c3ea802f28c641f27a5c85100fe0f8c1358f4b0b7256bc77891770fbe11bc7775463a0ca56c27a5d5a110a2518c7898f0b1e96564283ed0631e251f56368802f00fe0f8c2dc94a320fa20a4417816902e645dc3f3956708de1f5472a5097a12e007414d908324420bd485355b1981e302c91055af818256a61479548ab4345944285567a0ca3c3aa31c263212e007489a4bbf835a40e25decbbd177e0cba428d14f2b42559c4288d01084a518aad0c8510852108cab3914f21a633faac9d0d3198956468a78d06aafb55f43a25567ab22559c01780890e8a20bc8a78d072b023422ac8c8512ace10a4ac1c02f01121d144178f131e2a560636894a2aaf7007400b8074aacf09ac7778851085209acab254a18da211d487994a0aacb453c67d53b5a76a1422ab0c051083954460db852c88831b442dc807f07c6138c8bb844110520fc4a5054c98cb21b72a5bc57924a952862dc85e0a93f16e436885e09a2b1a5c3124bf589c6140a428c85104d62fd46ff4c238ad2319a5fac8511846032468a944704d62fe45fa9439a87211caa31d0d31e09511e1358eee9a2b00bc03f83e31a2a3402a1cc7df0fc63e9c9d6c73927594fce39b874b275921469e88c23005e02243a087390e4a152406482ad20c634046048c0d007e42449df8851046e314631991a922063c12611cc2327e6453c1358eef18a233eaa04c43f0a0542ce850873f2165308e9f9940903a200bc8a78f15011234246138c23287150269f982ad005e418ca0493bf229e3402a04c02f20c6180c777914f005e418c15686d30bae1b8c68090a12206281c2188f04a7e74f449f0c26b1bfd4f468328e04a4bb10c450251a988624972628c02f235209ac131802f27c209dc171863308e654c43f087e70fbe1f8c3e2883b1f4e1ce41fc93ad0bb62fcc62853bf805e42846048c0d10a23c4a9b7d0a1223a499a9b0c851214144c62419186a0bf1f8482d94a2842744c413182e905ca08dc13b821290a300fc39e87411f4e1ce40508fbf10a2018a39ad27b1049084e01f92b1212205a439a82131f4e417a898c02f214200fc39e87411f4e1ce40318065022e08dc898519f8622059a35cc6b9233d4c962419552a62316bc2b493c8a5df10d4a4f529582fa518a90cd3e104ee0b848d4c2372905454e24193248a8716d42d985430acd44c610a82e7031609dc9f9485181fe0e8c1418850a20700bc95050ef9c06434e231857b29f942ce01f87370e96424486882372991417e0c580a6a03304f424984de9e87015c20c4f2782f22f2636885068a3b14740c88bc897e71a3c348860c90c30984869910290bf417c8b846af9f32216215bc3bd02d208320e1c5690b6106a69cd8f04825313d487d40d983523b843578057025200bc80c944b0e8a20ec0e185b91f3615a48a986af25d204a401790192896070c301873d01b206a41f1907303560adc78741c38d5e06a4a858f1281b31abc06c81a9025200bc04280d3272209dc788944b0e8a20ec0e185b900ae3d0c7cd41c3825200bc0d480d90d5e02140698f1128961d143c98269272209dc0e18ecd252a3e1a425c469036a14dc9df95488d5f04a4017901928961d043e387390e7a1abc06c81a900fe34047828c09181a3c4c38dc5b90e751abe0e1846b0c0640640d486af054a17447828129005e512c3a087390e7a09a4042807f07c610942b6872520963024606823910962fec38d484b8a9a010421287cf087e4e9c23c95a08e371e8405a8f0f0356557c72a46af81b206a4680456d884a44c20e1c1c3003a04a404282a50ba22fca0e1c12901b20214069907681b30d6c06c81a90252070c80c44eda24e41ca0e1c43308ca012c20d857f2a16106425692f12076302c0e1802f28963c3c39e83e32af6093c89382b79e26560c72a41c3aaaa41ca06cc0d903523a5a06cd0190386036415b44eb879e078a15bc1290352054c017944b0e7a01fc7898f050b72216a06cc13b038604a4017901928961d0c3bb873d0e8a1f6c3c9882f04d2012c0d4807f01b20adc2f18f271f0d0ade0c583e30a9a152c7898c09181a4f6427684eb10163c5442783cf0dda1c6c0f083450d4503660e18129005e4064a2587410f8e06a406c83fb090615b415b816b1ca915b6025843d037a06e484180332aae037c42f884a856f512c3a18777031655dc78a40d9887a00bca25873d0ec61d143c9826900960f8c2a6854b181630246078c0d2aae211411b8249224e39540b5851d0e46557c06c85bd0f760adc15e87af073a0f141ae41c3825206a480c81c300be02140a98f0f08d242cc13b8f130ada3c120e1c1a91e1e070c0e2957b1816303c891456d805e512c3a2883b0f2620bc13485b90c224f44a5b82b90c1e0adc357856d10c20902276c5c109da1df2873c6a70cc140660d48f108a3b05ac95341a98a3a10a480c8cf90a3a108402581a9025240649d793c11d1d43360bc954ca18711d48bd87e0a03304a428e802f203242dc2108423218610a468250c3805e012c05e814100f608dc8618465207610644319391095a06cc13b90cd04d23f5e7eb944aa19b305c89150c3805e42dc78450b9805e42da80cc129005e406485bd3af28953c9e1e78f26a03304a46268e9a9e9f1f8439f93c09e4f0af411b95568a3b) (q (ReplayFast.packedGroup 6 0xcc03a80eb28811c861378720a67305acaa6523f8872530a8f4c26b1dd5452e87985e2a1673f3ca2b503588d247a25aacb5516a60cba803c28f244d3f7e21f85189e9f193c81a4b95a64253642fc4b3b9e9e4e6255ac653200d2ac61e4838c955b4ca40b249e98ad23f4a39dc28d293912fe0c78fdf28b10efe10d8584845708ac117832e87775064017807f0fc21f7c3f187c50e720efc1fc83f70e7609fe3398485238904060b9903e80e7452c5da4049820201cc0249338820301cc31a8049010a0404065826f13d10406039923f009256c48258101090618d401780890e7a1d047d387cf0f8e0fe42a4827f1a5a4f249dd93030a76041cad081370906125c69e8b3b061e3bbc7e88d371f6a14dc356923109b109fe09b94eb1a6e34f47e88eee820318d401790a10e821f1c1fc854902025682109c341007e434405082211729040601790a10e7a3bbc3e7873f0c6a0c3c156821304fe028c850873d209600bc3a087c707f219cc9b7873927ca0d047d381d11ee63f44080811f0eae1d847f6885709461a8c1378aad156a12fc558427f8d224f246354213805e4dbc08b904b21421d0439c87c707f2152431a93e5046e4d3c241843129d646a42da85af20661a9c355857f0dc209fc32d86c10426080410190b28427412c241802f26de045c26b84ad065e0f4c10981e7051a0eeaad8c04920c9568613785f8a9d710c429f53d184de17f299cc02f0112412c3a084830f8e0fe42a4824d0c6a00cc21e813b2aae16d400d93be9fa300bc0be8fd1173548fe02493d0a28f17047da4b9b8daa4df229fc53729d5087e10f853f0f012e5607f83a3201501ce024807285d310c425489fe80e700bc0d490631e21012691f8b9b0092093431a8263005e0ba40398177208a021c2a4873d0e861cfc2fc87cf1f9e1f84366847726fa3c3c978843d228e5682039c2630c6a01cc74b802f02fa4ce2039c24d00e50ba60178b91172a38141748de902ee56ea174c033019204cc1744049973648fc13195b102fa012401780870e7e1f84ad9802f010e1cfc83095b8ab6318d465e817d22e256c482255b58daa142a91fcb9b02fa56da8a8c021002e03ca8a0c0df030203ca5cdd5bd17353ac60c7945897f310d420c4b9b97362fe40178eef1d624ce4131824d0c6a01cc5e98bd5006605a472294a901be555c09d801d007a03d49268fbf091a09dc91f825a80e700cc01780c902660b8c0398277007a3efc3a5873f0f8a021c1fb816909064502758c1a9229e3ac270fc03d2aad2e6eada8bf90066098c0d4824d1bda2e6c70f8b99019204cc31a82e980e6454417455bd99a63bbaaddd045010e15243a1873f0bf23f3c3f086cd0db556d60d48e090c6a098c0178179208a021cad8c5490e861cfc2fc8fcf0fc21b34ad853f387a60ba25fcceef1bfe56ec67d802f20ce098c024802f2b6a05a4043873f17f24fcaadac63504c615249b18049007e2fe49f9873f274a393cada8fe8ab7706a477955b9981a4fcaadbc1a9005e4ce478855b588e2062c9a452058c6a4812ad9c46f1a0156c636d8e04ab5b3e9c868559182e63342ac2c1992605560e03b813900f552261d68628a62310f4a4441a98e3602fc38d843d2b0618ccac895850e36093401780890e4a1cf42a481a91c0a1f3c9885583ab0a5644ac155a19c0a4f247825591ab0a41929dfd4cd01f10a5614a93beab0b11041358eef04d6334c74840bf817e55aaab3c6990d2a16caa23c24d253950e623481bf015d3f4e2e88fd2a77f0a6419752ad8c660a4417152a9848e0b8a950d00f04b9440e12392a89a370bcc68d50bd8522429a59ac2912179212e89a801d1f2d1c6e59a8d0110962cd4a23828f005e02243a087c70e721cf482592a122061c6c7875103966a00bca23808910960a3c95090731e0a1cf4156807f07c60e44881471b805e41cc782804100c6045c6078c0d1812302c2418469175a038405a801b0026015407c871b1e2618cca7e880f10b215dc38192ad1ff11c6e03f871aa5432cd401794470112212c15693bf1e264a843e653bfa77e2cd4017944701121cf442583e30b72559ca1c8f0eaacf01fc8bb5447966a511aa1cc02f00fe0f8c0df8e5502d6021cac2873ca77f2cd42208e9698a30a3c8394b3598a200bc59a4c51a0ca4d6c13584411d21212e4258c511a014d8621889e698a3212c7029447005e00fc85087410e72019411b87250a920ab46048c0d277e4d84628484b805e212c59ad06310a309ac67d484b805e418c4258441005e214423987e10fbe1f8c39f8fa70e7245c48b481d324cd21465e18bc72871212e9f090648883453c42880c110964e4459a844128c7518c7b984251a79518e21184291a692cf60d5816686cb0a6c853880f0d8e0d9259acb3516794cde17a82f704c12cf622090651e292cd613584411ded212e14788508fab1b4ca514441a29e21443ea844110962cf4212916516692cf669d8b39167a488259acf7118da31a4910484b88821f548a7885122ca10a42118d33166a2ccc91044418faa453c42893371096518c2208d37084a45947b65463a29e4ba483e936598d2109459c507d8182552414b8537036a56b49a5805508d241f2425c441085216e48a78851018201fc1f186d1294620a43ec93d909c2212c68153378faa214413595af08823bc2811c3432045) (ReplayFast.packedGroup 6 0x31bc5b693590e863f3c9008c710faa31d414d8bb31e4e31ea5d9c2f509c213a487d8bb2a3c7478c9d8d49d2761478ead983e7007641fc01e95ef05ee12048f18b86abdf00ec17982f90056124407c921781f6045c0b49216ab670f9c01d907f007a0bd45b68c6f005656cc5d9816b22e21d0439c8063022e57b624892a4abd33ff4596842718a53ff62148ffcaa831b342834c65a16614745f78c652a822dec5b492e9017e2c345b695f726764e62aa0c0bf2a822cb462c93590e7e1f84974913918a5550605f954116822cec9748b3298cb1f5405f82f52bd22cb462c8b6926b256cc0bc874317623f3c2748bc918c957a617b82f52be602fcaf181a916762d1c2109475166542ce83d8bee8a3b2fbc859851ca93b0bdc8f1c2f52bdd147605f82f705f241eca4e851d07d2015c013803b23c62d4c58a95411761478e1f482f705f2015c0138029017e05bc0c895e92bda0fa49ad842123c557a699c8b0ca93b41ec05f82f705ea1204af8848105ee0bd4213935b2be514761798b3316da2ecc9ad817922e210a439e874318a61d8c3bb803b092214729d8c0bf168e120459950b397de42cc23787e1017e0bdc9d8949d200e2d0aa4ed0bf017e515c59453b197de42cc23787df0f9e1f8485f850d26b657b4afa93b128ae57a405d949d18914ec6afb80bb030a52749d88c5cabef2db45c184812a4e2e1c2b4829b08d617143188626abeb2fbc859935b2bda11bc3f087c505ee0bd41799453090643f45b684812be757bc5c355ed85ee0be41f48057004e00dc5ae50b385ee0be421095ed084e10a485983e900ae009c01d80372b7a2da2859c2f305f2314c01d8491240243f407d8c7116da05a48b88c4b21661d0aaf6c0bf05ee0bd4af68b33090257c65a395ef8536429aaf6c2f705f20fa402b8027007600dc5968c4d1619478e17b82f92842015c24b8027255e00a48f18804abcb14e426b51b785ee0be41f491b69e870fa417b82f9006646da4e3c491138d27260259458938f00cc09d92a480db0144a2c406980d201b483f49c585ea0bcc4e389c506ce27223eacf430faa1c6c6c680bf2b7a33faaacc31d06520f6a7a1c05725ce1f54aac805708ca10b420d85691e860fa401d907f207616e423a87e10fce416c41d8c670c1a09dc3749073022615fc2bc803b0b724b3424890a5094e111c22485490ac6161c2c685e10bc6198436682630d960b8408783b11a36072c0aa80faaab3015c97387d52bca5562af5c009001a4f62af4cb7b28ae2d92af3c53909bd556623a87e71076015c7cd85690b721834aac8d9090bf217c23a55e5ab7a11d43f0873f017e57940178cfcabcb02fc4288088abc710a40d447d58e363c1405f87d5195e3bbc97480bf1a6e09ac0bb807f0b72515c3fc880122ee1d1c003808c8fab1f546c7486582f62192ae8c1bf18a156eeadd88628fab4ba401587d5010e05dc77747d58e863f3c3a2882f1dde1f54a2b8f808fab09ac3ea55bda75e4d628c9cc672326145aaddc2cd20e51c6e83d8481017e339438d84812b765744af0920b1d3609ac74855bb890235ca52bd4a3105e1f9c89c471b8e3657442408a571d363a4c1878427178e0eea6aed1c50ef9295e52b82630e36574421384811b0235e431a802d051e1c848038021003a005c10c95bb0312056cade4a578e36574424095e11aee36046bc8635051e09bc39090070042007400b82192b7606246ae8a56ab772d645ab842727da00b4a2983f90906152490280b502aa56eaaf0c02b29f51c6eae88427090202fc6b9871b1d2557760159062aba33a5c240d07b090156e6ac687de89031204ae880bf2b725774aefd0a50ac23412aeec0bf10a252ec3a2882f0bc6152485255dba4163412aecc6d507921c62ae8c481017e33f424095d116761204adc55d7817e3412aeac02f0846418aadcc0bf194d36ae21181a8890341ec6d584811703109c9ad44819702482c6d58b81084e11cc3ef87cf274e125c3f0905b07ca4be424890a5088e11242a4855b0ac6364c2dc85e30bc2098c147933704b6097401084810db22d9cac6866106c6358a852c03b092210dc2024b81970236ac213935b1b1536ae5c08dab24163bea6d5cd8f1dde36ac7888177005609ac0438745105e16e401d8491086e10142a486d90bcd36ae77d8b81a0f6429421293ed214a2e04016842500820fe42a484770fc61ce41478721200e09bc010801d002e435c0c481552b712e0659d842508ee1f843ef87e3217e1f143e787392a4e1a44aea8dab170237540bd92fd0daa141aaeac42508ee1f7c3e795270d221f8c39c87e10f8a42fc6c48b5b1b2e05ec97e8bc8a14b00b4212804107ca02fc1568eef1b1e1c6c0bb88472746411439e87410ce61f3c39c944d2122429403155d3a2f64feaae8c0bf1a01573e29884b30a6957360df80b4ab971b3428555c98082108c3f087df0fc61f143e7873907f2549c03285492b8f15a411b85acab8b11bc8799580a30b0ffc20284492309570e2e59232ab83005493855bf86b2059a940c459086e4a0296fc45d25bd56f61fc83f70a92120c2fc938b01f556ee8be9126ab73481405a55b78d5a1982ad9c1bf29d956c6274816f17912ac63698ab090cb1b6428543c387862192a8fc0350872547aad0d07b1b0552760c28fe6a8b30f9c01a907ea7cb11340b340eb9fce))))) (q (q (q (ReplayFast.packedGroup 6 0x57b60df8530ab9311d43f090bf20b64c5aad9c26929761d143a1882f1f9e46d421f8f26a95b120c5a547a78a7a176435887a6a93b05cc8b8545983be0db49be5189831e4c0a2f3c08b0e8a1d0c4178fcf2312179aa1dc1871fcd4f1605f80489fcf030c7f3536981fe5184a1d42ff85fe4da412053b9866e0c025f3c6910a762f9a9dbcedd04ca3baa9d8cb190c51042e084810b015d171e2e38546a6eb0a9407e532da9523f0a1dac0b1076a02ba91bc18701a1485e0b98086a2cf00a462b510fa6ea549a870c3ad215f0e9c36550a980ae119420d509f806e061c60b503785ea0be40d5818102bd1d463a88bf717fd305e17982f9206d1d4660b8bdb0ea127c627a82f505f227c2823c431208d344617982f9006e3442823c57b0b651d463a88c17164210a40168b8316ba314c8314fc988ba497a7cbc42908e64d148d34f4385ee0be41f494ac8ea300cc014875121522e42423c13325491d4660b8b83005204cc952848305f20bcc0798169108e108c603939b013e0c941918750908f0f8c4238b5c98eb453c0144c71817e0362608c2f505f2060c0af4bf7807600a409b95ec97cb022c0b48fc896af02e422d8fe293e306b40b347c984ee1f223a8c5cb0a3b0aac99b406984c60a3c12c40298a3a0ab403489f101b200a462e83e717ca01a401489f10a3a0ab406c8c5d13922d0c5ab803d00ae31c421395ee80531474156806913e2036401489c917fd00a628e8b5704d20ab403489f101b20bcc17c87510fc21cfc04590a1011205a45968029178b124407d475188e61d4428e82ad01a62d5c13489f108422f141f480572722119420d907f04ee15a401480890e8a20ec6338b53183d2f16603913916412d5e3a88b5c96a70bdc17a923693e32e444f882770a3a0bdc17a93b093e3147415690c904c627c45c889f5a8664ebc82349f18ea22d5c5a789f1286602924f8cb4f031e2d4a4e2c46b138a3e5a4ecd0e103bd271685780b28beb00b4ae440a988b215842fb406997ee2f140bd89c50a3a2f141e282f70b960bd41308277055a0c8c18c83d718a61d440348bab01a6033c05494590bea2da484f93988beb314c4ec851c80d3271428e8bc5078a0bdc2e582f504c209dc5f582ad06460c641eb8c530be617bc2fa89d90ea2147415689fb12a6034c0349167159e108c5b449c5938a14745e283c505ee172c17a826104ee314c3a88b6d02ee2766887808a938b14745e283c517d6172c156832306320f5c3a889d9138a3d0c06949c588ca0fa417a82f3175627c44fa88630bea0dc422b89c502ae06224ecc3e917d60bdc2e582f504c20c8c18c83d7064a0bcc06782ab175627c44fa84630bea0dc485a89c503123f040ab89d9172206646084c5384c62fae17b82f5276d2f4e2149064978b2f4c28e8bc5078e2faa5e2c75116ae14745e9826502fa022c3a2879305ee0bd42e590f104c11d465c18bc5265a4c2428e93b917ae31746299217173a31d402380a118921d443c9910505ee0bd413b8281214e318290bcbd700620ab41918319009602dc90b907ea773147415680d9172214745e2932d180e108c02382f705ea4e0c13b93b18502429c60f521787ae31241e2887e978b2f1428e82ad242e43225e2c51d27620ab4191831907ae196c328827117ee2f141e286df17554ec628e82ad01a2485e5c1851d055a4c2406c8bfea1930c9419182f705ea096412f85d105552eae17a82f313e227d41b989fc97070bdc17a93b8918b10fc284451d97de14745e290b311892cce126955694cb0f9c01c907e918b2e445328b83031e05ac46290c9242e2ccc04380011755485e13182f705ea301c028825928b209dc5ff80a5236f3ea49d150c994ca2e0c862c04724de2eae002929696831f849e287de918b29945c1816b01162ccc0c7873d1f4e028401e8323064e051c0e3803305ee0be44628b4105aa23440134b4190e241fa462c8c520fd2cce5c1818f14ca05ac39e8fa7014200f4981903f29aa2ccc9738b40970729945c18bab071e05a472bd3af01152e0e5328c1714d309ac5fb4a659706395c9fe8a65006246dc5348047180d29a67d380a103162eac17a82f902ce111c9624a659706395c532818514d12c56864816694d32e0c72b8325064e2c545348bb107ce00e483f8b8d00b92eee2489440971b116c9664a65871e2c545328bb114d310a45c64a659776196c32882f505e63f9c29982d10dca2ebc36c817b14d229941b38a709caf2e0c5a99433260645a48624b83a42e2e0c0b784e91cae1fe45e48b88a65b00c48db5329a866028290bc18f006e05bc2748e570ee61fe40ee8505022e120c95251e3831e43eea199168a18b2c347a18b6ca17b0bdc17a90bca1672f6c5f74e579f4e1d8c25f4b5383160bd417c8b4f16a606640b384f516f50e3e191832705ea0be40af9329071d31ee996873c971b00b45c68477286a00dc3f081170f8a395c9524c7585ea0be40c5818f03322ec48628c5898cb10c402e4bdb85ee0bd413793b6976709dc8534b1b8852012228ecbef0a3a2c6c83d8b56963702fc58d8bdb17ae10a417b81a917652f6e83d80bf16360bcc17c8b5700563194009803d00ae2f6c2138491242e4a92632c3e717cb0bdc17c8c6e9767401c5f2451d97de14748598c6507ce0bdc17c8bb300ae31be01d80269767478c21093b1084e) (ReplayFast.packedGroup 6 0xc1c33194db299a03a407680e700e207bc156968509a20dd631584c1026e50741d68a7506ea2974533837714a9297654389cf14b929e653c8a7b0e1e29f2525c28b0432523413043bf81d201c40f784d114ed0b8e71580491ab5071e194941c81db3f8416880ed0139039eb4280e90c5653a2038c169038e01c416e82e32d0a18aca7480e685c703b404a40e786965a1403880e70596071c88f83d31a36086412c40e78c920c1a038c0e706964c8403840e7838e05a4b42834b05e60b5c18380ed0c920254525824680e307bc03884d50b5901c69a781c702d207bcb428a4d05c60814038843101da039c04e80bb08861114224968714a2017431483bf2a1d039e073816906960bcc88f80cb29d2059489384512d0d071e09b81692d0a071c2238b5901ce05925acc26d223d071e1688169038e3f8488f41c782d25a141a582f301ce3f845258b59038e346a544c4d103dd273e1109022939b360c38d8d7a83df0d2c18389cd0c9a19fc34480ed05a60b74074809505b20b2cb4286330b6218aca748137223e507419482590b0a00749738539139d071ea74816503de2a240e349cdaa0a1a2433f941f13992a8612385b4939b541434480ef01da1014074867f0d0a1924b4282f30b6a0b3c12385f9012a292c4e686e315422a0c556c6d51e923bca550c6e31dee3da45ea8db89513113482441c78756071a53ac52f14ea3bc2528c697075a346a526c3a90d3208c468d41c7955a071a525c3ab07a653a488f437586ea2934528837714950dd6297911515120e1c1ba8aa0955b2ab40af5687845a5a1ab46c2c504c15a2e2299689804a0982b43c2332a1d4dbe015936e941714045055685874e5a0e09b941c97ab09ac36c8a5896cf09ac36c85e696b32f545ac817b16cd2f560bc817d17a929d65238a750a2629f2149c055052602b2883c6c1220d5a062dc8fa2aa1f03b4a8747878f5a1e1ab3fc0b7109150de01692b1010e1d0439c873d1f4e50da8b9c14122e558de0a092faa25301ec8e891292c6d58d6b1a8828ac07580c40040eb8876012c075567d8da24df2b3dc1732cd559e60c5919ca48300bc9209276a6ab163c26f47f7805a1094020939926aa1f843ef87e30f8a1f3c39c83f7274e0194242810306821fdc24f50eda6b205e487651cd802e4732323c1270c8d59de0c79328aceb00c405b809886ab066497a410b88d6012c897807500ee0ed40858354a1233e9c39c8213212159ce1489100ace31b0c3825431892250c27e6c46b1f992ed62e5825c8d931b245da566fa72603e2084c1090a4a072a128c32906360942b36d5f308ed484622e803724210676239819d270554462548461026e14dc070843125ce53ac8d984dd092615e4355866124f613cca88566b80fe44eab34d303268b4d149cc51e5805647949e4566782d214ca9b5c7c526d53d0e01b80b71e854dee24b817926f54ce60179338accb09dc63354b7a96e47ca5dfc53709ea2efab31c039257a116c2339306a297452c23a566180824d52b2fd3cf08aa48f2b2ec447260d596e93e91210d564f6a983c3e7260e470a95ec4492579596627c84f722b5595e90b8173287959562799610a0330884157823c96130d24a6c4ab385e60d241974aaf86c62182544caaf1512144c5594ad9a0322b645848adcaca70144217803523ba01dc25b858d2ac158a6238934524ed582e22e9628aabf50cc93b53b98906140a979c05727221e8406950198dd2582a7a1cf4325e512060e8848090970a9442546a98d524062829c3e52abd0a7e14f9052a5c7037c97146778cee4ee2423c033108d21264e4884882ff119c0bf4115809a04527cdc0571f352f4605e8bd097bf00a45ef4c858ea23212a12c68d284951a62309468a337119c8cd544f8a9a513ab28cabb0df22c029bdd2f7290a1cf49bd4b27964e0292b27c1ab0182218a911d24d245e086c911453f885604dc248853e9f7303247dc564da8663f12b25c4bd0a69592601d81370922461ab23c18f2691591606f818509ea062c0b056438866530ab20c19908ea4d1497a563f83164d729a4c03f26925062b1ec0c72c77061c01b91acac7302047d3877d001a49dab1bd1d122f14e7623580b9225e4e748fe532f80a24cbab1ac3e527b158ce0e0836129d958c67f58e6aac5f1b440b985e6abe71f84af987deac5b09c42ff562b80724a6a95ec5cf23854aa684a8053053618cc95e92a8ac3311acb0c562984e2172c04c8457002e476c12f56278f82004c94d5355884e4d52889c623205a444ab12c1690a15588e1e78ef6889f113c2fb5621884a48f2b0fc48b0801587601b92deac3709349885619a0ee1744152801d003e115c05991db214d585e36896158db23bdab09c2691e11474600a91d095d31b8c57456118c3a0edc38353f5a7ee4fd2b07d1f11dfd58361d7825eac172b64b058b098e262c22b05c70f15b52c2638a8b08ac130b141a79248a3e309a476e43fb805e47c41fd526780ca084c9335607815e02cc009822f024e490c8fe5605969605e496d88010002580e3a39356ac0312c426c44078a92101a91dc48324755306a608514abff036406655fd8a9217e2afdc0c10e35435691690d4aa2b13d41f49514abf300dc92d55f7806e57d60c3925aabe71d947d384beabe3014420d858d00ed57be01783e300fe13a43be873d242d)) (q (ReplayFast.packedGroup 6 0x9ac0be8b4f011631643a189f11f9e45745d84259884a0122036c25900da2fba17ac425289909666058bef04b241ec5f78b9d005109665f7802908822d740af8bef05ee0bd4136865b04b1057e5f782f705ea057c1368a6482bf2fbc5ed815f190a0be42208b9e85f32dcc63a8bee82bf2ffc034c9c700d101b65ed8c8480d32fbc17c82f705ea01a45f7806d14d20be40af8b2101121d1441d832729f6301a193c02901821d4402b8465272210b484a841b04ee308c60f415f80da021417b82f5167200ac5ed90bd051e09646428c8d04c602245d38bab0e7a057c5db82f705ea0a3c8b282612a9231a42db905319010be65f78b9f064e302c0368a6905f21d440438745105e27c404289f32c2e528c5a790bd19392d3e27191ee85f30bd417c816902ca111c966803b27bd0c9e605832702d20bcc17c803b17890c9e5f7806d14d201b4042875113e6021c3a2882f064a0c8c18c8327169e2ebc36c94a3217a2ef25a7c4e90ea22d36b0b91ee95b707fc56d4b3d82d6063c4e04a6980562c820afc1ab232e0bd417c8b3c80db302c01491ab14d200a45b6916514d22db40368b0d02be52023d5c01325d5057e18c8323064e0c945a7815f16aa13a487d940f010229a45b687510052079429b950d170e16e44ca87a282bf00fca4090bf02be062c994415f805227c45bd84e30ea20bd417c815f0f562d92534c03b14d202fc5fb8b0d084e1d4417b82f5217a0a3c5c3825904c62d325fbd1ab005129a62048325064e29a463a805c94d30f9c83f45cf886e28120f2ca6917ee079413185cf0c6d2fde62981e494d32f6c64281e514d227ca5cfc029181529a65cf8c0a94cb525496249f394d22d720f2c9f303ca299417b900719092ece015908a83cb07945fb8c0a969b02fcae28b4d2bba41ec5c441e593e6299405f81e51862301c61b907b176530de38d844120f62d72618c9f303ca29945d59162984b119402b94210b22107a608c5870b3642a25d9cc572bd22da4aee8b2c975702ec0608ba78faa2f7a42ec85d214129966058a65173f427c0144a6593e629943a8802917fe2e762208b5c94cb2e740f287510b7230945908a6516ba00ac368908a94cb1d44532854922952996192832714ca471c02e4b9d8052453c4f941e583ca307a5ccc70f12b12e5e0158089223a15b25c8c5ef0e1e255a4fcc429290527ce60581e50ea2175c31b46df850246fa32fc89b0ca31c4c44b45cf96a643220f2c6330c5e07943288c8518162d4c2e7865f07de27e45c886df1641197e319862f190a07943288c0b16a6173c192832713e6197c4fcd50d2bd127ce5a982f705ea27cc5968a65007a2ecca0149f396a60c9419386df0cbe2e7236fc2f705ea00fc5d993828cbf2994a86805c8b9f0bdc17a85cf214e196e13b865b08522c8232dd40527062e422e7c325064e1b7c1f38a6508b60174231842d23923e5424b85490052196c17b865f05ea429c85a827709c213ec608818b184a1e4461f85cf1de11e4623a90430a2d1b7e17b82f5173a2cb401f84750fbe3e9c36f465196a619445b98b39173e428401f873d1f4e1e42328c651169e2c3401f94330f230bdc17a86de8f1f4ebc85046df97663efa328c2f705ea429c13b865113ea2c42328d0a10e7a3e9c8688b908b9f1b4c1e387910bd1079631786330b9e00c43288c710096483c4e480b722ce4204a5881e5227d19469cd8c850ca23ba45cb8c31186e1b4423a87e10fbe416c7d385e51f5a16dc13b93368ca34e6c642865b0ca20c6417b82f5214e09dc92486df13e631a464a8b9f1dde3eb41e3878e93e70bd4179802901862e645d38ef717561b644f9836713f12e9eb2594b918952e665d38b992c970f1c5d54be5a1e611d22e7c03327360bdc17a90a716a609dc60585cf16da52e45a745cfa75e00a417982f917c914a629483b902261c2432c84b088fb1f04009842d239211242e78401080611f48ad5505885200b401f8473270650d4a4187df04420d047d395052031543e213803f08e64e0ca1a933d0fbe08841a08fa7047a5416050877f294f0e8c07f900ca91b10a4a1a541f95fe1c3c58053b19596052454d45d5889217548e151158d96433a824c6350acd3f861d482c907bd3da61d482cb07bd3d261a186a2873b0e741ae4e4b8b8a4ec2723c6c51f8d36966d286d11b4135ee01880949a37034c63880ce98cb10940d44b5981b23cba544c5b50b6215dc31b4a87806241d2033c0cf00ce02d253ed64b0a7129d622284530bfd299e10483de86bf0e7c1af48b99172009a52ec44b294d295602580ac94170d0c80c4545855e273a1dfceef1a2e109c7a2437584120f721a5c45d0bed0b66779817b02ea392a0f7c1ef1cd605bc75641ef82f605d4723406b80d604dc1ee41c79416285a076c443088e14c2073d1151de101ae1a581ef09aa4c8403582cb058a29342d6406b80d60ca4b41406b81da5a1422482d92d0a03b4224806b059e0972035ca5101da1124221862903de11141a5806b26421354a8785ad00e31514218858480d70efc0f7806b09aa2a2407480e700e20ab4b42834b060e536c09b86490cc6295452e82d1038e0dd405d8c6494bb04dc0e3834b060e192452a81ef00d603b4221862b0166319252ac3a9045e346a1dfc01d01da1124b42968c85b30b4c12e40ed877e0b6416582d30696) (q (ReplayFast.packedGroup 6 0x2afc78a86a5110f518c7ac84271a551a9644181d1004a006400f8023026e21b45608873110e0d04352811c9583169c449488790da220c0128019003e008c439823b110e040c08f86a58ec2215c3528897099e531a443c883004a006400f8023110e12e4a634abf957210f44414ab98032007c8f64a9f916224c41bc8956953b11a486c4a9b863e414254bc05117f12a56023819901422a4e94190de952305ec5cd4a8f805a10a48334a8da9523f12545d30d1fed2a0677b82651dd11b7e13486df050200047eb4a7f885a4722531d05b217e1b44a0491b494c3329c0d48d0494bf13a49da919094b70d1c527c2cb2491292617b806d00d22f5a372c6c10dc9291e48d8715123129161a2902f146528fe27a84692bd928f62928538946719a435149f381fe0e6480647eb88f227cc3f5848894530b4c1ee42c587520b141ef4a09941228a41ee4a099412082c5724a3184424032186c103061928be0aa924a945b00cc89442cf869e0b3c1ec43d7868e0f5a514caeb05ba2822513c439211d28961059416944349ec20f49278d260c5c3fa84a291770d14a32479d829232023add123087a4f6a30dd2a30169185603082fe8be31d6c08f4527866e537218ac14906290bfe33a82fe86e31a4411294a682c70884a534105840a3eda048c2dd075a4d44a0b83d9298a41340e8820b040a07cc1988a910c2a1aec0488acb14662afc9b38a30812317c430a86c505ba0eb49a88fdb209a505c10281f315220f64198820b298a04140b180910de9058e35d86ad03a2143437e86910c6e175c2f68163149e292453f8a63144a088c29d8675124e205c2a8416382c62a6c9d88a3d062b03fc640416386f20dc456341058be20b741d68fdb26a20f6418e86150cae1b143618a810d761ab48269417040a07cc54883310416531430d86f514c21434548816303a222ec29384690c6e0aac2f685b108420c543ce8a211db628a47778149190239b46ee8105265928861bc8371145d1e765138a2106e60bf218ac2ed062a1e72493c0ff28c11e763488a5b148e297c11294a7109a4e5218ac3150f3a2a3454b88cf86e218f218ac315044608948358a9c9177115c011801901e5186e36280918c3a186c04890ba8be30b741d6935107b20c7430a86570d8a1b0c54086bb209a505c10281f315220cc40e894c5119e17c430e861b012222ec22b45f185ba0eb49a894c51fb64134a0b81d1040a07cc1ec833115220c7430a86570d8a1b0c54088cf0d761bd428686370be222ec22b852708d20aac5168a45124e28fc31e8af2945b2a3c5168a9e924f291480f48bb917626b44d7892706f2407a540c617271216141f4846108ae29862f88636948b0dc41b98a8094672a2c5498a45152a0e1480f461585ba0eb48269417040a584438381f3152218541d6935122a20982048c0910be243020e6c1cd272928b655c8ac514c228b4110879c919f233c5608a33159a4d9e07f906b8cd6047c3ac901106012a46363900f1f321c1c85184f500464d9c83548cf919e2a44363900f1f321c1c9329367812217c413a5351868e0f62118c623046218a2994d5f308e94bce2e2862f0c454b4e26f84d70d4e4d9a7ead1a705024b4a14fc29f2a49155e1e281771fa9154e2a9863b0aad2dfe34d8b7ea5df2f948ea52a9a9a611d28ebc02f2895471e31a85f8a37f2bf457f871515a5465eb1b81af835e54728b1c62f270145267d385b90efa00347e1511d8d361a6420b50bd88823bca7d4d44b1f523f0a859c6312701429e2f78952a13f10fc2f0508189c61b44281505384320a74a79504384e2172c23582a529e6097400e8025016a476c5de501588ba00dc0c294ab18b2034264ec2250c164102640c39f20ae06943d9c7710f6531d61d581ce98d30884159823c8c271bb48ac8613087e15a428a84972ac1317685f87a326e2141a62cc27320e9101e7778407017603140638dff19f63a44634803f0852591c9a4962918b1101e7778c5d088e116c7758c7519f602fc0188dff19023a4464e8423080e3bb264ec03108ee59b43f087df1c9e04ec3e28fa72ac64d74241818b27560fda640d56518eb3bbc62e845b1dd610a4223963b1d2241ec6ff9341268e062c9ae8e4e98d34c247754c5d806e4b0a62cce4f2c8a3bc2629c4e329ed312e2338ef0989318cc12680c922920be261fc2690bc620a44188fa70e8e3f0c000944a986f146413b86e90c5130c6028843500f1308e01d945d2339307e15292f2980f10a49f64bff81be061401b936a97ef55042ff4bdb80e617f25e2c1852bf1212605e8848962b0d841468b14977b172c22e8456976f1ad41af4833906627425d8c0e5233d2ebe9d793a2975740fc3fc4ba784ca3a423d3c66d0f4d2e7e14086ed0c25160e1da81ca8837016c2c1841a973b09c4a794b8787f2152413891f696f711741389674905b138c8ea86d126a220b25b9c7e708e92db614091d696cb11ac9544b55849a03149884b2d8db247ba590c0810ef9019e03380d294d319a423c880a94cb0a3c06c479b89e614aa091c1030245155633986770aaa204c3cd49f3820604824f8c10308f2128480a8120917b19d4a1482408cb759c481985fc880f093497743278906101a17cc2f9009e013445e42f980ea01dc124812c85ef01a403690b318ba057c5968c490db204dc6888b690056) (ReplayFast.packedGroup 6 0x76e55f8f1f15ca2b0435281db02b60b8c36d86351dd2034c43a8ac7174d1b6e572802f0d4a076c229844507d217ec2a486db0e821f1ca3183f88db72b9436d802f1502022236dc45303b611142fd854915ca00bc5608bd7084641141fc80490f861f3c55c86da97af2b94560802518f210945eb4c798d4a34f25ebd00700912afe1f38f0315ca2afc35283e928c606a2579c19924d52b960ad8d96957f056c6cb8ee90d4a076c0ad82e304d2034c43a46a587d23c340ad82e307ce3c5477b8abf15ca36e42118af3017e3ba41ee83c50d492bce78a83e702b62b946dc81db08a600946ad804727321f7c7d391ba95cb0f9c7818abf158f3bdc0bb807f22763c5255fcef702b60b8c6c2817d02b60b8c6c2807f1e2a0f9c89d8ebe858b0d3c1624ab982ee3bda443c0250032007c01194c68ebf0f9c0ad8db905c605e475f42c1845216120edc2630ebe0b8c0ad81db110e0fa455f8e3107ce3d646e194070e7a3e9ca458ef702ee31e463e8ab91dd2006400f94cf17a61084a31824d00ee505c16a82c112a623ac9498916957f056c3af8263157e57546cb4abf8ebe056c13188871dee0f9c6dc81771cad221e0ad82e307ce361475f888720c9076e171875f04c60f9c1f48abf03b63b1caea8ebe8db70b8c1f48ec708a6112c05f871b19ee3b64572952683b7056c171875f157e3bdc0bb86db07ba3ba41e2887f01a6098c045873f0fc21d0c3bb87450f26006400f844b08e6516c15c8421046e09dc03c80b5022e076a36dc26301161cf43e7845307ce112c1f480bf158e1b6c7ac8d2b0902549c7b58ae58ad2455236dc08b0e821f1c1f4802f28c60fe40d486da958f007c22582c305aa02c236dc54901161cfc3f087431f9e114c22283e916761b6c9038f7a957f0b8c0ad875f08a60f9c00f844b07d236e46c28dc308462afc05f8481196e375c84a82d522aa15a49999526957f0f9c0ad8db90ebe0fa46e1842305c6361477b8ee907ba0f1443f8947087a034a3afc15b1b960f9c7b082e31d9e1d7c55c8ee900920b8c767875f15723ba41f38f6107d2007c210927f28c52ae677b815b05c60ab41e283dd019e21fa3afc2e304c6056c6e583e71ec200bc77b8ecf02ee02343a087390f8e1d7c77483c50e8a1e4c87882e31d9e098c0ad8dcb07ce3d840178177011a1d0439c87c70ebe3ba41e287430eee007c22580b5031650aa3afc3e71ec2056c6e5802f07d23dcc1718453088a006400f844b004602fc38d8d3d28c63e1c02083f707f206a403190950536120c2a48f85022e0b5407c85f726461a143af415b82b63c5247ac74b26d61d32350d2bb1291056e17183e700320fa43508ee911ea4b7c62c92e10176056c7ac8ebf1a5638ac2138185268e39e20adc6a11dd2006447a92df01764b841f48ab91c62333c016815b157d2ae63508ee911ea4b841f48ab91a6a00b46038abe95731a8477488f525c209cc00c8ab918b2056c55f802d030a338caf99398957f1a8477488f525c209cc1f4946308a6111455f4ab987d2518c1718453088a33dc0168ab9157f49cc1fc4ab985c60fa40ad8ec691eb1a847748abf018a2b1c22983e7004a0fa447a8ae51eb234ac715842700822ae2572c3e90d423ba455f80c528c623d45638453004a096c16682c91c1a3424016921891eb1a841368ee886df23d447c836f123923d61b4836711e923de57288f70706250a572c36f06e6242255fc6a1157d2b1e2228019003e112c05d80b101320afc129887f10fa3bdc1b686e311312ae612d827727051a861718e9f07ce3c0c1f48f0d15722b1c15686370c06108c77b82ad05c60f141ee89470b36169c2c885a3129e23744a889550d42209a563c01924b62b0455c82e3055a0f7477b83c510fe023c563887f011e114c012818500e52b1e211894708a611142cd85fe95730b8c74f82ad05c63bdc1ee83c512a5221e17183e707d23b1c2118ebe8d4b10f44a342e38d4a2b9405c83e9110e0b8c5638ab91c192b961718d96958f518c0618dcb0846370a55cc2e31b2e1a940618d091582221c78a8ab9158e3ba4566c02d29062b2e11c823b005a301c1fb83f9008e44e4a98910f27061f7c3f18691104e09f47d387cf0e725694411918322d12ae65638ee91572469c7d387df08e63c5255ccac71dd20b8c44386a515723f147d387df273234f40618dca958f0b8c35280c71b2d2b16a53877f04790b8e44386a507d20b8c04f8ac50192518c0244ac585c6221c01786a508a211142258ee91582011c5628ac702d208040f393a324d61cf47d38fad1f8a09dc7c390bb233a11442258e871f32067c2988f80958f2b141718ac1008e3ba4443802f08a211142258023158e4e8c935873d03163e9c0b08fad1f8a3a1c13b8f87033e42ec7c085371f3214c2563cac502fa3bba562cac51582221c00c80232cd62b1c0b4918c958f108c0179552958b0214171809f281a1a92560c3e91e190b8e17188870d4a0fa470680bd28c63c54540906485c7021444386a507ce0fa406480c128c60b8a443c3e71e051a961f38f030d4a3ba4222801925861a945608887158a3ba40248d96958b1a94774801f08963ef2560c6a51dd2007c22583e91582372c5628fbd00912b168a7946295831a9455fcee9088a00649614ab9888a0fa46e191cf1a69221e1f383e91572221a352c3e707d2)))) (q (q (ReplayFast.packedGroup 6 0xe9c1ec83212a4a033444b887b11164e5442988130aa50c1e129862f07da0fa435282451d8e16141808227046e16c4210807308a611142ff82630ebe0d9c13b83068617006400f80bd1a390c1e1f393dd1df501ce18082530c5e09141b38227046e1a940ad845307da0f9c012801f07d21b342f785eb1df63c041ee8ec70b0a16c4210846f0fce1f6c38c86e90dda3bf412d807307520aac51f820b28710c061298453004a0c042f790bb04bd0c06129869503ca0c0435390ce86030914352835308a61144a6290af07b1094e229844504a617dc2af82450d4a0c2c4cb83dd060e0824180430b848a1a941a883470603265c00c8023209e03ca129c2450d4a11141f3801904a624141ee8c7904f702740ff809884a709143528453004a094c1a98ed884a71a941228ec7044e08dc2f985d707da112c1f485ad04a6161499183a924924d4419889290602268a129c2450d4a006401183ad0d764d441ec835123c203e2122c445048a0f9c352836711f231e44a9815b08a6009412f82530bfe2f14039425387da0fac2cc85eb0abe25544ab8ff91731091613d830b299a18641b3815b12ae25544a68665044e0d0c3468245129e2e4454085d704a60e141db861d12622544385905d05da088c29d8521118e153c4a5839f1026041c3bd461986ce056c185827b299a2e445408453004a098486c8f98870b0fb41f486191f250c2e1b390a684f70d9c11385d7123a0cd413d85f3129e0c0633a8553102e1cb4180427b86ce24741b38957044e0cd4138875f0bae114c22283e707d209144a785f71df23bac6c585530c5e0dcc1c288171e023bec498913d0f0a094c120827b121509161b385ed12a505260a48e6a847f0914185823e8ebf1a943af459f928e230c2cf8a8091af230c540859f12d1230e2cd859915811d7e1f38edc83b7076c4b745a993361c444cf45559fae266a1b3c3e71dd61a94640815a844f1a942eb815b07ce112c11388c30aaa1a5433c94cd0b52131c25a84cb11b2433c85d86bb12461e6c47283e7089616942cb92f306ce3d1c77886ed137116a6a6688e30ebe16942d4859712d226ac20589970976261a1b3c36711c624cc49e840b126d1d7e00c802311ca134c07c45559186089c62b83ed07d21d7c2aa938d0c420edc2d5937f0a1a26cc19f89971f5614844688987020e1fb4262897a8aab1d7c461822718ae1a942eb815b07da0fa446b862f1f26236c47689a5135a169c29d896b1332238c2058989097a12cc455897d0aaa2c2449548db867e1c4c4d489b10cce14eca0d48d788a611142fd909d13651d7e461822702b617ac3af82270be6157c22983ed004a0fac7fc825e9187089c46b88dd1186236c4aa85d712a617ac2d38593129a253c4a389510cce14ec2a788111006206442786670d460c2c1a28573113e102c25e894a9187235c853822798ae235c2eb815b118629d48288a810c5e16742d3859315822b1c1138b91129e255c82e86f90cda14ec463850d0a9e253440885211fda252c20581070945089e0ad88c320a229d4113909d11d326f438889ba844f1a9462b88c3044e29d40ad88d720a22a0431783e7003e0edc37c82ab04e2238c775901f2696407c1e380bd1e56342ca3f8d9891c70f9c1f48f29078e3d12461cc5711ae175c0ad83ed07d223744778ae51cf2188447588e511d218bc2d18599282a1be446f88e711861434290866d0a76238c2a7840b020e20447f684a298af235c62b88dd08a6009412d826121c217bc47550e182b639e47cc88eb21b318bc9474c5788a600941308c5720a242ee360923098af114c012826104b6235c0ad8c5717223e64947862f12a52e464aa89591722254a62bc453004a096c0ad8c57213a26f44d987110bde26ea84ec7150e2626fc2f789b898af114c012826107da0fac7cc900f1ff24a3c286862f18ae2c243418929136625ec4cb93951f56148442688d1130e3fb40924b0587722c12835c15b1fae1c543889415137941760ad895712aa1c3c4ac94151299414622984450b4a16842fb4f23a03e3c8c1e78eaca03f0f1c1e48ea098b7033462d48d78d4a114c01288d7069e3b6262bc453088a112c31786270b1a17da53ac453088a17f42ce8a7491b7114c22285a50b4217ea46cc75118ad235e46c86a507ba23ac22283e7003217bc46b8c790132082c47248d98d4a056c47788eb0c5e407c476870f11e223941d68707282a1b1c46188db20ba0d1c46c837325fe4e5280fc6a506a63eda7eec201112d3f5e38a89989f7b22ac38a889e9f6f114c0128ed9a4923b641ec4f7b803e112c05881f301693b661d382609d8f0c747ee4e7991de1c444784c8187ce0f1c76e4c7d8d2e1aec8674c79a76e362a62dc899112e1c5443f4bd792d625bc3878970948f291c4854ae595ca23ba563cac7135d2b9646e871511d92b1e4d6871512a12b064a3896b0e2a25ba55fc9b913661c4c4a946a58c6a056c229845107ce112c3528321065a1a5434b93e718c626e44d986ed0e26316c4cb8953213a07dc1ed4ab988a611441a990e107b52a064da89b30e2a254a352c63508a611149e883e7055a1b6c352475f93721c4c4d946db85ee459a352c6a508a60094137825e8d4b18d422283eb0d8215645e042e393721c444da41db80c222b20adc3e702b6076c6dc86a51a562b043af913d1ec1) (q (ReplayFast.packedGroup 6 0x244c466896311ce268425d82b1067608844c2810708f2102c25084d30fe6229c3c194de850f19b42ef828707e20b0a143c8df121a0a1c4b242c3921e23844bc828785620cec110853b0f0107ae033815b07da0fac171891711a2131c25d839712f6261c34981eb1346168433d88eb09a63fe419d8221056622a449f81d705da0db44f987bc83d701cc1f881a7899e25a2047c0ef00ce01cc0128019003e008c267808f1166166445c83f1098e22d2047c0ef00ce133c00f844b016a069c04785a503d5023e47d808f110507ae263807303d622141f88599111507ae267807303d60b540fec599098e240c1f888fc83d7006400f88c101a1076646683f11191069e1008879040221c40778067099e07f410081d1110621b407f85a510e6018411082b3200904264b2859311bd019e0ad8715077a007c22588bf15021554471810900ce25043639611016a069c4838fdd112e023e16a808f019d069e229802529dd019e084815b077a1c5435a836d03b23ef4033833301d224aa033c15b058e15541768359077a238c0f588d307322a0403386f90a4226240838287120e0b0c1ae87af0eaa069c1e78eda850f114c012826304bd019e163855503fa0bb44698399077a2a041f6844b07d2291c44b8067120e0ac41ce87af0f621eb43c587bf07a20a1c10e82250b0a2b1a143c75503260a1a163c55503fa234c1cc88e3077a2a0422586030c2e18745638a47044a225c033890705620e743c3828880cf0b54047806683b30db435a82ed077a056c38a855511c607ac08488d307322a0419e81d701fe07643aa81f1834e185c30e8ac7044a291a0d3c21d02b62a041f683e90b0a2b1c1128223148e2b941db86f9058e1434155809f034e1ecc1ae41eb82b62a041f683e90d221a4c56389890c2e161429083290e1507660ad87150212234c1b683990f5e3fd2084c15b11c615540f58a3c81df056c38a83bd0032008c0b4838111f22a042aa88e311d203bc45580f51f320cf40ec894105da0e5408488d3077241ac2598525271218744c48ac71f1e291c08182252015042607f8bb70be21eba077c16902b623e42aa88e311d20ef454083810e2a042446981d5126e0e6407784b7125607c44c482eb066653744a08693020e1e5c80886c7201e40343b687bf2c2214340d383d104f2291a49bc50112f923e647c84cd09a61354352896091f305a40ad83ed00320fac011924d01ea131c26584b50b52265c452905913063fe42c7833d03b22394349810312722644111811f05da0e5480441f1870205a400c8023125603cc19994dd0f2e1e645db88d302130ee40f8810891b30ee47ce48c189a601e2352c0730ceb265c4ba85990b5b0fc44c7454f80e616842d2827b93460fc44bd40978b522532039c0730dc6025c2a7816900e6056c1f38019003e008c1f4827b132e16942c785a30d4a01e407a84b50b5a22b44c5896f11de19d44d746a5812e01cc0ad84c3133616b646c898312c2102c4c8427b812e153c0b485ac812f09ec04b88c08293132444f409780e6056c13d86a51502153c0b48453088a009400c855511c623a40a4809d012e0b5431b861d223105262a7816902b61a942aa88e311d23e642a7816902b61a942aa88e311d209ec54083e70032007c2258149282a18cc30e8f2328d607c40fa94b118b505261f388f90e2a25040a488d291f30f9c4a1814911a923a6228802302ca0c540b048e391d21c5438989be840f081c43f48db8d2e1aec0f290ce86d7236c4a6414986d6052246dc99f0e2626622a7c54f04f6230646086a512ad153e460854e91b30f9c1f486d11ea92306039815b07ce2ab233ac0611a41153e35286750a9e056c4dd8713137e09ec5408453004a230412d8453004a5844363825e9183056c13d8a8100e6226404782d504e91d7e16a88988ceb1a94a6688c1125a01cc3af89a70cea23bc46c84d31335236645688c3096a262c08184cb03b6404a461c01900464efa3afc3ed07ce1d7a460c5a5136921d62cc89b48ebf19ec2b346a580e61b8a30cc679272d153e2a788bf116e16b626980230032157e26380f48a9f09ec458807302b61c5437188c0875326cc4dc870f136909ee13d807302b60f9c3718aad13690d9e1d49488860f009489a42d3830a0f6ca6583a724590b2e16e83dc84f709ec18083dc84f70b2c13d835305a63eda165c453004a0b2c13d802506a6114c924825a84f70d9c229802505960d9c13d807307ce0c1c43a820b120109ee222801904f50d9e03986e305a6098c039815b08a6111401280190c6e0d9c12280910c3a09d404b818322310d9e1f38eff088a006400f83e904160dd41018097296222643698da71dde345c1df95dc862b1494807430b8032008c07984c901f50c1eb078d8a86030b4c229802505970b2c12d42539fc2096a122c999133e1c3c4cd4227919622dc49c8315114901ce12286a508a6009403983471db101ce35282451d8e01cc129862f03ca114c01282270bda0c04183845308a20fac19683ad074e1b2c2ac43078556096a180c2270abe094c2cd85ed0d4a091476383dd00e60c040f2815b08a60fb401283eb1ef60ea4924831f0642097c1858ff917ae0f9c1f48ef91df6109c67e422784a61a941228ec70602089c11b807308a611142ff83dd03ca175c0128019003e09c41838f7b04c2) (ReplayFast.packedGroup 6 0xe7c1af879d0f5e1434a0886f527121874446822510f10cd619a8203041621ba19ac0250032007c01188b703fe531a17fc3a726a10b0e033895505fe2662077d61104b5025e033815b0dd2025c12283a901de1c3c4aa82c305ff082c44b42c382b61c3c1ee82dd112d076e1a383a707b503be0ad80970dd2091403380190046255c0ed82c309a203bc10180f481df056c04b86e900ce255c0778347048a0b0c228844b0a7212e4a6585348587076c4bf806712ae03bc1a3815b012e1ba41d481e5048a01cc1f683e717ae0fc44d3868905864e4c171904914cd0b8e00c802301e9076e04b806712ae056c37483a903b60b7444c41db8dd2056c04b83a903ca019c4ab80ef0d160b0c122834703b60f7a161c45308a20cb41d3911484870eacae741db84162262077c0971376019c4ab815b0dd20ea4496833901de164c4d7859d134e51944268819193a582448d40ef91de03bc4bf8097125a019c4ab815b0dd20ea412281db098a23bc4d389bb067209142d89465070a214c48d878314162424512889883b703bc4bf8097137624b4335833905d6056c37483a9048a161c2cd89af17ae088c34784c909661a8c456898b109a040c2058819201a1bbc2ba40ef812e26ec496866b0672019c4ab815b0dd20ea41228073048626bc351884d10320b0c477822305c6166c5eb80ef084a076c44c857506a208247f0860b12350b8e4dd83390cd61a8c42790110b62134433b88ac8587056c04b86e9075201cc2ce85a7134e0fc45eb4243812e056c37483a900e6161c121428784160f7a121c9a707e216444b740ef812e26ec3358f4910a61e0c19c869e812f1ba404b80ef132e0a1c26382f304850a1e0778997098e25ec03989290976133c269898712d222a413d83370b42162447589ab00c2102c4f840ef8b46166407789a700e625bc1f88287133503be2cc81e5012e1ba4077898f098e090c26984c70032008c07c40ef8b46056c374868f08a2006400f844b07d203bc10e828712ea133425a88a50b4a260c295858f11ca01e4081899100c20d04205822328be2cc469788230de21ea2143c4d3098e12ec4b982870b4a2382143c8a30032007c1f4823700c201e467f840b0b1e25e210ec961098e256a077c1e5012e0d4c374807309060fc44b0858f0b4a259446f8243123e03bc25d895c81df0cd4111807307e2258410e878501de08f445082ad06e9090e34a845308a2006401184d30cfe433c36583a7272603d210ec823193a293c48640ef866e01cc1f8872d0ec2538c18688fb03a228a204bc6e900ce01cc0ad8097098e254c4a48599099e253c1f8894680cf01cc0ad83bd00ce1ba4388809711c60b8c26784c70b32023e4b7897f07e2269a033c067137e056c04783bd13760cfc07789a70cce087437981a6843b019c4df815b011e15541de89bb067e03bc4d3821d158212e44c586670d1a50541d988d512860e6417681070f3e056c54081d90b4e2b9210ec9bb00e6056c1f8897f28ca213442b88191fda069ca0a88d50766250c10e84b313150876346810728c207ae0ad83ed07d208742c28ac7044a102c52384a30a1a1be20d3ca810c06187430b8a47158e089482040ef83d6056c1de808f00ce26fc5408587158e15544dd833f01de069c57281d915820edc30e96110e165054363850d0a4223544a1898b07320bb42058107124d07ae0ad83bd011e019c4df8a810b0e2b1c4dd833f01de069c57281d9158201cc52382b3050e2424161824305fe180c0f542ff8f0a215c3bf88190ae218ec35142c387d210a4212889905aa3cca143c33f18d20cfc3bf87850f32215c35183ed07d618e43318fa11ff2250a0f5c5ed0ebe18da0ecca81044608845638385148d069e0ad859d150103be047815b077a166c540408f80ce21d403389a700e6266c267896f07e2131c4bf406782b60fb41f480ef00ce023c0d388b70b52265c31096110b322644363898f0b4a24e4472836d0676088c2d189610d4a1334452806105fe03c449141a7811e03bc0338073098e07ac0d384cf070a0ac425d83b70c3a5844a0a870b0d5a1b1c28684d30b4a0a1c0ec8399062a23844bc88a312e60b0c49a431587e2239c4d088a7130a24ec161c33b0446040c20582ed124d0a1e46f895b12c622844ae893312ca0cec111866f02061a4c23c82ed072a3eca0d3c1eb00e609ec0d341eb82b60ef41f683eb0b4219ec2c484d30b320b8c4bd88eb115226ac25d8ff906761a441118987127e11e408182ed072a0c5c3fa84a10816235a047c0ef00ce056c039808f050e131c16181eb05c6133c2cc82b083d701cc229844b09760c54a0a88d90d5a134c26781eb0b12166431341eb8c0607ac4b488df12b6258c4ae89330c2e19bc23c82ed06672f9c4b241eb84f6185c16383f11226239c4d088a7130a07ac49d42c7921e23844bc88a312e624d40f5c2b30d22018408181ea8587133c2d2854f12d10ac64b889a907e22602143c15b07d216a44cb89110a52260c2d2899711ca0cec11082b30b1e16642d18991131e2584352840b099a15cc45288230f0a537a047c0ef00ce023c4cb89111196169447282b302b6265c2d483ed07d6163c2d1899112c21a4435284cd0cfa22947fc80ff00c224e40f5c2ed2525023e077806703d616940778067098e07ac0478599099e01cc2c7828712ee))) (q (ReplayFast.packedGroup 6 0x167c0f545a9861a22242d484bb0bbe167c241833500e6056c44582b107e21c4c4b545df9112074c1f583e90d7640f22cfc33502b6194444981d30d02167a2d4c30d0906224c444852709b50c3619a8889099e12e4268830d067a0cfc455430d83a60c342d48681111516a619a889302b616a4389859b134916a644981e503a631f42cd89a887371a043428924861b224c0f281d3061a225c1cd85a918f90e6e0ad83350e26226a186c8970ce60cd4449815b03a61a8c427885520221cac7c894e507920c3481588fe861b224c0e9830d20562272179c2f30d0a19821cac39b072a25121f3c3ed07ce17ac2b345ad84ce3a6a2d4c68510f50cd619a887e8b3f236c44d4335866a22222bac67918f90cd619a81d329b60c2a19ac1d3066a1b8c31a8892866b0cd41ee45558d0631f22a7c4251a6d0cd60b483348a4f01cc2cc84cf03d512f621284bc8997036470c44bd8846343a20dd3f51b250f7e06c8f5c85830fb41f482c087770fac1f4811309610ea61a2833d12a90d7635a839506da0d721cfc3e707d23b8476f84231db9019e03380e912ad025e0748097137d0e7622a936c873300b4a1743838d2e391a1c0c43928610de61a294e086eb00bc1fc4373868a28ca0f4c1e92a850d7e1a9901a80e308b40384339806e558a19bc45926990c5e03686da860f118c20d40e98d9a03a2180c01726250bae21183ba814700ac05142e3849e313a161c23b28490afe02b9468848b04d492142418b72513a113d567224108260e887d483ef0f94ace41f182f64c3a0e9c89901d307dc04b89b901d207c41d683db03a603a40f88351068e22a44949395109e40442938383120a505c449420781b20342101c453004a080a0e9c1d31365080e168825a83ef07dc07481f107b907de18080e883a7074c26380e906a61a540f8809700e62ae41ed8323075a433c33d84cf056107ae445888307e222120e9c1d303e203a404b89b906a607aa0ecc5ad12e9074e07481f1012e006401181d903ee0bec1018a0909aa074a101c35320360b742d1888283ef03a41a981f70b4616640f2869501d207c404b807308a61144158892f0cfa076c88a41f781d207c40f541d9884203a41a981f10b32025c03981d9099a0ac40f5c3ad07b5076607481f103ca1a5404b81d9084216640f2869500e60fb4325867d05624b4c7f241d99572433a0a4c22104462452074c09700ce01cc1f683eb12b203a448e814912a616642c781f7129e254444f833703b20fc44a4867d1ff2169449888dd06e6088c30a41d980ce05244a981f701d20064011894703a7132c07c414980ce07c44a681490a71069e0cf8e428293019c0ad8955129a03a448e83390ce20bac04b89590a1a1484292894b118e041c0d3893106e6052444f81d3158207ac40a81d883d7019c4aa83390e521fba0ecc4c51291074e033895505d60ce40d3893103a61fd442a939483a7019c4aa81070d1a056c540809712b2128c205895126d2185c0f541a7820e019c4aa868d02b62a0404b895907da0fac3638ff9076658443018617148e2b1c1d182250ef60c5c40f87f5208220544a7868712910526033809712b225544a685211296149446381070a1a03a448e833909921fb44a440e9812e019c4ac869707da0fac179820312aa19944a680e91162069c8678ff90d5a24c454f81d91296081c2868525118e05241af810703a61ebc44f87f1099220544a4420780ce07c429c894c83b30fac1f6809700ce25640d38ff904062554332894d01d222c41f48529097a231c0a481d3113d069e033820312aa19944a680e911621a2c280894881d3019c0ad809712b203c44a480e9158212e44a581d90c961a2446c894f118e041c033895502b62a0404b89590b4e2b941a186a30fda21342868819034e1c120ecc955158212e44a5868d15020bcc34b83ed07d6433c7fc86ad12620bb42cf85a70b22253c5728ac70a760d0c53494ae81d3019c078894900ce25540ad8a8100e60fc44a7859d15ca3d24429878303b203a444f41d982b62a042ce8ae503b2019c4aa834300c20902101c06712a6168c4a3806700e616644a783f11292131c4a641f180ce080c0f8894c83ef16644a78073099a25241f884d5128d07c6033820303e2080c03381f7098e081c171420383ee089c1018023098e006410480f4844f025c11383ad133d089e11381f706a60f62113c227012e0c044dc83d303ee0d4c00c801f00460914383870b057e292c55a42bf88a2112c0d894e6848b114c18382bf2d12089e0ad8097060226e401283b30522489c36a86d11de507de113824506ea0b0c04b81f7110d0dd616e820b132d0916113815b00ce2a04122863320b9091603382c3129a091404b806706f22562113c09700ce089c4ac894d06ea0de629b900e86eb019c113894d06ea07d443f437580ce089c161894d048b07440a481f1840221fa0a4c067118e24c435a894d11622a7c1af87af0a0225240a4839f05da025c033895902b62a0407f81f12821089e0ad82c303a2025c22880250032007c011833502d207dc1228997298e0eb404881f3020a24044658161114a0e1c7cc893905da1ad41cf8bb7044e1ebc28694110dea4e2430e8991044a24420fbc33502d20744228802303ee082c104816110e2226c43683751f3221f21bac0ff075a224c17686b506f2) (q (ReplayFast.packedGroup 6 0x1ba10ec06f0032007c129821d00f1094e0a0802483fb0094037810903a60fa4036839b017a050415681e5064a0c8c2298019003e112c03c85970c4614720fcc1e700de07f433c80250d2a04241f683eb07d21aec63e8ff905e60c8c036839b26fe0ab40a0850d0a6e53140f2815b03a20fa4108852903f222c444f891d1262233c4a541f9878e261c454863d1251079e037802503a6080416d802503a608040f381f900de07f433c810908a2006400f844b07d2094c03c839b18fa14c418681d9863212d40ec425380de08762d2899683fb019c01281d3041603a44cd402580de074c0748025012e019c1af82dd1369009603781d308a6009413d81fd06a6094a0fec27b00de19e42298445068a07f435d821d0bf61b720fec34500de0c2c00c801f0562169403c806f068a0ac42d2858f03f90ac6158806e83fb0d1413d810900de19e4185869503a60fb41f585af03ca198436082c10d420b141ca81fd097614e4286831511c20b1c15a82cd073d0b06037834504f60fa4084815b08a2112c26384b50a560c3418c86e307d2074c22291f70c6a0b04068839f0dda02ac4798959056a23c21a2c30b00de16644cb84c7118509ee037834504f617cc3714345898e40ac4cb427ba05609ea186c30d084610a4697430d8a9e3db2185c06f099a134c16282db8b32265a162c1d902110ac64cb8287898e09ea077ce491ddd01be07781d302b60a1c55f8997041601bc16b83dc80df03bc143806f02b6265c0e98abf0416114c22583e907ba0b249469559044d0a1e03780ef061a025a121c28103d700bc9294105808e09a4920406f81de041414382b1020a03bc0e9845308a200940ad8abf00de08040fa830b233a40ac9c5825e80df03bc082815b157e07940f582b10d060fac084806f099212cc1bd848307da14e412185b10d320e1433086c12d15090e228844b0a6a062c55f83e90d9a074c2c982db068a034c0688429084a0364a7f8ec11cf617bc0b78a5f16120dbc777410581de074c229844b0486082c1f385b5020a0b14314424383a6090c10282cb83a60b2c4cb4243821201bc1bd82b101de265c1d488ab048616c4476838500c20d0448c8221117a536c495424383a60b742228019069e164c1218a5d0c6e17bc1ee904d013a3dec06643a9932e267c45288bb109a20641d4834f0b26090c4c88c9d12210ea645d88550e56074c16e88e500c204740e883dc8487074c00c80231ed2296c0ff80f280df03bc121806f050f0dac0ad406f83a60a1c0378205059616d2143c2b10032007c03c94db049a074c011904d01e5090e02f837b03d6042407781d308a2007c22584b3099221147fb824d0a4e164c0ad834504160a1c1218538868b0d141ec89bd115626244d683a90206102c29d81210eae20647f6856f0dda128a1ecc667067e1c4c351898d07b222ba1a2c9551296227c0818345205e22ea293c01f108a03bc0e98453089604143148527157e056a293c20b1fc10dee07789a506f6056a1ecc85502061cac090437b93521c4c4a7898f07ce268a18cc99f1196144c4c142fd85024aa2160cf1308463c2a158c0ef012d07ae084827b01de0ac40f581d305821a8416e833503b10b06389815a820b16d416085aa81df0bf408280ef063216d40e9806706f60eb416b828687373ff49b2437b80ce0d3c2da4347868e10942118d38868f34c42148f6e8667448c2da43198d76478408280ef04f709ec08442fd81de265a179c3ed07d60bca082c0ef020a0ccc18c832300da0ab417e83d912a50bf608280ef066601b419186bb02b61c244cb83cf0a6e2f7a082c0e90209073618e8349044d04164da80ef83a607940e682dd01d2041419989bb01de24b41a3901b0416266a077c1d303ca0ccc0488453004a0bf436380ee85fb074c04880e911ee3f6c81088ee820b073407481d305ba0eb408282fd115a26ec4d388bb109e40441bd940112590dee0e9809105ba114c01282ff04bd0bf60e981cd0122114c012938d04b507360f2810900ce31f42aa83330d0a07ac350837b039a0bf449041cd82120dec19f866307e207341cd437b8d0a149c1f8892106f640ac47e452787360dec815890286671a0463e421d83ca15d4033410982122582101c1d30592080c0e9410992d2042446f821d12d60d0c0e9815b01d225bc18689630cce1a8c42987830666149c2f786370b62185c4b88713144a251a293c96b11be23ec505890d070a16c2199c1d3059a0b54486901911f5087646f81d303ca0fb41f5869509a6166425d821d01d222844b1895d0ce625bc1a081030d2611e433c8c7d0cc225c435686c112660bb41d083e7128e0ccc16682d5121a23ec11087331f410cce074896f0d2a07941f683eb0cf219843608933066617bc47d82b506d23b6a199c0e912de1a540f283ed07d619e433086c112660bb4356859912c618dc301858f06650f9e0e982dd0669042608485a512d504260e982db01d225bc18689630212251c19ac20b07b9042633380e912de056c11b810903a60b6c0f2833f0e261a8c4b8884d109e4e3463e8819202224343428225123e41047c8860311f617bc31b430d8d020f9a0f5c30d12f9074e44988890a4e07ac442889303ca074c3418c7d066a197c0ad459f99da108c6774527898e149a186c96b07e226920f5c48300e60c3444485a909a6) (ReplayFast.packedGroup 6 0x4e648799586894700c40c280df02762cda24fc6d5078e144c38c44538906114609d833888972f141d0c2c501a24c9c1d04411a07e1f7a1d0c3a11d2a390c20881ef1d5a111675d86d908ea13a4a4744119c860fa62748e9b1d2205d436c948f27310e861d082c51d2a03446f4803124b605a41f443ed833e59a21f4c5c51c8618bc749842327fe40fc91e84671d310e8672182c501a20e8499383e887d72f94ac343e987d23a8c7558ea11d520f94adc939887d3020c16283e91d8a3ad47578ec307c613a4acb43e981060f941cf84e90776565c75d83651bed0eee6fc8ebd08460eea1d0c2c501a20e8422e91e68743390c018925b02d20e841f3cedb09d23ba41ecc4750daa523a1d0ce95058a0e821ddca8d1d390ea6364825e873f0e7c6f643a19bd23a741b28e92873f3acc1b28eac870b1d9c8c84365a68a3f12162d07b06ca0e1422d82c52c310e562418c52858b08f41b28385016e006458e845b08d600a4162438586ca4e841c241578032483c22e8fcd02ae44fa1c2c39506ca08f4675838501b10e561b2823d016e33ac82180d886cb0d94993839f047a339c1ca8cf486cb0e7c2eb80d906ca08f475a8ea11d7a33ac01883e517b200a41d092bf1c850e862dc958d10524444756439f86ca08f41cf8039262603ac679439f87362dec6388eba873708f4672439588ea16e43f0905b222233a21b2c23d016e3392130c29b08d602cc84a801d27e2174413080530c66091c59a836505ce1b1c0df8fe4870b0a941808b9c86f7172c5ed436f8d3234521b5d501002611ac05d863316ca026422493e686bf15a4a7e4345a85a44d2158c08107ca1f843ef87e30f8a3e9c3e787391f5a549c97e86070ef908f611e8d731d2a2f1c5e182b1055a0d146f483498056543a1a2c2b11d2a0a1c74e83358c6611ac4f4910e847b4c2411e4325a21e0894213933d286a0d04562431986320692177d2b90c3508f617782b11d2a3a6c749802d178e2f0c15684272272443c8339553267a1f9c3ef87e3044615342a587db0f9e1ce481193a707323a7c23c8341047a1dfc40c8731104e1bac367871686331dbc3f8849e8617109c83395532732443c99e853b0ce61f8c11187390f020d041cc42f189ae168c26c42dba0ce554c339921c85633a5415882db1d1e3a6c89c87e10e7e450c6b942db9d2a0ac49848e8f05b60bc4301830b26790c56ad590668617109c74980d9159637a216dd1390fbe3e9c7498e9d01b23f146f442b1a9f23a5418582b11aea3a845e68bcb0bae0baa158c30b1d2a175c158802b005a35e2158c42705b60ac46bc430ba62a0bba179c02d05b50bbe17782f1805a3a4a177ce931d2a175c16dc42727324cf48339553221e1f7c3f186730a761f3c39c8551274e0e6440b81030682567a165c4272b450b1e0be9132856b006401c92bd08b60a6c23582b4858b0a942e882b5856a115a160c64f09f50ad622d8039086e470c7ca86c525190ac65d3906283f3137c0fc84dc850f1c6c74a427b88ce2cd212ac2a5221217445fd42538032037c6374233830253a210ec5cb04c1081617782f10e3d080e0cf817324d507f65d3940683f31a1c87f41f384ba07b61b191c283d3120ca3341118032037c01b816125c6073c12a811083cf12f479984291a1907662dc8fd483a70d24990415ba162033a0a4c019045a08cc013412380320edc1154109867a27cc42040e980a2118c5fc40ab885e508204bd55104c101ce0bb826b0115019e0bc8af280330064039401f808e557a00cc019003e019a047d3992676104203cc5f508e101be016948c80c3011ca42401f81d200644cd801f098e1314037401f83a6080c19a8997003e00640e9809105ba03a403085990b46023a030c0e90032114c222806f1376169c2cd85ff0c6e1874477897f123624243348544803f025c00cc01f00f202ac00c810902b5006600c81d303fe080c1ee402399be33ccb368cca8033008c00c80ab00f2056c165836a8047007c2d180ab132d006601184450032027413886e2804702ac03c801f03a6056c011820509aa0daa011c0ab132e007c03080ab00f2048c10881d30032008c16e80cd1ef6296c079412382b6074c0f98109932e168c1b540f1939a37242408dba8157007c26780ab098a134403c81d30032008c0ad80f5040240aca0b8abe8157008c055801f09a2006426280f4815701e40ad801f03a60804267812301e2114422584b90a7214d40f48109157e143437184d1087a169c2c8863501a25364055833103b23b6c0f3814903da0f244aa889f129619a481281190fd907b61f48ea519ce1fdc75141e791e207b447641d991e607640f388f103db1c4c46e41e7856a0abc48541d992aa0ad44764123803e134400c8023098a03e2084c98112fa1c4c4a440798dc601e42eb80250aa901e600f8451089601e426084d1132e18bc8198b050a5901e601186970d760bcc00c80f880c310f400f40258ea2302a00fc1f900de007c269802303ce00642af806e803f01bc33c869503fa433c360801f00f2265c08483e9061a079c012806f03a616942cc858f00c207cc0ec406180c20844261831880c307440e981ed077622944c18939132223944cf806106821a4c081812305da0e84111900880f301bc084844b0f3612d433a401f80de006400f825300f216942d0821d050e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x163c72f8ee92312063c310d28303e1187623393e71f8e115a30bc3dd0a722b4a25fc029253e117421e862f0b8a042c25f451d8eea09c462e44bf9c023bac0bd8a951dfa163c9948e50877f17d41c4411b82b6046c94f8d8b027211d4018929f00521f843ef87651f4e0efc6168b7b1c1e011c25f92771f5a4c0c72f8f2d04ee062c1388b9d176a008400e821906c25494891927d26a50efe7d3876500624a7c5bd83bf2c9a496c0b48bc507e7386c6ef84e907b238aa1dfce29097e2f1473b411b82b6046c1c4d4f91b15046e23a93151dba04e41c483bf084e046a1dfcd292c9a330a1c4c7e70fb61f8485f813908ba00a408d84271a5234ac1e782710712349437687190daa0efa1c4c5cb165e11a42a7845709c213d42788cd70ab205bc5fb411b8fd21de43ef87cf0fce1f6c3f090bf19fa3c0c9d383cf1dd605eca3b86d52b6a13ac5cd80ff0e3a046c3f6415b8272056c30b85c50c5e0fcc1c442a7809610f4aab884504920a9a1c4c42327321f7c1c48d49008e58a41fad23d08ce36421c4c7d716c210f40259557108a092415383891b210a9e0148bad054d042e23593e702150fce31785c508464e643ef83f32ada37f40239629247a119c77143f38a3a4e643ef87cf0846000420784970fd21de43f087c5217e10f4317805f0b8a04ecab683f31bfe58a4625923c87e70f140bd947703c603fc1f983f50906121c26d9013299a0f7456143f38a920fccae5834a8a3b14749cc410b806202dc085461782b617d430acca700f300b403c45fb82f605bc66a45f5806e410c2f9c0d1262517a619c950721f9147622e84230fc21f145c34079a7321f8403c87de82b7108c09c80290a3a056c0008005087a4e6404787e10fbe42fc3e7840f092e17a46ca8b611b0e0d9409d8d490096555c42282490be6556c6af80df224e0454891910d06c24f9405a45f389060fcc26d85a50b422b9a2f4c4232ada17a46fe966d178a39322f4d3990fd21de43f08765217e1a4421183e50be615ac1b28b8f1bfe05ec1e2947703c603fc5e28dd909d20b2c95385e88be7382cb368bc51cb5056e09c815b0a3917b629c8a0082b7108c1f293990fc21f141fc83f70906121c24285ed02b64e643f084231b0e17cc09d966d067239320adc54927321f9c3c987e1087a0f9401483650be635245b08b5f16b600cc09d804b2ad64714aab8845059608dc1248d5f01be449c07c8d8929b20f14a2d82bb04c609dcaa3815a8be70f9409d83392ada2e3c5c98dd90be3471416545eda17e365460e8c2102760ce477a8e5b02f613a416587a70a0d147621183e502721474000802d19f2341c6538b1f16464e643f087df0fd233ec04790bf0f9e1de40bd83c528ee15ac20781e301fe2f1466884e91ff60b2c2f4d1470a09147609c842327321f843e283f7090a121c24183f90fd21de43ef83e500f233e46838ca7163e2c8c8e282cb19a233ec19c817b078a525a165c083266901e621187c507ee1214243848307f215243e785d707ca0104185933d221e59849d3823704720b2c2b48691022e125c16d850d09c6147403c85af099e264c10291c50f45147629c82f088a7172c11344458b8a119c07093230c4e1bf438185770ab2198435383328737119c2a7413982723a521c4c4e3071104e609c851d088a0e6c22980290a4f00d4319843b049a559c95e813b1fee089c00d803d04c64224293816924121f42293c0350c6610ec12691e7092204ec7fb844300364efc7e9919909b51476229851d1d3a16e47d18e9089cb2abc8ad428d849a0b34145828d2cb50c662dc804701020f9423983bb2706574c3f087df050a07dc7d387cf09ca4c0c2078107063108f60c58277233504e62f48139019e149c222823d19ca17ae01a843725f21244852813b247e4c44221844923a20134027859d0b1a03e49f3902d1565134e2aa84fa854f0a9c26945e9888a08f42938ce50bbf10e4025846b23ce42947fb84490b3a16344b3401980322a72115c019045516b600c8bbc8b530064b05458f803249a22bac019216915be00c92648abf006483f455580321af22a7c01925ad151600c92908a7700647e044578032115a013c019004d149e74784530a3a3a745d384d91d3d1476222823d0a3a4a7c74d451da9f233ca26ccbe52b01134e01492b91389131eafe90448983093497d44bd8c6a172c1378226896b3eb413b824d2aae00749134453827235ca113c24d087a3fdc00e804f04b644d414682270d564512222c1391ae63a4c748817d2cd50fa688f89c2873f172c8fd4139897a04e2162cf990c662cd209cc39f058a586c1cd407788423eec03b807b0e7604e21ddd5b908e50e7e74a8e8f073e12d41dd839b1d220fa42298e4287d33a440ba83e908890e7e25a839b073e3a3a25ed327073512d61cd803126260b1616280c50735112e891829e87431f7c9cc42c59d1e0e8416280d108960e7c99383bb1d2a3a44229c4b508463aec23a86d90fc242fc82d9111087e114c28144b58c0611cc3ef8fa726061f3c9dd810727921a447d6827907461f8482d90bf0b5a051c74d86d9222217a421f85bb0b7a410440d88210ee2069424c85030ce62f0c40543bb858a37a21cfd327073e3b1475783eb1d850e7e16284b5073e12f49cc87df1f4e3f141dd44bd9d7a0fac75d44b59be237b46fc8def1bee) (ReplayFast.packedGroup 6 0x11cc3f387df0f263e9c981818b1a0e04cc0618d7b041a098c1de82bd046e58da35ec43d14591a86042840900ea061c01b86b505624c24042840900ea061c01b86a10842108c36386bd01720c2404a826309b234aa363c1872c9a1a9468546bd8842061c34386a58266030c51646a1a612175c042840900ea061c01b83e508e60eec3f387930d4a1a8464c80b901b2335c04a8e5f17a246c413192028d4b074418c46a19bfa11cc3f0905b05bf561c6ff42b1810a102403a8187006e1ad498482b10d3e0b7c35080d91e011a8634f82b126120b7c3508f311c32311c60e8325805a01042139383064a59a2350c4271c162b3478042df884e02142048075030e00dc1f282df193202e406c809504c6295c1dd86d91cd50b7e2138085081201d40c381d106320f9421383bb08e61f8c39c87e10f8a010401b8e0121ae037c6ec42b18d3e4c2435082b120f60b7a158c085081201d40c381d1006e1a9415886b5818e46b2158c4271e5e31146218e17056211ca352c42708e61f7c7d38fc505e6389a350c69f26120b6c7b3469f806e021420495f500e90b6e16d910e8d1711a4ae646878846109c661468588b615ba33ec4872b1d1996332832710c919de36887188ceb373494f8cb085b700b4213933d04460b6a332c6d9213e1992338d5c91e8d18f637486248a43062c374851a89cb11ac2ba44078cf233f216fc0d91dfd08fe08d8ee907923b6a03cc635054d01d609c82df00f201d411f84e50052011cb3b8d5f16c2101c6c38d890ce23644233856f29fa117c2b48521221e329a272c2df027208fc023967700f201d40148d9516c2357caaf84751b221f7c7d393030316139419a8d8a89cb11d43ef8fa7291602043f081f709ce1f3c85f80472abe2d6c5af8423011e4eec2b58fb510ca3622146c24d086e00d498890a51fee03841468563003a1392030c63d00c1148614885d3006a4af4319843b04f61bf48f9906908ce189c946857d0b121c0c93e84db0a42137a20dc18b066b429407094ed06c6456a16fc07900ea352416f80bf00f201d46c3823f00f201d4203813885bf01e403a8d49027208fc03c807505be101c6c383350272101c6c3841b1946520485f86751962515c6544675837e212c65482630249106e09c948109d205bc85f8bc9196d0b7e16f8d87080f57246c442df8e36365211fc07900ea364a0f9c4750fd21de43f3879308363bcc0bd83c528b6078c11b8117211d01de1ec8dd480eb19d403a813903e619dc33e8076824b1b6423a87e1217e416c8c54077824a3b7402396771ca209340628c03006200a4962826d089201dc16f4125808e59dc02f8423273259a4b1487e10fbe062c85f87cf27761a1434380c5049a101c43281250fe610f43c1823f13bd1a1e9af8ee28d0b2d54726467d8cfa04e233fc4ab022919f623a87df1f4e4c0c0c580472abe5724b3b8e4f26be3bc233bc6770cf231c45aa8dfc8cf3380405f8edc8cef57246ff8c711dd501d603a8675a64e07ca03ac13900ea011c77f84232cd258a4b36866d831619b203ac1f30cea116c03a8677258a385a33bc139005219da03ac43b2882116c03a90168cef10eca20848308b6405c23a80750fc21fa45d290bf0ef2556c6f296591de658fca3b467583e6198e7048c711dfd0b7e126804700520b7a298ca7d0a610b7e9c1827704ba096c16f83a7003a0864a924075806202dc02590e300ea16342ce84b7143228142058a0c8713062c42c41f3827200a41c486630cea07ca338d5850cd74b64a2b41f399fa34143358cf9080e1b640f98d070b7211d43f090bf20b619c20f9c0472cee33443358cf90072116c59285d104da0a440f94675808e109c9a093472c52062c984866e8ce3219419385e08cdf39449af8efc8cdb39649af8f168cd7572467d466985360dba332c6d92155103634886930819198e09c83890c76198c984907b1c01198e9848edd2b923baa32fcbc91e0518ee9848efe897f119c9f4909a871304e421193990fc21f7c3e28fa70f9e12fc09c863b27321f8c39c87df0f9e1f843e282ad0712180c32f907b1979197e2118041005a5984a9380651fde0fe21c4d3990fc21f1483d83888c77108c9cc87e10fbe1f8c3e28fa70f9e1ce425e84bf8102011cb14966d2a2e3eb4a4593c92776062c0cb82250d2212fc30acd0326be334225fc3e5005a5984a2982052512049225ec7c501b2108c1f28dfd197a38245c98b8f008200b4b3094532a4e01941fc81170906121411c824106720b2c6ec438988460f947058cbd1c120eec016966128a63764085c117097d01e60858079071212f200ac015265512f6014929f25c22dac25e4389a7321f7c7d3824d017e4b846a495571f5a00749144079821601e41c4810b0c2a01e609c931520f601e431d8475198657cc80a8cd68c77109c700966d202a394203cc42300f232f4b36901519a1185e23385550c390dae139836a8b8f0fe42a482a6897f120c19c43bf82f656d2153c45d0b963f2a0adc5770b8d046e1e296228217056c08d8139077e4a7c0858d990052369c0bd82a7019e353c54a8db3253e2dac21e862f224a4c44026824f05461112153d29f1b4e36641e2929f16d618bc1538616821710f494f862f0b8a00a408584bf1c1e3b6c023817b0c763cb4328d4850c7b4a1c96d84970906045caf2463b88ba)) (q (ReplayFast.packedGroup 6 0x174c072816917363bca244c04f1b724a7c6ea441189c6011c04084710d421f843ef90bf1f4e1f3c7df93c9277609e42088541093218e435885710a06206c81884888b9f102403a819b0dd6173a11ec0471f4e1f3c7df823d26051bae21086eb009e1bcc6c593eb0df711d43f092ef14c607a62a481e88de7011c02784750fbe3e9c3e78fbf260609dc0c58db917122e2c6e885d10ba6050429b86f1a3361bf436746eb8842011c040804f07ca11d43f087df217e45ec7d385b71f7e4c0c90a827703161bacb3e816916ba2d846c58d5f0ba60392375c4750fbe3e9c981818b008e3efc13b921507ca02043f0917b0b6e42fc2718421009e36e45c48b8b1ae2174c07281692c2a141a072c09706c647cc072463d882618f428a40e5806a1004a33844701ca456a31ec5690c791b7622384f122b6405a2e7c4730fbe3e9c98187cf27761f9c3ed87e1217e102403a819b009e125c0c58b5d16c2362c01a843b0ba205046cb85131b22119c29b965d0a59144e36884972102144c24187170d3a136a0d2c4590ac202a491d83fe8337066c0d285cf08ea1f8439f8d0519fa0cdc67d82632965173e0d2819b009e32ac65984590ac2173c21091fe8b9f013c655862f013e03342e741a5834a109c364846f0056109c023808107ca1f843ef87e30e7e3e9c102873917e24f1a36dc02b084e011c04083e52272443c83187df0fc61a447d3820527591b26015842728fe44e483187df055e3e920d2c19b009e027c0668427009e364c6c5862f0b9d066e0d2819b19f206940cd86c902d209a472b4127824e1b3e8f992d28d93013c65346c78db227aa0cdc169227a013c6c3840900ea06040cd41a5834a33f421386c723e25772363c04f1b1506960d2804f194e33e435ac269214a34242a492ee834b109c35a81a5005620dc2138bf117da3934051949c834b013c6c3819b884e011c301804f07ca44e49c1910f0fc21f9c3ef8d5f16be2d6c13e827905961f6c7d385bb0b7a274498185710336208c40f87a910ce06946cb46b5884e037c97c844702c2062ca8c40a38e7e028a352d1cd2591039607281608d0f1c0c31446778dc629ea337c4e3291e11d2322c6e313a9041e7d387cf020d18ee5ac8e168c2b119c2ba85d107510e7e96f801704e60e7a2e3c3592ce512f683d8cc088233e9c3e78fad279209e42a08571103a1e921d0c41108dd06961e586fb0ced041e9818fad27924eec1d18225020e0694322876e872b1e342b843018f8a171a158c2710b960c045ed4245852259cc7cc8624826b00dc92d81870be5013e042840900ea061c1ca813301860914042840900ea0e548e7845d0892110c061943b026a1d441588187006e0e8462f804f0422389a027c04f27fd0e86042840900ea0e548e784490886030c09a82b1030e00dc1d091cf08ba50ec33143a1809e0e821f6c18723a50e56042840900ea061c01b925b072a04d4042840900ea34141dec1d105e50e56042840900ea061c01b925b026a18ea18ac39b0dc1013e0998fa70f9e48f49818fad279252c40c582770ad2006c026804f041a18b452880f2848b10845164135810a102403a86bd02690846922824f17a104d61588085081201d40c391d3056202142048075030e00dc9848135008e091421184271a1604dc1088d2508ea1f843ef90bf20b63e9c90a8d17072a335a108c5d10a6e11d402387e70fbe1f6c7d387cf26063eb40c582770422466c1de86e90cee34aa122c135010a102403a93090562091467c804701020f9476e802d08de023c3ef8691040a0c92122c047010200dc1f2847327061f843f387df04ee09e485f87c50fb63e9c3e7930327924eec0c581070ad21a4418a8cfd0ba22c7c1228d0307da574c24c84bd19a1091628684670c2a18b41228d08897b090409b9575230d0e56898869e862b11cc3ef87cf279215a49dd8fa72606041c0c587e70fb61f8482d90bf008e4e0c13b860303a200dc18a85d1072a3bf490a8e51026e461c3528eea872b1434233866f0c5a3c0c122c4e90dd21b4438c87170a060f2c3f64135806e02142048075030e4c2460b85d7056209141ca842702690e5665f80d91a1504d62eb813508de1f843ef87e30f9e1ce425e4135830e00dc7078c2d193202e49ce90791cbe41dc09a8f2d00363b6c07a81750729091601b8085081201d40c39309182e0ac435a84210846109c3438b2f026e11ac64c80b9273a335c04a82450d5613a4131818b036a34ac692879108ea125c3f084db0906298a35ac037010a102403a81872612305c2eb82b108e61f8485f905b0d6a1b1c06c8cbc8d8f061c01b8b2f198602e49ce9077026a006c68b86a501e91ad698482b10c060214204807503a2443c2b483151c021744152846b193202e4058862d003a4462352c4830d3d0c5623987df0f9e4e9c88787e30e7200b4a94933d020608ec18a46a1aa6e11ba34fc6d928124442158c085081201d435e86a50d420ac434f8d448d4b02142048075030e00dc35a8085081201d435286bd830e030c09986bc8d4b4c2435082b10d3e349c68980d906ca332a350c6a1006e02142048075030e1ad2350c6a10bae0ac4042840900ea061c01b9309182e1b24363842108461a9469446c9817203647f18d2918c6110c5e890ad049e09248fe46c78d42382c7738085081201d40c386a10562) (q (ReplayFast.packedGroup 6 0xab420481391c02101caf0826323d23bfc31a821282ff05e436c886503d2179a093c5d10ba618cc21b82ad00d205fc29b846704f6189c37e87030afa049a175c34f07b50b6e8419220853f093431a826f0522489cb3982e1003a005c1d3829e842703043909007051e007405880ad163206ac925419b8dfa18a208ecfa7042502a631982ad05ee093401a95671891023e027808f0152361a083c759023d02a604780a9084610245f88bed020e175c669967b027239349f6945105d6120ca9d8cf8820f02a4017807f011e108c1f28ee52baa59aca9c93992aa6176c40487e081cb501c3a087c706ea152439e87cf172e571ca26408f81520394083804f011e329c2eb8409077a01d2047c04f081201d40cd8d9505b63524023862f00be2d6c0e88423028210f46cb8475140a28dcb348ae1011e1f7c08e820b1f4e1d5c5678fad07960dc216dc04f16c22d74108419b809e0d941ad8d48820f03940548423009e03646a48365020e2b3465341078846013c6c993990fbe1f3c9dd8fa726060d946ca85d10fce1f6c3f090bf081201d4099843d1b2e041c28983f4820f365c36887cf2776125c7d3930303a210f42898d91020e14dc27493b905e103960cd80e50152108c01788372baa099416d8cfa85e71abc407419b815210240cd81f3967604e20cdc0a9084600bc41b80e50336099403f83e52cd654e49cc95530fce1f6c0f986730a0213fc9a1853d0aa2204440185c3109e1adc38b8719067e1a8a0f9d5530ce6074402f84ff268614f42a8881710061cb43b0884f060604743008141087a28aca668a388337575405440e58152108c017883700fe0d949cc966b2a72554c3f0873f01ca069418793c10ce6108c1f282f3090a13fc591819a834b036470440e58152108c01793990fce1f6caa995392cd60d9441b807f07de198c18780e4833747149a140e58ce602a421183e5090a140427f9343238a1a3c3468717184d02a602780e51b0e03940548ee70336039424c819b01ca4a7c77285b91f463b6a0cdc0e51db904be0a1812f2039039607280a903363c0402784090822069467e843d0612593470041a5809e0cda0cdc0e50152066c0d2804f081210dc1c181391702154c295929f009607ca1c1c3832a3e127caef81d107ca109c0208473227a51fc88787e10fbe1f8c11c823b0ad61f3c39c840f00c6040e081811702d201fc08f8757042e004406a908887070e0c2a9d5df253e593470443838d9253e470441a584d210241c185532a3e06922a9c55304d21364706455384d20a044fa419b833653e478e419b886e09a40cd8d070df63c8212ac6d9118a3e8a072c04f1b1653e40278d8b081201d40548d952c9a3524a8f8ca722721f8482d8d932b0e3622054c0e5015209542a985711c0114864078521221115c6204804f06b610422a9c04f19fa0cde213802b18f2418a12ac0e50152095419b929f0bbe382219bc0e5015209542048337027214ae0bc849f2a990cde24f84752a9a1f840b9873f0112098c19b96491cb1127e01595de84ab095424c85df1bf91266204849902722e0467c449999f200ac01d8491026e461c244ce4d071305ccaa64255834a09a420482550707548409c425584d210dca8f86fb1c19069635a819b884e056e0158836815303940278d8b009e066c3a881a51b262d846a48d910b8a18bc94084590ac202a4235848f260e185c00b815a834b10dc0278d930b8a4a7c31784e3194e069421394268337066c2eb840900ea013c6a48d91038706d412a419b881201d4286804f1a9211d4271846b2a3e1f7c65387cf0fae109ca2682a50ba215a431686e9201e0e2428c40e5838603940cd8edd253e3b9404f804f1dd21b4423a87e10fbe42fc7d391e70bd645749818447019e59e472642e382fa2e6a11ec1730cdd070e0cd80e505c6070c1c1804f08123bf411e8411827231e4a90423d9dfe18bc2e28c030ea2017c0e881410a6e11d451d87df023a08f4070875d0dfa204c2ac855315ed0e0e02785d708be3bf42b78f031ca21b4423a90f522b9070e1c18751006a4a7c04f804f18363c5c95e90a50bd6156c0e180ce870710ec13486fb04d211d43f0873f011605f477b42e381ca066c171804f08ea1f8439f8c7929663baa171c50d008e102421d82e3027205e432842e387064a7c02384750fbe3e9c90a82e31cb10e0e21d804704d211d437d87df1f4e485472e82e3892254ea072c19b009e102403a83831b3203946cf8467009e4a7c21d803516c62fbc0a092bd0a6e369477484750fce1f7c3ed8fa7047a4c0c37487030dfa062c38b86dd0d9e1a74a73855b22462a22072c04f253e10ec01a8b6317de011c95e8da508ea19bc3ef81691f4e3efc98192150ba609dc0c580e51ac1070e233843b006a011c0a08537260e1b3c22386fd01da14ac0c581b1036e0b8c24b875b26061aac3a684df0fa60ff40e184128707066c2e7840900ea10443a88047009e11d43ef8fa70f9e3efc9818277031612246da8db30b8a18bc0a0843d08ce14dc8cd86270ad215dc20984970a5a137435383828913017c94f8035087619d45c2853702824af42e986f088231d4402380810c06013c1f284e30822108424484750fc21f9c3ef90bf22f61f6c7d387cf0fae16dc7df9303242a09dc0c584991b6a18bc31e849f1b4d126694f8b851ada) (ReplayFast.packedGroup 6 0x478435384da834f18bc2e2846727ce11745c18271034d07d6072956d003e11748e780ef1dde18bc1f287b703ea378c6f98e330106064428e947685f331743ba41f581ca11748e7801f0f6e03bc787845d239e0154981874b217e04ec22e862f04e20a9c1bd9163003a1b34aab81d3218e50b20d6c43d0c5e06b406f813b006606040799187091a10f48bc94cd063e0c6c19984b105f2156426e84f903ea46720d3c39b0ab247da08ac62f0b8a0e6c2ac83350bed0396012801f1b1d01560cc81a6804b045400f8ee1003e53e40128055064a34042eb8603084a007c7028e9702f202c6a9a92b1208a19f48f24055803e340401281d129f20c94187801f1c0a30341b88425005e02245cb936f023a1cf2012d4f9003e009477d8b53003e340431785c508d64f9c15286290c4e15a42bb80b104c64a8409b80550f4102c62128041005e02248f5873c804b53e419285d7004a0214069912f0c5e171423593e7003e0a944e280b126460ee4029832f0d5634041b8842501c9015602a8013003611ac07087030dfa0bbc330830589260c1407c4349835608ca08ac01f1dc2092400f8115009a0dc494f862f003e0dd41c1873d1f4e3eb413b87c906de1cf47d38fad04ee10f4317844506910e0ea038efa8693007c3a18fcf1e2a0d247874375803e381208ac43d02760924042801f224a21140678e05022a0dc61328eee822b007c94f8efb005e011c60785d7004a00cca03873d022a3c3c10183651ca904567d3930303163eb413b80470f9e18bc2e284670c4e4c8c91e85690afa1c0c2108413108a125c08a436581be06048bc434f82fa51ea1a4c2e31ddd0cfe0db8842849300cc025855f0c5e171423593e7042204ec21e9557067e211412482a50c4e4c8c05a85970772551429c84dc867f00cc025855f2af2012caab8bad22450cde8919524864b007c77d41ad8b1e14dc0d68324866b1b848f0864d25a50c96233862f088e03b4421852d29ce1bf425291230ab216bc2da857d2615055e05b8156863300ac101430ba42e4d5c7214303833e0e12178c45d24b2031c0c1839e83ff279c52981ff1551009e06f80268583155416086e082ff3bbc11f882b1d4903ee0c480fa829f171c0a7407380e61cfc3f087431f9e09ac23b842102fd05260a485848527124409d80f6851b05f40b996311de1045608a832e851313a43b542279a9e491c6d942138aba0ffa0d1ccb5017e3562047d6491c9901d6b248e5a809f39447f58efc803f084c204801f00ea07440d1850d0fee023c027801f0512365431982270346084c213840900ea14dc14693fe8513084c00f804f044e362c213840900ea074404783192416364a113c1a3011e102400f8075009e56bc6a441a3811e013c00f81a30426089c6a48b5b16be0ab41924227809e007c6c88213084e068c0168b61011e0ab4204807505ee0f9406092211b2a07cc2718d932ae22204aa9933d111e29942d1848710ee273c44a41a3809e007c6c88b610426109c04782ad081201d417b82271b2a48846a4808108de1a843ef8fa70f9e3eb4981944d034608942a083950511089e027801f1b22084c2048075011e0a4c06082271a910a4e027801f1b1636441098427011e0f94271843724162204ab78d92851b119cb2f423d886e137a113c081084e0f9488791390fbe3e9c3e78fad26064e9c303850f2685084e204801f00ea023c027914f194d07ce31a819b84de084a081c2912419007e04782ad003e36ac017830b003e10240f9808f003e108c9e282ad00da012408193a5274633440b4817d018206ac14981372436083422683d307aa2cac8fe41038e7e1f849cc401f82062e040478103047a007c0cd95db086e0744014929f006a306c86283371cb20c0c248813b01be03e4a66838109b6148c19a419b811e040c11e801f2bbe02fc94f8e08803f007c0cd8179044e42942a48b6719f5089e862817903a200a420493af2976098c11384750da21f8485f905b1e4e4bb421f84830bc215248344227849a10dc146956723ce1124113428d8c663974614828c8337007c0e8802905e22c9465e848108d24be485280e11a0e11242b1855b0cc218cc14d819a85e302fc23a87e10e7e01cc6ff401f85e2007c0bc90a50a922d9c778433782f20182178c1d1005201fc1f282f109c655c419b8cbd1a0e18cc40793af2976098c8079672866f102405f85271c150bc670380bf1a0508f65c08c0303a200a41568409080e33f411e8eff096a1d2c39f94bb04c618d4229423da75e47a4a5d4061808e0744286806082070bc411e81028607340c94f8f16847b023c2048139047a1b6c8a78d032bb6453c428914f214a3fac2a48d092c5e334211ec4090272023c36d823d229e577a11ed14f0076124409b91871a123344368823c82070bc404782ad1492102409c8103060653e4704907d1e2d0c0e8a783032bc209ac9f0907d1de10c0e681907d1979040e2048139055a29241f28303066e098c081802b084e01fc23786a12cc21f842db81170e7e477c8b8949d02d2421472c4103881204e41568a4907ca0c0c0158041084e01fc23786a12cc21f843ef85bb0f9e443c99e913d274e088c1a08102866f0f94af08303a29e01fc5928cbd2442138c68395712bb50bc6047840902720bc46008bfd011e0ab4181834919f90c0e8a7808e85e3)))) (q (q (ReplayFast.packedGroup 6 0x18fc132813302121c341198e4e821307445808a1f1482082c0848adc8567361c017954d003e05cc76f8b3f1c9909460668a13143e1c2c38686f520661be4a0a839304a227dc4fd84ff13de27744f182b305da0cec1e8828303422fc41f0411d804a30746ca8e0b184204740178d07003e55347858173167e396a063c5db018e026a300d3d72141176e8a785da8a7b1b5429e45f5848a3c2a2f3d17b1069176e2ed85f50bce3bba2edc5f50bb63bba2fac0250b9e0f8c2fa86011a92329c6c88b5f16b6020401684290c2b430caa9827f20cd18060178b1b2aba33ea2facd951636341a2e7c4750fc242fc2e745e79a023c3c6c7802d02fa177e36a8b4e8bb736c47ad86d509c6171c29e45cf9dd63bf41718d8a894b10c42528500882f129c20b45c7805600bc69145c5aa9a00ac0178d1718560f622e1c4a52a96107a159c9e313f60acc4f7444f8886113a154c46b05521a1a276d03b09d916ee2269112869f09941a7458f8ade1852130d08304c107361a681cc85a7060416945598cb215622c1c1791925111634b8444815310ec05443a988aa0ea21edc46507b515c604091488abb1a4c7da42c38cce0b0a15fc537057d155e13285568ab3194c55742418d2209022a9c081256d15060be8bd48a7b05f48f743afa01e0ebc312452b82723b02293d49b0a29148e02884331ffd147e28e8e251d72063c739451d80aa37bc0c88dde8a27507c57e44c5898a1062287cb0115fe1c445694501a4f64c0419744ff93f627dc1b68a1c89e3287450d871513f508c61188ab481cb0c1c07244b5805e47ba252c69b1751127e1e38ad28933018477744458d06400a030c17d00c1040e5808afd0e262b4a07eca7314a60dfc53540e5aa8a49ec87c402581fa039401281030269039622280e488a700fcb144445804a104613983ca87ff43d49be43db80ae42a425c841e813300dc22e9075246e02621e5c037030a41d207ed043004b03f46c78eef02fa040c680802b010e1cf47d380251e0a0f2c2088e04879703f401287cc825b015c9c8922501a5045636a81f10792062cadf838c81fb040c012812d19fe0f2c081812d194e009467f811519f2118ca868d0309c60ffc65e83d5084203f42bd92eb239209dc979803d092e1ba4a608fbe87ab41941328cfa822b04541e5d62719f904563188463194e2c942eb8751005e0f6c9bc8cbd022a33941ea84e3005e171423890630fc21f7c131873f0f8a0f2c90b83f9031633442a4936323390f6ea868d02825b00940968d8d07b635242228453007e00b42148c07072a50d4b1494531abe045c6b984830f56461a229d6271b1511160128d8d2a1a36421edc025025a36341ff8025025a36340818d9126f2307a08ec03f0056019c214941928861f7c08e9482825b04b41ed8025088a53e477c4445804a103e0158429035a418a096c02507b604b458d920b1df104b61ed802b02590f6e2079375088a138c23180fd2c4e15ec13b8e0125e60f6c8684445ac4e543477e440f8852103c23787e10fbe1cfc7d3917102fa111407e827721a237fa222c3ff2a1a3b8c5e982651de110468b590d0881f4de458d43d588420f5407e4407807a4baa1ffc4e300ae118c2bd947525e6107c21086e9092e4e121fac4970a290f4e975805907a50f6e374874f1f4e201c3ef851508de125c21091c887ab15ec7c6829927c60f4e93d82470d56411a1e5cfa70fae30dc05243bd82ea40fa096c5c50c62175c3a8812d219a04e21cfc03f00cd0e560cf9348871f160c0574249884211ba081c2492736040a1c1c7750ee61d947d3929886eb002c935424580a2590a08ad35726e61cf421092f68207009478280251c06091401892e1020604e42eb8751004a045476f8f070332496c0b48eed21be1ddc1b5c7e508e9045622e85c508ce115c278813b0229091601285d70ea23634122929f1df20d2e01781ad0c7d0cd61e2942a866759b47304103a4264e6c081432584ca3f4218bc173287a4e9218acdff04ca37f2175d6731f322cd20d6cedf04ca3bb2081c0251e0a009408181ad1dbe4ebca5a8eec835b2dbc2eb87511b5206b46b384e902ea0f646e141038192040a158c4e321ee11d214fc17d02e637720d8c1b10cfd07d6152880f20ee3e64865409b88ba09c40fa8183013507d622e82b0834f1a242da4025834e0094156815706d64b840fa901501c907d60d3802524b2060c07241a7803e363c012920b003e07d40d3802505d60c5c14f8314862f06fc137884a853f18c42e2846727ce0ab40ab829e85d7007c0fa802505d60c54318826f2ce6403c40743159c46096466342eb855a055c122c631049a10f4ab3829e83eb069c0fa8025013e0ab40ab8631052209bc1b79673053e0d8406592ad05d60b920facfeb004a09bcb3983630c6207d4221900f166907d61378631178248ac85941a781ca0092096c46b27ce488203ec12d00f90396318829104de0914b398f99166a392c072920482af01a418b40e5a20e54fa030c1751ad1009607295f7004a17d4072402582ae007c0128d9d1dde11748e78ea502f62fbc21e813b2ada384c0308f3901c204520abc62f0b8a039422e91cf034e055c0c2858f071e2a1c08884f909ee4fa42ac834b23c217a20d3c0e503ea03840d341158b8a117423384570c5e4f9c1cd843d0ab204541a5851f062a) (q (ReplayFast.packedGroup 6 0x512a0bbc6990d2a16aa099d4f901cf04cc0738392818f031c0bb80891d92039c1124177811214e40bb80e706510686150932e82ef022407380c71afe3a9c0848eb88267031c0448e98823b063c4ec847481cf031c044853901ce4b8408e80371de24b7c1e48ad30592068208ec0890a72031c7648eb919e204e4214843115c1039e0638f0f023a039c0448539018e00940d98ef1079204cc0bb8b790daa2bfc7a7817b14ee1bbc1e48ad3003e11d450983d90fc21fa416b82c909c242fc3bc8aa515760b4cada81f103c6182c110831f06620d4c1a8848301fe2be420a892715dd05de0bb954d005e3bf20d9cf631b9e00bc59d93571eee1cfc3f094190365047604480c71afe3b2408e8eb88783511c09c40e7811214e406380e7031229da0d9d4471a8103c624b85690839031e0d980890a720ca40d980c7011214e407880251dde0f241e0817b25c2009469d83d120f638da078c3f50366031c7778089083e1bb401284e302f62e6c3fc88010fae1d1c28c818b0332113c24f8c5101e1127e05f817b173620043a393591a01113e0bd93a31aa5107e0128dc909c605ec36a84b487eb031c77d43d183325424941930e87831bb409941b381123a5c063c0c703660ab41c9c089044b14e419441b3811204e40d981d504490db6b3887050d8a115a112c1b30dda022406380250a7208921a7c475051b1f9c3ef883b0fae184a112c1332ca20f1c1408dec836702240638025055a14e41ee849f1d6504269d781fc818f042404480250a72031c112828d03660ca61ee823f15a506ce01281b31d550a36146834f06510a3609c81d52b4108961128ea11e621bb411f8132844b0894146834f8dda2c04099870b0e1a1bd4382903307920f041dc8ac90d5a46fc1a78a98851b0be46db42259d7a35e4376845d04e6196c58040c7844a031c3768b0102661a5c385870d0dea1c14819839307722b243568aff237e2a641b6828d069f06440eb9057003e28ec3d784c3099a1fc4577883f15d90a3654c80291bda0a3402a40c7818e3864755819908ea1fa43bc81f11db5031e74e8995018d089601482250dda2c0434b870b0e1a1c1437c83b90c96195c54c851f0693467c01085588653027c194907b03450ca6ad094190fc242fc17c8a911b590be605d8a12818f0ca417c92e11ab236b40cc817b018e07c2194d4190fc21f7c85f8fa72a122a4471042f99a3e32d466683c902f6117413984e30102066417c81de844b38a46db8ebd1e6206649708d2922d21d3c3bb81f11e8d075623a819588ca015c376819483671bb409c805708ca11d40cac7df036651bc3eb82770ad241cc9e9841e82130224012853902121bb458081330e161c3438290330df20cac194839307722b2432c865715fe2aec54c82ed06da07548398139096216141e6819503222bbc57c94d70d26089439941d595922bfc1b686ed16020ee454c869700520a3428e8055005e37b40ea954c851b195c32580df233d0426044802502120d2401790cd005e0a321a4cebd1e6202fc0bc885f1a510a362c185df1d6504260448539010a0094084828d0613033c509428d805e00948668b1b0272511c67a41099d7a38a423a819902f22d02063c7fb1735022604480c7021232641468f5b1b8a00bc778817d03363ce4132808d0e8a1ee41a7835906910a360638109193202246c880c70112042408e8c991b663bc414683091e5a0de69d794b4861332646d980bf2c9e349489e8f52821302247878089018e0c240848ef101ce0de46b5437d82ea0de627483d886133bc404280e70612099472b43099de20c241b9c02f2ab90c2604280e71e5a02fc2e240898612022477783c707a20ab437680c7004a0dcc27194bf0daa21a485f8b9b0a0605a42418349026e03dc1d982ff15b90dce3768eef297e21a485f8b9b1f92126219dc1731ca90c26044833b1dc106ce23280570dda1f9c3ef946f10761f5c2b49159083e10fc1fa408986f202241e880c7004a0c24385870d2ce240cc37c82e5036641cc1b986ed003e11d43f387db297e34621b9c02d0852419c2a4844f21b90c261bc83d10dda031c1b983090dda2c041be84cf803e33fa1bec37d08e90dce016842906e6554a1bcc0c7004a0de438586f9036641cc25cc01f1df10de61e880c70dda2c0400f847506fa3be21b9c1d116022bac26884cf097229045838af506e6409c1bc4387803e3ca21bed46f0ad20f6a172c0bd05c90c2605e8a1e81130224063833b0212361a044c025018e0f44376808903363b6c67c82e31f9e1f94124830885cb1c2c37c81b314a9022601584752a9a1f843f3873f0fb6022413182e51db60e1c1be871885cb030450f86f50df20b921e8c0251e260f4406380251e02173c0848d948b9f11d43f0873f280e13fe1328ef487c3465c43143d1804a3b9c19dc19b018d042605c809a818f042478795f70676031c0848eef064a363a19dc1091df5031e06381091dc10c060128f1284a350cc8d3420b86021f82084c0c7021209c404d80c30131068622e82710b960a9c2fe8bb50d8240a2099cb010dea2b4a084c5cf0212364408ec02f2aba3bc2084c5cf02123524017955d1bfd042606385cf023a1bb40e8802504a20acc14084750fce1f7c41d87db1f4e4bd47e1924f0002011408494bf1b1104260d0818b05662e7c34886ed061e) (ReplayFast.packedGroup 6 0x3f648dc843922e6123c245957b2c120b3c19183a710c1023e030834d085e026c17e81b1006a4bc4291808f1b3e1b4423a87e1217e2fd4241906929e2110c2c69486811f3b8c368866f02e6023a1a6c2fd0362176a17ecee1036306c404d80612a3e10e417e8d49003e3634978939b06ad0bf603084390362026c13486fa8363107c0d8809a85cb55fc3a242a39c360a246ef40618d7a01820d7c01f1c2101860d78edd00c206bc1594227869a374a0d7c1af00c2026c21e82112736198c97884751e2e0d6c78e4211803e3c220d7c2a305fa2dac5b4806101360dd46a78227017a491c1f082112c6e36bc6db82e5035e0f942dc86ed136e295413b85e686eb007c6d792f1086636cc23a939b1b6e0d6e140828c85fb018415182fd06b6380217ec43d072612e49cd8f0085470a8c030809b087a0bf49cd8c711a924bc41abcd911b2a0d36140834e85fb0a8c2908060854742e4030cee10d7a0a8c03083df1c6906c677786d30dc606c2151cf1105462cfc17e42a380c2371c15180611b8e3d747b7834d0486163c7c142fd81363bbc369809b1dde0f1c371849905fa16ea1a6c09b00c2371c7ae8f7d005e138c29e8eee80c3018404d82d78da216ea030c09b05ae3bbc1e386d50dc6018417ecadb15050b5e0a0953b092610f4019914106ca533416b409b81360bf497885bc800b05cca39800506e906c613a8ab6813706c4061809b03620bf47c280c31fd6061c7438eef0dc6585c0ba89d483633ba46e581b1069a0bf20d8c1b1004a0bf49238e391f0e0d5c94f8f6086af0d5c9d144bfa7463bea1abc73d1f4e3f149788f72869b3fac24c41b183623e147c38dcb0b723e8c77742a384d23c42114c5b92bdd06c617e81b1006614dc25f84670282174430e843923ce12441c08447108e0cfc1a6832f05464f6c1148626869b00cc1a683571515187617e858f88be163a30bc5d1281643022c7c39b0ba214dc0a0924704ea43242c7821b0c3a124ca1694cd2341184e061809a8bbb007c6e042fd8bba3ba42ec80250bae3c543a882fd07c340ec1f042fd967e3c8478d8e0d05fa39721f0c0bd07c1177e71b8e8502023dfa2eecf150b7b007c786451998f6022a1e1d14b0bba0ac21d2c4e328ae0e943fc85b92c710e960cc84e328ae05ec3fc88011f4e1f5cb1c877924ee522c05285190b7a077c02286f7074a0f0a2eec2632ccd176e00f8ede8bb3042c774445381b210a42298d4a800705e4a90954d0cde177400145cf803e366a20cd1dd00a210bc20c441d8d3210722e3c4e3058d16de81d8c548b5f00b44fc45279976064465c44c980aa028225ac01f1aa1073e7f492e301ba073a24fc5b70fb9113e0008fc287b700f4892410b82163c7a0fad2b50671042e78d8f15021612d40fa84750fbe113c29383db0b5e3c021edc4e3099210c41ed849f28411716218851c8a4f007c7ac444f803e113c23a87df0fae3e9c2718e010a4e15c42c1c6711d79113e09c95c91e8907d678d84e31e2a042c25a844f0b06380405c81f51122223cab88f008b073c5400f810b096a3d6478d84750fbe138c2b887d71f4e12d47b5852789c617448b6857b08c609dc3118fbf0dd200f4293410b8b063c5478d80d9089e042c23a87df09c60f8c2e38cfb1bfe2a3c2148b210bb217122e3c4750fc2416c85f86d92b4e1a7c1f885c588622ba2085c4750fc21f1400f8cff1c060e5403794530216394a2c1cf151e3603642e285c7273611d43f0905b0b9e138c6ff8e910b063bd22e7c267024a561c74e45c78272572477b45c5889e030c77b86d90b771b8c50e45af8ba20a948b641f5817232640fa45ab87c60b4c8d3458387c60b4c1aa444f9e2a113c25a84b91e2a113c85c85aa889f16ec2d780d90b06113c78d84e308ea1f7c2e2939b1bad17162b88d488b7716bc85c844e8b5f12d47814583889e3c6c25a845f0b5e57fc85c85828b5f113c25a8db9216e00ac67e4583911e0f8c86185b709c655c46eb857b0b76457a227c44f096a3c6c77d939b1b1e036420f94070e7a138c70285711e2514462888570893f15a424b849e889f12d478d8f6101b257fc6e58f610b8e512c39e8d3d09c601fc2278fa707c638e48688b2104ee16dc8b68f868ab311d43f0873f296a3bca1cfc02b073d12d678f93090969000e0018007218514467cf851125e90c9ead383270d3d12d678a85af096a148600f8d8c8993264c4ca93d8896b160c2ac84c9019e12d48ee44c99e36138c78a8559085e01442d780ab2152125c2b484750fbe1f5c24f85211b2912d6067803509920c2220cc4b52ca610622d7cf150b0609a4a9084750fc21cfca5a8e90883312dc20c952c8b073c6c78a85830ab116ae00f8dc28b07160c6cb4419888610622c1c01f2a3e160c23a90b70fbe00047d38e03242a1244a9d8e528b0709a423a87e10e7e022c0b98b3f1cb915666cb8f151a12147e01590b68a3b508464d907287ff0ffc23744c989924e3c22194f0858f05f4a3882c689a30664a9544b5a9e2110c01a842f2be2101224fc7d70fb2464a227c5b9112245da09fc7fb027d107e1348d8e882b098c8a5433188b6030c19843f5803e3c1a1e8cf650852350a1c9c6df046e0a041348c3f0a9216bc2b4883d18cd0d461408c668663405cb2994f085af093c2a142d38ea6154a164c42b284106ce01782692afa))) (q (ReplayFast.packedGroup 6 0x2b404b907b04120fcc09c40ad812e06c483d920b0e3641f421395fb1de62e146e6828f015a35b40ba8dd508de43d45cd40ad835602b4059801b0026110c22681ed02cd06c604b907b241636fa04bc085012e08240d84097812e12fa15ac2b506de0e3a1f9d1ab1b190e3e21b801f214a2eec6e1854929410dbe01590cd036304e400f802b007604dc248918703610ad615a920b003e10dc5dd8dbe856b055c15a920b26b21cf47d3801f1c5a31cc1cf92cf22d23dd420d8e7c856b04e404bc02b003e00eca7c81370922461c1c48e7c80eb01d415a83f3012e56f474e42b582c201d4435816100ea137404b838f09e204e400f8157089e0a6c319836f056a359c6e195b11f9e0daa227c01f053611ac319836f056a36f40df8129016a004c22792bd091e122c31491810c4d13c60ab8139003e0a6c319836f056a13c46e185238da219ba278c29b0c660dbc15a817b1b51137603a8097097f56f409c444f86de10dc00d801324e24af420286290dfa456a1c7c09710d60e3a124c73d0e7e1f5c3f082490a390e3e1c78138883f456c852438f804a007c6398157056a007c01295bd1b7d025e04b838e87e741ec6ca4393851e401c00e80ac871f45941d7409782ae0b6a03ac16126120e3c1c9809700ea007c6e0853f1b9e00ec09b8491230e35bc1f0d43313a101d6015954d02e601d21d7c01f1e150e9e0998ef68523118429b9445095240e4009906d2cb9025e04b8025003e0f847844097812e0f84015801f0c7e049e1358eec812f009400f930902ae049c1d38157003e00fc31983df1b7a370c14885d10da219bc23a81690fbe3e9c05089d10316359c04b900f166a110c97c4127807e0e3c23a87df1f4e3efc05082770316049a1c9c161071e4c241c98d59005655340b48173210e379a163c26b058d0e4e00f839300560f84aa6816902e6421c6f04393803e055c1ef8d50871f4c240ab83af071e0e4c1f98ed5273e04e21f9c3df02710e4e1f9803f003e107c015839f02f24d6c93584210316063c1c992011ef10e4e22794450676004c1c9444fa73e3e2220fc01f1b824e7c6e943f3ab7a009400f83a787be36fa1c7c01f071e0e9c00f83e1071d0ebe98480cb02ae0ebc20f8e9d007e007c8f183f31b8239fc63b802b073e05e47bb841b24d50fceade842d007e42946eb83f32abe161c8d98dce883f4c2406583e1027256f400f86331b860fce2eb82d687c3055c1efc46308564474319857b08fa40b41e943af9c160eae00f90ee874f4e7c71f439387264a6c7464393804a5434744438f9c5e009471643819bee00946fc437580724b2a0acc26d2ce61a940ac857486ab13d4230911d21d50bf6a86835482c333f417e963d02c10a8e31a8c5c82c30bf483d816083df119402b84ad09520e3a0b0c2fd02c20a8c72184e903de3ab41ec8ebe85470bf40b082a303de0dd4994801f1cea39bc139845d0c6a172c1bd85fd003a1b34973866f1ce50dd60f783f2854711d43f090bf0546478c72843718c6a0b820b0d07b02c10d760c5833b88c20cea0b0ce01030a00fc25c8e9308ea557c3ef8efd1f4e13d48b4818b02c2006c973435789c658e21aac463069610c488e434da1a604e21a5c6330af6118c97583d300360a641d7902d0c4a1154a1f42fd85fa362a19dd2e525cd0bf617e8cfc86631184218911d2a210c061378bb485fb3bac167c17d10bd0ace147851c851b14dc81c425581ce3daa113d1750e7908560c8808307c6120c24384852bca125c98e92af0b7e1704402880d0f7642fc3b287790f5e4df4391835d03bd0806ac3828110621e54882414182f605020ffc3a7075653b20fdc4f521a905060cc8a9306a9030e230854e817b164c2ce908d088654b2047c6d90e8a1d0c4178fcf118a4442030c04f253e018431b804f00c210e40a085eb214a16742cc801507020804844404f811e013c76e408f8d7a023c02782b2811f013c770408984ca09a4779404f8d7a01840478089017a007c0278d4f1b5e030c6db8281086a36e423a828d25e236ca0d6c47509c615c43ef404f817a380406180bd011212e421a8f0308ea3c041ad804e818702f4044939b097102f604480bd167e4bc4061847501361f7a061c02f2a9a55740b98e4e817b007c6c6801f0695026e6c48d911abe0ef46a440898d7a3bec0308089011f012c05e8033297902266c783711c0a501c3a287930e7a023c012808925e22cfc94e8b6d0bbd02260128088811f3c54788843d011e3bbca0387431f9e1d1441783c702fa09d40ff825507e2569a047c41f1e2102267828e0504863c4a030c089253e0182027c4750fc21f7c027873f1f4e113c90b408980c2023c04d92f10111023e030929f00c2026c044808f03f6007c794801f0a6e11d450987e101861cfc6cd81ad280d07ee770808f80c24a7c0308613011e026c0308089003e3fac6c6801f1df200bc00f81b1aa9a05cc729408f811e184c030408f9b1e018404d8089248e3814030809b01123fac047873d1f4e0c041408fad1e09023e19d84be80c301840478ee480c3026c0d8806103f6023c198842f10924bc49cd85591aae089c6e641fb8362023c10841b19e22023e04d8061011e030c3718fe7066210e48b98f950b4206c482784f0836310e47ca80c322e616840a08b7f09ba06c456c8529042906c67f381fb0186) (q (ReplayFast.packedGroup 6 0x1c1b692e91e5a0ed475083e11cbe10c4a10849706d655a21f0cf2d0862508424b83e103164abc1b5c80706d50f8602b9073006e54bc12b8026876b3cb42718f3108ca015c05c8863076a3cbc2dc8f2510710ed605c85a886db01d4003820d06da4ba4796436d80ea001c2718d990056366476d853d1dd1083603a8007041a383c01f84630af610c4a8691c91e5a125c17fc5d107e5083603a80071c1e0bfc750836d041a0cec9948e5e86db3a84707803f2abe3cb217fc00700ea3cc417f836d185a055ca88436d800e383c10680071e5a383c1b683e11cbd0db60c38037000e4d74223809d04c63b6cafc8f2f08ea1b6482f42ff80ea001c7078d99019a00ac17f90cd1d410bfe6cc802b05fe3cb45df83891cbd0bfe6cc803f0056080c72f809b041b062c87d409b830204dc8ce8233041e083422682ff228203dc00984b3098901d6003807510d6119481d8157085a42a4a1092dd094a123c04d845b00723e54a2091c30b12161c25985550bb20db4289409b82ae1294247842d284242a42bf85790ad2119402b903b01a64e4443183b503de09dcaa2848902d2026a247c42d2842129c854857908ca40ecb1594f50426034c2479233062207ba252d39f094912fe6d181951b3d12262448474894b10b4a1084ad25ba42a42328057092204dc8528ee90c6e162426f946d28d603dc37c8a4d0dc62b62244c7e10fce1cfc41d91711b46319c6d0442782f605d4721421388b2172491c821283db52a44e841b1a3c639a203ac007261201d40d881ed0056122401590cd007e118c0ab8bcf14fe15ec23e849707e6543475343f389c6109c9fe41ed9a9635d401f955f2a1a367a0d8c07503620fcc01581ec87e7352c6b091e31ae906c603a81b100564e7c1f98489a19a37aa1f9c02b07e61224252817906ba5352252c02b1d523aac94a8eda8913433475343f380560e7c2528ea8836301d46a58d75007e11d4aaf87df0362367a03ac3f300ea12240ab80ad00560e24732407580ea122620a802b091110566a583e11ac10fce1f9841500ea00aca8680251e7a12969fb863e882b1294271846302ae10b453f911d092e10543eb85170316308a20ac73d082a45c2252cd4b08ea1f7c01f84e308c6174453f848b8af6113e24b84279f4e1f5c7df851504ee562a1f9c0cd273e055c0568ee309c60fcc015841baa9a10560be8eda87e7352c6d18da1010255c431b889080eb055c0568d9e800f01d400384ce874b2e6c65b438f83560e4a148c17b036f148c1d241619f4e0a4203bc01f1a65001e03a816100ee41ec0b08075000e21ac03b400782c201d40db800700ed0dde721820919bd0dd665982091949001e96e9165000e347c9cf8302800f447c9cf95d7041233a46528cf1252a01fc00341b782c201d403b83752ba2347c18185d7036d0dd6ae89165036e08246748ca519e201fc0be9295000f001ca2a41b788ca31440db8d0480ef055c03b83df1a0d0dbe0be8d3f000a337a16cccb319620b646514303996a35146a0829f84d6171a03bc0772c560a7c8d5809706aa11d43f090bf20b60c0a1aac4bd19d24ca466a43038cca0c0a14fc0772c560a7c22d815708560d54a20429f86ea0a7c6608cc91972332c16cc6d902ea19ba14fc375235611d43f087df217e0a7c2fd82d919d20c0e1448e42853f30ac28285070906510421080230db257ac674955f1de10a460cc8b2706ad096e02a852684a701fc23a822d0fbe001c08093d919bd08b623a87e10e7e485c66841718db21912092c3d9196d025e6658cf32652337a03bcca700ee5a0467d4077a73e3412002c171033e1cf43fc8005010e4df40008377060501d60b0807500ee41ec0b0807500ee025c0ab825b085642a414891650856508425384ad25ba175c81d803b259a12442238125007610ac24884050a924b3422490a908ca015c81d825301be06f4116850122fa0554147841504b90a462b4907304ee319c41d8b7284b745942159421094e12b496e903b00764b34248939f088e314412d812583960ec41dc812484b700ec2158491273e42a496e846500ae094c06f81bd045a12948be8169051e364c8b882491e2d06de39091db2b85049620084050892456c37186ca8137037c01d922f23e645f203bc077171a025a03bc157012e01dc04d802b024a4a548668e90824b055c04b80770136217c9cf87fe8137352404d803f0c0604946bb91e308ea557c6b187df03623bc2092c42b036e1184a2291b3223a004c00e85690baa35cc092847504c61f9c12d883b2cc906de23a87df1f4e02846b981991b21026e01f8603241606da03bc09702ae01dc04d802b052255340b49087053d0a460159295007e02b477882032a9a05a49bb41678436096a04dc42d015a026c77884750fc2416c77b958104c6059a04dc5b90db210ac01d8137092210148c385490bc2026c4144077812e055c1488076856b10acb0f4077815a482c7798dcd09c601dc0b48175210e35b2148c02b2416557477941ed9c8a55320dbcd81265211d4aaf8d6d0fbe37340d8cfa724f20cea0b3c7e710761f8482d90bf0b724204a4f91590906152413b9184815b10b42309445095214dc88e805b052206dc3238500812f0ad483d8167084e0ad438d83e502ae02b404b85b9086e41f40d895d31b2106c62eb86e32c2e25b20b3c157056a) (ReplayFast.packedGroup 6 0xa0c6548ca1196240fc3fc83a4850701ac091821f975e001a0c8c1910246012465083a1196106c603581b119a104962748124836301ac091801f05063464274819d87b234d20c8c0491945048e0b981751951044601e844e81fb33e4035c21f032201ac00383a3040e036407e94190fc20254214802d0f8a0fe41f780d907c606746f582b31bb5025601b818529560254223811081fb036400f8123050a06c407e8e112a1a38620d8c0d9003e10a40d8950d06663842159d0bf09d259b40b782cb275218ea0d8c1b109950a1609c950d1d55048e06c812301fa37f2091c60308520a1415981232cda3aa21d1c00700d6064410f83a31db62f142138429005a50643f087c507f2152422e82710b9613c42ff8e650d9a0ffa1d1c21f032201ac01b85f3074653fc00f92e91cc10e8e76d94ff084e0f9a1cac0b90755087e1d1819100d6001c214821f08e61f843f187c50e7200b42148037030e105420d803f09ba0676726803f08520e5461e8c41033a3cf220dc0d9003e384409b95530906546c9754415805a10a409b841b08a61054159ce67056639a2229c08108520f8c1ca84e91e7e55bc79e441b850a10569928338875711942d48862874701ac003801f043e03641d1950d1e6a384400f803f185e30cc2148feb033a39821d1c0d9003e0e8c79a8e1105663cda1d1c429177e1224142c0d907de0f8c31d84cb0776376a141c1570661087e03581911f9204d20c8c06b000e10a410f80d3003e06441428d9f1aea366c271845308e200943ef8da30fae0584ac48d4a832301ac10f801f000e06446ba8d9b050603646d08d4b056654346d1428380d6001c214801f1b3600941418d4b2cda4d041ae8d60832310a40c8935b17950646214819126b650645e68deb0fbe1f8c01f909128850646214935b0321087e035800707460a146cf821f01b257fc20a8d4b003e4d2410a8d9a843f01ac77481d1000e175c012821f1b450ade36a8b9b056e1c6210fc42908de367c00f821f1b3606546a543a380d60a145b18157003e54446cd428580d6001c016841a81af035c2504283803e4ba46cd42158316026a105c431139507b60ca8d84832304e402b84a4824716e421484730fce20ec5f987df1f4e00fc2d7806f2a624e0c8b480ff06820a141418fb0821f1a5c091406b821e41ec0c883ab00d50646003806b021e58f401f801f0852064486981392c523c1a0c8c01f085203f486981392cda394a07ec02d08524d7c0c5874922d2045c3a59153067101ae087800703da0e8c705820b2c7a00b400f84291bd211dc3f087df0fc61fa43e287390ef20fdc24180091c7638b45d08ba3086209b40c88de5030a0ce487e812b00d63bcc2f4817b01f906460b7819125560852004c42907c60eec2dc8e071bb245dc00484dc87470e8c70544f187c6506427887e08747082c1d144f1a17e13a498d82ca841718d4016842904150e8e01b801f085211dc3f087e30f8a1ce41d18e2d25ce006c01e90d709ba05a46f28ef309d20f6472043a3803e10a41f183bb1c06376416dd2e7007a13720f6c10f000e10a401f963d07460b6c27e8ed303da11bc2788e4289fb00fc214966d08ee58a42788e8a85b7001c016842905b618d4105c20b08ed13c63f08bff0fc5137601b950285b70acc16d44c588523b54b3693412c8a3a32252d2e702710e8e003810f2c7a0e8c286802d08524fb41fc854900f23a6cb36866d26810e8e15984291d3a478c9a096451cb50b6e040802d08520f8c60a8f1718321852159c081005a10a41f185b908e655bcaa995310fc21f9c27e905b1076528c5f99504821f001c2148157021e0acc02482db2a1612921c4c56f1acd0ace087801f21a63632087c3a30712001c0ab82b3021e1312263c4a90a690e4e0da8392894b4d6c09c410f88524d6c0f98139094a131c31a828f18a21c84803826f20a613b40aa810f002e092c89582e0898f10a4016906106151316214846f0fc21cfc9d1817d1de5129631a8c510e4209bc0df911f2496131a159c3a30712001c0ab82b3094912ce0638dd68567007c01684290c6a0acc5b784770fc21f141fb83f90906152425983ef018e370a259c469051e1c84803826f20a6008400e80170bf202d4517917d25710ace31a83ef08624ba406394190fbe1f5c1598dd0894b007c2148dbf08ee1f7c3eb805725ce10c41598dcc8747001c21480491b2a001c21483a3009214821d1c007085201241c4800708520e8c06584a507c2355a252c00707120e8c0658429076a001c1c483a3019610a41f084291b0259b49a0835d1ad90e8e1f7815706620e8c6ab848f8c6a031c6ad43a383a2087e01f8081005a10a41f1847320ce554c2d7806f2a621f843ef8487090a0d047d3821f22d23efc00883a301fe0a0c08f8757201a036c1ca8b7c891300b4214955300de1076241811729d50f8631a925c876b10c42f64389800e578c29080070712578c2148d9507c608246b983bb2c9e357a1c4c0072bc63654016842907c616e42398d4916b62d7caa987e10102541482d87a309fa17921c3c1d51dd10dd60ea85d8847b1aac11e436d803e34c21b5cca106ea32d2106c01f1b7d01d634d841c800f001c67c8075000e0e1c00380752612007c6cd802b041a007c6cd802b219a592409c420d8712398203ac0752a16083203ac20d00ea))))) (q (q (q (ReplayFast.packedGroup 6 0x57dc0db806b055a10a42eb8751004a0fbc6d680cd066210c44f38dd7018e1b542f78a06850701ac2148f97024a06dc156828301a235241389360850701ac09281b72bee10a42eb84730fce1f6c7cb87511a9a2d44a888d551ab61bb4a5f421fa5d20ed2092c125043e10a403584730fce1e4c156802502ba09dc15c8ef5078a3a7210fc125036e0e54096c0251b290496096842908e64ba4092415d88ca4e4483980d304e216b48ed8bb4825b10a403584730fce1e4c5478549036e4ba409684650b96087c22e82710b5a17fc12d815d04ee0ae41e383c51d3d0576839815d1769096e23282c0843f0ab4069939104ee0ae41e383c51b0904b6214806b036e11cc3f3879308ca0ab41ca821f025a09dc15c83c7072a365a10fc42908e61f84547802d2aa619cc1f18b5b16be357c24285f083f3087c5e941b780d606dc00f82ad081d06de0358025036e07e45e98e0b043f10a423985af0fbe0abcad641f9855a00b42148f97062a418a0dbd2e900d606dc01284ff17a506de016842908e6418c13281259de203f60ca8ef6813b075465b4077837e218a011c63322dd001603b8023000a03f483d809d024700dc06f81852592111c9ae92e3260902760918157000e01ac07e8005004601dc672907b26be062c092817b0139049600f84bd1a3211d43ef8fa7043e028204ec0df030a48bc9af818b2c6604941368037013a110c00f8cff084244740db91b301c2124c8b041b7a2fa1cd2092c4770fc21fa485f87c50ef2077408b8339090621941fb8ccb0002545a091c0fd0046104403bc023000a03f4035800702ae01dc6748c4d195101de03b83ef024600942e8845f0a760d340928b0f161632c4659829119410496012801f21a60db414f8d2e8247048c0928ca702f62eba092cca519ea5a04679412380ee049409181b7189a32d20dbc123189a32c4650819182c24ff2092c12302f6007c0928baf195904962e5826f00ee032c1f08421104a0cec31a801d04be05544e9412386e6329203bc01f07de01dc012846b08be15d409190d31a31048e27090d3195a0b1c69840778246007c03b8191195234640bc812480ef0a3c04f801f06d64f0403b8c51049206fc6a082091a7d01de03b82091a610646091817b003e33fc092c28f200e0074345821b0e420d841b1826f20a640ec62884ed037204942108635048e0b84a0e83530a7207e42da4125851e11c43f087df0e7e1f5c9d185c51961048e1478ca519d204e40be8c51037e0a2208ec421279a32b2011c06b000a03f400381230322049483d801f0506008c1a695932652335458b8b1319ba06dc66f4023823a0a0c0118c2b04b61b64a48425b99d23354b3684bc83230494136907b05060f8c22e8c2b032232e404082a32901064622e8c2b0c6a020c62e9480824b0a0c0c48125019607244e0825b19e233740c78cc8824b0fbc141812508be0a3c530819109ca13841598421003e51d468c82c719590ace2109475068d0646141809f06d60a240c883031a3d064699c8376824b1c841ac819106b20494402801f051e0a24210828f0566337428e8cd885671084159933919590ace6289421076212b40e54289994a04e46788249274506469fd81258e7e1d949d18ca319621c8c652412380d6001407e800702460644092828920f60472144c26d05110476141811d05663384666932919e90ace23a85b90fc20d5485f905b0db20acc285411d9de6337c6798ccb023a351a092d07b024a008a144c467058a59ca092c283024a1b4423783550fc21f9c3ef87e9217e1f6c7d387790a160a247218cb90792522c142c1e3148a1c72141c4270bf633a210fc03d25cd064607e812304da41ec002806b000e1174b0e801f0346007400b8c5902d20644973859f1a323314a31811d19b10646136845d2c3a068c00b8c5902d2172c83d81908347489c166837a8323007c092819107b20d520c8c4e109d2115c2308cd8823b0f2408e412599ee333cb368ce2824700140358007223e048c65481251945048e88f8bae800b03f4b1e800501fa01ac00381570322048c0d1821f05063284658808109c60a12159c3f10bc10a1665983e3003e55c465682fd19690a0e01784411a7e138c29e8d46843f001c03580fd07de593c10f86e714c1087e07e964f00d6001c220836c834756bc0d181f3803e0a120d1c44100922efc1a34191a17a32a2091c00700d603f400283ef07c6055c0f981a30322087c6598ca30dce32c4041812328aa434c65a41a3800e01ac07e800502ae07cc14183ef08be0f8c04f82b31966328c658808302465154b0c81a285670014035800701fa1104682428385b2030410fc44106de332a0f9ca61084606c42208331195906c61988346800b03f417880fd00d6001c1f780050666001c00283a1175d00167f5800700d603f410f83ef03620ccc0f980051de2335418b8cc0800b0a0cac881f307de30ac1ec83d1199e00146714283804a0acc1418049195232d465884e3026e32dc23786ed0fc21f9c3ef90bf0fb61f5caca82b685070e3c14142b3850656a41594283850607cc0c84283850632a4651817509d2524c65b42838726012210fc0fd00d6001c1f7828306660a0c10f83a181fa05f431a83a685073fac14143338c6a031c65b42b3803e0124142cbbf19590a0e0358cd100d603f406081b10246) (ReplayFast.packedGroup 6 0x4722032c04300223412022c043000a0ab406c8cbd002301ac15680430022081c0168429008a301c1fc803f0012019404b95310b5e01bc23987df1f4e3efc8b4827d01fe0b0c29c85ed1426168c50a4097805a10a460383f9007e007c28695310b5e01bc239823904761f9c3ef87db1f4e3efc8b4827d01fe249c161809705d204e4acd8f0c812f007c262950d1e11019603582ad008600441038045005a10a460383f9007e036403295310b5e01bc9c1827d0a7217b49a483090b4603fc1618a1480cb00240358043055a036402281f9002201941f7845f003e10a4a8681392cda0e22032c01f05223702008c06b008a10a403285af047608e40e8802d180e0fe404b854b00de10a423987df1f4e45a407f803f1f7e1f842d7823b047254c46039453010200b41f18485023e1d5ca5382170022036c4e88c12812f01bc21484730fbe3e9c8b480ff007e3efca989453005a0fe4339811f0eae1d74a5388130c821542032c53700d601146039453005a10a41fc803f0102010c15680d90012025c41b93830a9616bc037847304f208ec3ef87e91f4e45a40c580ff0912148403290da812f007c7848c852a1a327ca884065822e0744241802d07c64fbc0c380f501aa1c9c3978106808b01ac02182ad01b2007c7018043001201ac0228463005a10a41f184310af64bac7d791c9223a105c01e84772aa6419c3ef87e3090a121c2a4873900ca08dc8d485b103ca12ec353895f15be17341028be70a8e56da022c2ad01b2382a004c0d7000a002404b81ad07d63bc2004c005013a007c04b8009023a0114210814507d63462022c125013a047404b80050502007c004860308e63d2c3ef86911f4e011497a835d1661049604e811d024a001208ec005055a010c06c8097001232ecae48cc081af001402182ad01b2002465e409d812e0014004811d013a0a0400f814b0306056c21080d719fd056e0a58005013a007c140809700123d2c3488045177e2cc20a5c005013a049600f8097001204942108cff028b20948d9803d0ad23f0c9688350824b00141408081012e00241f18473265a55bc7a587e10fbe002c34887651f4e011497a82ed1626052c0a8409d8086001415680d90012027465c8bbf003e331204ec09707c655ca04bc00500860ab406c800919960a045a28b43023a025c69f84752c824aa43ef8cf319be3e9c97a8fc3031600f40c1803701be4d7401381372445025e0048043000a0ab406c801f1a62332c04b8421013a209204bc0970086001415680d90012332c08e84730fbe3e9cb2292f4812f00140048043055a036404b801f1a622d145a1951081af46cc412856901ae4b4463340d7803600f493c90a280130474021806b055a0364004820701ae10a423987e120b63e5c16f40d7801210a423987e30e721f7c3eb87e1055a3e5c06c8df7003e38b45478429005a554c33987c507c6121406b8de505b6025206bcba3174238b43b282cb02de16fc2e0880b0fde049471d92a701ae55a2092c50d0952127421889fe80130ab406c8f97024a051421484730fc61ce43f087c50fbe3e5c7f58008828b10a47cb83e307763762092c2ad034901161408081003e0f8c239932d2ade3d2c3f38001008a20ec83395531f3e15342a5857308f61ae208ec11d02b6329a08ec11d0c06010c214806b1f2e0ab400f80d301b204940a28d50824b00b421482ad01b220dc704411d8086001415695ff01b20474092815b196632840f981ad1961056e0178043000a0ab4aff811d216e3412092c043000a0ab4aff811d003e04941b68cad04523362092c00500860ab406c95ff023a0494140815b161a328c95483311961056e01783d5216e010c5a18cdf09d2094c0d88d3e824b328466582291971047600f82ad01b210a47cb811d1c5a056c6a8411d88520ab4301814481fb06ac119921b03020d842269606808703f45e28043003e049468c8373195903f6021801f024a346466c84e902ea0672021c005008606dc07e811c836f11d43f090bf0086119422e85cb04e216b4afc8bc504b613840b485071f361b3498f411d855a0344908405b88422094138805a81fb57dc021c125194e0014021802f219a0422021c025024a010c683409d807a50cc7e1405b8b96007402d825f24c253ca021c005055a049402180fd013a03346508281043e32c423a92a90fbe0854651409d824a102408e809d196103f60178005055a049407e80cd036e330423a87df045a08567d3821525e9087e2eb8751066103f610f92e91de203f423a421f800a06de13286428087049400284730fc21f7c7d382ad07c606dc06683d5161632841408fc325ea0004021818b2aa6026c651819f059632c42df85c108c212a429b855d0a5a14bc506965513d906de092800507aa11cc9748cb1032a32da092c125036e2a3c2a4845d003e09c4afc8bc502d213c47294135855a04d20dbc01f024a06dc6c6412d8b9658b2092c21f024a0a0c0358263036e0ab404c812c850706dc0358f9704c60ab404c8d48843f087c0928283036e04b210fc125043e0a0e547854904c60f2c12dc45d08ca172c97485ad04b617fa10fc06b055a0a0c0698429043d0a0e21484730fce20ec0db82bf1b2e06546c84125824a0a0c03582ad0512034401281b724220a462148d831ab24d04b36818b033235bc19d8dce8513)) (q (ReplayFast.packedGroup 6 0x1c79a8e2d08ea5904af987e10fbe3dd473e873f1f4e4bd47e1818b00024d5c9af8dbe800f000c00384750fc2416c85f8665003e3bb201cc5212a42584c76f4011800e4b1c00240078006007c6c68f09024e5482001c005253e010c0428007008a0044001806f019e00e42ec8f1703aa3c72021c00500d64a7c00380450022000c002842f1da236047548ed52cfe010c23a810b06b637da035c005253e001c0228011000602740358dd2813b004402280070006001404e967f00720dd46e6409d8022001c022806f019e01ae0218224800f00140288fb900c1000e0018011000e011423a87e1217e416c03780cf0bae010c2ec8005085e5104241806b21023cfa037c419000901ae2eb8005085e3e540218549293e1762022c00500a20934aab80048007001c2eb8005017e59fc008803908ea176425f80451e7e000c7554045800a02fc23a85d70bb20654771402980524cba003c007055a001402280cf0831011600882ad0bae00142178f952882152424180430bb24bbc368847504c61f8429990bf2c49010e002842f28823e5402880bd0b0e423c25b9560800f00442eb82ad00721764002967f008609a426c8006808700440214039800a10bc85480ab00a2164c01c4043800a10bc85485692cfe11d43f387df10761f5c6ca85b90c1e09dc28e8d908073161ca994029838a0a848394011a5e20012003cd952a423a72002c007000a00e467e400788ea0114b248005000e004401482690fc21cfc01c8042808b00140038011005209a401c952119c9010e8d28cd0805300a401c801f195a007c01c80db1a3100a60218029008a00e40028007194232c42718011035a32d423a87df0ba2118c53f857b02221f02032cfa70a210116035804508c6116c2ba84e108ea1f7c01c80db1de22cac594806480d700e406d8cc0808b011401c8011000a001c06d8ef1035a347a022c039199a332421581068053010c01c8029161a0014003801108ea1f8485f905b015a329498b8ca880535434014842d007200140038011008a02b40a28b10808b2d1c056402988b611840618029085a3e54a20911d2381010e215886b00724b745c68cb5196242a42b4801108ea1f9c3ef883b0fae011201cc03901ae010c08e806b003e01bc6a88dbd007e557c23a81390fbe3e9c4e896491acd01be04e804300d601bc0928a7f092e1f0401e84630af60bfa092c04301ae352408ec01f01ae010c04e806b10d6363204ec0d70072010c04e8d91023a010c06b8005000e00440d68d48823b035c0218d94813b035c021801f1b1a010c035842d215215a406b801108ea1f9c3ef883b0fae01bc0228d9480df010c06b80391b21010e9848043000a12e2021d309008601bc08e84312866027208fc27720dd01be0219309000a01bc003411d800a3802083d44109063e542a483c30021010e9848005003e010c77c4045808a319a021c4311f3615a4a8593090072010c23a87e70fbe1f5c022883b000a00446338f008073035c01c810725d201ac2168005000e004408e81451a91047606b8039020e54346ca4039820e543408e8107000a001c0088039086204940838039023e00146308330823f00e408e8107000a001c0088431023e04960a28e00823f00140038583002100e608e8107000a001c156845b085a00e406184a90a6e02b492b832305560e7499b40398072041c216845b0806156c230911d080200a406191f2823b4ba4083c0d7003e3634002801f26123be206dc011000a001c23a87e1217e416c19340d78022001428f8006813b543406d40978c6e1762035c005000e004428f8d8a80230044035821080ef02e49a5406ba9f2001400f80111df1019623e806a80230044682939f000a33f2022c2770a3900460088b8d00ca00440228005026a001a037ce0104a23c02022c0112c564ba401280051dfa3c040ea8f0280230014003801100de3bfc01f804500ee37341288dd308c615ec2e88a7f092e0fca03bc04504a254346e9406fa73e009403782511b6d01be012802b055a31e4850873d1f4e469caae8f4680cb001477f4011800a001c00880251de63bfc43583791aad010e0028efc802300440218ef300ca0b3c6ab4065800a001c0228dd31b9a11d40ca8dd4808700449cf800500ca36dc6a78db3008611d2032c005000e0ab49d793b72141010e0ca8db880231d440088005000e010c022c0890f1d010e9748d56802311840088421223a010cae1856129ea13cca5b4043800a010c01592e9066243346f74043a5d2353a008c011273e001400382ad01a631e402184730fc21cfc85080771a9d010e0028007055a034c0c4911f041500465df8005000e4e7c1568c7908e61f8439f90a11b4e35941be8db880134ba4714400580ca00440378097000a11d43ef8fa701ae002421184210086572468c8fa701b60112021c04501b604e2004c06f002200240218005055a081c04b85390bda284c2c8859b0b46169c5088a0f142a2784413834304463fc204bc09701ad01be04e806f01ae041c02284750fbe3e9c21080db88c61744975857b1f5e00f406d8fbe820f011403780d7003e004467f84630ba24bac2bd801d007a4e0c06dc2772395035e00880091a0d027600884ce80df01bc04bc01f0022543467f406f803e00440048b4716925444699406b88c615ec97584310222) (q (ReplayFast.packedGroup 6 0xe4003824d04de01bc03e80b7894a37d203ec005049a001c31a843500a201d42eb875101924fcc03e40ab8072000c70040738a1a001c01c80050c6a04cc8a78dfa808702ac05b84750fd21de43f38793000a001c03992e100c2010c97885390062496c0b482710b963d0c22e843d0bae1d44012811b07ba0ca40f181171862416411b92630b2616942ce84a70576086c56884df025a182c2228ad68157001c00280730062496c0b4804301563d0c9708061007237ec27183d91bd902ae05b804300e611d43f087e70fd242fc3ed877900720014978800725c201847a18df50062017c92d81691c7a13acabb80ff01563bc205bc005000e01cc97080431e8600e49788e1509c600c492d81691dd20f6476d4043800a001c039804316f6001400392e100c204e400f803900be11d43f087e70fd242fc3ed87791c3a0f140bd947703c603fc0558e3080870014003807325c200c401c8043262501ce002843d000e175c3a8800300e60ab4290805100ea4bc405b90a9284215fc24b84ad017a11d43ef87d72aae21142c980e7018655a488680070bae1d442768d708187000c00380e71ba102f6002852100a201cc15692f1016e01846bf81ed08e902de0028061018501ce002807325e202dc05f83871b3d02de00292f1017901ce00280b700e5030e0679124817b001c01c8003091e352a014c00508ca2a5c00385d70ea200a205bc0bf0b9d02b601c800500c237aa039c0390969013e0038025000a018475540398072007c0e8809f000e0094002804f00e602b404280cf0be902b601c8073015a007c05e80b708ea1fa43bc9329018e0664aaf9477007a001c01280051e9a030c73640c7a65200140038025003e3ddc7458051018710cc25140bd8072013c039801f000e00940028f371b4601442199329094639a205bc073009e00e40e8809f000e009400280cf048a1772056c073003e001c012800525e23c2a039c04f0072074404f800500e60214067824500e602dc01c4073809e00e40028073006202b41409641017a0144978843308ea1f9c3f487930ef23bc41e2817b05764b040f140bd8072007c0039329178a394a056c04f0072007c0028edf08ea4bc43ef81611dc501ce002852125e200e46c396411b21013e01c804f189a01cc002800725c2009400185dd25e218d425940ab87920efc36a828480e7013c01c8c4d000a001c97080390a4211d43ef816125e23642027c007004a000c7808039003e000c0028ef900a24bc42198efd033211d402786ed1e05013e3f387df10761f5c7ef80c2807300e402780ab027200140288435013e021406794c280df0864056404f809e00e403780731d32001c002803124b605a40128e8f1d3a0a0415892a9020d01ce027803902720014219806f000e00946c18d7f1aea0a0405e8d8480df013c01c8005000e4b840018635018e3612022c0390271001e00380050006198c00280eb008a4e6c0398007000a01bcb208f1c808b001403982ad00c2001c022813918e237dc21a939b1daa0a0402884a51da202f476b407380e607440028045000e036c042801f01e2346c1228f3481e30014a2380eb800e084206dc073000a0114638800701b6385c00f8f3525e23cf49cd81911e81036e0028b55000e0014a23820c817b0d3c0024073800a01cc1e08005229e01ce003800500c23aa2022c0031dfe001e003807321720112039d3af017a001c0398269297502f6001800500e60ab40308e92805312bc0144045800e01140398c4d01b501ce02280031db90116022801f1dbe001c0398139016f313404ec01f00063be2021c005016e06ba003c0bd000a018404e800701d6010c078800518e257246ff40f1803e03c2021c0430009041e24184511c8503c600180051c023d0c77c40eb817a001c00180050cf231c46fe404382723d0c6f44007808602f404e8005000e01449cd843501d6064477395c91de903ae002806101d63acc36c866f0946109a075c1ad01b7001406bc0611d1d001e00280bd00c204e4021819908ea1fa43bc87e70f26557c01e801f013a00c4003823f03c2045c76f82bd046e3fca021c043017a001406b939b1de2036c23a8f190fce1e4c77182812209036e00280611d31035e02183f4817b02745aa8004813b001404e8c711a92010c04e80bd000a018468d8d9101ae036c1ed955e81b7001409c939b1b05035e06b96411b0d035e00280611ae502f6002809d18e23524002824d015602f40028e1f2abd030e30680f10a3502f60218005003e511c6de40ad8afe0a2c11a40ab80e60f04002409d8006362a021c043013a001403092f10272007cae48eec813b001497885da808700145aa804280e7453c002406b8c9219542b3934e809f00e400292f10271010e00292f10a4100e60028003009e03240028003229a013a001c06b0006009400f8f0900d6001401c8061027201cca91804280e7001499385208087007c76f8039800a010c01c406fa5e23c5a01cc003004a007c784803900d70014021d39b000500e600f8eed0072000c0028073015204e201cc005138e000c96383df0a41001e76f82671dd9000e00f80430006001400380bf00c204e401c8007000a02dc0754043a53e0012003c005253e001c0028003027200468a78060800f0044001801f000e3cdc7bc95c91e99001e00f80110006) (ReplayFast.packedGroup 6 0x55dc0f94165829e0594022426781de069c0bf835a834f0a8c133806e82cb54340b280ff017a0cec056416582ca04440c7833300a105960788ee923124b64ad8414f808a08349af818b2a1a053c06b93030e9e0a8c055877703e1053e27a80df030a059401b813b249a0d0c15186e50db205fc0bd8a70827f04ec019912327b61aac3548542806302540218031041a04fc022950d029e03fca86818f007e02b4ad891d90ff1053e151814f26061d3c3bb816d83e201420a7c18f022104fe9af818b01be061401b950d027e029c105413faa1a4d7c0c580df030a00dc09f80a70a5504fe3198185054605ec36c86e31505029e01f842511ea4c0a018c043012a54345aa809d0422035c0188047020e029c3fc95b10155029e0c78fa70ec6029ca3e827706b209b48804031827e061401882a302f602ac3688676827f4d7c319852504f503462a284930d4e069c07c4095804a0114021813f00be025403982a3007e0664a84874b0e9a42fc3b287c50e720344167811d09de05b40a742cf854619aca8440d1855a01b401b805f030a037c17e9457068e435a04ac09f01a20b3c04a82c0859f034404a81c906d506ae1f19194827f0094021836d027e027410881ab00fa1344151413f827e0b041b781f903da04740f284ef02de0e0c16781f286df011409f82c106de042c09c8333035d0dbe09f82a301de1344a2b8bab01e104fe228848306de07e40f681e503320a8c0bd813f28ed0dbe29c86e3054605fc1ee86d915a90db65aa809d042206ac0cc836d020e0a8c0b784e328ae1fe43b1814f84da053a1b6c09f02450dae29c89da86bf321402482fd068d0d36233842506990bd61af82f4853342fc8404031818a00c414c4367827256cc0d7435d93ba27ec54d8c7486b70a8c37183dd0db22aaa14cc2ad02ae18cc126843d229e1304035958305320b9c1d686e30c560a8c36c835b08ce0d9c22a853086b714e450b42cf833255da160c2c1059d02a6054806086ab193ca64435380c201f21a8c06103550d3e13582a2869b4f3c22a96208697134c22b4343806e037c0ff818522590cee0c7833382de56c43fd957686534c0c07f41e996ce07a4432411b823658cc0ad43278e963f0a191c7d900c908960b7817904490b060c782c0862f09bc1b84315a50a45a2184c18b06b207ea181c2cb0e964cfa162c061034908b6162822c85ff13a42b841a384de068a178d50d069503f681b80fc85df543419d41338a1a04ca130cb5304c10bb610c9250825b117409642e989ee512208ac17b02290b7e31983d285b711a4177422782e6089c90b42d98aca12548bf42cf80aa06b2162c21108820692161c26b01190b060cc810a8007000c24c417f800605fa15fc0030f6d03be00180ee8577000c64742b980062ce215bc003190d0ace0018f828563000c5dc42af80063222151c0031ddd0a7e0018b708523000c6e4428b80062dd2144c0031b8d0a160018c7e8507000c635427d80063b3212dc003192909560018c8c84a7000c64542518006320a124c003181108ee0018bdc8473000c606423580062f82116c003195d08a60018d7c844b000c6b442238006372a10fc003192d085e0018c90842b000c5f14211800634e2106c0031e21082e0018f6e83f3000c7be41f380063e120f6c0031d9507960018f3a83c7000c79541e1800630e20eac003186906de0018c3a8363000c6e241af80063e020d6c0031d9106ae0018d36834b000c69141a180063d720cec0031ea106560018f5a8323000c7b0418380063ada0b0c0031ebd056e0018f7e8297000c69d414580063e1a09cc0031e7104d60018ea4824f000c7674125800639c208ec0031d05046e0018e848223000c72a410b80063a02084c0031d0d041e0018cda81ff000c73d40f18006398a075c0031ee1036e0018f6c81af000c69640c780063c12061c0031b7502f60018f32816f000c63640ad80063dca055c0031a7902760018cee80fb000c687407580063bea039c0031e1d01be0018ee080a3000c78a404f80063402022c0031d2d010e0018d8e8073000c78940298006302a00fc003181d00260018db0800f000c5bb40059c0a000e0028003000e00940148051008a012c05f8061087a010c00493c10e863f3c09d9557009e42a497885930b2e039c29c8f8b295a137a004c029000e0094022801f000a10f401c80031eae0024854929d0b260952021c005087a011405f80610096014401480070bae1d44012800300862fa475e8139174e5084acc9407095a555412440518052001c0128003000a10f402280511e8642a4978929d0b2612ca028c01f000a01140148007004a55b46e0404f8052001c01283ae808b00a401c8007004a382a021c0290072001c2eb8005009e02fc8a783808053010c02884750fc21cfc9e0802908ea1f7c3eb801f000a10f402280070bae1d4400185b7013a1194a1084ad03421472028c04300de001402280bf00c204240284029808600a401790cd0052010c0378005008a02fc030810880530114014809c80df01bc0218c4d000a00e400186788053001421a804b00ea000c0148efc80df011400280bf01ad01460028045017e01840018e92808b010c0558c4d01560114021800500e6018408480ac808b010c0228c4d0155011601c8005008a01440378061016d01be002804500a2)))) (q (q (ReplayFast.packedGroup 6 0x9e0018439006a017c00082a300b205e4042802501120adc12886e303e60f2436a80270316064c24880df027607ec83480f906b20bec0e981db07162a8c51a87b506823e9c0908fad02c61d5a044c17904d652ec3a18fcf03d101660018001055a01a402c821500fb598c114405980064c2402c8015804a027c14482250546062436c80150196191200ac003006a10e4248813b052641a400a80f480b3000402c800308b6119c0ac405980b200940018001013e032c01d849105120a8c36c817b01be088c37183c9142e27544fe81ff283a59ba02cc0250006000402f803525e210e424880df02762eec83480f921120a8c144828b053e030c17d81d302d21b6402382230dc60f24013818b032e064ca76835903b60e2c51a8aa30f6a0d047d381211f7e28c43ab4001808a01cc0368001073e013a000c06d010a022402c822500010166012811d218a01f410540018006017c0cc83ef2c0a01f4047873d0ee61fe418581dd03be4df4000833d0dae0162047cfa702020ca2044c00323ce111c2489069087204ec036803b010a027c06f81cf01f205a40e98ff700f6007401e80cf24ee1d2c39f953d011501f6001803508725814241840108864dec074406d800601ae984804280b31faca4240278c424c0a001c07500065434012820d00b201ac02f8025004e021403695ff000601f415f808902720a1408591d704d210c42bd81730e8a1d0c0d7882f1f9e1b448da91d50a12217424283f104f209045014089804e01ac0368059004a000c03e803f005e118c10180f104d221742188faf0af6047a03ec05f010a57fc04d818b27ee1802036c02700d600fc02f802507c601640018463013e0ab422082f7055e07e4319857b06be0b7c08e849f205901ae01280590006009c042806b06a60d4403095ff0422475c39e8fa70202041c04d818b080e0282035d13704590166001950d004e01640358183073e0652035c07d034a0166013807d000601640128211007e01aca8681f880d700940f6802f00cd0166001950d00b201f404f8027010a032c0e482c106d501660018431004a009c042800308be118c88e830700d613d425495152366209430f801300b214d40e0808904b601b4ad98bde8113038406f8545065e4a2c182406b804e000c03e802f054605f41618745105e022403582350476027409a9437011e569a035c02f02fa0b0c39e8fa7004a0d9ca84806a8113118c88e82ad00da0bc203ed39b0007009c001802501123bfc042809f033a01f409b8095034a117c31981e3019a09a48a1885d0e7a1d0c13b8fa71f9e0644981818b01463fac29b839b041e4e1c86040a3832a0b8c151409580fa000c31980608113031c03e802700060094301863300c202247f580950146029c108811d02e602c2051c1e103aa0d4c07880a32749025603e80030c660094013806101123fac0178425068e079ca31959128961b440d982a3011f0fc40474089804e000c319807d00c200943018089012a0834053c047005e0f8c04082692896412c39281eb0e7a19cc2a582790f9e081420693bb279211e482082411036422c3be86b310150256001863300dd0226017830d068e079ca31944b0da2138c3a181b31f9e0fc4281407d804e000c012863300de083402295b300a101ae03e806b042101369e081fc80070094001401583a60052018c12b027a4a2c14a918e8007009c0428031009a02242338feb0006068416281e304d2217413b86168007009c0428031009a027c03080cd011214dc7f582a300064e8c39e809527ee09d4363409584160d341084089804e021404f8031009a018406685d901120b5c0d04089804e0214018809f009a018406685d905461b8c04a81f903ca02247e8409585461b6450e404d809a00c40138085013e033c22f827527ea15bc1f4409187ba05fc4f2406b813a56cc055404d8062009c042809f019e1764026818303c606541e7819906b90136106806f008a031c08280728063009c04f8031229e017403a403180ea009c042809f00921084018804d08be15bc017806b01ae14ac07f803f24d901ae212804e809b03841568157006604ec126801500d6117c02680d10311013692680f3299a150a018c027013e0124018804f084a031a018c027013e0124210802f055a055c09d824d2aae0054035801d007a0134151803102fa49ac0c58539162a04fa02ec441068e0122018c0850582447c93540278062009401380950086083403a81371a220cc40d382a3030e018429b8feb0db201bc027811102ea031c1518025084a014437183c713aa29645398a8314e2168c0488a78804f00c404a804300ea061c01b8025004e0a8c02e81f9023a05d41de87f9173607ca02ec061026e01cc151804f00ba035408881751065017607a8483022227443a5829900a1009e09b8d11030e00dc030802501be0ce49268483091a0a8c01381f904220abc271803f005a17340f986d50a061ff43fc8421068e4724231848a804f04dc19c848d090600dc0c380df249a3444030809f034e0d9418f8321063a48bc330821b004e01742c092550a9201cc4168050812b00c41f68042806301d401280950062010c1068267006e053c02f8207030a037c9af818b014e02f437183dd2a1a14ac88d80ac817b543405e414f829e059408e81e503da063c274816f0706) (q (ReplayFast.packedGroup 6 0x26498981a3043600f412e91f904e2027c02f809917064c64360832d0cc21a0403c403d800609c404f805f0132117401b931303460074973803f054609dc1668fbf0e961d3c3e28777262a000c1538549007a011402e805b005a012202dc0ff00b602b202ec1250322016e0c781f0809310941fc4047807a000c2e582710002027c023804925c2016c5ce92632c1a0aac117955680b700f40018049008a4b8400e8021027600dc07785cb04e2117411f805d087a2114aab93210b3a03e402d85fc80bb4b8411f813b006e172c138812d087a2114a6c80f900b74784360825d04ee51e4088404981de0a8c04e810709d2063c1c181f10155011e5e28002807b00f4001c003008500f601e963d00dd00f6000803d04aa0cc4023403d8092011c1568001013e00f421091b30ad2076402d805c807b01248d3874d0e721d2c3e2803d005a00fc02383f7083a018a02ec047190a0cc2024c2ad00c2011c15c8330808f0ab40308001007a012406b8047029602047f58187020e13a419381f72bf20842024c039009210947f5818701fe13a42d595f90415012601f8039234e1d343e980a90e961f1401683e307f20fdc243848504923fac8e282cb022100f603a806b0007000c01e403b88c2131a001c09f0006033405e803b007e019c034804900f64d6439e8fa721a209dc03e802b02f249ac0c5805d02ae180c00f9227003a005c97380a3018e096403a407da44e007497394f901fe0964092404980d2000c02480cc80f708ec11a8067005600ec00180cd054605f4043873d0e7e3e9c06890d1084209dc90092270306007421292e70a5501a605e802b242e1cf47d390d104ee051c033803b0c06000c06692270602008400e801704360d649738149044e181c30486351f322c0a033c06f00bb00ac05e8003019a0a048d3885d0e961cfc90b9359174e01267f58110807700ec01ec003009d00ee01d80bd041a00fc01580ca807702f401d803d0b723e8c151403d8006084201dc003019a027c01e80e1190a0abc01d81ed02f253540c5818f023a53b41b18049083e0682024c04905de0d1a01dc2af056e3214128802b0006033404f81d11fd604740b9921729aa1cf439f818b1f4e0344868842104ee00ec0d0833100b900ee7f581370a6e0384248803b237a137c20280ed0cf653347cc942d10c100f601580bd252a0a8a001c0010072000ca23803d0006019c03a802f014e453c0224067807a10e4900807d018e083402284e307ca011c1699276807b00f402282a300ce01d421c920101120832033c00300e64bc4063803d008a0a8c02393c10e7a3e9c7df8277166600749139681041900f68a7800380c2021404f80cf048a031c0308085013e033c0349125007a4c44127802f0006057c0db8135228a49bc03380f12c6604e2001c03d005e0fbc001807b04aa085c13e914524de019c08d407b814205e4058406980ea027c0308085019e00d421c813b092201a403d40d1805600fc39b874b24cd00562468014819b0334088804f00e600acb2b40a381be489c16c821b01450336039804f00560e7c151817d010e1d0c7e782e3024e013c05e817d29aa062c01580870e7a3e9c8d387431f9e0b8c77490d10e8e180c0409649030208cc0c8870d088206ac0f986090c6a2a12065cfa900dd032627193bc817b000401c40a7a6ae029c39e40b1974e090a053c7d71f4e029a054c6910d26104c14140a789c606641ab8c052661028e22c80a3062247cc33095c3056a49c423640a38c96195c1b18348814346dc7e2409b81be0a3c1378721200e314482984ed02aa005c8be409585661c6c105409184520a241048290811f0a1c13e406d835a056c24080da80b340ec232826f0e4231441d881cb063e044c98c94211442162c8e340018002000c047802500da07e402c802500da04740008003015210dc108803f17760c64144406d8002000c036808f892214dc09b93f900764a9421b823d257a135c2558491007604dc952853727f20384233843725f2429426f844722b6166419f86fd046101b60368059057e0b1c151407d826e124401d8061019210e48b98069a0d247440e980f880b30004b248002804f0ab403484370c66174c8ad90e71541005625382e8800300040428027013e033c01293f504ea0242000c001000601640018015086e01f200ac0150002000c342804280fb2eec0014059842a2f7c03e4027808a01640428003000200941568069013e009c1518189011e0254065809b055e04741058b3d0856511482a80e5003a4fc204dc0850312447c06582a3004a05c204ad2f1041603fc135818f28e6035409d9088811f016401390c50221009e02c80030002009427a82a3004e0254047821104164d64a2287450e86006c00e87b90eee07cca9e8114811f0004151805902f2021413594bb0e8a1d0c3dc8777011e087c04a8003055a01a417880ac812b0164042809f0002009c06582a302f2009404a821126b253543a2874303161ee47e781fb06b21b8c0f983c90daa0efc87689fd071a120c08b81db04c60d1204ac04700b202140018001004e0a8c0bc826b0db252ec28c87450e82062c3dc873903f60d64558838d0156075c0158b6700c600ec24893d4804f0004151805902f2021401292f1004e082c13594bb0e8a1d0c3dc8777015a023e558830903e1) (ReplayFast.packedGroup 6 0x405f80610066060c1148ba727461d143c98001017e01840259557046e05fc15e4033806a010c02682a3005f00040259557046e155a010c00500ea00d40218001008e00bc09d80f705f631c493a80d5004241c402580330abe037402682a304ca023439e876300b60f14189835900ba0ac402a405d80be0a8c0268265005e000405f8047011a04ec07b80dd20e249d401080d50e7a1d8c02d83c518e201849e5818d04ca00bc17d831306b20874a6682a107ae288c5368a4514dd016e0008c71009600cc2af80bf00c20854721815106b2015602d821c809b000405f806e806b55b40004005a372001400089c9006a02fc030929f08761004202844308921524022806f041a010c0bc826901161d1441780550099016e02582a1053a0cda02ac00100960a940a99083251a0ee4225404d841a178c01c4005800202fc030804b20d210e40988a270b42579c21c81310956136a000c001000900b605f81d10015005e05f804f20f60744005828926b21d0c3bb801703e607c41514017817e013c83d81d100160a2400382ad002e062c0268c5104161c6c159802d007e07e2026c18b18a20a3c02f81d100160134105871b056611ac42580b305aa0bca026c2a3031641ec02f81d100161b640c4804d07921b8c53889d505ba0b4417985410121013683d86d904464d643a18fcf22ba042201fd083051e2eb407081292c660d8c013402da6b21d0c7e7937d05461b6417181f2802f060c0d081e320f60154004845f04124d640b0874309ca3f3c270865e8017001ca7c8074800f002c00380d9009e011400b8025005a0f8c5e282a301de031c01c8111084a020c274803f00921f2c3e187db0f9e1df4a2686052bb2014201fc025007208e412483e30a9204b436693b30a0e12142438d5d0ff1005e0638043084a009403f830f02f24d64a9a90450e7a1d0439c83990232003e3e78487090a10941f1823900724714a2693a70efa216c2b584e70ab9002e003804f00160214069800f026a4d6439e87d725d210c409c84e32949003e04280d3009a1d0c3bb804500ae1194057818b066a0a8a005c00701b2002c1388042801703640ae84650016095c0218bc5075216b2005c0250086015c2e5825f04364b9c5f58465178a16b400586bf025a3044885400b88ca015c27d864f08fe170c0389420800f0ab483d828f02ae00fc005800705120094803872104de0a4400e871b001e030a005c03f0016015c81d82ad02ae0a3c00b872104de003e973800f00b1005e02a93a30e7a1f5c14792e9086214740fc400b807e013c005802508d607b410593590e7a1f3c17a400b80aa0ab40ab828f20f6023c9ac87410e721f1c02e820b016e401c390826f0042007400b82190c6a002c21080630906124c24683fb00b6152436085f880c718d410c8017004209bc031813d25160d845ca80fa80c750b40e68b94801718d482294510a92120c90285f9016a0ec4517800a80bb0a3c01684250e360e642b6804928a20acc08b82370a92120c803826f285a18d418b94db0bf100fe02a803f0e864e8c83d804280ab41ec023822902f60a8a023c17d054500fe7e7907b0bae013c01683e3007e0a8c0238091006e01fc16194570e7a0e4413e404787de41ec2eb845f1f9e0a8c36c84e509c2141a01fc3ef20f6175c22f804f007e13942708bc9044606a48699462807f175c04881a9084210949e6808f007b0824075403b841200e201bc1ad0412056a00acfcf28ae0a8a007c01501360d8c249805a801b007410e400ba51603d2001c4f30d86115a000c003000258f4151800b02f60112005c045017a003c0068111001600dc000809f01be048c851818b22d21d3c3bb81f1043e000402380bc806f0004a89804e801f002c01b8001001e544c108400f806e00f40fc81990016542418a874b022e42fc0fa803d03f20664a84874f0eee077c01f8001013e04740e4838506d209b4521400b830a002c0888037000202f404f84e9001a063c1c1803d04da07e40e4903f13ae077c3fc80548017061401b8001017a03140058107001a0842005c185006e00fc005811d007a13a40c792cf03f20e0c1c2874b217e5162005c03f017a002c0c281108017003c0054037800200dc62c816904e60f2c15192e100760444274818f070605b202ac37f26f900ee2eb80bd013a00f401f81ad058213243a788070192049a000c0bd00de0a04000805500764d7c0c580a50e96416c032403b80aa01bc05e82a32b0e00ec1008829064606b202ac001178a0832000c06f017a0a8c00095870076080441482ff1c85000601e82a3000201bc02e81f8800301bc05e80550e96416c0318001023a0196ac382a280030004031850d017a01bc02a874f100e067c064809680ab0a048d392f5249e041c030805480c701bc15185d700bb57dc02e400d801a002e27485b90606154c00587691d61017605e8045028200f4039403b80c202f4ac388291f4e1f642b88065234e3f1497a8f9f09c20d4406b818b0dd200ea006c00d001f003c94b4047800600f4151820102ae13d401b935f01be0614971805d037609dc115804722fa1d2c24190bf10c9017613684f501c200dc95980df030a4b8c1b192c900b6112492682ed2515016e87481670cc1011e96a935e807b08340018047178a017c00185cb04e2117404f80e1006e))) (q (ReplayFast.packedGroup 6 0x40108008801f0004007800902d602fc027802b010e1d0c00a8001002602fc027800902d600ac04387431f9e56c40d7400f807200040048085001a180c104800f0032006c00b811c80370004215800d059207bc25392dd08ca006c156815708b2084c9198561069617dc16a954e802f0004004816b010a082400b4019800200240428209001a006403a801f03f20474a11873d0fae00740f9401f855a055c00c800f0002003402c401d8dda487a007c603001d006600092e90002002403a8013010a023c016804c802718cc0008029055a055c14d80130ba20aa48ab857d05b5004e01482ad02ae0c7c18d86ab0496007400984370b662a842bb80188027000400e848304960a6c00982e104c6002403a94d1003d00760008029055a055c0128009001a007403a801f084206a40f6811d004305ac00b401f8002092c14d801305c2098c0048075280e1d0c7e787410f8e1aac18d831f25d20ab40ab8029004a02fc027802b001a2a842a483f9068e518c21280ff2b6214aa00ec0010d560c6c18f8469086e2a842b1801d23464af4ae085cc803b0c6c18f86fd01c2009a00cc00123e60ff400c4013800211a401082d1001a0baa004c0090085003e00080390e36031a006c001001a030400f80fc801b000400781bf09ea004c0129117001a00fc00040138002003c009907b00024ba400e803b011d004e000800f25d200ca007c0010012003c0118635002604cc0168126804700040078009017e013c01b809109c6008c151401b80360002011c02b02fa2cb429e81f2801f00040078633101e403c01082d12ce500861308000801f000483d8001004218cc31a8539012200dc03f84e3001e049c047827d03da10c4a1095bb0dda16e424b9413133a00d2007c001004218cc31a80370122003c29c80bf009e008c0178f9b0862120c9aa40238002017401b4021800214e405f804f004206b40d78031036200ac9ac81790e863f3c009802503f21b445e4843f069e422a009c001035e0ab40ab806d006e3e6c2189421095a039c2bf85610046004a018c2f9000100860008029001e14e41568157017e013c010950b1f3610c4a1084ad0afe008c385832f0d56137c24180090206088c093802f805600ba011c001055a055c18d829709d900860008029055a055c0108127015a138c38d814508d60a6c01140218052003c29c82ad02ae04cc0108103237e40cc1aa937f0d76014c19586832c010086000813300520ab40ab86a70042403c01887050e12014c0de865d176100c60008619201e1aac01485390cb213e43618047200212c401e801d00621b4405d8a168063000400e808f055a00c41048054807b000436182ad02ae11ac8ab86ff0afa0102018c001086e165403a9157011e013404840218a7204cc371850e801f0004147800f0c6618d402b802100020acc13e800900910086000800f0c6618d402b871b0042012c01e803080af00040369499006d00f6000871b0dda000408684b7092e0084156815709c6145440290bf00ae000429c808f003a00f4258967d01760d540e3403180021c6c31a8633184a023c83d803c801f0004014804b00b6130c01884d52842003c047806d0266017600e80498092024202dc539237e040c81980250dc5012e00082ad02ae049c0d784e300b6051423580238096017411180bb222e06f4011405d800200940f980bf009e00ac0bc8b4c80b7000415681570e3602b402bd0731f3606f42bf928a80ab0004a10853904fa0acc12982bb02b605143688abd15aa2bc457180eb079a0e5c205849b0f122bec1108597154d00c600084cd09860ba401482ad02ae11ac35385cd00a618a437f8030807b000401e801c806f000401b81f8809b000400e8209009a03aa029c0010cc217342bb9156809b000405f8c65009d012e000831f065606e430d4049800205e405f804f0056138c5a64047800206e407140418002449c30d4033805a023a014c00100421c6c33482168037008438d8216801f000400780bb055a055c1738247037a006c059401d812a0002007c0010176003c00dc4432955004e0bb9102801f000402981b9015d003622f84e4801341ec0004003800200a402381b508d2003c1d98537001202e403b90352a9200cc00d8013003a043c00186c304be050c049820e8013010c02380392b5e01bc0048265054500260269247009e42843a2883b008e56bc004804b00ea0104023800f07661ba43088277001a1e82020c30f018e1d043e3873d0f9e00ac0208049235e02a413f404b808e003c0da804a801303640d0819102c2078c00482690da216e45d9404d808e56bc29b800f0d2e00a40da846925ba013432b84f300061b0c380923329ce18dc097901d063a1614849404d808e003c1d9869700521c1c84c83b7002600749e191c28097015c84c870709e60a32007c047036a14dc29784a923ea138451f80ed248e013c06381110096010c0158173242e1cf43a087390f8e003a025c537036a03b492f4047a0f2009487281c280671c1c0e28032806b48d428a400f87ca00ac020807f040a1d8c08892f900ea1094822839907ee05340074033876e02ca002c005054500beb018b4a800b00140274021a07602da002c005000200840218b7b18e2124403a4021800202fc017806e80172dec0054005804205a40268035000a) (q (ReplayFast.packedGroup 3 0x4c240028042800301d4004800500060004021400580060114002805f0016001c03a400b8006011400294f9214a002c1064003801a0044001800f00ea014419282a28023003c00880132bee010a009c0090341004600785d7001201d2007c00f00860044a7c820c8023004402790a5001715240068051228609a4172400180160002003c0070001003e5ab80008013000400480d8801b01bc004c001001e425c000800f22ca0004007800d03360024106400d801218d41064009802600340638111001e0024220807509de002403f90a50a92014401c9635293d004e0078003800601ca007c045001e0034088400f801e) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38109 : (runProg 6 (evenMask 217) (s38109,get4 s38109 0) p38109).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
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
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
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
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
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
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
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
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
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
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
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
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h38 h39 h46 h48 h56 h74 h82 h85 h94 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s38109 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3749,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z818,(R (R Z4861 u8 8) u48 48),Z818,Z818⟩,⟨Z1760,(R (R Z6363 u18 18) u82 82),Z1760,Z1760⟩,⟨Z2805,(R (R Z7085 u18 18) u82 82),Z2805,Z2805⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4009 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1158,Z5185,Z1158,Z1158⟩,⟨Z2112,(R Z6610 u104 104),Z2112,Z2112⟩,⟨(R u121 Z2977 121),(R Z7372 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u27 Z520 27),(R Z4344 u48 48),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R (R Z1331 u10 10) u18 18),(R (R Z5849 u48 48) u56 56),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u46 Z2348 46),(R (R (R Z6798 u18 18) u82 82) u104 104),(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨Z3253,(R (R Z7529 u18 18) u82 82),Z3253,Z3253⟩⟩,⟨⟨(R u74 Z698 74),Z4620,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1516,Z6089,Z1516,Z1516⟩,⟨Z2632,Z6943,Z2632,Z2632⟩,⟨Z3509,(R (R Z7811 u104 104) u128 128),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3791,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z941 27),Z4908,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1818,(R (R Z6395 u18 18) u82 82),Z1818,Z1818⟩,⟨Z2850,(R Z7126 u94 94),Z2850,Z2850⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4084,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u85 Z1188 85),Z5361,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2194 u44 44),Z6713,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R Z3074 u52 52),Z7424,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4436,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1382 91),(R (R Z5974 u18 18) u82 82),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2414,Z6839,Z2414,Z2414⟩,⟨Z3319,(R (R (R Z7566 u18 18) u82 82) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z742,Z4676,Z742,Z742⟩,⟨(R u27 Z1566 27),Z6157,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2688 116),Z6979,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3833,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1013 u18 18) u52 52),(R Z5053 u56 56),(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),Z6475,(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,⟨(R u57 Z2920 57),(R Z7171 u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z387,Z4184,Z387,Z387⟩,⟨Z1230,Z5593,Z1230,Z1230⟩,⟨(R u108 Z2258 108),(R Z6737 u94 94),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3138 121),(R Z7453 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u108 Z609 108),Z4504,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1402 27),Z6010,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u57 Z2499 57),Z6876,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3375,Z7685,Z3375,Z3375⟩⟩,⟨⟨Z766,(R Z4751 u8 8),Z766,Z766⟩,⟨Z1616,(R Z6289 u128 128),Z1616,Z1616⟩,⟨(R u37 Z2714 37),Z7007,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3620⟩⟩,⟨⟨⟨Z161,Z3880,Z161,Z161⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5122,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1995 101),Z6562,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2945 121),Z7334,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4280,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1249,(R (R Z5770 u48 48) u56 56),Z1249,Z1249⟩,⟨Z2276,Z6777,Z2276,Z2276⟩,⟨(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z7504 u18 18) u82 82) u104 104),(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4564 u48 48),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u85 Z1487 85),(R (R Z6048 u18 18) u82 82),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u116 Z2579 116),Z6920,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3439,(R (R Z7747 u104 104) u128 128),Z3439,Z3439⟩⟩,⟨⟨(R (R Z802 u8 8) u48 48),(R (R Z4792 u8 8) u48 48),(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6319 u104 104),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7059,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3755,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z822,(R Z4867 u8 8),Z822,Z822⟩,⟨Z1765,(R (R (R Z6369 u18 18) u82 82) u104 104),Z1765,Z1765⟩,⟨Z2821,(R (R Z7092 u18 18) u82 82),Z2821,Z2821⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4024 u8 8) u48 48),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1170 u21 21),(R Z5215 u48 48),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z6620 u104 104),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2981 121),Z7389,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4364,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1362 27),(R Z5871 u56 56),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u46 (R Z2354 u38 38) 46),(R (R (R Z6805 u18 18) u82 82) u128 128),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨(R Z3260 u128 128),(R (R Z7536 u18 18) u82 82),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),Z4640,(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨Z1521,(R Z6098 u128 128),Z1521,Z1521⟩,⟨(R u116 Z2675 116),(R (R (R Z6948 u18 18) u82 82) u94 94),(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3539,Z7846,Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z35,Z3810,Z35,Z35⟩,⟨(R u91 Z971 91),(R Z4930 u48 48),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1831,(R (R (R Z6400 u18 18) u82 82) u128 128),Z1831,Z1831⟩,⟨Z2856,Z7135,Z2856,Z2856⟩⟩,⟨⟨Z332,(R Z4108 u56 56),Z332,Z332⟩,⟨Z1194,Z5454,Z1194,Z1194⟩,⟨(R u108 Z2201 108),(R Z6720 u94 94),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u108 Z3094 108),Z7431,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4456 u56 56),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1387 91),(R Z5986 u94 94),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2427,Z6846,Z2427,Z2427⟩,⟨Z3331,Z7643,Z3331,Z3331⟩⟩,⟨⟨Z750,Z4692,Z750,Z750⟩,⟨(R u91 Z1584 91),(R (R Z6237 u18 18) u82 82),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2693 116),(R Z6983 u94 94),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3579⟩⟩,⟨⟨⟨Z113,Z3840,Z113,Z113⟩,⟨(R u116 Z1025 116),Z5070,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1892 101),(R Z6494 u94 94),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2930 121),(R Z7299 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z396,Z4220,Z396,Z396⟩,⟨Z1235,(R (R Z5689 u48 48) u56 56),Z1235,Z1235⟩,⟨(R u108 Z2262 108),Z6743,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3150 121),(R Z7463 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z621,Z4520,Z621,Z621⟩,⟨(R u91 Z1422 91),Z6024,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2541,(R (R Z6887 u18 18) u82 82),Z2541,Z2541⟩,⟨Z3382,(R (R Z7696 u94 94) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z772,(R Z4757 u8 8),Z772,Z772⟩,⟨Z1622,(R (R Z6296 u18 18) u82 82),Z1622,Z1622⟩,⟨(R u101 Z2734 101),(R Z7014 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3637⟩⟩,⟨⟨⟨Z174,Z3888,Z174,Z174⟩,⟨Z1111,Z5136,Z1111,Z1111⟩,⟨(R u101 Z1999 101),(R Z6570 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2949 57),Z7341,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u74 Z497 74),Z4296,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1253,(R Z5784 u56 56),Z1253,Z1253⟩,⟨(R u46 (R u37 Z2285 37) 46),(R Z6782 u94 94),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨Z3211,(R (R (R Z7511 u18 18) u82 82) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z671,(R Z4576 u56 56),Z671,Z671⟩,⟨Z1502,Z6062,Z1502,Z1502⟩,⟨Z2594,(R Z6924 u104 104),Z2594,Z2594⟩,⟨Z3449,(R Z7767 u128 128),Z3449,Z3449⟩⟩,⟨⟨Z806,(R (R Z4809 u8 8) u56 56),Z806,Z806⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6344,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7068 u18 18) u82 82),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z826,(R (R Z4884 u8 8) u48 48),Z826,Z826⟩,⟨(R Z1788 u39 39),(R (R Z6382 u18 18) u82 82),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2830 u39 39) u56 56),Z7109,(R (R Z2830 u39 39) u56 56),(R (R Z2830 u39 39) u56 56)⟩⟩,⟨⟨Z289,(R (R Z4035 u8 8) u56 56),Z289,Z289⟩,⟨(R u85 Z1178 85),Z5253,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z6624 u104 104),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7400 u18 18) u82 82) u94 94),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4396 u48 48),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1368 27),Z5958,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2398,Z6824,Z2398,Z2398⟩,⟨Z3268,(R (R (R Z7543 u18 18) u82 82) u104 104),Z3268,Z3268⟩⟩,⟨⟨Z728,(R Z4656 u48 48),Z728,Z728⟩,⟨Z1526,(R (R Z6114 u18 18) u82 82),Z1526,Z1526⟩,⟨(R u116 Z2679 116),(R (R Z6954 u18 18) u82 82),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3817,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z980 91),(R Z4995 u48 48),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6458,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2889,(R Z7144 u128 128),Z2889,Z2889⟩⟩,⟨⟨(R Z349 u69 69),Z4148,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1203,(R Z5484 u56 56),Z1203,Z1203⟩,⟨Z2222,Z6726,Z2222,Z2222⟩,⟨(R u57 Z3110 57),(R Z7441 u94 94),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4472,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1394,Z5993,Z1394,Z1394⟩,⟨Z2432,Z6853,Z2432,Z2432⟩,⟨Z3341,Z7650,Z3341,Z3341⟩⟩,⟨⟨Z757,Z4708,Z757,Z757⟩,⟨(R u91 Z1591 91),Z6254,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2697 116),(R Z6993 u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1036 u82 82),Z5086,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 Z1898 101),(R Z6527 u94 94),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2934 121),(R (R Z7310 u18 18) u82 82),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z404 u104 104),(R Z4240 u56 56),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1241,(R Z5733 u48 48),Z1241,Z1241⟩,⟨(R u108 Z2267 108),(R (R Z6765 u18 18) u82 82),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u46 Z3172 46),Z7480,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z643,Z4536,Z643,Z643⟩,⟨(R u91 Z1426 91),Z6032,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2563 u18 18) u52 52),Z6892,(R (R Z2563 u18 18) u52 52),(R (R Z2563 u18 18) u52 52)⟩,⟨Z3388,(R Z7733 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z777,(R Z4762 u8 8),Z777,Z777⟩,⟨Z1627,(R Z6305 u94 94),Z1627,Z1627⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7030 u128 128),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3644⟩⟩,⟨⟨⟨Z185,(R Z3984 u8 8),Z185,Z185⟩,⟨(R u85 Z1131 85),Z5146,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R (R (R Z2033 u8 8) u38 38) u39 39) u48 48),Z6590,(R (R (R (R Z2033 u8 8) u38 38) u39 39) u48 48),(R (R (R (R Z2033 u8 8) u38 38) u39 39) u48 48)⟩,⟨(R u57 Z2953 57),(R Z7354 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z504 74),Z4312,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5821 u48 48),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2313 101),Z6788,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3221,(R (R (R Z7517 u18 18) u82 82) u94 94),Z3221,Z3221⟩⟩,⟨⟨Z679,Z4588,Z679,Z679⟩,⟨Z1506,(R Z6069 u104 104),Z1506,Z1506⟩,⟨(R Z2616 u52 52),(R Z6931 u128 128),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3465,(R Z7774 u104 104),Z3465,Z3465⟩⟩,⟨⟨Z810,(R Z4827 u8 8),Z810,Z810⟩,⟨Z1726,(R (R Z6355 u18 18) u82 82),Z1726,Z1726⟩,⟨Z2795,Z7073,Z2795,Z2795⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z4894 u8 8) u56 56),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1813,(R (R Z6391 u18 18) u82 82),Z1813,Z1813⟩,⟨Z2839,Z7116,Z2839,Z2839⟩⟩,⟨⟨(R Z296 u69 69),(R Z4044 u8 8),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1183,(R (R Z5294 u48 48) u56 56),Z1183,Z1183⟩,⟨Z2181,Z6677,Z2181,Z2181⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7406 u18 18) u82 82),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z570,Z4412,Z570,Z570⟩,⟨(R u91 Z1378 91),Z5969,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2406 u39 39) u48 48),(R Z6830 u94 94),(R (R Z2406 u39 39) u48 48),(R (R Z2406 u39 39) u48 48)⟩,⟨(R (R Z3288 u48 48) u56 56),(R (R Z7559 u18 18) u82 82),(R (R Z3288 u48 48) u56 56),(R (R Z3288 u48 48) u56 56)⟩⟩,⟨⟨Z733,(R Z4664 u48 48),Z733,Z733⟩,⟨(R u27 Z1559 27),(R Z6126 u94 94),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2684 116),Z6972,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z995,Z5018,Z995,Z995⟩,⟨(R u108 Z1859 108),(R Z6463 u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2915 57),(R (R Z7151 u104 104) u128 128),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z381,Z4168,Z381,Z381⟩,⟨(R (R Z1225 u8 8) u56 56),Z5516,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2254 108),Z6732,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z3117 57),Z7448,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4488 u48 48),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1398 27),(R Z5998 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R (R Z2485 u104 104) u110 110) u128 128),(R Z6860 u104 104),(R (R (R Z2485 u104 104) u110 110) u128 128),(R (R (R Z2485 u104 104) u110 110) u128 128)⟩,⟨Z3353,(R Z7662 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z761,(R Z4720 u56 56),Z761,Z761⟩,⟨(R u91 Z1598 91),(R Z6264 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2703 37),(R Z7000 u128 128),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5100,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1937 101),Z6550,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2940 121),(R (R Z7317 u18 18) u82 82),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z424 1),Z4264,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1245,(R Z5747 u56 56),Z1245,Z1245⟩,⟨(R u108 Z2272 108),Z6770,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u46 Z3178 46),(R Z7488 u128 128),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨Z654,Z4552,Z654,Z654⟩,⟨Z1447,Z6044,Z1447,Z1447⟩,⟨(R u116 Z2568 116),Z6899,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3433,(R Z7740 u128 128),Z3433,Z3433⟩⟩,⟨⟨Z789,(R Z4773 u8 8),Z789,Z789⟩,⟨(R (R Z1654 u94 94) u128 128),Z6312,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2758,(R (R Z7054 u18 18) u82 82),Z2758,Z2758⟩,Z3666⟩⟩,⟨⟨⟨Z191,(R Z3996 u8 8),Z191,Z191⟩,⟨Z1154,(R Z5175 u48 48),Z1154,Z1154⟩,⟨(R u57 Z2067 57),(R Z6597 u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2973 121),(R Z7361 u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z509 74),Z4328,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5843 u48 48) u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2322 101),(R (R Z6794 u18 18) u82 82),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3234,(R (R Z7522 u18 18) u82 82),Z3234,Z3234⟩⟩,⟨⟨(R u46 Z686 46),Z4604,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨Z1510,Z6081,Z1510,Z1510⟩,⟨(R u116 Z2623 116),Z6936,(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3475,Z7794,Z3475,Z3475⟩⟩,⟨⟨Z814,(R Z4847 u8 8),Z814,Z814⟩,⟨(R Z1735 u38 38),(R (R (R Z6359 u18 18) u82 82) u94 94),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2801,Z7080,Z2801,Z2801⟩,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3750,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z819,(R Z4863 u8 8),Z819,Z819⟩,⟨Z1761,(R (R Z6364 u18 18) u82 82),Z1761,Z1761⟩,⟨Z2806,(R (R Z7086 u18 18) u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4012 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1167,(R Z5188 u56 56),Z1167,Z1167⟩,⟨Z2117,(R Z6617 u104 104),Z2117,Z2117⟩,⟨(R u121 Z2978 121),(R Z7374 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4348,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1332 u10 10) u18 18),(R Z5865 u56 56),(R (R Z1332 u10 10) u18 18),(R (R Z1332 u10 10) u18 18)⟩,⟨(R (R u46 (R Z2350 u38 38) 46) u48 48),(R (R Z6801 u18 18) u82 82),(R (R u46 (R Z2350 u38 38) 46) u48 48),(R (R u46 (R Z2350 u38 38) 46) u48 48)⟩,⟨Z3257,(R (R (R Z7530 u18 18) u82 82) u128 128),Z3257,Z3257⟩⟩,⟨⟨Z699,(R Z4624 u48 48),Z699,Z699⟩,⟨Z1518,Z6090,Z1518,Z1518⟩,⟨Z2639,Z6944,Z2639,Z2639⟩,⟨Z3512,(R Z7815 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3792,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z945 27),Z4910,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1819,(R (R (R Z6397 u18 18) u82 82) u128 128),Z1819,Z1819⟩,⟨Z2853,(R Z7129 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4088,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u85 Z1189 85),Z5371,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2195 u44 44),Z6715,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7425,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4444 u48 48),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1383 91),(R (R Z5975 u18 18) u82 82),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2415,(R Z6840 u104 104),Z2415,Z2415⟩,⟨Z3321,(R Z7633 u94 94),Z3321,Z3321⟩⟩,⟨⟨Z744,(R Z4680 u56 56),Z744,Z744⟩,⟨(R u27 Z1570 27),Z6159,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2690 116),Z6980,(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3835,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1014 u52 52),Z5058,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1889 101),Z6481,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2925 57),(R (R Z7293 u18 18) u82 82),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z390,Z4192,Z390,Z390⟩,⟨Z1231,Z5598,Z1231,Z1231⟩,⟨(R u108 Z2259 108),Z6738,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3142 121),Z7458,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4508,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1403 27),Z6018,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u121 Z2516 121),(R Z6877 u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3376,(R Z7686 u128 128),Z3376,Z3376⟩⟩,⟨⟨Z768,(R Z4753 u8 8),Z768,Z768⟩,⟨Z1618,(R (R Z6293 u18 18) u82 82),Z1618,Z1618⟩,⟨(R Z2722 u21 21),(R Z7008 u128 128),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3632⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3881,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1095,Z5124,Z1095,Z1095⟩,⟨(R u101 Z1996 101),Z6564,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2946,(R Z7335 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z443 65),Z4284,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1250,(R Z5772 u48 48),Z1250,Z1250⟩,⟨(R u46 (R u37 Z2278 37) 46),(R Z6778 u128 128),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R Z7507 u18 18) u82 82),(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R Z668 u69 69),Z4568,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1493 85),Z6056,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u116 Z2581 116),(R Z6921 u94 94),(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3441,Z7761,Z3441,Z3441⟩⟩,⟨⟨(R (R Z803 u8 8) u48 48),(R (R Z4795 u8 8) u56 56),(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6320 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z7060 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z823,(R (R Z4869 u8 8) u48 48),Z823,Z823⟩,⟨Z1773,(R (R (R Z6370 u18 18) u82 82) u104 104),Z1773,Z1773⟩,⟨Z2824,(R (R Z7093 u18 18) u82 82),Z2824,Z2824⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4028 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1175 85),Z5235,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 Z2145 108),(R Z6621 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2982 121),Z7390,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4380,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1364 27),Z5953,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R (R u46 (R Z2355 u38 38) 46) u48 48),Z6819,(R (R u46 (R Z2355 u38 38) 46) u48 48),(R (R u46 (R Z2355 u38 38) 46) u48 48)⟩,⟨(R Z3262 u128 128),(R (R Z7537 u18 18) u82 82),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z724,Z4644,Z724,Z724⟩,⟨Z1523,(R Z6100 u128 128),Z1523,Z1523⟩,⟨(R u116 Z2676 116),(R (R Z6949 u18 18) u82 82),(R u116 Z2676 116),(R u116 Z2676 116)⟩,⟨Z3540,(R Z7848 u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3811,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z973 91),Z4981,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u108 Z1846 108),(R Z6449 u94 94),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2857,(R Z7136 u128 128),Z2857,Z2857⟩⟩,⟨⟨Z334,Z4112,Z334,Z334⟩,⟨Z1199,Z5462,Z1199,Z1199⟩,⟨(R u108 Z2203 108),Z6721,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7432,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4460,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1388 91),(R Z5988 u94 94),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2429,(R Z6847 u128 128),Z2429,Z2429⟩,⟨Z3337,(R Z7644 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z752,(R Z4696 u56 56),Z752,Z752⟩,⟨(R u91 Z1585 91),(R (R Z6238 u18 18) u82 82),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2694 116),(R Z6989 u94 94),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u116 Z1033 116),Z5073,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1894 101),(R Z6498 u94 94),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2931 121),Z7304,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4228 u48 48),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1236,(R Z5690 u48 48),Z1236,Z1236⟩,⟨(R u108 Z2263 108),Z6745,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3155,(R Z7465 u104 104),Z3155,Z3155⟩⟩,⟨⟨Z622,Z4524,Z622,Z622⟩,⟨(R u91 Z1423 91),(R Z6025 u128 128),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2547,Z6889,Z2547,Z2547⟩,⟨Z3384,(R Z7702 u94 94),Z3384,Z3384⟩⟩,⟨⟨Z773,(R Z4758 u8 8),Z773,Z773⟩,⟨Z1624,Z6301,Z1624,Z1624⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7015 u104 104) u128 128),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3639⟩⟩,⟨⟨⟨Z176,Z3891,Z176,Z176⟩,⟨Z1115,Z5138,Z1115,Z1115⟩,⟨(R u101 Z2000 101),(R Z6571 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2950 57),(R Z7343 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 Z498 74),(R Z4300 u56 56),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5785 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2287 37),Z6783,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3213,(R (R (R Z7512 u18 18) u82 82) u94 94),Z3213,Z3213⟩⟩,⟨⟨Z673,Z4580,Z673,Z673⟩,⟨Z1503,Z6064,Z1503,Z1503⟩,⟨Z2606,Z6927,Z2606,Z2606⟩,⟨Z3452,(R Z7768 u128 128),Z3452,Z3452⟩⟩,⟨⟨Z807,(R Z4811 u8 8),Z807,Z807⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6346 u128 128),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2790,Z7070,Z2790,Z2790⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3776,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z827,(R (R (R Z4885 u8 8) u48 48) u56 56),Z827,Z827⟩,⟨(R Z1791 u39 39),(R (R Z6383 u18 18) u82 82),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2831 u39 39) u56 56),(R Z7110 u104 104),(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨Z293,(R (R Z4036 u8 8) u56 56),Z293,Z293⟩,⟨Z1180,Z5255,Z1180,Z1180⟩,⟨(R u108 (R u74 Z2159 74) 108),(R (R Z6625 u104 104) u128 128),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7401 u18 18) u82 82),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4400,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1369 27),Z5965,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2401,Z6826,Z2401,Z2401⟩,⟨Z3271,(R (R (R Z7544 u18 18) u82 82) u104 104),Z3271,Z3271⟩⟩,⟨⟨Z729,(R (R Z4657 u48 48) u56 56),Z729,Z729⟩,⟨Z1553,(R (R Z6115 u18 18) u82 82),Z1553,Z1553⟩,⟨(R u116 Z2680 116),(R (R Z6956 u18 18) u82 82),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3550⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3818,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u91 Z982 91),Z4997,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u108 Z1853 108),Z6459,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u116 Z2892 116),(R Z7147 u104 104),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R Z350 u69 69),Z4152,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1206,(R Z5493 u48 48),Z1206,Z1206⟩,⟨(R u108 Z2250 108),Z6728,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z3111 57),(R Z7442 u94 94),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u74 Z602 74),Z4476,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u27 Z1395 27),Z5994,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2433,Z6854,Z2433,Z2433⟩,⟨Z3343,(R Z7652 u104 104),Z3343,Z3343⟩⟩,⟨⟨Z758,(R Z4712 u56 56),Z758,Z758⟩,⟨(R u91 Z1592 91),Z6258,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2698 116),Z6996,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3862,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1070 85),Z5092,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1899 101),Z6534,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2935 121),(R (R Z7311 u18 18) u82 82),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z405 u104 104),Z4244,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1242,(R (R Z5734 u48 48) u56 56),Z1242,Z1242⟩,⟨(R u108 Z2268 108),Z6767,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3173,Z7481,Z3173,Z3173⟩⟩,⟨⟨Z644,(R Z4540 u56 56),Z644,Z644⟩,⟨(R u91 Z1427 91),Z6038,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2564 u18 18) u52 52),(R Z6893 u104 104),(R (R Z2564 u18 18) u52 52),(R (R Z2564 u18 18) u52 52)⟩,⟨Z3390,Z7736,Z3390,Z3390⟩⟩,⟨⟨Z778,(R (R Z4764 u8 8) u56 56),Z778,Z778⟩,⟨Z1640,(R Z6306 u94 94),Z1640,Z1640⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7034,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3645⟩⟩,⟨⟨⟨Z188,(R Z3988 u8 8),Z188,Z188⟩,⟨Z1137,Z5155,Z1137,Z1137⟩,⟨(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),Z6592,(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56)⟩,⟨(R u57 Z2954 57),Z7357,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 Z506 74),Z4316,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5829,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2316 101),Z6790,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3225,(R (R (R Z7519 u18 18) u82 82) u94 94),Z3225,Z3225⟩⟩,⟨⟨(R u46 Z680 46),Z4592,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨Z1507,(R Z6070 u104 104),Z1507,Z1507⟩,⟨(R Z2618 u52 52),(R (R Z6932 u18 18) u82 82),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3469,(R (R Z7775 u104 104) u128 128),Z3469,Z3469⟩⟩,⟨⟨Z811,(R Z4836 u8 8),Z811,Z811⟩,⟨Z1732,(R (R Z6356 u18 18) u82 82),Z1732,Z1732⟩,⟨Z2797,(R Z7074 u104 104),Z2797,Z2797⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3786,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z4898 u8 8) u56 56),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1814,(R (R Z6392 u18 18) u82 82),Z1814,Z1814⟩,⟨Z2840,(R Z7118 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R Z297 u69 69),(R Z4048 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1184,(R Z5295 u48 48),Z1184,Z1184⟩,⟨Z2188,Z6679,Z2188,Z2188⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7408 u18 18) u82 82),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z582,Z4416,Z582,Z582⟩,⟨(R u91 Z1379 91),Z5970,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2407 u39 39) u48 48),(R Z6834 u94 94),(R (R Z2407 u39 39) u48 48),(R (R Z2407 u39 39) u48 48)⟩,⟨(R (R Z3289 u48 48) u56 56),(R (R (R Z7560 u18 18) u82 82) u128 128),(R (R Z3289 u48 48) u56 56),(R (R Z3289 u48 48) u56 56)⟩⟩,⟨⟨Z735,(R Z4668 u48 48),Z735,Z735⟩,⟨(R u27 Z1560 27),(R Z6128 u94 94),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2685 116),Z6973,(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3568⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3824,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1006,(R (R Z5038 u48 48) u56 56),Z1006,Z1006⟩,⟨(R u116 Z1860 116),(R Z6464 u104 104),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2916 57),Z7164,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z382,Z4172,Z382,Z382⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z5568 u48 48) u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2255 108),Z6733,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3132 121),Z7450,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4492,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u27 Z1399 27),(R Z5999 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u57 Z2490 57),(R Z6861 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3359,(R Z7664 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z763,Z4724,Z763,Z763⟩,⟨Z1603,Z6282,Z1603,Z1603⟩,⟨(R u37 Z2706 37),(R Z7001 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5108 u48 48),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1938 101),Z6552,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2941 121),(R (R Z7318 u18 18) u82 82),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z429 u10 10),Z4268,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1246,(R Z5748 u56 56),Z1246,Z1246⟩,⟨(R u108 Z2273 108),(R Z6771 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3180,(R (R (R Z7501 u18 18) u82 82) u94 94),Z3180,Z3180⟩⟩,⟨⟨Z656,Z4556,Z656,Z656⟩,⟨Z1457,(R (R Z6045 u18 18) u82 82),Z1457,Z1457⟩,⟨(R u116 Z2570 116),(R Z6900 u128 128),(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3434,(R Z7743 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4777 u8 8) u48 48),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6314,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2760,Z7056,Z2760,Z2760⟩,Z3668⟩⟩,⟨⟨⟨Z192,(R Z4000 u8 8),Z192,Z192⟩,⟨Z1155,(R Z5176 u48 48),Z1155,Z1155⟩,⟨(R u57 Z2070 57),(R Z6598 u128 128),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2974 121),(R Z7362 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z510 74),Z4332,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1307,(R Z5845 u48 48),Z1307,Z1307⟩,⟨(R Z2325 u110 110),(R (R (R Z6795 u18 18) u82 82) u94 94),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3237,(R (R (R Z7523 u18 18) u82 82) u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u46 Z687 46),(R Z4608 u56 56),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1511,Z6082,Z1511,Z1511⟩,⟨(R u116 Z2626 116),Z6937,(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3477,(R Z7795 u128 128),Z3477,Z3477⟩⟩,⟨⟨Z815,(R (R Z4855 u8 8) u56 56),Z815,Z815⟩,⟨(R Z1737 u38 38),(R (R (R Z6360 u18 18) u82 82) u94 94),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2802,(R Z7081 u128 128),Z2802,Z2802⟩,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3752,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z820,(R (R Z4864 u8 8) u56 56),Z820,Z820⟩,⟨Z1762,(R (R Z6365 u18 18) u82 82),Z1762,Z1762⟩,⟨Z2817,(R (R (R Z7087 u18 18) u82 82) u104 104),Z2817,Z2817⟩⟩,⟨⟨Z247,(R Z4016 u8 8),Z247,Z247⟩,⟨Z1168,(R Z5189 u56 56),Z1168,Z1168⟩,⟨(R u46 Z2122 46),(R Z6618 u104 104),(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u121 Z2979 121),(R Z7375 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u27 Z529 27),(R Z4356 u56 56),(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u74 Z1349 74),(R Z5869 u56 56),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R u46 (R Z2351 u38 38) 46) u48 48),(R (R Z6803 u18 18) u82 82),(R (R u46 (R Z2351 u38 38) 46) u48 48),(R (R u46 (R Z2351 u38 38) 46) u48 48)⟩,⟨(R Z3258 u128 128),(R (R (R Z7531 u18 18) u82 82) u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u74 Z702 74),Z4628,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1519,Z6092,Z1519,Z1519⟩,⟨Z2646,(R Z6945 u128 128),Z2646,Z2646⟩,⟨Z3515,(R (R Z7816 u104 104) u128 128),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z954 27),Z4918,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1822,(R (R (R Z6398 u18 18) u82 82) u128 128),Z1822,Z1822⟩,⟨Z2854,Z7132,Z2854,Z2854⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R Z4096 u48 48),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u85 Z1190 85),(R (R Z5399 u48 48) u56 56),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2197 108),Z6716,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7426 u104 104),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4448,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u91 Z1384 91),(R (R Z5976 u18 18) u82 82),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2418,Z6843,Z2418,Z2418⟩,⟨Z3322,(R Z7640 u94 94),Z3322,Z3322⟩⟩,⟨⟨Z747,Z4684,Z747,Z747⟩,⟨(R u27 Z1571 27),Z6160,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2691 116),(R Z6981 u128 128),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3837,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1015 u18 18) u52 52),Z5061,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨(R u101 Z1890 101),Z6483,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2926 57),(R Z7296 u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z391,Z4196,Z391,Z391⟩,⟨Z1232,Z5644,Z1232,Z1232⟩,⟨(R u108 Z2260 108),Z6739,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3143 121),Z7459,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4512,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1404 27),Z6020,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u121 Z2529 121),Z6881,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3378,(R Z7688 u94 94),Z3378,Z3378⟩⟩,⟨⟨Z770,(R Z4755 u8 8),Z770,Z770⟩,⟨Z1620,(R (R Z6294 u18 18) u82 82),Z1620,Z1620⟩,⟨(R u101 Z2729 101),(R Z7011 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3633⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3883,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1109,Z5125,Z1109,Z1109⟩,⟨(R u101 Z1997 101),(R Z6566 u128 128),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2947 57),Z7338,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4288 u48 48),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1251,(R Z5773 u48 48),Z1251,Z1251⟩,⟨(R u46 (R u37 Z2281 37) 46),(R (R Z6779 u18 18) u82 82),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R (R Z3209 u94 94) u110 110),(R (R Z7509 u18 18) u82 82),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨(R Z669 u69 69),Z4572,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1496 u94 94),(R Z6058 u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2584,Z6922,Z2584,Z2584⟩,⟨Z3443,(R Z7762 u128 128),Z3443,Z3443⟩⟩,⟨⟨Z804,(R Z4802 u8 8),Z804,Z804⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6338,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7065,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3757,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z824,(R (R Z4879 u8 8) u56 56),Z824,Z824⟩,⟨(R Z1786 u39 39),(R (R (R Z6371 u18 18) u82 82) u104 104),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R Z2827 u39 39) u56 56),(R (R (R Z7094 u18 18) u82 82) u128 128),(R (R Z2827 u39 39) u56 56),(R (R Z2827 u39 39) u56 56)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4032 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1176 85),(R Z5240 u48 48),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z6622 u104 104),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7395,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4384,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1365 27),Z5954,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2382,Z6820,Z2382,Z2382⟩,⟨Z3263,(R (R (R Z7538 u18 18) u82 82) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z725,Z4648,Z725,Z725⟩,⟨Z1524,Z6106,Z1524,Z1524⟩,⟨(R u116 Z2677 116),(R (R Z6950 u18 18) u82 82),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3814,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z977 91),Z4986,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u116 Z1847 116),Z6456,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2858,Z7142,Z2858,Z2858⟩⟩,⟨⟨(R Z347 u69 69),Z4116,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1201,(R Z5469 u56 56),Z1201,Z1201⟩,⟨(R u108 Z2205 108),Z6722,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3105,(R Z7434 u94 94),Z3105,Z3105⟩⟩,⟨⟨Z596,Z4464,Z596,Z596⟩,⟨(R u91 Z1389 91),Z5990,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2430,(R Z6848 u104 104),Z2430,Z2430⟩,⟨Z3339,Z7647,Z3339,Z3339⟩⟩,⟨⟨Z754,Z4700,Z754,Z754⟩,⟨(R u91 Z1586 91),(R Z6249 u94 94),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2695 116),(R Z6990 u94 94),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3858,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u116 Z1034 116),Z5076,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1895 101),(R (R Z6501 u94 94) u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2932 121),(R (R Z7308 u18 18) u82 82),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z402 u104 104),Z4232,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1237,Z5699,Z1237,Z1237⟩,⟨(R u108 Z2265 108),Z6746,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3158,(R Z7466 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z640,(R Z4528 u48 48),Z640,Z640⟩,⟨(R u91 Z1424 91),(R Z6026 u128 128),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2558,(R Z6890 u94 94),Z2558,Z2558⟩,⟨Z3385,(R Z7703 u94 94),Z3385,Z3385⟩⟩,⟨⟨Z774,(R Z4759 u8 8),Z774,Z774⟩,⟨Z1625,Z6303,Z1625,Z1625⟩,⟨(R u101 Z2738 101),Z7028,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3641⟩⟩,⟨⟨⟨Z180,(R Z3976 u8 8),Z180,Z180⟩,⟨(R u85 Z1124 85),Z5139,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z2009 u104 104),(R Z6572 u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u57 Z2951 57),(R Z7351 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 Z499 74),Z4304,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5798 u48 48) u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2290 37),Z6784,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3219,(R (R (R Z7513 u18 18) u82 82) u94 94),Z3219,Z3219⟩⟩,⟨⟨Z674,Z4581,Z674,Z674⟩,⟨Z1504,Z6066,Z1504,Z1504⟩,⟨Z2613,Z6929,Z2613,Z2613⟩,⟨Z3460,(R Z7771 u104 104),Z3460,Z3460⟩⟩,⟨⟨Z808,(R Z4818 u8 8),Z808,Z808⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6353 u18 18) u82 82),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2792,(R Z7071 u94 94),Z2792,Z2792⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z828,(R (R Z4886 u8 8) u48 48),Z828,Z828⟩,⟨Z1799,(R (R Z6389 u18 18) u82 82),Z1799,Z1799⟩,⟨Z2834,Z7113,Z2834,Z2834⟩⟩,⟨⟨(R Z294 u69 69),(R Z4037 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1181,Z5256,Z1181,Z1181⟩,⟨(R u74 Z2163 74),(R (R Z6626 u104 104) u128 128),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7402 u18 18) u82 82),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z560,Z4404,Z560,Z560⟩,⟨(R u27 Z1374 27),Z5966,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R (R Z2403 u39 39) u48 48),Z6827,(R (R Z2403 u39 39) u48 48),(R (R Z2403 u39 39) u48 48)⟩,⟨Z3277,(R (R (R (R Z7545 u18 18) u82 82) u104 104) u128 128),Z3277,Z3277⟩⟩,⟨⟨Z731,(R (R Z4659 u48 48) u56 56),Z731,Z731⟩,⟨(R u27 Z1554 27),(R (R Z6116 u18 18) u82 82),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2681 116),(R (R Z6957 u18 18) u82 82),(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3820,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z985,Z5010,Z985,Z985⟩,⟨(R u116 Z1854 116),(R Z6461 u104 104),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2898 116),(R Z7149 u104 104),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R Z352 u69 69),Z4156,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1212,(R Z5503 u56 56),Z1212,Z1212⟩,⟨(R u108 Z2252 108),Z6729,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z3112 57),Z7444,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u74 Z603 74),Z4480,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u27 Z1396 27),Z5996,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2434,(R Z6855 u128 128),Z2434,Z2434⟩,⟨Z3351,Z7657,Z3351,Z3351⟩⟩,⟨⟨Z759,(R Z4716 u56 56),Z759,Z759⟩,⟨(R u91 Z1596 91),(R Z6261 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2699 116),Z6998,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1073 85),(R Z5095 u48 48),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1901 101),Z6536,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2936 121),(R (R (R Z7312 u18 18) u82 82) u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z406,Z4248,Z406,Z406⟩,⟨Z1243,(R Z5736 u48 48),Z1243,Z1243⟩,⟨(R u108 Z2269 108),(R Z6768 u94 94),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u46 Z3174 46),Z7486,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z647,Z4544,Z647,Z647⟩,⟨(R u91 Z1428 91),Z6040,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2565 u18 18) u52 52),Z6896,(R (R Z2565 u18 18) u52 52),(R (R Z2565 u18 18) u52 52)⟩,⟨Z3401,Z7738,Z3401,Z3401⟩⟩,⟨⟨Z780,(R Z4766 u8 8),Z780,Z780⟩,⟨Z1649,(R Z6308 u94 94),Z1649,Z1649⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7035 u128 128),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3661⟩⟩,⟨⟨⟨Z189,(R Z3992 u8 8),Z189,Z189⟩,⟨(R (R Z1147 u82 82) u94 94),(R Z5165 u48 48),(R (R Z1147 u82 82) u94 94),(R (R Z1147 u82 82) u94 94)⟩,⟨(R (R (R (R (R Z2035 u8 8) u38 38) u39 39) u48 48) u56 56),Z6594,(R (R (R (R (R Z2035 u8 8) u38 38) u39 39) u48 48) u56 56),(R (R (R (R (R Z2035 u8 8) u38 38) u39 39) u48 48) u56 56)⟩,⟨(R u57 Z2955 57),Z7359,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z507 74),Z4320,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5834 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2317 101),Z6791,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3227,(R (R (R Z7520 u18 18) u82 82) u94 94),Z3227,Z3227⟩⟩,⟨⟨(R u46 Z681 46),(R Z4596 u48 48),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1508,(R Z6071 u104 104),Z1508,Z1508⟩,⟨(R Z2619 u52 52),Z6934,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3470,Z7788,Z3470,Z3470⟩⟩,⟨⟨Z812,(R Z4838 u8 8),Z812,Z812⟩,⟨(R Z1733 u38 38),(R (R (R Z6357 u18 18) u82 82) u94 94),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2799,Z7077,Z2799,Z2799⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3787,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z936,(R (R Z4899 u8 8) u56 56),Z936,Z936⟩,⟨Z1815,(R (R Z6393 u18 18) u82 82),Z1815,Z1815⟩,⟨Z2841,(R Z7119 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R Z298 u69 69),Z4064,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1186 85),Z5327,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2191 u44 44),Z6682,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨Z3052,(R (R Z7409 u18 18) u82 82),Z3052,Z3052⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4428,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u91 Z1380 91),Z5972,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2408 u39 39),(R Z6836 u94 94),(R Z2408 u39 39),(R Z2408 u39 39)⟩,⟨(R (R Z3290 u48 48) u56 56),(R (R Z7564 u18 18) u82 82),(R (R Z3290 u48 48) u56 56),(R (R Z3290 u48 48) u56 56)⟩⟩,⟨⟨Z738,(R Z4671 u48 48),Z738,Z738⟩,⟨(R u27 Z1564 27),Z6130,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2686 116),(R Z6974 u104 104),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3570⟩⟩,⟨⟨⟨Z88,Z3825,Z88,Z88⟩,⟨(R (R Z1011 u18 18) u52 52),(R Z5039 u48 48),(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6473,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u57 Z2917 57),(R Z7166 u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z384,(R Z4173 u56 56),Z384,Z384⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5570 u48 48),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2256 108),(R (R Z6734 u18 18) u82 82),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3136 121),Z7451,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4496,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u27 Z1400 27),(R Z6000 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u57 Z2493 57),(R (R Z6862 u104 104) u128 128),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3372,Z7679,Z3372,Z3372⟩⟩,⟨⟨Z764,Z4728,Z764,Z764⟩,⟨Z1606,Z6286,Z1606,Z1606⟩,⟨(R u37 Z2708 37),Z7004,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3614⟩⟩,⟨⟨⟨Z139,Z3875,Z139,Z139⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5113,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1941 101),Z6558,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2942 121),(R (R (R Z7319 u18 18) u82 82) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4272,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1247,(R Z5749 u56 56),Z1247,Z1247⟩,⟨(R u108 Z2274 108),Z6774,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z7502 u18 18) u82 82),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z660,Z4560,Z660,Z660⟩,⟨(R Z1469 u21 21),(R (R Z6046 u18 18) u82 82),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2573,Z6917,Z2573,Z2573⟩,⟨Z3436,(R Z7745 u104 104),Z3436,Z3436⟩⟩,⟨⟨(R (R Z799 u8 8) u48 48),(R (R Z4780 u8 8) u56 56),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z6317 u104 104),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2762,(R Z7057 u94 94),Z2762,Z2762⟩,Z3670⟩⟩,⟨⟨⟨Z193,(R Z4004 u8 8),Z193,Z193⟩,⟨Z1156,(R Z5177 u48 48),Z1156,Z1156⟩,⟨(R u121 Z2093 121),(R Z6599 u128 128),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2975 121),Z7367,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z511 74),Z4336,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R Z1329 u18 18),(R (R Z5847 u48 48) u56 56),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u46 Z2335 46),(R (R Z6796 u18 18) u82 82),(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨Z3251,(R (R Z7526 u18 18) u82 82),Z3251,Z3251⟩⟩,⟨⟨(R u46 Z691 46),Z4612,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1514,Z6083,Z1514,Z1514⟩,⟨(R u116 Z2627 116),(R Z6938 u104 104),(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3479,(R Z7809 u104 104),Z3479,Z3479⟩⟩,⟨⟨Z816,(R Z4857 u8 8),Z816,Z816⟩,⟨Z1755,(R (R Z6361 u18 18) u82 82),Z1755,Z1755⟩,⟨Z2803,(R (R Z7083 u18 18) u82 82),Z2803,Z2803⟩,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3754,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z821,(R Z4866 u8 8),Z821,Z821⟩,⟨Z1763,(R (R Z6366 u18 18) u82 82),Z1763,Z1763⟩,⟨Z2819,(R (R Z7090 u18 18) u82 82),Z2819,Z2819⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4020 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1169 u21 21),Z5190,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u46 Z2134 46),(R Z6619 u104 104),(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u121 Z2980 121),(R (R Z7376 u104 104) u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4360,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1355 u82 82) u94 94),(R Z5870 u56 56),(R (R Z1355 u82 82) u94 94),(R (R Z1355 u82 82) u94 94)⟩,⟨(R (R u46 (R Z2353 u38 38) 46) u48 48),(R (R Z6804 u18 18) u82 82),(R (R u46 (R Z2353 u38 38) 46) u48 48),(R (R u46 (R Z2353 u38 38) 46) u48 48)⟩,⟨(R Z3259 u128 128),(R (R Z7534 u18 18) u82 82),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u74 Z708 74),(R Z4636 u56 56),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1520,Z6094,Z1520,Z1520⟩,⟨(R u116 Z2674 116),(R (R Z6947 u18 18) u82 82),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3538,(R (R Z7817 u104 104) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3805,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z967 91),Z4919,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1825,(R (R (R Z6399 u18 18) u82 82) u128 128),Z1825,Z1825⟩,⟨Z2855,Z7134,Z2855,Z2855⟩⟩,⟨⟨(R Z326 u39 39),Z4100,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1193,(R Z5401 u48 48),Z1193,Z1193⟩,⟨(R u108 Z2198 108),(R (R Z6717 u18 18) u82 82),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7429,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u74 Z592 74),Z4452,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1385 91),(R Z5985 u94 94),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2425,Z6845,Z2425,Z2425⟩,⟨Z3327,(R Z7641 u94 94),Z3327,Z3327⟩⟩,⟨⟨Z749,Z4688,Z749,Z749⟩,⟨(R u91 Z1580 91),(R Z6166 u128 128),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2692 116),(R Z6982 u94 94),(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3839,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u116 Z1022 116),(R Z5066 u48 48),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1891 101),Z6487,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2929 57),Z7297,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z393,Z4212,Z393,Z393⟩,⟨Z1234,Z5650,Z1234,Z1234⟩,⟨(R u108 Z2261 108),(R Z6740 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3144 121),(R Z7460 u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z618,Z4516,Z618,Z618⟩,⟨(R u91 Z1421 91),Z6022,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2537,(R Z6882 u128 128),Z2537,Z2537⟩,⟨Z3380,(R Z7695 u94 94),Z3380,Z3380⟩⟩,⟨⟨Z771,(R Z4756 u8 8),Z771,Z771⟩,⟨Z1621,(R (R Z6295 u18 18) u82 82),Z1621,Z1621⟩,⟨(R u101 Z2732 101),(R Z7013 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3635⟩⟩,⟨⟨⟨Z172,Z3884,Z172,Z172⟩,⟨Z1110,(R Z5131 u48 48),Z1110,Z1110⟩,⟨(R u101 Z1998 101),(R Z6569 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2948 57),Z7340,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z488 74),Z4292,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1252,(R Z5775 u56 56),Z1252,Z1252⟩,⟨(R u46 (R u37 Z2284 37) 46),Z6781,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R (R (R Z3210 u94 94) u110 110) u128 128),(R (R Z7510 u18 18) u82 82),(R (R (R Z3210 u94 94) u110 110) u128 128),(R (R (R Z3210 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4573 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1501,(R Z6060 u94 94),Z1501,Z1501⟩,⟨(R Z2592 u82 82),Z6923,(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3446,Z7766,Z3446,Z3446⟩⟩,⟨⟨Z805,(R Z4803 u8 8),Z805,Z805⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6340,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2778 u38 38),Z7066,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z825,(R (R Z4883 u8 8) u48 48),Z825,Z825⟩,⟨(R Z1787 u39 39),(R (R (R Z6372 u18 18) u82 82) u104 104),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2829 u39 39) u56 56),Z7108,(R (R Z2829 u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩⟩,⟨⟨Z287,(R (R Z4033 u8 8) u56 56),Z287,Z287⟩,⟨(R u85 Z1177 85),Z5242,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u108 Z2157 108),(R Z6623 u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7399 u18 18) u82 82),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4388,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1367 27),Z5955,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2395,(R Z6821 u104 104),Z2395,Z2395⟩,⟨Z3265,(R (R (R Z7541 u18 18) u82 82) u104 104),Z3265,Z3265⟩⟩,⟨⟨Z726,(R Z4652 u48 48),Z726,Z726⟩,⟨Z1525,(R (R Z6113 u18 18) u82 82),Z1525,Z1525⟩,⟨(R u116 Z2678 116),(R (R (R Z6951 u18 18) u82 82) u104 104),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3816,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z979 91),Z4989,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1848,Z6457,Z1848,Z1848⟩,⟨(R u116 Z2886 116),Z7143,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R Z348 u69 69),Z4120,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1202,(R Z5481 u48 48),Z1202,Z1202⟩,⟨Z2214,(R Z6723 u104 104),Z2214,Z2214⟩,⟨(R u57 Z3106 57),(R Z7435 u94 94),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u108 Z598 108),Z4468,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1393 91),Z5992,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2431,Z6851,Z2431,Z2431⟩,⟨Z3340,Z7649,Z3340,Z3340⟩⟩,⟨⟨Z755,Z4704,Z755,Z755⟩,⟨(R u91 Z1590 91),(R Z6250 u94 94),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2696 116),Z6992,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3859,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u116 Z1035 116),Z5085,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1896 101),(R Z6524 u94 94),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2933 121),(R (R (R Z7309 u18 18) u82 82) u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z403 u104 104),Z4236,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1238,(R Z5713 u56 56),Z1238,Z1238⟩,⟨(R u108 Z2266 108),(R Z6747 u128 128),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3160,(R (R Z7467 u104 104) u128 128),Z3160,Z3160⟩⟩,⟨⟨Z642,Z4532,Z642,Z642⟩,⟨(R u91 Z1425 91),Z6030,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2562 u52 52),Z6891,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3386,(R Z7724 u94 94),Z3386,Z3386⟩⟩,⟨⟨Z775,(R (R Z4761 u8 8) u48 48),Z775,Z775⟩,⟨Z1626,Z6304,Z1626,Z1626⟩,⟨(R u101 Z2740 101),Z7029,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3642⟩⟩,⟨⟨⟨Z184,(R Z3980 u8 8),Z184,Z184⟩,⟨(R u85 Z1125 85),Z5145,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R (R (R Z2032 u38 38) u39 39) u48 48) u56 56),Z6582,(R (R (R (R Z2032 u38 38) u39 39) u48 48) u56 56),(R (R (R (R Z2032 u38 38) u39 39) u48 48) u56 56)⟩,⟨(R u57 Z2952 57),Z7353,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z501 74),Z4308,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5819 u48 48) u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2291 37),(R Z6785 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3220,(R (R (R (R Z7514 u18 18) u82 82) u94 94) u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u46 Z675 46),Z4584,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨Z1505,Z6068,Z1505,Z1505⟩,⟨(R Z2615 u52 52),Z6930,(R Z2615 u52 52),(R Z2615 u52 52)⟩,⟨Z3463,(R Z7773 u104 104),Z3463,Z3463⟩⟩,⟨⟨Z809,(R (R Z4822 u8 8) u56 56),Z809,Z809⟩,⟨Z1712,(R (R Z6354 u18 18) u82 82),Z1712,Z1712⟩,⟨Z2794,Z7072,Z2794,Z2794⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3783,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z852 u18 18) u21 21),(R (R Z4887 u8 8) u48 48),(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨Z1812,(R (R Z6390 u18 18) u82 82),Z1812,Z1812⟩,⟨Z2837,Z7115,Z2837,Z2837⟩⟩,⟨⟨(R Z295 u69 69),(R Z4040 u8 8),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1182,(R Z5285 u48 48),Z1182,Z1182⟩,⟨Z2170,(R (R Z6628 u104 104) u128 128),Z2170,Z2170⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7403 u18 18) u82 82) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z565,(R Z4408 u56 56),Z565,Z565⟩,⟨(R u27 Z1377 27),Z5967,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2404 u39 39) u48 48),(R Z6829 u94 94),(R (R Z2404 u39 39) u48 48),(R (R Z2404 u39 39) u48 48)⟩,⟨(R (R Z3285 u48 48) u56 56),(R (R Z7558 u18 18) u82 82),(R (R Z3285 u48 48) u56 56),(R (R Z3285 u48 48) u56 56)⟩⟩,⟨⟨Z732,(R (R Z4660 u48 48) u56 56),Z732,Z732⟩,⟨(R u27 Z1558 27),Z6122,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2682 116),(R (R (R Z6958 u18 18) u82 82) u128 128),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3563⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3822,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z989,(R Z5017 u56 56),Z989,Z989⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z6462 u104 104),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z7150 u104 104),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z380,(R Z4164 u48 48),Z380,Z380⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5504 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2253 108),(R Z6730 u128 128),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z3116 57),(R Z7445 u104 104),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4484,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u27 Z1397 27),(R Z5997 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2468 108),(R Z6858 u104 104),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3352,Z7658,Z3352,Z3352⟩⟩,⟨⟨Z760,(R Z4717 u56 56),Z760,Z760⟩,⟨(R u91 Z1597 91),(R Z6262 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2700,Z6999,Z2700,Z2700⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1079 85),(R Z5098 u56 56),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6538 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u121 Z2939 121),(R (R Z7315 u18 18) u82 82),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4256,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1244,(R Z5737 u48 48),Z1244,Z1244⟩,⟨(R u108 Z2271 108),Z6769,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u46 Z3175 46),(R Z7487 u128 128),(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨Z648,Z4548,Z648,Z648⟩,⟨(R u91 Z1429 91),Z6042,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2567 u18 18) u52 52),Z6898,(R (R Z2567 u18 18) u52 52),(R (R Z2567 u18 18) u52 52)⟩,⟨Z3432,Z7739,Z3432,Z3432⟩⟩,⟨⟨Z783,(R Z4769 u8 8),Z783,Z783⟩,⟨(R Z1653 u94 94),Z6310,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2753,(R Z7036 u128 128),Z2753,Z2753⟩,Z3663⟩⟩,⟨⟨⟨Z190,(R Z3993 u8 8),Z190,Z190⟩,⟨Z1148,(R (R Z5174 u48 48) u56 56),Z1148,Z1148⟩,⟨(R (R (R (R Z2037 u8 8) u38 38) u48 48) u56 56),Z6596,(R (R (R (R Z2037 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2037 u8 8) u38 38) u48 48) u56 56)⟩,⟨(R u57 Z2956 57),Z7360,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u74 Z508 74),Z4324,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5839 u48 48) u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2320 101),(R Z6792 u128 128),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3233,(R (R (R (R Z7521 u18 18) u82 82) u94 94) u128 128),Z3233,Z3233⟩⟩,⟨⟨Z685,Z4600,Z685,Z685⟩,⟨Z1509,(R Z6072 u104 104),Z1509,Z1509⟩,⟨(R u116 Z2621 116),(R Z6935 u94 94),(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3472,Z7789,Z3472,Z3472⟩⟩,⟨⟨Z813,(R (R Z4845 u8 8) u56 56),Z813,Z813⟩,⟨(R Z1734 u38 38),(R (R (R Z6358 u18 18) u82 82) u94 94),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2800,Z7079,Z2800,Z2800⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3789,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z938 27),(R (R Z4900 u8 8) u56 56),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1817,(R (R Z6394 u18 18) u82 82),Z1817,Z1817⟩,⟨Z2843,(R Z7125 u94 94),Z2843,Z2843⟩⟩,⟨⟨Z300,Z4080,Z300,Z300⟩,⟨(R u85 Z1187 85),Z5347,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z2193 u44 44),Z6704,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R (R Z7410 u18 18) u82 82) u128 128),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4432,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1381 91),(R (R Z5973 u18 18) u82 82),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2409,(R Z6837 u94 94),Z2409,Z2409⟩,⟨Z3317,(R (R (R Z7565 u18 18) u82 82) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z739,(R Z4672 u48 48),Z739,Z739⟩,⟨(R u27 Z1565 27),(R Z6138 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2687 116),Z6977,(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1012 u18 18) u52 52),Z5048,(R (R Z1012 u18 18) u52 52),(R (R Z1012 u18 18) u52 52)⟩,⟨(R u37 Z1885 37),Z6474,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2918 57),Z7170,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z385,Z4180,Z385,Z385⟩,⟨Z1229,(R Z5591 u48 48),Z1229,Z1229⟩,⟨(R u108 Z2257 108),Z6736,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3137 121),(R Z7452 u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z608,(R Z4500 u56 56),Z608,Z608⟩,⟨(R u27 Z1401 27),Z6009,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u57 Z2497 57),Z6875,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3373,Z7680,Z3373,Z3373⟩⟩,⟨⟨Z765,Z4732,Z765,Z765⟩,⟨Z1615,Z6288,Z1615,Z1615⟩,⟨(R u37 Z2712 37),Z7006,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3615⟩⟩,⟨⟨⟨Z141,Z3876,Z141,Z141⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5120 u48 48),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R Z1957 u104 104) u110 110),Z6560,(R (R Z1957 u104 104) u110 110),(R (R Z1957 u104 104) u110 110)⟩,⟨(R u121 Z2944 121),Z7333,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4276,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1248,(R Z5769 u48 48),Z1248,Z1248⟩,⟨(R u108 Z2275 108),Z6776,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R Z7503 u18 18) u82 82),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4561 u48 48),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1470,(R (R Z6047 u18 18) u82 82),Z1470,Z1470⟩,⟨(R u116 Z2578 116),(R (R Z6918 u18 18) u82 82),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3437,(R Z7746 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R (R Z801 u8 8) u48 48),(R Z4789 u8 8),(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨(R Z1657 u128 128),(R Z6318 u104 104),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2771,Z7058,Z2771,Z2771⟩,Z3689⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4008 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1157,Z5180,Z1157,Z1157⟩,⟨(R u121 Z2102 121),(R Z6609 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2976 121),Z7368,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4340,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1330 u10 10),(R (R Z5848 u48 48) u56 56),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u46 Z2336 46),(R (R Z6797 u18 18) u82 82),(R u46 Z2336 46),(R u46 Z2336 46)⟩,⟨Z3252,(R (R Z7528 u18 18) u82 82),Z3252,Z3252⟩⟩,⟨⟨(R Z692 u10 10),Z4616,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1515,Z6084,Z1515,Z1515⟩,⟨(R u116 Z2630 116),Z6941,(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3508,(R Z7810 u104 104),Z3508,Z3508⟩⟩,⟨⟨Z817,(R Z4860 u8 8),Z817,Z817⟩,⟨Z1759,(R (R Z6362 u18 18) u82 82),Z1759,Z1759⟩,⟨Z2804,(R (R (R Z7084 u18 18) u82 82) u94 94),Z2804,Z2804⟩,Z3747⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38109 ok38109)
