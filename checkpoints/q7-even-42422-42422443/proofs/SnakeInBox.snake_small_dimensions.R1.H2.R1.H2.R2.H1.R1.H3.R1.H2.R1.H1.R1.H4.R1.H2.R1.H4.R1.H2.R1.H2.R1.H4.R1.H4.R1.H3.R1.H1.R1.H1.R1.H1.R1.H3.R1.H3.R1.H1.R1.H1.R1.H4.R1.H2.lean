import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s38685 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 8560136005003482988558) (lf 57349)) (node (lf 1384489) (lf 11677859886) (lf 1384489) (lf 1384489)) (node (lf 141300197728433) (lf 1134999473396514856) (lf 141300197728433) (lf 141300197728433)) (node (lf 1941613) (lf 936847139790258212) (lf 1941613) (lf 1941613))) (node (node (lf 9961448981879698046982) (lf 3277151) (lf 96767761055776) (lf 9961448981879698046982)) (node (lf 26941189316623) (lf 139653412798566) (lf 26941189316623) (lf 26941189316623)) (node (lf 130855844044942) (lf 109964048597056) (lf 130855844044942) (lf 130855844044942)) (node (lf 62129722499121) (lf 5903588682303826657288) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 32437673631771) (lf 10604339230) (lf 127557308317776) (lf 32437673631771)) (node (lf 516119) (lf 8486529178191163850776) (lf 516119) (lf 516119)) (node (lf 1567320846489043028) (lf 9150621013826612281444) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 1121531563521933496) (lf 846751503045066760) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 53328528793629) (lf 10201464856) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557187765) (lf 8486529180390187106332) (lf 106115557187765) (lf 106115557187765)) (node (lf 130307766132901) (lf 98415686696972) (lf 130307766132901) (lf 130307766132901)) (node (lf 70927023611969) (lf 130851279847436) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 872488965) (lf 3506485) (lf 87971265249306) (lf 872488965)) (node (lf 128104447402149) (lf 126456320278586) (lf 128104447402149) (lf 128104447402149)) (node (lf 14228750536) (lf 8265096202707324796972) (lf 14228750536) (lf 14228750536)) (node (lf 139104127393965) (lf 15839158380) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10403111059) (lf 3342697) (lf 936836689732173856) (lf 10403111059)) (node (lf 855780697969049742) (lf 9371648634557661675544) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5839167571) (lf 1008923977697722454) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 6936615357632695353352) (lf 2023651) (lf 2023651))) (node (node (lf 1286173) (lf 16912572540) (lf 936845485825196080) (lf 1286173)) (node (lf 9076653869361316282518) (lf 8486258964412544385052) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1843297) (lf 1112466082901360648) (lf 1843297) (lf 1843297)) (node (lf 17114816699) (lf 9445795890026731372552) (lf 17114816699) (lf 17114816699))) (node (node (lf 123708011454621) (lf 139648446742556) (lf 123708011454621) (lf 123708011454621)) (node (lf 139100905906333) (lf 954849989938020382) (lf 139100905906333) (lf 139100905906333)) (node (lf 131407277777063) (lf 12013649934) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304358969537) (lf 1044912086343991308) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 9740061028098481635332) (lf 3547567) (lf 10335535130) (lf 9740061028098481635332)) (node (lf 8560081976655523119240) (lf 15436677222) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1486246157188972554) (lf 9372080991117006307372) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 69826438324271) (lf 1112516663926652988) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 116560313417874) (lf 3482023) (lf 114360215797796) (lf 116560313417874)) (node (lf 11216124826914795126824) (lf 774702706307989528) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6376054867) (lf 9150548947436481200212) (lf 6376054867) (lf 6376054867)) (node (lf 8389566549) (lf 9445426594857286320136) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805813389) (lf 1008898684836642856) (lf 8707908152260916215888) (lf 10805813389)) (node (lf 12953526441) (lf 6862972507520915324956) (lf 12953526441) (lf 12953526441)) (node (lf 6510223393) (lf 936847137911209992) (lf 6510223393) (lf 6510223393)) (node (lf 141304224653501) (lf 6936669403027247153164) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 88255274414894044227608610) (lf 102265856147496) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523341871) (lf 7822284270745919422504) (lf 8523341871) (lf 8523341871)) (node (lf 66527500738601) (lf 846775146571595802) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178761) (lf 8707556835206096961550) (lf 3178761) (lf 3178761)))) (node (node (node (lf 122891) (lf 3260753) (lf 8707800036183045177370) (lf 122891)) (node (lf 97318390243469) (lf 138552827412566) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679501) (lf 1116991671688364084) (lf 1679501) (lf 1679501)) (node (lf 9372022478413690945710) (lf 135805658841182) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1253401) (lf 3391869) (lf 9445795905419894161444) (lf 1253401)) (node (lf 417827) (lf 9371810764144247308312) (lf 417827) (lf 417827)) (node (lf 1549291054145634328) (lf 1026938370301657174) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1040503) (lf 8707601867903835865096) (lf 1040503) (lf 1040503))) (node (node (lf 88521357615255) (lf 1008923970718318603) (lf 88521357615255) (lf 88521357615255)) (node (lf 1126004372998078618) (lf 1035937875927810076) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504007331) (lf 806229005090111500) (lf 15504007331) (lf 15504007331)) (node (lf 141304358887615) (lf 9445453618654073847820) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1026919682631049378) (lf 116559775957036) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 70922862567473) (lf 8486466136592473571368) (lf 70922862567473) (lf 70922862567473)) (node (lf 1117020816129425576) (lf 98417028874272) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3326223) (lf 738668410522861582) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 90119) (lf 3359023) (lf 8707800029585975410702) (lf 90119)) (node (lf 26940786647049) (lf 102266661453876) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197695649) (lf 9297969755648862617644) (lf 141300197695649) (lf 141300197695649)) (node (lf 68727060930661) (lf 1112518861339328548) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 81605370723245044522893318) (lf 3514795) (lf 127554087092256) (lf 81605370723245044522893318)) (node (lf 61027123585039) (lf 138555109113976) (lf 61027123585039) (lf 61027123585039)) (node (lf 184725470322766) (lf 963875880890449984) (lf 184725470322766) (lf 184725470322766)) (node (lf 70926083956785) (lf 6936606350433440595976) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 85232590957988797898440714) (lf 12483387450) (lf 15570108510) (lf 85232590957988797898440714)) (node (lf 1515687) (lf 1116976278525575192) (lf 1515687) (lf 1515687)) (node (lf 1567320846086340636) (lf 1135032458745348196) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 8389615723) (lf 8560226073697495678984) (lf 8389615723) (lf 8389615723))) (node (node (lf 53328528777241) (lf 92369446043676) (lf 53328528777241) (lf 53328528777241)) (node (lf 103916399665309) (lf 9371972895929856196636) (lf 103916399665309) (lf 103916399665309)) (node (lf 16443613413) (lf 1062947927746248716) (lf 16443613413) (lf 16443613413)) (node (lf 70926889525313) (lf 8560081960708442816524) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1006706695) (lf 3473719) (lf 8707583863400931000346) (lf 1006706695)) (node (lf 101716705222821) (lf 139650460008506) (lf 101716705222821) (lf 101716705222821)) (node (lf 179227241136206) (lf 9298113870836938735660) (lf 179227241136206) (lf 179227241136206)) (node (lf 1135037413930401964) (lf 16577839214) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 12147957907) (lf 3178861) (lf 9445669802431304302624) (lf 12147957907)) (node (lf 8781505959783715618958) (lf 711652311524687896) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 1144031966519083094) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 8707502788712033533960) (lf 2056403) (lf 2056403))) (node (node (lf 33537051025421) (lf 774704907143184412) (lf 1044931877553291312) (lf 33537051025421)) (node (lf 3825639449) (lf 9371702679952213475356) (lf 3825639449) (lf 3825639449)) (node (lf 6510338081) (lf 806232303356608520) (lf 6510338081) (lf 6510338081)) (node (lf 2072701) (lf 78074720927756) (lf 2072701) (lf 2072701))) (node (node (lf 8265006124671624773784) (lf 105563719991326) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9298023808194401632412) (lf 9371909846634584522782) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1108013067185963174) (lf 135799216259086) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 141304224555201) (lf 8707908114877520871436) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1188972293469052934) (lf 3260743) (lf 140747824168986) (lf 1188972293469052934)) (node (lf 1417261) (lf 17047289982) (lf 1417261) (lf 1417261)) (node (lf 1679499) (lf 9150539919346505515054) (lf 1679499) (lf 1679499)) (node (lf 110621361578709332567638062) (lf 1044949469739221043) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5838675991) (lf 3424627) (lf 130852890460196) (lf 5838675991)) (node (lf 97318524526761) (lf 6862972505321892069400) (lf 97318524526761) (lf 97318524526761)) (node (lf 16510541974) (lf 9150621005030519259220) (lf 16510541974) (lf 16510541974)) (node (lf 7852433461) (lf 6936696422425988169736) (lf 7852433461) (lf 7852433461))) (node (node (lf 846764701413228684) (lf 837764098019508268) (lf 9445795929609149972560) (lf 846764701413228684)) (node (lf 16711622825) (lf 9150368772665060474908) (lf 16711622825) (lf 16711622825)) (node (lf 15101198496) (lf 1044933528968298504) (lf 15101198496) (lf 15101198496)) (node (lf 1153060609606975676) (lf 8707556834106585333772) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 99517145063587) (lf 117659019165736) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953575583) (lf 1026930677478359080) (lf 12953575583) (lf 12953575583)) (node (lf 13282196222757368004648) (lf 1062947928685772826) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3293449) (lf 6493974567954688507918) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1269899) (lf 3211609) (lf 1071941381092261914) (lf 1269899)) (node (lf 130304007577741) (lf 15033303136) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376005711) (lf 109963645943866) (lf 6376005711) (lf 6376005711)) (node (lf 62129856946225) (lf 1112518865902731368) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2214797321) (lf 3539325) (lf 11811930160) (lf 2214797321)) (node (lf 1466531) (lf 109961364242456) (lf 1466531) (lf 1466531)) (node (lf 778331) (lf 1117010363386036310) (lf 778331) (lf 778331)) (node (lf 2089207) (lf 103363220307976) (lf 2089207) (lf 2089207))) (node (node (lf 105014166282383) (lf 1144052853146370172) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311931) (lf 8412670146501176623132) (lf 68723839311931) (lf 68723839311931)) (node (lf 64328745951333) (lf 1112477078286237708) (lf 64328745951333) (lf 64328745951333)) (node (lf 1153061709118619838) (lf 7674584201973245181964) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 6912548903) (lf 11543642156) (lf 6912548903) (lf 6912548903)) (node (lf 96718788228421268288241696) (lf 8486511172588747358248) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1117020815994978472) (lf 1044923082466983968) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3162395) (lf 103363622961166) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286739) (lf 3178801) (lf 1071934784022495246) (lf 286739)) (node (lf 57727112224777) (lf 126455917625396) (lf 57727112224777) (lf 57727112224777)) (node (lf 9445602264933595545760) (lf 9150449846254446313516) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13429788193594314408036) (lf 12617932860) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 927828394254614662) (lf 3408231) (lf 7674638256163890004000) (lf 927828394254614662)) (node (lf 11142328850567594819598) (lf 6198808653873847435288) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 123709085573321) (lf 9298167925027583557696) (lf 123709085573321) (lf 123709085573321)) (node (lf 958563) (lf 8707493781512778776584) (lf 958563) (lf 958563))) (node (node (lf 120409073885339) (lf 14362435670) (lf 129757942218856) (lf 120409073885339)) (node (lf 1466535) (lf 711654510547943452) (lf 1466535) (lf 1466535)) (node (lf 69825498701855) (lf 1144040757645934694) (lf 69825498701855) (lf 69825498701855)) (node (lf 8523833403) (lf 1044909887320735752) (lf 8523833403) (lf 8523833403))) (node (node (lf 10625756967207516209176) (lf 116558702215196) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557138605) (lf 1116978477548830748) (lf 106115557138605) (lf 106115557138605)) (node (lf 1892455) (lf 1071933685114978316) (lf 1892455) (lf 1892455)) (node (lf 70926084087873) (lf 8560136003903971360780) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 319495) (lf 3440955) (lf 6936714446720102334490) (lf 319495)) (node (lf 128105521160357) (lf 125357211287616) (lf 128105521160357) (lf 128105521160357)) (node (lf 15638077641) (lf 9150548925446248644652) (lf 15638077641) (lf 15638077641)) (node (lf 62129856929895) (lf 936845487502917680) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14295670931) (lf 3309933) (lf 1153009474127773728) (lf 14295670931)) (node (lf 62125695688749) (lf 8486258962213521129496) (lf 62125695688749) (lf 62125695688749)) (node (lf 696403) (lf 1117018065336205412) (lf 696403) (lf 696403)) (node (lf 1728691) (lf 84671522357256) (lf 1728691) (lf 1728691))) (node (node (lf 2214830093) (lf 963856091493089308) (lf 8781695110963702595632) (lf 2214830093)) (node (lf 8120705081) (lf 7822194192156302082076) (lf 8120705081) (lf 8120705081)) (node (lf 53332689952801) (lf 1112479277041090568) (lf 53332689952801) (lf 53332689952801)) (node (lf 8658067517) (lf 639588119208902668) (lf 8658067517) (lf 8658067517))) (node (node (lf 11208532131) (lf 123155906297886) (lf 11208532131) (lf 11208532131)) (node (lf 4362592315) (lf 9372080983420424912926) (lf 4362592315) (lf 4362592315)) (node (lf 62129454243941) (lf 1112518859862933518) (lf 62129454243941) (lf 62129454243941)) (node (lf 1157564759124213952) (lf 9445795892225754628108) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 110512261111943) (lf 3195211) (lf 8560081968405024210970) (lf 110512261111943)) (node (lf 33538393350157) (lf 14227996756) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925339) (lf 9298276001523035996206) (lf 1925339) (lf 1925339)) (node (lf 140203773452495) (lf 1071971072536854608) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10268893319) (lf 3408249) (lf 8781442902787499622436) (lf 10268893319)) (node (lf 864788446912544936) (lf 8264925054926368129048) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8120967255) (lf 1144030862041284692) (lf 8120967255) (lf 8120967255)) (node (lf 16712114357) (lf 8707583853505326350344) (lf 16712114357) (lf 16712114357))) (node (node (lf 18144022421519) (lf 963869285632622644) (lf 1153049056546455646) (lf 18144022421519)) (node (lf 94905178124558541550665754) (lf 8264979100320919928860) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1859683) (lf 1071955126732570632) (lf 1859683) (lf 1859683)) (node (lf 2089087) (lf 87970325725196) (lf 2089087) (lf 2089087))) (node (node (lf 125906229436579) (lf 11275206696) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325179) (lf 7896161319033439420456) (lf 17114325179) (lf 17114325179)) (node (lf 128108608659657) (lf 12013797408) (lf 128108608659657) (lf 128108608659657)) (node (lf 3244301) (lf 8560009904213916385294) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1206988891270258698) (lf 3195229) (lf 9445795899922336022554) (lf 1206988891270258698)) (node (lf 130304812884109) (lf 126459138850916) (lf 130304812884109) (lf 130304812884109)) (node (lf 909391) (lf 9298113878533520130106) (lf 909391) (lf 909391)) (node (lf 70926084202577) (lf 1153049056546578536) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10268893321) (lf 3441023) (lf 140749300564016) (lf 10268893321)) (node (lf 11363716797751741530148) (lf 9150539907251877609496) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14698569883) (lf 9372081014206750490710) (lf 14698569883) (lf 14698569883)) (node (lf 8121131113) (lf 129751499767816) (lf 8121131113) (lf 8121131113))) (node (node (lf 720663361889681550) (lf 95667712540696) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 33539064438813) (lf 8486466129995403804700) (lf 33539064438813) (lf 33539064438813)) (node (lf 13134568226422340206628) (lf 12013633548) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 70927023841401) (lf 8781388846397831544844) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 11342766215) (lf 98967723868206) (lf 11342766215) (lf 11342766215)) (node (lf 141300197744829) (lf 8486529186987256873000) (lf 141300197744829) (lf 141300197744829)) (node (lf 8255283307) (lf 1071944679626792992) (lf 8255283307) (lf 8255283307)) (node (lf 3440927) (lf 129751902421006) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335431) (lf 3326257) (lf 9445777878926756741134) (lf 1335431)) (node (lf 89464347826477860678582280) (lf 139650057355316) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14295867593) (lf 1026930677746794540) (lf 14295867593) (lf 14295867593)) (node (lf 13429788193594314358828) (lf 1466462) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1204243) (lf 3178857) (lf 8781442900588476366880) (lf 1204243)) (node (lf 131404458762415) (lf 8486204919017992585240) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912791199944) (lf 1144019866925006912) (lf 114912791199944) (lf 114912791199944)) (node (lf 2007267) (lf 5903597689503081414664) (lf 2007267) (lf 2007267))) (node (node (lf 8043492070650799079562) (lf 15436177510) (lf 140753327095916) (lf 8043492070650799079562)) (node (lf 2023615) (lf 7084306414808068325404) (lf 2023615) (lf 2023615)) (node (lf 105784551419033653416149022) (lf 1144050653250650224) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980599003) (lf 8707908112678497615880) (lf 16980599003) (lf 16980599003))) (node (node (lf 106113677910169) (lf 126454307012636) (lf 106113677910169) (lf 106113677910169)) (node (lf 139101174472877) (lf 9372062967922403770396) (lf 139101174472877) (lf 139101174472877)) (node (lf 7449927779) (lf 806229005224329230) (lf 7449927779) (lf 7449927779)) (node (lf 141304359002361) (lf 8560226075896518934540) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 10134610055) (lf 3408193) (lf 8781388854094412939290) (lf 10134610055)) (node (lf 128104984289417) (lf 138551351017536) (lf 128104984289417) (lf 128104984289417)) (node (lf 127557309112456) (lf 1116987273641852972) (lf 127557309112456) (lf 127557309112456)) (node (lf 62129856897071) (lf 1062946276330856496) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14295670941) (lf 3309935) (lf 8781713116566119088160) (lf 14295670941)) (node (lf 62125695672361) (lf 7822194189957278826520) (lf 62125695672361) (lf 62125695672361)) (node (lf 1761367) (lf 138551887888496) (lf 1761367) (lf 1761367)) (node (lf 8121131109) (lf 693629115714191368) (lf 8121131109) (lf 8121131109))) (node (node (lf 103914654638235) (lf 1134992877333479452) (lf 1044949469739335760) (lf 103914654638235)) (node (lf 12953526453) (lf 774704905331245084) (lf 12953526453) (lf 12953526453)) (node (lf 794657) (lf 1112485874110955528) (lf 794657) (lf 794657)) (node (lf 114852675792889672658419772) (lf 5903651734897633214476) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1351717) (lf 139648580960286) (lf 1351717) (lf 1351717)) (node (lf 4228341807) (lf 9297942731852075089960) (lf 4228341807) (lf 4228341807)) (node (lf 62129454243881) (lf 806234503587856410) (lf 62129454243881) (lf 62129454243881)) (node (lf 3318163) (lf 6493947546356924235790) (lf 3318163) (lf 3318163)))) (node (node (node (lf 109962438189190) (lf 3342667) (lf 8707709964190497603610) (lf 109962438189190)) (node (lf 59927477723173) (lf 123159664394326) (lf 59927477723173) (lf 59927477723173)) (node (lf 1712333) (lf 9297996781644673400884) (lf 1712333) (lf 1712333)) (node (lf 1144045712696983726) (lf 135805256138846) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10671546503) (lf 3539321) (lf 1044925280483524644) (lf 10671546503)) (node (lf 105564995961000) (lf 7896071238244798824472) (lf 105564995961000) (lf 105564995961000)) (node (lf 6510256153) (lf 8412724221582542372950) (lf 6510256153) (lf 6510256153)) (node (lf 16443547861) (lf 6936714436824497684488) (lf 16443547861) (lf 16443547861))) (node (node (lf 52228882915343) (lf 1008922874092453972) (lf 8781713156148537688168) (lf 52228882915343)) (node (lf 855787295844221082) (lf 9297996768450533867548) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15504023779) (lf 639588116323221516) (lf 15504023779) (lf 15504023779)) (node (lf 115457138711704186634747966) (lf 720652912501719052) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 125906229502117) (lf 95669054717996) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 9150539916047970631720) (lf 1581121) (lf 1581121)) (node (lf 128108608430249) (lf 1112492472791433248) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162383) (lf 90169483231246) (lf 3162383) (lf 3162383)))) (node (node (node (lf 112160656171146) (lf 3342685) (lf 7674584212968361459744) (lf 112160656171146)) (node (lf 1062952877965025420) (lf 139653278580836) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7449731087) (lf 1135009369001164858) (lf 7449731087) (lf 7449731087)) (node (lf 62129722695761) (lf 1153051258992459884) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12416393353) (lf 3211649) (lf 129754989428796) (lf 12416393353)) (node (lf 16443154597) (lf 9150548914451132366872) (lf 16443154597) (lf 16443154597)) (node (lf 8389402709) (lf 1135030259722092640) (lf 8389402709) (lf 8389402709)) (node (lf 141303956185273) (lf 792708307516522504) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 855771350710796430) (lf 116558433779736) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 68723839311925) (lf 1008892085954936860) (lf 68723839311925) (lf 68723839311925)) (node (lf 128108474425509) (lf 1112485874379390988) (lf 128108474425509) (lf 128108474425509)) (node (lf 70927023808609) (lf 114358605185036) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 11745419399) (lf 117659421818926) (lf 11745419399) (lf 11745419399)) (node (lf 106115557171377) (lf 9150620980841263448104) (lf 106115557171377) (lf 106115557171377)) (node (lf 16846266603) (lf 12013830180) (lf 16846266603) (lf 16846266603)) (node (lf 3244321) (lf 792711606051405838) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 90117) (lf 3326245) (lf 8781496933888400261134) (lf 90117)) (node (lf 22542605918217) (lf 136351119769646) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197728417) (lf 9372080988917983051816) (lf 141300197728417) (lf 141300197728417)) (node (lf 62129722712165) (lf 1112503468176310308) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 9961593097067773902854) (lf 3293535) (lf 103364830920736) (lf 9961593097067773902854)) (node (lf 34637904994319) (lf 16643981424) (lf 34637904994319) (lf 34637904994319)) (node (lf 1712209) (lf 1117002671636545600) (lf 1712209) (lf 1712209)) (node (lf 70926084153425) (lf 6051162634893771505672) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 50029859659795) (lf 11275427880) (lf 129756331606096) (lf 50029859659795)) (node (lf 93696104730989123072213014) (lf 1026904285441196056) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1567305452923551772) (lf 9298194966416557129828) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 1153058410315186360) (lf 8560136001704948105224) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 35736342749209) (lf 136349643374616) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557187741) (lf 1026906484464451612) (lf 106115557187741) (lf 106115557187741)) (node (lf 16443580645) (lf 135799082041356) (lf 16443580645) (lf 16443580645)) (node (lf 70926889590897) (lf 140746884644876) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 6936696432321592819738) (lf 2483101701)) (node (lf 97318121824393) (lf 12483166266) (lf 97318121824393) (lf 97318121824393)) (node (lf 15302492360) (lf 8486457131592242069548) (lf 15302492360) (lf 15302492360)) (node (lf 1135037413930598604) (lf 16577822828) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14161207443) (lf 3391851) (lf 8560226086891635212320) (lf 14161207443)) (node (lf 1071961176731410598) (lf 6862900447727854010392) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430150867) (lf 1035945575461994582) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 7674485120582419595272) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236557) (lf 17046790270) (lf 8560226095687728234544) (lf 18143888236557)) (node (lf 1515577) (lf 756690506821730332) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 806222407751811080) (lf 794719) (lf 794719)) (node (lf 16846250171) (lf 9445804897225986129928) (lf 16846250171) (lf 16846250171))) (node (node (lf 123708011454617) (lf 92369580261406) (lf 123708011454617) (lf 123708011454617)) (node (lf 7084401006900703232156) (lf 9298113863140357341214) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 131407143526567) (lf 16577052686) (lf 131407143526567) (lf 131407143526567)) (node (lf 141304358772929) (lf 1062926485121908748) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1188963496369373188) (lf 3162439) (lf 127553684439066) (lf 1188963496369373188)) (node (lf 8560118005452542083208) (lf 1638512) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1695949) (lf 9297996778346138517550) (lf 1695949) (lf 1695949)) (node (lf 69826438291503) (lf 114355518177331) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 116560313417880) (lf 3539313) (lf 11006623780) (lf 116560313417880)) (node (lf 11216124835161333678124) (lf 9150359763266782461976) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16510542034) (lf 1008922872280514644) (lf 16510542034) (lf 16510542034)) (node (lf 8389566517) (lf 6051252706886319079432) (lf 8389566517) (lf 8389566517))) (node (node (lf 12684894365) (lf 92368305782824) (lf 8781695128555888640080) (lf 12684894365)) (node (lf 12953526425) (lf 900815593455075356) (lf 12953526425) (lf 12953526425)) (node (lf 70925010214945) (lf 1112503466297262088) (lf 70925010214945) (lf 70925010214945)) (node (lf 139104664527037) (lf 7674539165976971395084) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88255274378863047984037892) (lf 105564391079976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341855) (lf 7896071247040891846696) (lf 8523341855) (lf 8523341855)) (node (lf 66528037642281) (lf 1112492472388780058) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211529) (lf 8781343811501069385742) (lf 3211529) (lf 3211529)))) (node (node (node (lf 221195) (lf 3293521) (lf 8781587012478017601562) (lf 221195)) (node (lf 130304007577765) (lf 139652339056726) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906480269) (lf 1144013269855240244) (lf 15906480269) (lf 15906480269)) (node (lf 62129856946281) (lf 140749501890654) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 18143619768329) (lf 3416479) (lf 9445804912619148918820) (lf 18143619768329)) (node (lf 417811) (lf 963880281621315608) (lf 417811) (lf 417811)) (node (lf 1549304248956272664) (lf 1035945569556414550) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 974951) (lf 8781388844198808289288) (lf 974951) (lf 974951))) (node (node (lf 88521357615247) (lf 117657073221718) (lf 88521357615247) (lf 88521357615247)) (node (lf 1548349) (lf 109961632677916) (lf 1548349) (lf 1548349)) (node (lf 15772442787) (lf 1112473779751305228) (lf 15772442787) (lf 15772442787)) (node (lf 140204578824383) (lf 90169349013516) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1026919682631073957) (lf 117659287601196) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 70922862534705) (lf 963862686750916648) (lf 70922862534705) (lf 70922862534705)) (node (lf 1049465172316979368) (lf 135800424218656) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3375385) (lf 8707601871202370748430) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 155655) (lf 3440943) (lf 9445669792535699652622) (lf 155655)) (node (lf 57727649128485) (lf 105565196386356) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197630113) (lf 7084387488397454164012) (lf 141300197630113) (lf 141300197630113)) (node (lf 62129722662957) (lf 1071955128611618852) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 96217938911367) (lf 3375461) (lf 129753110380576) (lf 96217938911367)) (node (lf 11142112670088899641358) (lf 139654620758136) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1513271053890756686) (lf 9150548936441364922432) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 111225898279995991999184944) (lf 7674476113383164837896) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 87421711769747) (lf 12886040640) (lf 15838576734) (lf 87421711769747)) (node (lf 1515671) (lf 7895918118056491204636) (lf 1515671) (lf 1515671)) (node (lf 1567320846488993820) (lf 9372063007504822370404) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 8389615707) (lf 8707800026287440527368) (lf 8389615707) (lf 8389615707))) (node (node (lf 10625756950164884652056) (lf 94568469331996) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100906021045) (lf 1035913683719208988) (lf 139100906021045) (lf 139100906021045)) (node (lf 15906676901) (lf 1112518859728715788) (lf 15906676901) (lf 15906676901)) (node (lf 70926621089889) (lf 8707655913298387664908) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 73735) (lf 3522871) (lf 8781370839695903424538) (lf 73735)) (node (lf 97318121808009) (lf 116561118134336) (lf 97318121808009) (lf 97318121808009)) (node (lf 179226167328774) (lf 9371900847131911159852) (lf 179226167328774) (lf 179226167328774)) (node (lf 9298226494919463764140) (lf 17181335680) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14295441555) (lf 3195245) (lf 1044923081460269088) (lf 14295441555)) (node (lf 1071961176664227982) (lf 9371657641756916432920) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698569875) (lf 1117015866312949856) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 8781289765007005958152) (lf 2056371) (lf 2056371))) (node (node (lf 1946378253) (lf 837755301926486044) (lf 1062946276331208752) (lf 1946378253)) (node (lf 8120639541) (lf 6420241642551826022428) (lf 8120639541) (lf 8120639541)) (node (lf 6510338129) (lf 1112477078017802248) (lf 6510338129) (lf 6510338129)) (node (lf 8389615725) (lf 6493893502061884063756) (lf 8389615725) (lf 8389615725))) (node (node (lf 1008911880453079196) (lf 13423067166) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9298010295745849426076) (lf 9298194927933650157598) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1108016365787996326) (lf 1112516660839645198) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 141303956119745) (lf 8781695091172493295628) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1188972293469052932) (lf 3293511) (lf 6936768489915630878746) (lf 1188972293469052932)) (node (lf 33538393350181) (lf 117661971955796) (lf 33538393350181) (lf 33538393350181)) (node (lf 1794255) (lf 963865985285799982) (lf 1794255) (lf 1794255)) (node (lf 110621361574202983892762670) (lf 1112516665268830288) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5838725143) (lf 3539315) (lf 7674638258362913259556) (lf 5838725143)) (node (lf 106114751783085) (lf 7084333434206809341976) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510272597) (lf 9298194957620464107604) (lf 6510272597) (lf 6510272597)) (node (lf 16980582645) (lf 7674566185375712411656) (lf 16980582645) (lf 16980582645))) (node (node (lf 1302559) (lf 94567329038380) (lf 9445804936808404729936) (lf 1302559)) (node (lf 16711622809) (lf 9297942725255005323292) (lf 16711622809) (lf 16711622809)) (node (lf 17181712544) (lf 1112516660436992008) (lf 17181712544) (lf 17181712544)) (node (lf 1153060609606910140) (lf 8781343810401557757964) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 125905424130211) (lf 123156577386536) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114341567) (lf 1035937876733116456) (lf 17114341567) (lf 17114341567)) (node (lf 13282196226605860044840) (lf 1071955127940530202) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3326217) (lf 6936696425724523053070) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1155085) (lf 3227993) (lf 8707908122574102265882) (lf 1155085)) (node (lf 103915460010125) (lf 136354475212896) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747535) (lf 1135017069743407162) (lf 7449747535) (lf 7449747535)) (node (lf 70926084202601) (lf 1071984266676387944) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 3825410057) (lf 3359103) (lf 127555160834096) (lf 3825410057)) (node (lf 1466515) (lf 1117002668952191000) (lf 1466515) (lf 1466515)) (node (lf 1007707) (lf 1135024762163953750) (lf 1007707) (lf 1007707)) (node (lf 2023655) (lf 114358336749576) (lf 2023655) (lf 2023655))) (node (node (lf 87421577519247) (lf 85772107743256) (lf 87421577519247) (lf 87421577519247)) (node (lf 33539064504365) (lf 9150539909450900865052) (lf 33539064504365) (lf 33539064504365)) (node (lf 59930430971941) (lf 806234502648332300) (lf 59930430971941) (lf 59930430971941)) (node (lf 1153061708850118846) (lf 738667311011233804) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 6912598055) (lf 136350985551916) (lf 6912598055) (lf 6912598055)) (node (lf 96718788228421268019740704) (lf 1008898683024703528) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1925227) (lf 1112516662047604768) (lf 1925227) (lf 1925227)) (node (lf 3195163) (lf 114358739402766) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 9518673074317735018500) (lf 3211569) (lf 1152999578523123726) (lf 9518673074317735018500)) (node (lf 57728186064937) (lf 12080513076) (lf 57728186064937) (lf 57728186064937)) (node (lf 9445602264933595480224) (lf 9298023798844391161900) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13429734148749317144620) (lf 16577429564) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 927837190347636870) (lf 3424615) (lf 792721501656055840) (lf 927837190347636870)) (node (lf 97318524477583) (lf 6420169582758764707864) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085556937) (lf 9371954901322555981888) (lf 123709085556937) (lf 123709085556937)) (node (lf 111830139851395718072385586) (lf 8781280757807751200776) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120407194820755) (lf 15033171979) (lf 130857453863016) (lf 120407194820755)) (node (lf 1466519) (lf 9371657643955939688476) (lf 1466519) (lf 1466519)) (node (lf 69825364451415) (lf 9298276032309361573990) (lf 69825364451415) (lf 69825364451415)) (node (lf 8255266875) (lf 1062924286098653192) (lf 8255266875) (lf 8255266875))) (node (node (lf 88521357631641) (lf 117658213859356) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115557138589) (lf 1134992876326748188) (lf 106115557138589) (lf 106115557138589)) (node (lf 7047274595) (lf 1112519959240359948) (lf 7047274595) (lf 7047274595)) (node (lf 116061638510497148659695712) (lf 8707709956493916209164) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 9597689991) (lf 3522875) (lf 7674584209669826576410) (lf 9597689991)) (node (lf 128104447385737) (lf 126456722931776) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027399305) (lf 9298122878036193493036) (lf 14027399305) (lf 14027399305)) (node (lf 69826572574827) (lf 1112503468981616688) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12147990681) (lf 3342701) (lf 8707908125872637149216) (lf 12147990681)) (node (lf 62125695688745) (lf 756688307798474776) (lf 62125695688745) (lf 62125695688745)) (node (lf 958549) (lf 126457259884646) (lf 958549) (lf 958549)) (node (lf 9224480056518695862450) (lf 6493947543058389352456) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 4093911069) (lf 1008892087766876188) (lf 8781713125362212110384) (lf 4093911069)) (node (lf 3825541145) (lf 8264916049926136627228) (lf 3825541145) (lf 3825541145)) (node (lf 70925010329633) (lf 12013600776) (lf 70925010329633) (lf 70925010329633)) (node (lf 8389566573) (lf 8559928838321111941132) (lf 8389566573) (lf 8389566573))) (node (node (lf 15235063971) (lf 10604118046) (lf 15235063971) (lf 15235063971)) (node (lf 4362592303) (lf 7822194198753371848744) (lf 4362592303) (lf 4362592303)) (node (lf 66527500755045) (lf 1071955127135223822) (lf 66527500755045) (lf 66527500755045)) (node (lf 1157564758855778496) (lf 9445804899425009385484) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 110512261243017) (lf 3244363) (lf 8707655920994969059354) (lf 110512261243017)) (node (lf 59927477755949) (lf 136353669906516) (lf 59927477755949) (lf 59927477755949)) (node (lf 1794187) (lf 9372080992216517935150) (lf 1794187) (lf 1794187)) (node (lf 140203773452463) (lf 1112519963803762768) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429659287) (lf 3424633) (lf 8707709969688055742500) (lf 14429659287)) (node (lf 864788446912544936) (lf 9150368770466037219352) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6510272537) (lf 9298276022413756923988) (lf 6510272537) (lf 6510272537)) (node (lf 16980549861) (lf 9445453616455050592264) (lf 16980549861) (lf 16980549861))) (node (node (lf 34636831121423) (lf 954865384912748602) (lf 1071986461069115486) (lf 34636831121423)) (node (lf 11585104751532957909018) (lf 8412553052910864777244) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6913040483) (lf 1112519958971924488) (lf 6913040483) (lf 6913040483)) (node (lf 70927023824991) (lf 6493974566855176880140) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 99517413531813) (lf 136350717116456) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819226783) (lf 8265096200508301541416) (lf 12819226783) (lf 12819226783)) (node (lf 128108608659625) (lf 10738393120) (lf 128108608659625) (lf 128108608659625)) (node (lf 3260685) (lf 8707583856803861233678) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9887652997285959254020) (lf 3244381) (lf 90170691190816) (lf 9887652997285959254020)) (node (lf 846773498580074636) (lf 15301738596) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 647183) (lf 8486529196882861523002) (lf 647183) (lf 647183)) (node (lf 70926084202545) (lf 1153057309863182440) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 88520954929289) (lf 3473791) (lf 114361826410556) (lf 88520954929289)) (node (lf 12685090997) (lf 8265105198911463276568) (lf 12685090997) (lf 12685090997)) (node (lf 16846119067) (lf 1026943867859796064) (lf 16846119067) (lf 16846119067)) (node (lf 8658034793) (lf 130851011411976) (lf 8658034793) (lf 8658034793))) (node (node (lf 855771900802187414) (lf 98966247473176) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 68723570860077) (lf 963856089681149980) (lf 68723570860077) (lf 68723570860077)) (node (lf 13134604255219359170596) (lf 16577036300) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 70927023841393) (lf 9445471633052583362572) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 15503532199) (lf 102266258800686) (lf 15503532199) (lf 15503532199)) (node (lf 106115691323553) (lf 1026913081534218280) (lf 106115691323553) (lf 106115691323553)) (node (lf 13355992209000642732130) (lf 1071955128343183392) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3490079) (lf 130851414065166) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204363) (lf 3375413) (lf 8781713106670514438158) (lf 1204363)) (node (lf 89464347826477860678565896) (lf 105565599039546) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 15369609417) (lf 109962706419756) (lf 15369609417) (lf 15369609417)) (node (lf 130307900350637) (lf 2023518) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1237139) (lf 3211625) (lf 8560136014899087638560) (lf 1237139)) (node (lf 131403519221903) (lf 702645112269930520) (lf 131403519221903) (lf 131403519221903)) (node (lf 123159329751244) (lf 9298276011418640646208) (lf 123159329751244) (lf 123159329751244)) (node (lf 2007251) (lf 6051171642093026263048) (lf 2007251) (lf 2007251))) (node (node (lf 8043618172539944263818) (lf 917515) (lf 140753461313646) (lf 8043618172539944263818)) (node (lf 1368215) (lf 900812294920142876) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424664186910) (lf 1144052852273938544) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 16980598971) (lf 8781695088973470040072) (lf 16980598971) (lf 16980598971))) (node (node (lf 123705863954585) (lf 10469900316) (lf 123705863954585) (lf 123705863954585)) (node (lf 139101174472861) (lf 9372080982320913285148) (lf 139101174472861) (lf 139101174472861)) (node (lf 7449927719) (lf 806232303759261710) (lf 7449927719) (lf 7449927719)) (node (lf 141304359002337) (lf 8707800028486463782924) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 96767358402586) (lf 11208351879)) (node (lf 128105521160329) (lf 139650862661696) (lf 128105521160329) (lf 128105521160329)) (node (lf 745551) (lf 1135001672419770412) (lf 745551) (lf 745551)) (node (lf 69826572574767) (lf 1062947930162167856) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 98966516727954) (lf 3375473) (lf 9445804910420125663264) (lf 98966516727954)) (node (lf 62126769446957) (lf 7895981166252251250712) (lf 62126769446957) (lf 62126769446957)) (node (lf 712787) (lf 139651399532656) (lf 712787) (lf 712787)) (node (lf 8121131093) (lf 8559982879317617229832) (lf 8121131093) (lf 8121131093))) (node (node (lf 10537361549) (lf 774711504212951080) (lf 1062963868517253200) (lf 10537361549)) (node (lf 12416622761) (lf 9150359765465805717532) (lf 12416622761) (lf 12416622761)) (node (lf 8657838161) (lf 846751500763291656) (lf 8657838161) (lf 8657838161)) (node (lf 141304224768237) (lf 6051225687487578062860) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 55528357437477) (lf 94569274638376) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228341791) (lf 810740299420041256) (lf 4228341791) (lf 4228341791)) (node (lf 66527500754985) (lf 12013748250) (lf 66527500754985) (lf 66527500754985)) (node (lf 3514795) (lf 6936669404126758780942) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900812294652502150) (lf 3178833) (lf 8781496940485470027802) (lf 900812294652502150)) (node (lf 59926403915789) (lf 126458199326806) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906513101) (lf 9298023803242437673012) (lf 15906513101) (lf 15906513101)) (node (lf 1076488969238724782) (lf 129754385449054) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14429708439) (lf 3187075) (lf 1062939679261442084) (lf 14429708439)) (node (lf 105564995944616) (lf 8265006119719660945432) (lf 105564995944616) (lf 105564995944616)) (node (lf 8120868889) (lf 8486511197877514797142) (lf 8120868889) (lf 8120868889)) (node (lf 16443547829) (lf 7674584199774221926408) (lf 16443547829) (lf 16443547829))) (node (node (lf 52231030431759) (lf 116557561593940) (lf 9445795942803289505896) (lf 52231030431759)) (node (lf 1126004373065261234) (lf 9371783744745506291740) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15772459235) (lf 806222408020246540) (lf 15772459235) (lf 15772459235)) (node (lf 115457138711704186634616894) (lf 8560009903114404757516) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 810742502202319010) (lf 98967589650476) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 35738356260897) (lf 9298113868637915480104) (lf 35738356260897) (lf 35738356260897)) (node (lf 136904835899593) (lf 936836688792412192) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211535) (lf 6493992582353198022670) (lf 3211535) (lf 3211535)))) (node (node (node (lf 112161729912970) (lf 3162463) (lf 738678306127511584) (lf 112161729912970)) (node (lf 1062952877763625100) (lf 15435956326) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040730831) (lf 9298276008120105762874) (lf 16040730831) (lf 16040730831)) (node (lf 62129722695729) (lf 1153052358504087662) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 101715631349897) (lf 3309953) (lf 130854501072956) (lf 101715631349897)) (node (lf 9002857885867424759972) (lf 1008889886931681304) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510256157) (lf 1144037459111051360) (lf 6510256157) (lf 6510256157)) (node (lf 1153058410315284712) (lf 8560081958509419560968) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1318945) (lf 117657945423896) (lf 1318945) (lf 1318945)) (node (lf 68723839311917) (lf 9150593952646429409308) (lf 68723839311917) (lf 68723839311917)) (node (lf 15906676963) (lf 1112492471449255948) (lf 15906676963) (lf 15906676963)) (node (lf 70927023808577) (lf 9396011020) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 15503581351) (lf 123156980039726) (lf 15503581351) (lf 15503581351)) (node (lf 106115557171361) (lf 9298194933431208296488) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040943843) (lf 16577232932) (lf 16040943843) (lf 16040943843)) (node (lf 3277089) (lf 8560081961807954444302) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 155653) (lf 3375401) (lf 936826794127523854) (lf 155653)) (node (lf 26940786663433) (lf 138550143057966) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115288670369) (lf 6862999537914772619308) (lf 106115288670369) (lf 106115288670369)) (node (lf 68727060930667) (lf 98417297309732) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9961593105863866925062) (lf 3318163) (lf 114359947362336) (lf 9961593105863866925062)) (node (lf 61026184060943) (lf 16912449648) (lf 61026184060943) (lf 61026184060943)) (node (lf 1513271053890756686) (lf 1144024269400817728) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084153393) (lf 76974940848136) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 85232590831888008332066826) (lf 11543863340) (lf 130855843250256) (lf 85232590831888008332066826)) (node (lf 1515699) (lf 1035911484695953432) (lf 1515699) (lf 1515699)) (node (lf 12839492374438240485404) (lf 9371981942711529554020) (lf 12839492374438240485404) (lf 12839492374438240485404)) (node (lf 2056315) (lf 8781496930589865377800) (lf 2056315) (lf 2056315))) (node (node (lf 53328528793625) (lf 138548666662936) (lf 53328528793625) (lf 53328528793625)) (node (lf 139101174472891) (lf 9150611967044938924060) (lf 139101174472891) (lf 139101174472891)) (node (lf 134705812644005) (lf 1044933529236733964) (lf 134705812644005) (lf 134705812644005)) (node (lf 70926889590849) (lf 7674638245168773726220) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 2483134469) (lf 3408183) (lf 7674566195271317061658) (lf 2483134469)) (node (lf 128104984289447) (lf 136351925076026) (lf 128104984289447) (lf 128104984289447)) (node (lf 15302557896) (lf 954857686519414828) (lf 15302557896) (lf 15302557896)) (node (lf 1135037413930598572) (lf 15972810803) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14161240211) (lf 3441003) (lf 8707800039481580060704) (lf 14161240211)) (node (lf 1071953480082833550) (lf 7084261376612771282968) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14698586323) (lf 117661166862422) (lf 14698586323) (lf 14698586323)) (node (lf 2023603) (lf 639585920185647112) (lf 2023603) (lf 2023603))) (node (node (lf 33537319477275) (lf 83572212760600) (lf 8707800048277673082928) (lf 33537319477275)) (node (lf 4362543157) (lf 9150341751067296202780) (lf 4362543157) (lf 4362543157)) (node (lf 6510338129) (lf 1112467182413004808) (lf 6510338129) (lf 6510338129)) (node (lf 16846119099) (lf 5903597691702104670220) (lf 16846119099) (lf 16846119099))) (node (node (lf 864779649745649816) (lf 94568603549726) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9298023808194401697964) (lf 8486466131094915432478) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1108016365787996386) (lf 1112485874513608718) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 141304224751841) (lf 1071933684510867468) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1188972292462395396) (lf 3211591) (lf 129752707727386) (lf 1188972292462395396)) (node (lf 8560118009301034123400) (lf 16644636792) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1794253) (lf 900825490267832366) (lf 1794253) (lf 1794253)) (node (lf 110621361578709332567834702) (lf 114361222545488) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1237015) (lf 3359091) (lf 127554355527716) (lf 1237015)) (node (lf 11216124835161333678120) (lf 9297933715856727310360) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 135254360342678) (lf 9150593983432754987092) (lf 135254360342678) (lf 135254360342678)) (node (lf 7852564565) (lf 87970057289736) (lf 7852564565) (lf 7852564565))) (node (node (lf 103914654638221) (lf 1116985075893731368) (lf 9445777915210640457808) (lf 103914654638221)) (node (lf 16711688377) (lf 8412499009715336232988) (lf 16711688377) (lf 16711688377)) (node (lf 141302345375905) (lf 98415418261512) (lf 141302345375905) (lf 141302345375905)) (node (lf 1153060609606975724) (lf 693631314737446924) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 88255274414894044227608580) (lf 13423149096) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953575611) (lf 9150449844055423057960) (lf 12953575611) (lf 12953575611)) (node (lf 13282196226605860044900) (lf 98416626221082) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227913) (lf 6051252710184853962766) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1155211) (lf 3342673) (lf 1044919782925385754) (lf 1155211)) (node (lf 103915728511117) (lf 125359358771296) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 9298023806540972556346) (lf 1695823) (lf 1695823)) (node (lf 70926084202605) (lf 1062977062656868403) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1677910025) (lf 3441021) (lf 103365904662576) (lf 1677910025)) (node (lf 1482931) (lf 1008916277895102488) (lf 1482931) (lf 1482931)) (node (lf 1549304248956256280) (lf 9150621006130030886998) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 974935) (lf 9445471630853560107016) (lf 974935) (lf 974935))) (node (node (lf 105014166282395) (lf 1135030260728823904) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738222026805) (lf 1117002669220626460) (lf 35738222026805) (lf 35738222026805)) (node (lf 1053968771944571042) (lf 720652909616037900) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 1153061709118619886) (lf 6493992581253686394892) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 1368103) (lf 123156845821996) (lf 1368103) (lf 1368103)) (node (lf 70922862469153) (lf 9150548923247225389096) (lf 70922862469153) (lf 70922862469153)) (node (lf 9150634525732254580904) (lf 1044923081459916832) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3408153) (lf 8781388847497343172622) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 286727) (lf 3457327) (lf 1044913185855619086) (lf 286727)) (node (lf 31338833158153) (lf 123157382692916) (lf 31338833158153) (lf 31338833158153)) (node (lf 7121298999747529801888) (lf 7822257251347178405932) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 68727060930605) (lf 12013928496) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113811198828687) (lf 3391845) (lf 130852622024736) (lf 113811198828687)) (node (lf 11142328850567662002214) (lf 139654889193596) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1513271053890756686) (lf 1008911877164236864) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 111225898279995991730552880) (lf 630578720930889736) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 102815008792731) (lf 1638539) (lf 15972810846) (lf 102815008792731)) (node (lf 2023609) (lf 8264852999531353325596) (lf 2023609) (lf 2023609)) (node (lf 69825498701911) (lf 1117019159479058534) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389615675) (lf 8781587002582412951560) (lf 8389615675) (lf 8389615675))) (node (node (lf 87046201075363972919820312) (lf 95667980976156) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 103916399599773) (lf 9150620974244193681436) (lf 103916399599773) (lf 103916399599773)) (node (lf 16443547813) (lf 1071933684510515212) (lf 16443547813) (lf 16443547813)) (node (lf 70926621089857) (lf 8781442889593360089100) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 122887) (lf 3359035) (lf 90170288537626) (lf 122887)) (node (lf 128104984289445) (lf 117660629778496) (lf 128104984289445) (lf 128104984289445)) (node (lf 179227241070598) (lf 8265105209906579554348) (lf 179227241070598) (lf 179227241070598)) (node (lf 1135037413527748780) (lf 17181892736) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12147990675) (lf 3244397) (lf 1062937480238186528) (lf 12147990675)) (node (lf 1450033) (lf 6346436649659320827928) (lf 1450033) (lf 1450033)) (node (lf 981902380739747986) (lf 1035953272043389028) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1859795) (lf 9445372551661757775880) (lf 1859795) (lf 1859795))) (node (node (lf 4093878299) (lf 109961632899100) (lf 1071953475720167472) (lf 4093878299)) (node (lf 4362543145) (lf 6862963500321660567580) (lf 4362543145) (lf 4362543145)) (node (lf 8657838175) (lf 738665109102297096) (lf 8657838175) (lf 8657838175)) (node (lf 8658067565) (lf 6936615359831718608908) (lf 8658067565) (lf 8658067565))) (node (node (lf 1008911880453079192) (lf 116558836432926) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9298023808193998979228) (lf 1116979577060458526) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1108016365720846502) (lf 1062947927880466446) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1157564759124410592) (lf 9445777877827245113356) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 92919001325703) (lf 3342663) (lf 7674638252865355120666) (lf 92919001325703)) (node (lf 26941055082509) (lf 123159530176596) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925327) (lf 9150593962542034059310) (lf 1925327) (lf 1925327)) (node (lf 131407411994799) (lf 1062963873282097232) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10268893331) (lf 3252619) (lf 792723700679311396) (lf 10268893331)) (node (lf 106114751783081) (lf 7822203197156533583896) (lf 106114751783081) (lf 106114751783081)) (node (lf 8120885333) (lf 1117009263874408532) (lf 8120885333) (lf 8120885333)) (node (lf 16712114405) (lf 720650713478463496) (lf 16712114405) (lf 16712114405))) (node (node (lf 18144022454287) (lf 1135001673426501676) (lf 1062977062656868446) (lf 18144022454287)) (node (lf 9150449853405299277976) (lf 900822190524940316) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140752589553824) (lf 1062947927477813256) (lf 140752589553824) (lf 140752589553824)) (node (lf 1139548161054703804) (lf 9445426597056309575692) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 99517413499043) (lf 125355600674856) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819325103) (lf 109962437984296) (lf 12819325103) (lf 12819325103)) (node (lf 13282196226605860028456) (lf 806234503990509600) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3178765) (lf 7674566188674247294990) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1206980094170578948) (lf 3277145) (lf 8781695098869074690074) (lf 1206980094170578948)) (node (lf 130304812884133) (lf 138553498501216) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465167) (lf 954865383100809274) (lf 5436465167) (lf 5436465167)) (node (lf 62129856913489) (lf 1112519965414375528) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10330428900450345598984) (lf 3383707) (lf 129754184122416) (lf 10330428900450345598984)) (node (lf 93091568025198314593337380) (lf 7896161310237346398232) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 745499) (lf 1144031961552912470) (lf 745499) (lf 745499)) (node (lf 2023639) (lf 9127575560) (lf 2023639) (lf 2023639))) (node (node (lf 105014032031887) (lf 86871619387416) (lf 105014032031887) (lf 105014032031887)) (node (lf 33539064504349) (lf 9298113862040845713436) (lf 33539064504349) (lf 33539064504349)) (node (lf 13134604257418583777378) (lf 1112479277309526028) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 1148555360443678910) (lf 8560027917512914272268) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 11342766243) (lf 138550008840236) (lf 11342766243) (lf 11342766243)) (node (lf 106115691421873) (lf 9150593959243499175976) (lf 106115691421873) (lf 106115691421873)) (node (lf 7449976939) (lf 1062947929088426016) (lf 7449976939) (lf 7449976939)) (node (lf 3277083) (lf 9530228750) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1138823) (lf 3244337) (lf 8707908115977032499214) (lf 1138823)) (node (lf 57727649128457) (lf 136351522422836) (lf 57727649128457) (lf 57727649128457)) (node (lf 9445602264933327044768) (lf 9371810775139363586092) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13429788193594314407980) (lf 13960110160) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 927837191354310794) (lf 3457383) (lf 8560081971703559094304) (lf 927837191354310794)) (node (lf 131403519221927) (lf 7084252369413516525592) (lf 131403519221927) (lf 131403519221927)) (node (lf 1008921229322191048) (lf 9150620994035402981440) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023669) (lf 9445363544462503018504) (lf 2023669) (lf 2023669))) (node (node (lf 120409073901723) (lf 15033524320) (lf 140753058660456) (lf 120409073901723)) (node (lf 1564839) (lf 6346436651858344083484) (lf 1564839) (lf 1564839)) (node (lf 69825364418591) (lf 9372081023002843512934) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114833147) (lf 1071931485487611912) (lf 17114833147) (lf 17114833147))) (node (node (lf 106113677910173) (lf 123155772080156) (lf 106113677910173) (lf 106113677910173)) (node (lf 139101174472885) (lf 1144000075715706908) (lf 139101174472885) (lf 139101174472885)) (node (lf 7449944167) (lf 1153057303689166860) (lf 7449944167) (lf 7449944167)) (node (lf 116061638510497148122693696) (lf 8781496932788888633356) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 738675007592628250) (lf 10134560903)) (node (lf 101716705222793) (lf 12885819456) (lf 101716705222793) (lf 101716705222793)) (node (lf 15638012041) (lf 1008900882047959084) (lf 15638012041) (lf 15638012041)) (node (lf 62129856929839) (lf 135801497960496) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14295474329) (lf 3211631) (lf 8781695102167609573408) (lf 14295474329)) (node (lf 62126769446959) (lf 9150341748868272947224) (lf 62126769446959) (lf 62126769446959)) (node (lf 1745107) (lf 1117019164847833190) (lf 1745107) (lf 1745107)) (node (lf 2007157) (lf 6936669400828223897608) (lf 2007157) (lf 2007157))) (node (node (lf 4093878285) (lf 85771236016156) (lf 8707908141265799938108) (lf 4093878285)) (node (lf 8120639529) (lf 8412490002516081475612) (lf 8120639529) (lf 8120639529)) (node (lf 794705) (lf 16577003528) (lf 794705) (lf 794705)) (node (lf 8389566525) (lf 8707502790911056789516) (lf 8389566525) (lf 8389566525))) (node (node (lf 15235080355) (lf 136350046027806) (lf 15235080355) (lf 15235080355)) (node (lf 4362592287) (lf 774711502401011752) (lf 4362592287) (lf 4362592287)) (node (lf 57731273498665) (lf 806232304564568090) (lf 57731273498665) (lf 57731273498665)) (node (lf 1157563659344150720) (lf 6051225688587089690638) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 92369178402950) (lf 3260747) (lf 8781442897289941483546) (lf 92369178402950)) (node (lf 59926672416781) (lf 138552693194836) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925259) (lf 7084387492795500675124) (lf 1925259) (lf 1925259)) (node (lf 140203773255855) (lf 1153035865829670992) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10671546515) (lf 3449251) (lf 936838888755429412) (lf 10671546515)) (node (lf 97318457409704) (lf 8264952076524132401176) (lf 97318457409704) (lf 97318457409704)) (node (lf 8120885273) (lf 9372062998708729348180) (lf 8120885273) (lf 8120885273)) (node (lf 16980549845) (lf 90169080578056) (lf 16980549845) (lf 16980549845))) (node (node (lf 52229017165839) (lf 1135009370007896122) (lf 1153051255569743966) (lf 52229017165839)) (node (lf 105016045559963) (lf 837755300114546716) (lf 105016045559963) (lf 105016045559963)) (node (lf 7181492323) (lf 1153019920025387016) (lf 7181492323) (lf 7181492323)) (node (lf 70927023726687) (lf 6936696424625011425292) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 125905692598437) (lf 138549740404776) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325167) (lf 8486457129393218813992) (lf 17114325167) (lf 17114325167)) (node (lf 136904835915977) (lf 16577200160) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293453) (lf 8781370833098833657870) (lf 3293453) (lf 3293453)))) (node (node (node (lf 112711552966797) (lf 3277149) (lf 6493992592248802672672) (lf 112711552966797)) (node (lf 1062952877965025444) (lf 136354743648356) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 7449862223) (lf 9150620990736868098106) (lf 7449862223) (lf 7449862223)) (node (lf 62129856716849) (lf 1071986465699643500) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805780617) (lf 3539327) (lf 12617236540) (lf 10805780617)) (node (lf 12416622757) (lf 8486466127796380549144) (lf 12416622757) (lf 12416622757)) (node (lf 137453652033690) (lf 9298194964217533874272) (lf 137453652033690) (lf 137453652033690)) (node (lf 8121032761) (lf 140746616209416) (lf 8121032761) (lf 8121032761))) (node (node (lf 855771900802187406) (lf 102264782405656) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 68723570860061) (lf 9150548916650155622428) (lf 68723570860061) (lf 68723570860061)) (node (lf 13134604257418583777316) (lf 792710503654096908) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 70927023841345) (lf 96766418878476) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 11745419427) (lf 105564793733166) (lf 11745419427) (lf 11745419427)) (node (lf 141300197744817) (lf 9150611973642008690728) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040960235) (lf 1071944680231256096) (lf 16040960235) (lf 16040960235)) (node (lf 3178785) (lf 140747018862606) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1335443) (lf 3391797) (lf 9445795893325266255886) (lf 1335443)) (node (lf 97318121824421) (lf 123157785346106) (lf 97318121824421) (lf 97318121824421)) (node (lf 15369674953) (lf 1117002670294368300) (lf 15369674953) (lf 15369674953)) (node (lf 139104127639725) (lf 15570722920) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1269907) (lf 3228009) (lf 8707709967489032486944) (lf 1269907)) (node (lf 131403384938639) (lf 9150287705672744402968) (lf 131403384938639) (lf 131403384938639)) (node (lf 123159329751240) (lf 9372062987713613070400) (lf 123159329751240) (lf 123159329751240)) (node (lf 2007219) (lf 78074452492296) (lf 2007219) (lf 2007219))) (node (node (lf 8043618171440365453450) (lf 1138800) (lf 846773493277622320) (lf 8043618171440365453450)) (node (lf 2023591) (lf 7895963154052764991516) (lf 2023591) (lf 2023591)) (node (lf 105785658228184424664121374) (lf 9372081032898448162936) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114816747) (lf 9445777875628221857800) (lf 17114816747) (lf 17114816747))) (node (node (lf 123708011454623) (lf 136349911810076) (lf 123708011454623) (lf 123708011454623)) (node (lf 103915996946589) (lf 9297942726354516951070) (lf 103915996946589) (lf 103915996946589)) (node (lf 108203214782563847118798886) (lf 806234502782550030) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304359002305) (lf 8781587004781436207116) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 747680011046158471) (lf 3473729) (lf 103364428267546) (lf 747680011046158471)) (node (lf 6789194545579406164104) (lf 14362935382) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 876623) (lf 9298276000423524368428) (lf 876623) (lf 876623)) (node (lf 69826438324327) (lf 1112518862144634928) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 116558702772370) (lf 3441009) (lf 96768029491236) (lf 116558702772370)) (node (lf 62126769446953) (lf 8264916047727113371672) (lf 62126769446953) (lf 62126769446953)) (node (lf 778327) (lf 8265105231896812109908) (lf 778327) (lf 778327)) (node (lf 8121131061) (lf 8707556831907562078216) (lf 8121131061) (lf 8121131061))) (node (node (lf 12684861595) (lf 783718703467708456) (lf 1071971067906211920) (lf 12684861595)) (node (lf 12416622745) (lf 9297933718055750565916) (lf 12416622745) (lf 12416622745)) (node (lf 6510223393) (lf 846775145363636232) (lf 6510223393) (lf 6510223393)) (node (lf 139105067180221) (lf 84671790792716) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 55528894308389) (lf 95668786282536) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341883) (lf 7822257249148155150376) (lf 8523341883) (lf 8523341883)) (node (lf 66528037642341) (lf 16577151002) (lf 66528037642341) (lf 66528037642341)) (node (lf 3547567) (lf 693632414249074702) (lf 3547567) (lf 3547567)))) (node (node (node (lf 109962438312073) (lf 3211601) (lf 936833391197290522) (lf 109962438312073)) (node (lf 59927477723149) (lf 14362214486) (lf 59927477723149) (lf 59927477723149)) (node (lf 14027432077) (lf 963869283820683316) (lf 14027432077) (lf 14027432077)) (node (lf 1144045712696787118) (lf 135805524607070) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 14429642887) (lf 3219847) (lf 1071946878650400804) (lf 14429642887)) (node (lf 434227) (lf 8486367048604578218008) (lf 434227) (lf 434227)) (node (lf 8120967193) (lf 1008923971792142422) (lf 8120967193) (lf 8120967193)) (node (lf 16443416757) (lf 738665111987978248) (lf 16443416757) (lf 16443416757))) (node (node (lf 86440483642843358226989070) (lf 1117009265149542484) (lf 9445804950002544263272) (lf 86440483642843358226989070)) (node (lf 9224227824150620029082) (lf 864776897878818844) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15369789603) (lf 639588120886624268) (lf 15369789603) (lf 15369789603)) (node (lf 141304358985967) (lf 8707583855704349605900) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1026915284316102818) (lf 105564659515436) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 35738222010401) (lf 9371900844932887904296) (lf 35738222010401) (lf 35738222010401)) (node (lf 136904835899561) (lf 936836691409895456) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244303) (lf 6936714440123032567822) (lf 3244303) (lf 3244303)))) (node (node (node (lf 918828892453707914) (lf 3211615) (lf 8707601881097975398432) (lf 918828892453707914)) (node (lf 8707709976289488437388) (lf 136354877866086) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448463) (lf 9372062984415078187066) (lf 14027448463) (lf 14027448463)) (node (lf 70926084186193) (lf 5239505895649074839560) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 828750302635278472) (lf 10201686040) (lf 140750105870396) (lf 828750302635278472)) (node (lf 466983) (lf 9150593950447406153752) (lf 466983) (lf 466983)) (node (lf 8389402653) (lf 9372063005305799114848) (lf 8389402653) (lf 8389402653)) (node (lf 9445854497302812360888) (lf 8707655911099364409352) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 18144022470681) (lf 123155503644696) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570810925) (lf 9298167905236374257692) (lf 68723570810925) (lf 68723570810925)) (node (lf 15369789605) (lf 936847138179645452) (lf 15369789605) (lf 15369789605)) (node (lf 70927023743073) (lf 127552744914956) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 15503515783) (lf 125356003328046) (lf 15503515783) (lf 15503515783)) (node (lf 141300197728441) (lf 9371981909726180720680) (lf 141300197728441) (lf 141300197728441)) (node (lf 16846282987) (lf 792723702357032996) (lf 16846282987) (lf 16846282987)) (node (lf 3326241) (lf 8707655914397899292686) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 286725) (lf 3457321) (lf 8560226076996030562318) (lf 286725)) (node (lf 57727112241161) (lf 139649654702126) (lf 57727112241161) (lf 57727112241161)) (node (lf 141300197695665) (lf 7084360466799689891884) (lf 141300197695665) (lf 141300197695665)) (node (lf 68726792478765) (lf 1062947929356861476) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9961593105864873598986) (lf 3342687) (lf 10738188320) (lf 9961593105864873598986)) (node (lf 61026049777679) (lf 17046683760) (lf 61026049777679) (lf 61026049777679)) (node (lf 184724396580942) (lf 8265105220901695832128) (lf 184724396580942) (lf 184724396580942)) (node (lf 62129454063665) (lf 6493884492663606050824) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 85232590957989897477251082) (lf 12080734260) (lf 140751448047696) (lf 85232590957989897477251082)) (node (lf 1564857) (lf 9150620972045170425880) (lf 1564857) (lf 1564857)) (node (lf 1567320846489042972) (lf 1117018059967430756) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 8523849851) (lf 936823495592640520) (lf 8523849851) (lf 8523849851))) (node (node (lf 35736342732825) (lf 139648178307096) (lf 35736342732825) (lf 35736342732825)) (node (lf 103916399665325) (lf 9298185919634883772444) (lf 103916399665325) (lf 103916399665325)) (node (lf 15638241445) (lf 1112516660705427468) (lf 15638241445) (lf 15638241445)) (node (lf 70926889525345) (lf 792710506539778060) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1105927) (lf 3424567) (lf 8560009910810986151962) (lf 1105927)) (node (lf 128104447402121) (lf 138550948364346) (lf 128104447402121) (lf 128104447402121)) (node (lf 15302557900) (lf 9150539918246993887276) (lf 15302557900) (lf 15302557900)) (node (lf 1067481769849749676) (lf 15973376110) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10537345171) (lf 3539307) (lf 8781587015776552484896) (lf 10537345171)) (node (lf 1071961176731410574) (lf 8486213926217247342616) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14698602707) (lf 1117010368754810966) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 8559928836122088685576) (lf 2056419) (lf 2056419))) (node (node (lf 2214830107) (lf 756690508633669660) (lf 8781587024572645507120) (lf 2214830107)) (node (lf 3825639465) (lf 9297915703657241051164) (lf 3825639465) (lf 3825639465)) (node (lf 8657838175) (lf 806229004821676040) (lf 8657838175) (lf 8657838175)) (node (lf 9372081034554964132026) (lf 6051171644292049518604) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1008894837821505688) (lf 95668115193886) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 9298023808194401697948) (lf 963857189192777758) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9076870068535266394278) (lf 98415820914702) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304224751809) (lf 1152998479011495948) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 9740061028098481635332) (lf 3227975) (lf 130852219371546) (lf 9740061028098481635332)) (node (lf 8560118009301034107016) (lf 16913072252) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1925325) (lf 963880283097710638) (lf 1925325) (lf 1925325)) (node (lf 110620845065368920025317422) (lf 114357196013648) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2080579607) (lf 3391859) (lf 129753378816036) (lf 2080579607)) (node (lf 11216124835161333661736) (lf 6641611576436974796824) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 135254360342678) (lf 1035944470044786772) (lf 135254360342678) (lf 135254360342678)) (node (lf 7852564533) (lf 6493974564656153624584) (lf 7852564533) (lf 7852564533))) (node (node (lf 12684861581) (lf 783720902490964012) (lf 8781713142954398154832) (lf 12684861581)) (node (lf 12416524441) (lf 783712104586002460) (lf 12416524441) (lf 12416524441)) (node (lf 17181712592) (lf 135798813605896) (lf 17181712592) (lf 17181712592)) (node (lf 9445872513900345131196) (lf 8559982881516640485388) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 95119098552483) (lf 116559507521576) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953575599) (lf 963880282695057448) (lf 12953575599) (lf 12953575599)) (node (lf 13282160193960349040680) (lf 1112516661644951578) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3260681) (lf 87970459942926) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1171595) (lf 3178841) (lf 1062934181703303194) (lf 1171595)) (node (lf 130304812916909) (lf 126458870415456) (lf 130304812916909) (lf 130304812916909)) (node (lf 663631) (lf 954873084648259642) (lf 663631) (lf 663631)) (node (lf 62129856946257) (lf 1062977063395098728) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 31338296188937) (lf 3473789) (lf 114361021104176) (lf 31338296188937)) (node (lf 1532083) (lf 1035937875659374616) (lf 1532083) (lf 1532083)) (node (lf 1794139) (lf 9371981935014948159574) (lf 1794139) (lf 1794139)) (node (lf 2040055) (lf 96766150443016) (lf 2040055) (lf 2040055))) (node (node (lf 88521357582479) (lf 136348770959472) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222026797) (lf 1135017067730141212) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876069) (lf 720652914179440652) (lf 1876069) (lf 1876069)) (node (lf 9445881521099734106302) (lf 6936714439023520940044) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3154452519) (lf 125355869110316) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228421268288241712) (lf 8412724196293774934056) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1117020816129196200) (lf 1044933530578911264) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3490073) (lf 96766553096206) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 155659) (lf 3506479) (lf 1062927584633536526) (lf 155659)) (node (lf 57728185999397) (lf 125356405981236) (lf 57728185999397) (lf 57728185999397)) (node (lf 9445602264933595545776) (lf 9297996777246626889772) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 68726792429613) (lf 16577331248) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 783713206178758790) (lf 3424613) (lf 140748226822176) (lf 783713206178758790)) (node (lf 91277957943850287122137102) (lf 5829873772398985314328) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 184725470445649) (lf 9150593972437638709312) (lf 184725470445649) (lf 184725470445649)) (node (lf 1007733) (lf 8559919828922833928200) (lf 1007733) (lf 1007733))) (node (node (lf 120407194837147) (lf 14228217940) (lf 17180917854) (lf 120407194837147)) (node (lf 1564851) (lf 8412426952121298173980) (lf 1564851) (lf 1564851)) (node (lf 53332690001951) (lf 1135033558256975974) (lf 53332690001951) (lf 53332690001951)) (node (lf 8523833451) (lf 9445669789237164769288) (lf 8523833451) (lf 8523833451))) (node (node (lf 10625756967207516225564) (lf 13423050780) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100906021037) (lf 9298194926834138529820) (lf 139100906021037) (lf 139100906021037)) (node (lf 9003074085041039229092) (lf 1071955127001006092) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70926620958785) (lf 9445525676248111906828) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 188423) (lf 3391803) (lf 6493992588950267789338) (lf 188423)) (node (lf 101716168319113) (lf 123158187999296) (lf 101716168319113) (lf 101716168319113)) (node (lf 1468229559387799558) (lf 963864885774172204) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 1957999) (lf 936845484885434416) (lf 1957999) (lf 1957999))) (node (node (lf 14295474323) (lf 3260781) (lf 1071944679627145248) (lf 14295474323)) (node (lf 26941189365801) (lf 8412471985918548705304) (lf 26941189365801) (lf 26941189365801)) (node (lf 1744981) (lf 125357748256868) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 6051225685288554807304) (lf 1859763) (lf 1859763))) (node (node (lf 33537319477261) (lf 954848892238331932) (lf 8707908134668730171440) (lf 33537319477261)) (node (lf 4362543129) (lf 900814493943431196) (lf 4362543129) (lf 4362543129)) (node (lf 6510338081) (lf 806234502379896840) (lf 6510338081) (lf 6510338081)) (node (lf 70926889492541) (lf 7674485122781442850828) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1008911880453062808) (lf 117658348077086) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1564735) (lf 1134993975838375966) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 1062927585371848718) (lf 1908841) (lf 1908841)) (node (lf 1157564759124410560) (lf 8781713105571002810380) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 110511187370119) (lf 3162443) (lf 792718203121172506) (lf 110511187370119)) (node (lf 59926672416805) (lf 126458065109076) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695883) (lf 9298167915131978907694) (lf 1695883) (lf 1695883)) (node (lf 140203773485231) (lf 1112518864292118608) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671562903) (lf 3375481) (lf 8707655926492527198244) (lf 10671562903)) (node (lf 106114751766697) (lf 7895990173451506008088) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839167513) (lf 1135023662652325972) (lf 5839167513) (lf 5839167513)) (node (lf 16712114389) (lf 8560009900915381501960) (lf 16712114389) (lf 16712114389))) (node (node (lf 52229017165851) (lf 95666840666158) (lf 1071984262045827166) (lf 52229017165851)) (node (lf 11585104751533025091634) (lf 7822257242551085383708) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 140752589553824) (lf 1112518859460280328) (lf 140752589553824) (lf 140752589553824)) (node (lf 1153060609204256956) (lf 6051252709085342334988) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 125905692565667) (lf 126455112319016) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819325087) (lf 1117002670025932840) (lf 12819325087) (lf 12819325087)) (node (lf 136904835916005) (lf 1112479278651703328) (lf 136904835916005) (lf 136904835916005)) (node (lf 3195149) (lf 720654012013346830) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1206988890263601156) (lf 3178845) (lf 8781713113267584204826) (lf 1206988890263601156)) (node (lf 130303739076749) (lf 139653010145376) (lf 130303739076749) (lf 130303739076749)) (node (lf 778319) (lf 9150539925943575281722) (lf 778319) (lf 778319)) (node (lf 62129856913457) (lf 1153049056546455603) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10805780631) (lf 3408255) (lf 130853695766576) (lf 10805780631)) (node (lf 11363716799950966136882) (lf 8265096191712208519192) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6376087579) (lf 9372062999808240975958) (lf 6376087579) (lf 6376087579)) (node (lf 2039929) (lf 127552476479496) (lf 2039929) (lf 2039929))) (node (node (lf 7010483411371519295630) (lf 92369177608216) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570860085) (lf 8265105201110486532124) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598678076773038304280612) (lf 9395658764) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 2105473) (lf 8707601870102859120652) (lf 2105473) (lf 2105473))) (node (node (lf 11745435815) (lf 139649520484396) (lf 11745435815) (lf 11745435815)) (node (lf 106115691421857) (lf 9298167911833444024360) (lf 106115691421857) (lf 106115691421857)) (node (lf 7315742819) (lf 1112518861070893088) (lf 7315742819) (lf 7315742819)) (node (lf 3408159) (lf 127552879132686) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3309873) (lf 8781695092272004923406) (lf 1204359)) (node (lf 89464347826477860678582308) (lf 138550545711156) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 9445602263833815416992) (lf 963880282963492908) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 13429788191944845590572) (lf 16577593424) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7600842271574514024582) (lf 3539303) (lf 8707655924293503942688) (lf 7600842271574514024582)) (node (lf 105015240155279) (lf 8264843990133075312664) (lf 105015240155279) (lf 105015240155279)) (node (lf 1008921229322191048) (lf 1116998268758130752) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056437) (lf 5682236760618164142088) (lf 2056437) (lf 2056437))) (node (node (lf 6862900449933387776138) (lf 15301959780) (lf 130857722298476) (lf 6862900449933387776138)) (node (lf 1564823) (lf 6862945485923151052828) (lf 1564823) (lf 1564823)) (node (lf 105785658228184424664186958) (lf 1135043453861691504) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980599019) (lf 1152996279988240392) (lf 16980599019) (lf 16980599019))) (node (node (lf 123705863954589) (lf 125354795368476) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557073053) (lf 9298275991627431346204) (lf 106115557073053) (lf 106115557073053)) (node (lf 7047274535) (lf 693632411363393550) (lf 7047274535) (lf 7047274535)) (node (lf 116061638501487749844697152) (lf 936825694615896076) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 11208302727) (lf 3375425) (lf 8707601877799440515098) (lf 11208302727)) (node (lf 128105521225897) (lf 136352327729216) (lf 128105521225897) (lf 128105521225897)) (node (lf 128107132035209) (lf 9150593961442522431532) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826572574823) (lf 1112516663121346608) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14295670937) (lf 3285391) (lf 9445777888822361391136) (lf 14295670937)) (node (lf 35737416605737) (lf 900814493674995736) (lf 35737416605737) (lf 35737416605737)) (node (lf 2007253) (lf 136352864600176) (lf 2007253) (lf 2007253)) (node (lf 8389599349) (lf 7674539163777948139528) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805813403) (lf 1116978478823964700) (lf 8781695117560772362300) (lf 10805813403)) (node (lf 8120639513) (lf 8486276978811053899804) (lf 8120639513) (lf 8120639513)) (node (lf 1056865) (lf 806241099449761800) (lf 1056865) (lf 1056865)) (node (lf 8389500989) (lf 8781289767206029213708) (lf 8389500989) (lf 8389500989))) (node (node (lf 1017911383462019235) (lf 138549069316126) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8523358271) (lf 7822203205952626606120) (lf 8523358271) (lf 8523358271)) (node (lf 66528037642343) (lf 738675004706947098) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162371) (lf 84671925010446) (lf 3162371) (lf 3162371)))) (node (node (node (lf 109961364447366) (lf 3293515) (lf 8560136011600552755226) (lf 109961364447366)) (node (lf 33538124849165) (lf 139652204838996) (lf 33538124849165) (lf 33538124849165)) (node (lf 1053962173398220938) (lf 837768494254080052) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 1144045712696983758) (lf 127555362160734) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14429642899) (lf 3473785) (lf 9445669804630327558180) (lf 14429642899)) (node (lf 105564995961004) (lf 9371783742546483036184) (lf 105564995961004) (lf 105564995961004)) (node (lf 8120967253) (lf 9372081013107238862932) (lf 8120967253) (lf 8120967253)) (node (lf 16980549813) (lf 6493992579054663139336) (lf 16980549813) (lf 16980549813))) (node (node (lf 52228882915351) (lf 954868683447631936) (lf 1153052355081388126) (lf 52228882915351)) (node (lf 138001394393243) (lf 9150422815860589019164) (lf 138001394393243) (lf 138001394393243)) (node (lf 6913024035) (lf 1153057303420731400) (lf 6913024035) (lf 6913024035)) (node (lf 70927023595583) (lf 7674566187574735667212) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 125906229469349) (lf 139649252048936) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325151) (lf 954855487496159272) (lf 17114325151) (lf 17114325151)) (node (lf 136904835915945) (lf 1112485875721568288) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326221) (lf 9445453619753585475598) (lf 3326221) (lf 3326221)))) (node (node (node (lf 94568470126730) (lf 3293533) (lf 6936714450018637217824) (lf 94568470126730)) (node (lf 1062946280693858444) (lf 138553766936676) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989263) (lf 9298194943326812946490) (lf 6375989263) (lf 6375989263)) (node (lf 70926084186217) (lf 1112519965682810988) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12416458905) (lf 3178881) (lf 127555966140476) (lf 12416458905)) (node (lf 12685058213) (lf 963853890657894424) (lf 12685058213) (lf 12685058213)) (node (lf 8389353501) (lf 1117015860944175200) (lf 8389353501) (lf 8389353501)) (node (lf 113643749955258445950943288) (lf 7674638242969750470664) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 855771900802154638) (lf 13423018008) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 35738221977645) (lf 9371909845535072895004) (lf 35738221977645) (lf 35738221977645)) (node (lf 15638241507) (lf 792710508217499660) (lf 15638241507) (lf 15638241507)) (node (lf 70927023808625) (lf 103363488743436) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 15503515811) (lf 13423198254) (lf 15503515811) (lf 15503515811)) (node (lf 141300197744801) (lf 1035920280788975656) (lf 141300197744801) (lf 141300197744801)) (node (lf 15906726115) (lf 1112519960582537248) (lf 15906726115) (lf 15906726115)) (node (lf 3211553) (lf 6936768483318561112078) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 89070240874630) (lf 3473717) (lf 9445804900524521013262) (lf 89070240874630)) (node (lf 92919941079177) (lf 125356808634426) (lf 92919941079177) (lf 92919941079177)) (node (lf 125358554317000) (lf 7896161321232462676012) (lf 125358554317000) (lf 125358554317000)) (node (lf 139104127590573) (lf 16577790056) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1728659) (lf 3309929) (lf 8781496943784004911136) (lf 1728659)) (node (lf 131404458745999) (lf 9297861658262689251352) (lf 131404458745999) (lf 131404458745999)) (node (lf 123159329734856) (lf 116561655234644) (lf 123159329734856) (lf 123159329734856)) (node (lf 2056439) (lf 6493893499862860808200) (lf 2056439) (lf 2056439))) (node (node (lf 8043618172539877081226) (lf 16644137080) (lf 8707709976285125509168) (lf 8043618172539877081226)) (node (lf 2023575) (lf 8412471988117571960860) (lf 2023575) (lf 2023575)) (node (lf 105785658228184424395685918) (lf 806221308240166920) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17114816731) (lf 8781713103371979554824) (lf 17114816731) (lf 17114816731))) (node (node (lf 106113677893785) (lf 138548935098396) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100905971885) (lf 109961766895646) (lf 139100905971885) (lf 139100905971885)) (node (lf 131407277777123) (lf 1112479277443743758) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358969569) (lf 9445669791436188024844) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1122313) (lf 3522881) (lf 114359544709146) (lf 1122313)) (node (lf 8560118009301034123428) (lf 15034024032) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 876635) (lf 9372062976718496792620) (lf 876635) (lf 876635)) (node (lf 61030076833839) (lf 1112519961656279088) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 116560313385106) (lf 3457393) (lf 103365099356196) (lf 116560313385106)) (node (lf 11215908654132681343016) (lf 8412490000317058220056) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 712727) (lf 963886876006727764) (lf 712727) (lf 712727)) (node (lf 8389566565) (lf 8781343808202534502408) (lf 8389566565) (lf 8389566565))) (node (node (lf 103914386186381) (lf 954855489308098600) (lf 1153035862406840400) (lf 103914386186381)) (node (lf 16711622837) (lf 9371720694350722990108) (lf 16711622837) (lf 16711622837)) (node (lf 8657838113) (lf 846751504722788360) (lf 8657838113) (lf 8657838113)) (node (lf 141304224719085) (lf 6493947545257412608012) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88253503491431971867082756) (lf 98967321215016) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228243487) (lf 9297996775047603634216) (lf 4228243487) (lf 4228243487)) (node (lf 62129454227497) (lf 1112485875318915098) (lf 62129454227497) (lf 62129454227497)) (node (lf 3383707) (lf 8559982882616152113166) (lf 3383707) (lf 3383707)))) (node (node (node (lf 106507) (lf 3244369) (lf 8560226083593100328986) (lf 106507)) (node (lf 103915728511141) (lf 136353804124246) (lf 103915728511141) (lf 103915728511141)) (node (lf 1941709) (lf 1026919678603984948) (lf 1941709) (lf 1941709)) (node (lf 1144045712428351662) (lf 130853897093214) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7895918115861830975622) (lf 3375485) (lf 1153011673151029284) (lf 7895918115861830975622)) (node (lf 483379) (lf 864774698855563288) (lf 483379) (lf 483379)) (node (lf 1549304248956272724) (lf 9150593984532266614870) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 991351) (lf 8560027915313891016712) (lf 991351) (lf 991351))) (node (node (lf 86441664369572614550798358) (lf 1135023663659057236) (lf 9445804952201567518828) (lf 86441664369572614550798358)) (node (lf 1126003273486450842) (lf 1026930676673052700) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15772475619) (lf 1112467182681440268) (lf 15772475619) (lf 15772475619)) (node (lf 141304358985919) (lf 8781370831999322030092) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 1026919682362613922) (lf 13423181868) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 35738221944865) (lf 8265105207707556298792) (lf 35738221944865) (lf 35738221944865)) (node (lf 136904835670185) (lf 1112503467907874848) (lf 136904835670185) (lf 136904835670185)) (node (lf 3260687) (lf 7674584203072756809742) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1171471) (lf 3244383) (lf 8781388857392947822624) (lf 1171471)) (node (lf 1433647) (lf 138553901154406) (lf 1433647) (lf 1433647)) (node (lf 16040714383) (lf 9372080998813587701818) (lf 16040714383) (lf 16040714383)) (node (lf 70926084186161) (lf 5682227753418909384712) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1269787) (lf 10470121500) (lf 13959413840) (lf 1269787)) (node (lf 466967) (lf 9298167903037351002136) (lf 466967) (lf 466967)) (node (lf 8389304349) (lf 1035953266137808996) (lf 8389304349) (lf 8389304349)) (node (lf 1153058410315284664) (lf 8781442887394336833544) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 35736342749213) (lf 126454038577176) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723570745373) (lf 9371954881531346681884) (lf 68723570745373) (lf 68723570745373)) (node (lf 15906709733) (lf 1112503466565697548) (lf 15906709733) (lf 15906709733)) (node (lf 70927023743041) (lf 129751768203276) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 8486285992611741450374) (lf 126455514972206) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115557105825) (lf 1116985074618597416) (lf 106115557105825) (lf 106115557105825)) (node (lf 1126030764565946594) (lf 1112485875990003748) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3195173) (lf 8781442890692871716878) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p38685 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d32943c71b06b54a161a1840ca507149c283528181f20c8293fc45d028149f62a2849aa4f703d402b527984f227a293bc45d00f149d62578508a4e720d43eb527180664732937c75d0cb949b645b87faa4d7237443844c78dda131a2a1c543091d498e0329262a4d304cc283526788c2161c211526580ce498e0198090a4c30084037525f86221abc2d3525d804201123f6c8b70fd9471e10591c6a4b7493c03752598e6e097409a861522fa01c292bc61524ab22c443b525387ee1024190525185d60ba400f524fa2fa18528e2c021042a471240bc885102d49364328879090e492e21d8502a49314d429b8523227d491e11d80f900b549160b38169064147fe29e848e916322144584769868e03f2262c0d709890e1e37483d123fd0d66374876885f70b9c1c382fb06b20734921c09d003d49061a48244a47f1c1c37087730c761d62490c2e71241484602187d98fb2236c3e051d3a3a601947ba51d38256474a8f3d211123d474e034903aa23b00a4825c06f0f9e23743e1804290b321642204ff780de3ee624389498fae20d44324921879e0d6237fc3cb081d0fee37386fe832b3ee449081950342068c0ce923f120223fc03483fb1212040481d43fb803625220cac3fb032a43c448a853b21cd25261c080ba92571b9c8e9492980de248e3e88045120f23343e243fb8892113c24d8fb9032a2484878923f123a0fec3b987831246247c37491e70d2e1bfa381c6e70e052416482892b06e624a2482c37506fe25220cacfb90806481422a844900ca2484484923f248206547fb836f06e6241c482827304f207643114ff79202100c034806720963fdc0ac911ca483245449084fd11fd48fe902890900d206840ce88ff12020dd4080904aa4270a840fd86569f733ee484048eba42623aa488c8dd115523f648f891111f9469637391a4a47b48041775237869646927dccfb9246d244626a891086a30b7c0808350a4770b7c1a8523986160c1c0b7523782f601a40338171120148d641b923391da23aa7dcc06900ce3ee4827814d1ff13ee60348067029e05547dc523189de0564082522f8342104a916c843115148ae8c087cca3a7177c8e952298946131a913c847119a1f72474c87b11b6216a41fc83f108223a2416c8ed1059489636b80c0a44707cc2d4417582ea0bba8fec6e7069247f2910c6e70bba1bf290fc6890cfe19cc8a3521d8dce47f290dc1ef055548661ea865aa32f085c181919710090bbe16e82eea42f1ba438a8764a42b0ffc3a5521391da233a908c9210f0a242a460d20d0431201e4608806907720ec469c8d511a5483e3698748a40b01a41739204a41b201c46088d682eb2074468417182e20c5c0ba520b831648263e7920791ba1fda3dec7bd107d48161e28358912b230444a48c58dce1b4419f86fc8f7f1efc4628692a40715642d4520190722076471881ca3ff1c843b448238f7e208c18151fd8d961bf245fc8c1117d47ee35583208fcf1c543a282670e911eee3dd87e6a3f30b9417d51f7a17a43b412d8f748ecf0974872434f85be0d3a153c7150ecd0a961528315054d47d656184d7157147ce0d881fe8e9f0b9c1ad869f06411d2e3a786970e9547c6173871b06bd47be37386cd15f147b6369874d23d71a9c2c74bd385ce0d625e2c6e723d5251636a874c927f25044a284d7127d2f0e3738bd297831bac0fb85610b4d105e5e28bc3099a2f02209c417060e104a8f5c3490d9e1c028f4c307062a090a64bcc971a2e1dd468c51e78f460f2c3b451e5868e09120a0c14100f1478e05a807980ca01e28f0c343033203f244fc40707ea0c823dcc7b9113d477e032826f08c601ea8eec28f23b70c0c8ecc80b11aa209a8ebc6e723a54756032846100f5474e1a4870295af0ee41e08ad6913722ac46e889aa3a3098403d51cf91e62036460880c97bf034c07e424783e616aa120c2410612091a57cc3490e012bc6229801e95df2bbc5788af909962bf25ecc34b0e052f4e1a5870097a32f445f28bed09962f625e8cbd117be13345e94bd189a2135c5e84aef95da2bcc2668aee95db134426b8aeca39b019c04951cb83f615642d351c98d9a1bea8e3c025049a471603782c123871f3c46e88129003019440051c18fa621d645b8874a37f17d48df81b70b52162c32b84270c461c7c36a84a50d6546fe0fb81f50cb546f636986b2a377008c1088044a37317d422b51b781ea02ea8dac47b08fa0aaa8d9c5f50c4d46c601691af850a468a8d6c47d093146ae39b861680df017c03751a98412469e0158044a34b1b2c37f51a380c202128d0c23900b1467e02c8057068e08fa8cec8e3118d210e46d8842a33719a430951998606206c8cbc8ed104546561e382aaa32708ac02c5191805a02128c7c23300b1463622d918b88f612628c4c3d722f71c548bd51878f9a461646d87d8a30703cc190518191b61fa28bfc7eb11ba1f6a8bec8b1110a1f52400c45d00f5127e4668800893b11f40494301893a110c24f42ff85fe0c041f4517b8dd21e6c3b440a7814e007a8bcc6eb03e60c828bbc47f012d45d62308422a2e71ba4329917183f616b25fcd1711a1a16fc5fc51718b6216d45ff516f8b6232da8b6c1f30bb216a28b5c0d3098945a611b82250641459e37186e519c94596192836507cd458e2a9859ca2c311540e3c1c7003d) (ReplayFast.packedGroup 6 0x189a9b5c26100ed035606a80d9003d4da68c280828fdb1fb43ef8082a6cf11840a0536584020b629b1c72d0cfe18629b0c01700ad4d7e2b585c6a6bb148c281535b88421b642c75359895e109a9abc72d0cfe18529aac0bd0db6076419e91f8a6a71f04421842aa6a321bc281534f88c201e29a6c029235d4d2e3b687ae8af306cc2bc5349881606929a3c01700324bf417a81df083a02fa0d6c40b03594d160f3828ca68704dc991534184720b6299fc29706b54cf625a86b291eb102c16c4833906623d299dc615267310fc283526f826e49ba99bc57d0b1a1aca2e7c5cf0ab2163a349c7bd0d254cd621a842481e703cc8b7533389da209a998c4e7095e140a997c59508594cb6323932b9172212a994c02900854c9e1158054a64b20cc1a75323813a0462980c3f326014c86010806ca63f03d402a531d8536473298dd16905b14c6625e9164a62f00a4041531584aa498297ac0ef01ee0c822bcc5790b3e1592971c29b258f11fc04a52878052468a937c09d0179497e0378001234548fe39083d106b548c61429190a3a3056446691bf8016020a8cbc01d017545be111823506414596016842aa2c700a43e6918523452bb6010919691f7112c8df48ed88ce4bd2471c4670911238612992da91bb11ec93e48db88fe4b1a46ac5fd24dd23360319230919701948e848c989ba2bb2463c6e322c51676371859c86a70b7c1a946f78dbe1bda3adc6e10eb51d6637087588213018c084410780c6041a45bc5b322dd04160318104810f018404342ed85ba0bb2178c2dd05e10206030808081130184044408380c2020a453c3b122c901b602f806c80e3017c038407380be01ca447c2e7250d210623392e290672104419485791aa215a412c8d5104920d646a888e900720d440147e1906a1f82427c8dd109d1ffe46e87fe914b238c463485391c6214a451c8e311c12236471888c905f238c417480991da2022442c88511f521b645b886c913b233444e486b919a21aa423c8cd108d209e46d88268027236c009487b91b621ea349c8cb0d25215e46486928be7229c2f94855914a17ca429c8a30be5110642a844090a3214c220484f90a21102414c8570881209e4278440860720a41814825904e0c0a3dbc8250605004e3db8012a32311cc0309190a46f1b9c91b5223878248fa262c6eb244512a625484c4854f1ba4153522186924882901c6eb24052f663738bd8a3931b9c8e44af98dce2be28e5c6eb2395091e3758246823701a408d411780d2045a08ec0690239047e034811e811f019c047517780ce45da04bc067012d1d96374876486c30b9c1b0435f85ce0d7a3b6c6e90ed90466034811880fb019403e407780ca01da380c6e70e011bf637386fc8df71b9c37d476b8dd21daa2d4c6eb0b5145c637591708b5b1bac2d645a58dd616922d3c6eb0b4d16ae37585aa836f0ba40db516d8dda45b2048c06701211276033849c80f7019403d516b8dda45aa261c6ed0985132637684c8812711fc04946a58d4a497a8f7c47d24c917762ee91eea2cf1b7c8b34881916e2202989c32101ee0bd405d53118de62a0a987c235044605940b08320a60703d496482350446491498181a4a61b12f4220842b10a22374422530b85260c8245cc88511714c262bb85830d654c1e21c84228c931d54324530588fe0a6c32d5303a48a019c1f982cd064200e404752f981ea4be2980c40525f9021601680610f861f6c4228043008a020c042842b01920efc0f39196a5fb00d497e52ff87e60a6416c52f580be4bd297ec03706414be697c80bca32f49740218333232d4bee2ca85c4a5f3005c02a52f7899e010a97ac02125e91f2e41a87caa5eb01b43ebc7d7106a219424452f384b642fa978c23900b91d1e3698746a5df1cdc28352ed80564972975c0e90a720642974c02b258146761818693233a2092049c06700760a7404952e7894a13d2972c16b06414a9e23392a6a5c711bc238913ca5c3495430b423b84760c82415c303108220aa3f5c8dd0fd54a9602487fba54a1fea812c12d02664092903c341081921c69038870a5bf17a42f385590b594b7622c84209eab408c7aa81271e81408e098812b20454b6e12a8f76a5b3085402452d78f861f3e46e87cea5ab075412052d384aa43e2958c02125614b4609a812d1e894b3e38f8358a387008410a806f23860b1a966d1c305854b2e1a1881501f94b260198054a58f1d8414f865ca58b1bcc7d052c38f9e23743e192c181d2010a79cc133026a04b479c52bf88ba126a95eca3b145e1de451b52bb8a7e141a1aec2e706b94ae61ef82c2a56f1cdc30a489391aa224a40cc83510314ad63d8874d0d961eca959c5670b994ac610a91a6a55f03a402048c7918e1a4a956c13b013a0302955c01903b9222600c81da8fe722243f952a984fe052c04a51d98606476414852a788de43fa952c8b70f8d4a8e22c8426a54303a4024529f829e14bc94ec0e903154a6e28188aba4d62172025c8ab11ba2172024c04b0002012294cc4590862125240ac31708191f163e288cd1029478606791e0a52f1f4c9368190a52b07bc151435b85ce0d6a5aeca9b23c22d723f4c7e911b61fd23fec8350ff948a63769228a52717f42fd86b2812b019c04a529187be063a947c01904f20772946c1df05ea0c82945c0fb045e0172944c6990d4e)) (q (ReplayFast.packedGroup 6 0xac215553788fe49c2316c5df15f1189631284470c5954d6914831b0b5154ce00f925103ea0c82a98c7170e32115aa97c34b01f954b61e08758aa5700640f05529853e549e0b48094aa4b17745e28424aa471ecc3d886cb15f1524e012856b29255486388923aaa3f1c1c3ac551d88b2108aa8dc469090a23a428b55198d02238aa8bc46d091252bc8d155158bea18a2a89c71506b14a0e2749282aa23009412d806eaa1f11ac3368488aa1b1654a83550b80565426997866d2a01541e2e395058f72212aa81c44b0cc15406a4f88e2a9ff098403e54fd82625274a5354fb87ae1db2a7cc53b0ce21212a7bc5eb0e5218a2a7ac82711521852a79c5f50c45207e403881ea8b7516c99154f188a2189aa77c039113d53b637b883b07cd53ae25a93d0a9d3048428354e7a95e121aa72c5f90bee538e25b933ca9c304ec99154df8b0e08b4213826103c602e403e54dda9ae536e4a494a6a9b349cc92654d780425356098806ca96f0084a5b54d388ce53462a092e9299f526424354cda6d21f02a61d4c31dd1532e09584ed0a05110622094c990ea1402a61d0f308ce530aa63d471298b1b9c2f054c3805614d4243885b108610ac25e90f4a983096c87c54bf845a098c16d54bd8afe46caa26d35d09d25132a5dc587084d52e613f8094a96f01bca5ac7cf296a217424354b580561f343e88843120e010c269842aa967102c16d54b18a7a053423694ab090d52be3f08864a95b209c42d54ab90b6461498b54a9829a020aa53c53d090d528633c94a0a94b4cbc2f68850a947216c24254a180464fec47194998f962192a4bc53d24995246233949911d950462c59410a7a7119c010949127a6525aa4fc84710bd52764a4806ca92f00ac3e18845292d526e455850aa93300ac03687cd0fa2210c4839497885a16e4976549590c61222a49c61322fa01baa48c021291f238ca46c94900dd522e276884ea9134b8c14d9245080a08a41684811a30a2042a43d18528d5521600b805aa90717d432e54678db6519aa40c22f043e071ca3fc09b064150eea1d82c9019e4b22a0fc27f283d51f6394862aa8f7008ca125479897a1462a3bc20105a951d625b9473896a51c69e88626905322c4414546f90562362a36c1f5036d51ae0168473010521464238850a8d314bc0aa8477005a12f428c888726ab1f84a0152ad813a4ab49aa8076a8cf07648fc540981d250229f5c43527d5519693183d324e1518e1428086a7fb04749fe8118a35f11e48d754618e5a14fc285545f86561bdaa2ec31b0545516e1e7811ca8b3228c39c545790da2122a2ac563036d514e3fd818aa8a313cc278944f8af61624359544d90ea1102a25d37f280651263f08878a88f132c2155445829a4c5aa04c0292811510e2c381dea88312f4652543f83ee15840db543b80664c2c8b7943a985b12f4616543d864250ee07c92c8a873036c264519b8bda466a11dc22704754d4627694190a5246049a8543788ea209aa1ac09d003e06c4190816d052e023aa19c12309de053c28c887d10fe1fac42381052863002c215530b81224c2c8e6542f80664c9aa16c4cf03154c2e1e9930aa85700cc8c9537f8a524dfaa14c09d0239509ea1092e8a84b4ba4015935388de12f49a9542388ae0474391835aa8431f0c3e79320a83f052c04b541d83a2007aa0dc30702e550660a784ef0209505e01c803b06414e8e22f93a2a82b111427984f128274cdc213532f88e24cba972c16d25c9504613181e28fd313b40a681050fd2062a3f6c4ed029a1fb4082540f81f24bf2a06c01903bd502e96b92e8a81305542979403280f062ca02d26d0fbd500e23b8155010550060168473029a048c9ffc083230e01b29fec3cf111d4e8e2c593a2a7f708448d353f9867a03f29fbc0e926514fd62938500a7e7118c0a053f188c609bc03e53ef88c609a403e53ed849a01ba9dcc6d127714fae22f93e98afe108a9f3c4bd27a94f9625e93e38b2a328a9f0c341047d4f7e23b8159010d4f7605d86dd01794f6e8fc80baa7b312f49ae93c727a94f5e23f8093248a499298ec47f26394f56238859508514f4e3e7806ea7a317e42fb86b2a79f02ec05e86dd23f14f3607a9326a79710b413f85910cb54f263948500a63f162c131822b03ba006498f53c7908e21ca9e2c4bd08554f0e04f86b2a78313cc99153bf88be115a9dec477250d4ed622f93b4a7774d343ec8040a73b11dc9ce53b9867e0fea9dbc09f09594ed62c58422a767093410493a125d94ec6216922723214ebe1268209275b498496b925ca75713c43594891a5ae01ba0b3d2e30536024c0b48167248a45a420282d88adf2244446856ea753058c9a153a7879a223a9d2d3a125614e8e2fa82630c4d4e8696b9260a73f1f3c930539d82b2020a9cdc47f24c5215642b8854a73312f451e41938066064c0b48167272f45bc02a473f8e7e1aca9cac7db0f9e01c29c9c26923a94e463948622a71f1f34039538d8b16109a9c5c7b50f661c8638a876c87a30f44390876ca7131e643a45387888611343135385812200e41905383840202e40f1534d88f24d329c0c4ed02114dfe2748502a30703ec8c1535d89d24d729bed27300d94dee421842ca6f3160431353778a324dd644088488b8b172c0dd85c4a6e721143e7806ca6e31b543a4536f90861f029b6c45f0afe) (q (ReplayFast.packedGroup 6 0xa944fb563d806647bcb1e95f4a74f0e3c9d3465f877a1c441a788330eb1196632f844d0cb159d6231807cace7027408b53c588de4f12b38c76b070e0f2c1d4464f8c9e195422b566f8d8e0bba7aacf391ea959b60f58639118d59ae35c85c12cd30cd437b5647877a591aa37c0c728dd484e22a844f00ce484c15254ed85ee0782196c32d0b861af43c694ecaccf1b3c31656658d6e170c37b46c38d860bba41fc3310d6e0da438683e9107e1ce2b31c3392cc31b5c8fc565f8f4e0d148d2565d8de63ea2a60d0bf29823ddab2dc25b2181596636586faacaf48cca8f56558c761dfc388952caca70f543b556518e0e1d6a176c2ed24020fa2b27c3cd0cb9593612f81daa6d311b49b49320ac9701a41c791f0abd3049c040522b89da57a49158070ac931c443ad5421804200a4a108044ac8f1c44288875aac831b44b20564587921042b20c33f0e014f2e19f86d123f1259623993ca90172094405828c92b359044b284ff12b1590e3a08628ac83590427d84fd12bd590649784f9127158fe48a801e8dff0d143d086feac7b0f4c02b80592ab603e40f78320ac771b3c5e15639805a58de913932eac6b29148ebcbd923ae0172b00d6010a3158ce3f088868f2b0d1c19043e187c21cc43ca547989d251e2b18c13100e158be12592b8a7db00949f6562d824601b2b15c13b00f158a612595d0ac4f2044160562584d601eab11c3df25d558861ef813325d5587e135807ca543241c950561d80464ba2afdc02b2bf6238ab0dc5b313a55866016932eac2f150424256159156141ab09c5312c2312f452c560f90d6217aa66d4cd0085583607a805cac17052c07081a8a7f7008c9fd560988e25712996c471265a5712b03c75519f95816016932f109a1f8423c91a2ac0715642d25601910e1f8404155ffa6de011aafec46d00521224afdd499008957e6471949925d957de1d991dcabeb00cc24e55f38056469c9b7932eabe305940d24081829a063c3fb87f50fd6461404380810876002c08241618142058408c55ef82664a42af6c2f703b557ae04d80f1017d57a60958104abcf470403854f1888a53c2178c32b05e1579639b85ed249d578e17b81df003a0ba4af0c1b12625577e1cc874aabbb055486955db88d6199c24555d988b61262aebc46b091157562c0846304de46ca9e5c02d230a210c9e591a2aba7118c138807caba30f7c1635355a63200b49aa884cab9f117446555cd805612f49bb842aab9713b40938104ab9304cc29484e925dd571e21a8422ab8b00ac21655c384120112ae0c25500dd56fe0108131284d56f62c08624ab77141c9bed37d10f1029605284acaad355a403955ab8a8203a4ad5848eab731d0431255b787f208a416d55b5826256ceab48070ab63118421055af8d06123a61bc4710855308600e80be903f30dc26d8c20842f085c40f82f0ab5b21842434fb99f7201b2ad5d499009156a61a18410ab4f0c5c18380fcab4b26744c884cd1325533ea678042ab4711ac33a8488a09700a4010904aab43267426b8994ab3f10b4a4f8488ab3b119ca53559b803a077aaccc531090d45962399164ab2f11b4243559584ae01caac9c47d0121564636a8744a4230f5c3b5517f8dbe0cdc0638824979f02ac00f4bcba2fe2f3c2db8bcaa1a700a4a6680449833306c60c85bd1839302e888825d21ed3026234852b090d301e6b08d8102b2356a572c2510ece43b2571cae521a62b8a572cae50ece3dd2572cae51f1530166028c1318120d946074c05980a302c1b78c06980b0da41bc8c04907b203441e40cd81a2033400f51d188da468a88fc0292422468a869c25515c93e4e8c0918508ee47427b3c02d2a2d035e06b801e995716ec5224aeb88a2112c37586e90cc12b96572911f04ae433a572c251049a434a571cf671f26092c7b744d195c632ac57284d115d532ae26a84d319552b8e6508ae309ba329aac7c3050e0156360168080ab1714ac246c4690919562623684889ecf095412782531ecd2b165628ac10c122afaac3c451088a188aa2fc6bd28bd561646988bcab0716ec5c55581905a237a8bfc5c30b7232d266fc4510896331637586e90cad33060148044997b04a40384c69813602ea229c45306262e7e01e925095df46148c8410198d22d8c0808b9e919b45fc46648c995de232465e84d3099e331265eccc109b2337a464c4db1192135465e557f8ba2480aa3fc0c3017a0b94a3f557da5fa016a5e4cbc92afa32bc2e08cb6aafb16fc2e18cb097932f345e785bd179155ee25e8f86aaf31a1c471449588f61252abbc5ed08d6209aabac681091555ce3028826a6d300a49b487ccaae32174a5354ada95a122aab7c2550cd21852ab6d1bf020955ae09584ed020955a68e08502aacf2174aaf556589d211a44275563805a10b2ab0caed24c1557e29a8486aabb048c12a8070aa771f3c8c2953b00d9556e06c80cf00ad55664378506aaaf11f424b55558eaa1472aa9c3470485493e9278072aaa30ffc16b554f897a017c9ae852309d221bc421887b104e10bc31e8516aa9b11fc932554b8c12180c220554988de12f4a1955478eaa2dfa9cbc0f507e60ffc20293cf25fa026c9cb554582c60242aa1c46300f155064a4848a95db008401492870106497402183bf018e0abc0f38aecaa7f03e4a9ec2f3017554ee0008082aa73) (ReplayFast.packedGroup 6 0x16aabfac6330a2d55ceab98506afe70ce419057f184b642f2bf7c27713bd5fb612690c6afd7495430c57e98122005c05d833903495f9e17a80c2afcb199c87757e38a6a11aebd5866708d6528abf0d58b2fbf527c9e257dd85ea0d32bedc23b23060172becc5950b8d5f5e39b812d0a0d0a9e3ce82a6ae67217cac540fb81f65ccabeac04b0c315f4e1e382a2afa3210cb4d57cf8bda50dabbec7372ef95f363f59418af9717b42388826af9317b4238884eaef7094c39b977aaf8f0f2c3b557bd8cfe14fcbde57c584fe1962be1c72306bd5f060a784ef0a395efe04e8172af7b0f94396879697bf12a406080bd067a2f7abddc009286d5ee60d98564840b08142a957ab80c65eaabdbc5ed0c295ed61298737267704cc99d57b38af21acabd8c4cf085150a6060801d03c115be09d94288aa7154c2b7859caf5f08547d457ad8e9a1ebabd5c4ed2aed5ea64b09564a8bb0c5ca2e57a791621862bd2c5312b3212f442d887b2edd5e8e17282e903bd5e861359798af3f0014ae5579d8a9229a2bcdc66d2d995e660a38076af2f03c404d80bcaf2b08bc10f8320af2704f408e5791897a5dbabc7c0cf06414ae612992b8af1b0bdc13c537b90b600049bd40df81e2026c06f578b85ee57aabc4c14f2f015e1e33c866722615e1633a868722b15e0e1e682a2af030494948577f84a64adabbcc4ed2ef15df60c888710a155dee2f6866929e95de609385028a670f94299818eaeef018c27696172eeb55dc42d57738142047abb8c5a123e55dbe0a784ef0a315db6bb682c6a4af572439b9256aedb2444409576b813a04f405d574180c65d02bb4c13b2ce55d9e09985292b9221c49485765826614a439b8b7caec7019c0199250aec30a5c04a83c905ad408e17a81e29e7301ac79c902294e329c4539975f8b6e29d2baec25721815d6eb4a8148aeb34704039575789da04ac28343ad85ee050c1ff83acaeab11142288628aea700ec9855751826a04ac82d574f826a427a0b4c29702d2023aba6c4ed09d23ae2ba5c0f525915c9e14d95290bea11fc32e972705ae1aac2058358a91b523424457498a4a14ec858574782624dfab85c4432e155d16235866d09095d0e2389538ae8313bc413573f80564cbab9ec4ed09d24172083c4ef029e041ab9dc2eb05ce0472b9cc09102d64c2ab9bc1630122112c9d45735802e0242b99c22f00a95cc604e813d05ee03029d5c4f327555cbe019927a891b14c4246572d888a11443155541aa8201b2b95c06f08d61f5a996c59526595ca69e8862aa70b1b6c8fc5245a48a4e12b93c29b08fe17d4982931d0cba0b5416b809501b20f5c1a09178ae4b284431b8a18ae471d04a8954c58dd65312b90c14325ea0692b8fc6712bf55c7616a82d70682090a324c4750c9134462ca866b0eaa3442b8dc0f125915c66b54885a92932524b0b568d88e25a32af2c25d2bc91fb609387ec8fd3049c3f4543388de50ca999c063266559c690b9670865b0af4196525f88da497a915c12b245520fe3c2883eab9b11bcae6535588e64d52aeec4772bb952460109490a927096ca4952ada55a5c32a7cc46b29f14d460939350a4b3017c92c51a1886e4682b8bc45d24f925660908958accb1e0cb32531988e64c6265ec25d19792b961b18ae4ae2b09543b352f384ba4bca229c31108a5537e23094dea6f3098c9bc56fd8ac65bf2b89c4632dbd59b62d8966caac711ccab15649877a5922178c6bd05e15c4622e807caa430ef4a90552988fe54a2b31c3952cc55c3e3d29236ae1b118421345798bf615e2254c6ed095148863669220ae171134314570985ee078ab83ca8b14761e14546570587fe0b6ab81c0cf02ed5c06119805cadff13a428c56fd8e4617fab7dc63b0a395be639685ed08815bde1ac865cadeb09041a656f388b646caaf8d27b01ea04dc07993012be15bc607a926eaddf0b8c16f9380a433486432b56ed8b0e1092465c46111955bae29e8502add310cca8e56e78d021222b72c67b0c255b8e23395c4adc304e41aa8165022d03ceb70805701e60162b70c037006a460c8b7805cadbf09c403d56dd828e01e2b6dc5f50cb558de29784bd08de14628d8c02d08e658dc8d856d98b5a178ab6bc34b07f55b56b0b89492c615b4e21a91a0ada32174b67416182c20c82b67c46d2abd5b362ca8a7aad974f44a3e56c984ea4752418c8d3106155c62369570ad8f4bdc21556c58cbe1472b61c45b09355b06054801eab3311a4acc56bf8052500ab5ec4e90a0d5aee137862aad731b3c37d56b7a4d62444281843f0c255ad64b287c0ad6711ac3338488ad5f10c4b5754b788ce52daa3bc27f28ed5ac613d89dead5f161ca8e56ad8b2a2902b55c02125624b5cae056a989d211bc413533f89e6025499f9672ad4f196c32c83d70bfa0d62b52c567083d5a8e22f8426ad43119cb4fc90710be557ab4ec7510cad5a6e01593c4a7d3117c21893e8ad3300ac3e6884327895a5e28184692b5b21d4ad655678f9e559a9c6c45f271957f610880232bf952ae23694ab294d58060aa84770a5213a4b005695813a047ab49c02127ed5a4623694a6ad1f11dc041568d80c200b4a52568b8a2e10bcb44c6370c255a1e25184c2a86f13a4a1b56858bda198c30956838cf2238ab40c4332cff11648c5567d80664c72b3dc431084559e61268072acef)))) (q (q (ReplayFast.packedGroup 6 0x11c4b9c98ce94cf4d3c02b80b52b6122861498297059250f204dc1690135064e094853082d300cc0b4974b260645bc11a81933015026e04d8f7b0136299c84348038b8e200c4504a6788e2299c01996d331ca026c7dc90d92a1e217442d87cf10864cbc00094d4a1b3639404d90fe9f733e84855913921b241942a0802502463ee204dca6731ca026c238959531d23d0c7ab814f31d95656c7280332da63d6c7cc97a51e8d14c6012959481376394298809b31d2421204dca670a62639401996d3006659f403385492c26088c123971b0136007c0db86ad098663eab8dd613006659f48b784c9052e62fc0475613806659f4964971b01a6584cc5fc54902e663ec18a85aa913b2274b09c08f05260a5ca1e453180665b4c84498e500665b4c03391010a6263e411a82232c26026c00f81b70d5a130cc5f80deac271324b0958f9b1ca63e2c7ec5492c21336e2a48a3e94cf00cc04e8067003e5b4cb3e8bc131ca336c88485950a9243fc29a8a6699b700ccb69967d00ce027400f8bc131ca023496480d30a92584c2ca84bd0a46336ac7dc5950a5e63eab9cc4e931cd584e84485492c264402046c223046a00cc033809d25ca5ce4047844b011a0a5c00f9323036e04f4353835aaa9314c4aa458fb897a336ac7cc4bd2592034c2a48a58b1ef165425e8a5a8c6310a4318958ab1eb156c2ff86970b1d63cec749086b1e3562cab2885cb19f43ccc67905eb1df13544bf58ed89de639ac75d33310dd63a6336973327cd639e25e963726ea4f52c72c4332c795cce4239732b1c714acc70c4bd19b9034e06984c8b1bf012cc0e58cf8a5e0492bccc2652f3162c643f85c6a87757d48f7847d10020a5ca1d489db19e05ca43fc89d10bd049625e814f2ede13bc092887d10fe1fac42398b1020963766b18d610641636e6b98d7106412f865f08ce30b863392c6cc5950de619ac68658d78d4206dac6ad3e51ed5634e29e85251eb163467c881251eb5633e0198297011e0f2416c58cd819e4f3ac65ce751cee0c82a91c1632a4550f6b8d943ca17719b434190bab193099cc3a408d8896023408f58c791721912c2ac26730a963160678172b187327c57484db196d630608f811902720d6ac5fce1f221238742a084bd25ca50cc82151fb8d3e47eac5ec6990bfd62ee0a182f7074562e60988ec4979b04c46e64bcb979632dc65985bb1799416609a812b20b10e761ce80beb16f08a410e8320a37f05348df95caa13b04d4098909caebb5d7487958b5a106095c83958b388ce121ac58c00b278962bea9981f9064162b67f482571fb162ae77482571da9629618498a4b15304ac7c958a781d24222b2fc6250c4e46cc16d82d50bee597c8b885e0b14b0c1c15558a384ce18943a19470b14304c409a8fcab13f050c1ff81aeb13b1cc494154b588ce52d29cbc2672b714c9e07a9327272d626e1e282d8835311b4acb81a901056266398850ab12f11dca66589582625082c49c09d312304dc05d588f82564082c46c14d2b95622e0988189aae201b20c0c18103125332c44c7cd0fa246144839888835314840d458899982621ea3b9286b10b04ac75858838296521aaaac47909de0564aaa540f80b2503c02e5881b0e60b5416d83c7113e56a2c3fc5912f8961f6190829505b261c61e5865c852b0a54c38587b8296045aab8c7cf2ae161e609e9322b0ef1bac37385e6b0eb100416d587385ca0ba40ed584d88026132c38c299064161be12e8ee8b0c700e41e49862b0db464431c9562b0d745a416a586984b641cac31d4c530c54a36bd1801900724a32c33c3f905b1619644f82d8b0c75fcc0ef40c98192010abf9c2e52fe561863e59328a58700a409892c300d9061603787cf10ba1f348c2846d223a4c5c0c29596b0bf210c3e65209a41201b2c2ec25f03c60b4c20093b8aee300ecbb8585b85364232c2cc40105a5615e236885d10b6217c3e79185120e4c8498b817d2651615620082d68a8719f42a1582b84ba60aa3c0c751257a1dec3c08a6aa683102c9a057ad8d2a1a7c37497acb0a7058c08f55238272069257cd38b2a462be434b876cb0a313d422b58498cce6122c27c40b05ad4cb6331932cb09b08b416d5811b02201cac25c25b21915ede39697b6b093198c3329144b08f1aa43a258459a963524190584389b62a22993d301264d610633c9588b07f17b43328610b07b17b43318610a99b00a4a66583b8dd21962bbad7752d6560e600e80c0b06f10fc28058358896111424c4f0189d23c02c19d1972bd960c612e8fe8b05f10dcc16c0f525e15ede33297b6b05760947745829ad364012c0ac3ff3029609e37386e90f65609612f9708b04711b4a4643ad84be0eb2c10c4373031607e2f686670c2960762f686670c25606e9d5811eb033151418058178fba211c98c581584be0b6aaf2c1352bc9604e09594208b0b161436b81e28353052c0d45811824206aac07c1f92a654aee098872d2575603637086e30c895dae17b976aad8f00acb63572b8cce5caaaf1c1432bc5602e06f980989861a6c25197972bd6050c8fc52f7ae8600ac97b58078a5e5e42a16c4cb28596016091818aad7b14a4b5e58038066463a3d8c4030f614f5e01980fb27ad600613b89e4afff1a1c88857bf81365efabfec46f2e815fee10a95f2a28719a433d9142aff306cc00f57f783f6) (q (ReplayFast.packedGroup 6 0xc3c1828313317262fcc6d8da102464da40c498fb849263e6ab880708313048c2348df9004a06229b4c123029a4da469951bfa30a46048df58bfb17237441ed98beb1e3356c0aa8d80b1db0c3c18982e705d6638e0bb8116b19f1d041d25487a90e1f32c5fcda1317e5a44098885d10b61f3c8c2806d00e20004012824928063814c63c2e905ca162c0f058bf9ac201a4b48925110b6009c8c294031b0162e69c98e0cb16b216caaf588f886a08e4ad891e300b9510e17482e5288536d60ac8db4b1130084236988888d308acc3943db9ba238341ed8469011a35146c0985b88ce5372c2acdf9309b095c708497586220c3c4b9c3050626636a234ce0d011a34cc70691d504ca4e4c355869d0e9a5d1423482e705ca03a44b9897506de2612234c48329850f6e706846909060c3c189817325c60f6c71344699c1a0234699846906220c3c182831329ba40acc6d582b8b225b6e14d847f2db55e4e0a784ef2b9948f61b2923d114d5d16182831301f95cae07e80baac3b34dc33a8d50aaef02f419e80c0a92b0024abb5453a8a6012289fc567095e10921abc09d06ae5e4a450c1331141169e2af85a69edb14a489f4bc197824e4c1ed908b17824754124979907b611c404685ed210a199ca4a8f6d0c29525633388b129295726012948eab2b162c9835435811a3b125e0c08d07b63b141ed94352b922f02aacc907301550d61ed84712ab22f04a5b94352f4a565412480210056422c22f857f084e4e5ca7884b5096e5d24243885d10b6217c3e78843120e4c84b7180450242623c2c882012e76531aacac0212b2a41caa1ad61d049262d4845858b045a56f49b6938d0b0a12d4a1a561d84ba420aae4d50b211155661ed8f509dbf0084b954bc1a10a0f6e76f83db17824e4c0468ef108e2199cbcc808d0a7a121442e926b1dd257247764edf87b611c40468bc12ab2172cb0e8edf2a1e217442d87cf10864cbc00098b900d93b7e78c8131294e117c42e93070f9e162c03680251dbd5876b59885d10b61f3c421813100da00049978eeeaab311c404685cb2ab23bc422f857f084e529c257885d0f9e49acb1882490c4a1ca4c5c853d0a1550d6116987328695566b59885d0f9e58c412d8ed50b0e08b4c1554d187ba32caa52c08d1de12f061ed94a487bb091cb018bc103b90f6e1ed93932f32023446591d504920f74a688471294e217c483961d218d5346b59885d1222607c7b6c73729850f7688190f3269e04848158737207e14e403184ed2f9655621edc47107ba53741ee8471011a0f6c22f9745260e162ca68950b1ed95d1622f84710afe109c25784b5096e5d14c2694c329a235b46b598a2b09b11c4c2694d180465342c26cd6d1ad614f4a53813327a22174311926b2e355d162d78263045a4de4ba29435a98a4f421edc3dd08e20f6ca53885b10865cfc7be43db87ba0f6cbd28471294e217c483885b108600ac9e292e900463daa1edc471294e216c42196e30b32166c371974310ca1ff442e891124d635bc7bf8f770bda199ca1a853d0266141c308850b25d612fc25d84eb0d8a0f6a8ced8c710950f76adf8f7887b70f741ed919cb07f117c2bf9833884e12d4c51580b80420bdc01592ed008608040709832af4b08b42c39824ae970d0c07e5745b0e608b46c254a38a7a528ab9cc6e32b895cce44f82daae371ca4285571184be6132b66c439276959f6a7c804b2f6d584eb99969aac2352d40375609829e5732affc0252b2b11c4333825b2919552623884bd2d361d54a83c8491102145aa52c08d1dd54c0e0119302a8770274bc954358e6e3ddaa17c02b285711c4a525303842257ca916c4e9226b2144b4d50d98e6e43f285dc72d307d427e2ca8663042215aca839608a0cb099409f9710a07300ac10895ff265d40d6997922d0c25228639b850a913b11f424d45cb811a3a1204dc4e92b99023604d85cb011a50bc115809b1142388c019808d2856026cb6984331c2e199c37596cd1c3d026e04d808d00664f3204dc06700664944046822b285e03c404d889c9f7300049e248a1a71a098c2c580b703c5026e046942f01f203c4033803324a250d2046c08d0136172eb3e8e2882d31ee42e5409b813605a4046866d0b2a1bac53d416980665b4c70f808c8137026c01996d3011a1a8434a847d08665ba4aec858e8137385c046c03300ce494404d967d221a59f404d98e502d222847dc8841011a4234bd2967d208d40ae09d934e9f7321047ce90a7227a5e649a7852f21e604ec09290629143026cb3e910d114205a404d967d011a3ee483f954920713ee604688a12cfa6394420816900665b4c04d84bd1f7242d4815985b09de14ac019967d011e052c28c887d11021f3c43081932b16427c85d867930aa42e27dcc4bd0a5659f4a199046811b2284c728169011a4b2406985490a565842450d8e52cfa441404dc03300ce494404d446b88e21d5429684bd0a3d026e04d943b272605a4019854908c24d3cb6991d52dba04ec12488a1011e052ca1c8fb921b214d481a846b221540d6832903520ce5d142b598dea1b300cc9a7813b2da64e4c86c98e92166409c2f6866700c663c286cc03308c25b74b698471272614d486c806309de4c0cc74812522694c0e333848d2f96216a86cd34f027600ccb69939321b263a483550d98cce638a7dcd0ff210a) (ReplayFast.packedGroup 6 0x3cc07a93cd04564d1a9bbc477097a4ddc8b25809b0121322c20c5c328bd608e0958dc299fb162cb744c93972a2e443bc8b788f23324c3c88c8f0efe33f2b95c25721c91e463be87911939324e3c6878b0eee324ab47c0cf01a20242b0ec771147154663c08a6eaa0317dc2b254d9a39a0f4c0485443a81a016a9b4c711069d4d06095806c9c7700a40a687ed000a5332715c0292d1d384636783fa9bdb27444e182b5137932f6012982283c35404b7141a9835236840f08df905a708b4a2141e185a6217442d918508da060417382eb03c236ec0349251004e04dcc3d808283c31f3c0288181197a37e40f08e1085a70144c208c091cad07860a181e0835301446f68e3b0cfa368470e805104b6009403787cd230a06e403586010302464413f8e2b03520ffc13d988883530144012825b00de1f3c42e87cd230a464413f81810c0201ac0dc8e2b223a00a43e889071982080407081a905a6050c13d4e2b830238ac9a08d329c770094028825b291d37b60288d618cf2009412d9493087a5232082c7eb020925d617382eb02c604dc08b495185ca0bac07a989092530514ae941e185ce0b941ff825f0745062650e8a0d06de29b2028ce2100a2117c0f08d6112ea15fc188831300fe00f4928845526da092448b842724524e4c0c48d33061e0c14c6d802300520b94037911d12521f3c0de885d12a2134cacb4d619c3a0784028846d1a6600a40c4969f237525d66998d612a3225d26b0c07f06220c4c01e8d60831337b46fc8311061e0c14189818931b537b6699807f06220c4c0108ded007a494422a936d049258426f6cdf91b330c4418298c71c76098c1224d3785ce0b9413398ce80a34da469b86b10626131c34e93eb060a1c0435783110b52014469e8d5591fa29ec2dd89d09a7b29f44e985b9150523f62db85c3139d0146028805311fa494269bd3eb0d5e1a7418883050b52290452185b70e022912234c20b138907866cc8da103c237b4234806b08be5d8c188830f060a0c4ca8c8d3729b234f469780250416523cc22961d0d1215fc2fa8d5523655466a5b84698492631c23454d9aec601ac188830f060a0c4c69b8d3d047a11a469789bb004a523c343961d0d1261142fa8d559aaa497e4a48dc09a7b01acc2b938d1a7a63fc257813523ff01c429a94d89c770ba4172858b03bd37b622f8181028225d20f0c2e905d6019c00f80272ec606046a68e3b03c2381c0118209008a1f0c3e793ed1bd90786bb18d4d0302078412494b71bdb4d9c6c441e186220c1417482e503c136666d08e2123fe3664a8c8ded03020b9c172925f309954669c98974a4bf0ffc0a183a2a3ff4e4c188830f060a0c4cc6d82491b3237b6012806f011a52d46994d99a72602346cc824904c635aca5b8d2e9b33631c6fc497385ce0bac0b18139022d25263a0827288d338341268df887b708249764205948218dc5244181840a06041ed97631a9a37b4c2d897283030f6cbb1818112e60954182831305ca0bac234885d0f9e01c4090972a88d354640c041e183c2076c2c3824487b70f6c188830f060a0c4cc6d8205030211a46cd8dad04aa252442e87cf00e2557409098ed1b3125260c0820508d236b434091ff1b3511a60c082051c421a042368dd1129206046e882051c420954037955d000211a46dd4bcd90ba216c3e7918524bd081623382050f9e2174c8043ab809a007a102c973040a63c40c082ad00e24fb40908bcd04da0eaa21dc43b2c2d25ce188830f07b625cac80d4a71ba1370622f857f0c45215e25888569023204415f436d821e0522102c1811ba238441ef83db055a6404139830f060a103417482e5040a370430f81df146a08cc3438e1c840b06046e88e1107be0f6c156990104e606e41878305081a0b9c1728dc11416286c30f8a31146a1b1c1b6872908ce37441ed82051b025af445594a6840b63c403887cd0fa21f3c421890710ba060434386751ba21804acc8d4525da0814b715901830263c46e882ad061e0c142068e1107be2772c78c3db030263c4c7fc97504a23842c78c3db06220c3c182831331b6060412698571bf162fe3a08622b0af09b4c635573860a0c4c17282eb2e550eae187830505ce0b941d183ab0e8210521edc3db2ae31184b6e553b8d0257eaa73c0e912dd4da671093eb1c39372634382152bf50f6e70883db03023744156830f060a1034355869d07be1d346e0c2e705ca36e65058a1b06de28e21edc18903023744156830f060a10341888df91c220f7c1ed93eb047e387410589c287b737e41568311060a08f469982091385062613798c6830338341ed8dd1031206026b0c06524a106066d0846d1ac206040a681232d22061642e953b10b506066b0802d030236e40c28d2708d235326dcc1811ac255c46dc8071024263b2234c46d00c20b9c17598ed024201c43e687d30f9e461443a885d0106052c6e0811e8303358412481811c42092412d8d3308d237e20c0c46d0042615cc44848703024c826e0c4e70a7a55ccb0b4185804206126dccdc92a2236e4234825f0492370409780709ac335840329369317e4614a018e189ac346fc6b098f100d211b429e94e708da020cc5fc02724a146fe23691bf26d118163ed918510b649ac23680610a7a049c2769617109e181428358b9a30a4da642d9690831337441ed8e0d0622))) (q (ReplayFast.packedGroup 6 0x7a416f88a70762208c10c8a1707d6038ccc34225855a120c2ac85af150a117403c82171512626c46b88bf0d1a18bc46c87bd2c562004bcc95cf044a281416491710d8e1a6451388a70762285c1f383eb016647e44c283070306610a112c3d90c5e2a14156827f0c760b645468225046e48fc2d68a270d32229ccc24559842e2a2422e807910020ab454285cf13aa0b241678a0514720cc43c6998b0b7a16dc53b8a7f0ab21312cc5ca85090651bc53f81f33136235c45f868d0c5e16aac4dc6f728be1aec50b80b914a951be0f586393135173e54282171512117403c962b10025e64ae782ad24fe120c03283350b86173c53f81e928de0b2c5028639313666263b7878b0a9629b2c4dc68d117a224c469859d0d221bdaa37d79908ba58ac100806524fe573c4008079042e2a242e78a7f150a170c16c946f2112442482190f7029e610ec2189b6a8df2a145448a390f1a0f5414c8a8d0f5e18dc8ae46c797a60f34c4d45cf8d8e50fc19a82010dbe0ab42418a850b9e0c6c184831503fa07ec5e980a7003e281416c849d144e261405683b9082205bc16f8a170ede26dca3798408b9f16a42e190c50d32156453b81bd142e47e419c85ce8d8f0ab424181e503ce28141658a850b9f28e43c685c3240616ac53b862f192e59aa10bca472b9e5e649e58a17055a173c2ed82170d8e29da2e7d5cf2f324e4c2e789d52cce1774b8645cfb312173c53b85bf1509173e36685cf14fe16e45425989a796285c86281bd14ee1b3420e8bc314aa02fc4c284a9099e298210bc5af0bbe176c2ea89d514ee29fc19381bd03d2085acc3c0b31309610e22e962b06c62f4c51380792b9e49fccc398431471661e40082cb02e6036424e8170b0870d8c1b28a17017202cc9e58a5530862612cc2d1f9142d660e5e9835b013a13cca115981862a0c1c11e597f84ea2002cbec15921a51fee09387e9029a00140c587fb27ed65eea3594af31654dce01093732ac565e6257971ab2ef197432b81fb0b514a7e093929eb2eb058c93258c5ab4e6312cb9c433231965c63198ce2b2df0084a12596d905a4da2ac4d49f2b11637e2979792ac7358e4c265627b1be576aa67c02b299d561622d993cab030a7c8bb523b89e613c49844c9988c658aa64bd5850d19316638687392b0248ea62ac6a70d52131c18d85ac929f0cecb30494b8ca6472a4a3c2e506760c82390c3d50e410df61be837318a924f6225844d0e4d24ee3d1876a82eb1af40ba945e86ef0ddc49d893d0562250a49dc2b9055e253a1bbc94b12760acc4a3436786ce0dec1bb8c588f231e4464d8c972c4e3262cb5c309063603f2accc02d28075664a579402891b500ca57848ca8a703a4a29416982d2212acb4c4af0a0146a601191a8aadf55bccb3c209042a4312ab7cf0304163b62572cae52add326e3a88c9aae570934b95577184425dc28a1c68122855fc612a97f0af0b1a04bc257878d025e1aba4c53d2e9156de12f95b6907f0ec441f52ad82764ab2cb2c45d2315516e04e945aa6d30ef49b44d37880234dac72d76331c9037e01a80deab7b098cade5665866a5992726c0511c990216239808491f7117c47d554f88ea553aa11c0692845658e38e8456b2c31f6c3e793ec8f931ee43e4595f8a7256cab1ac6f32c6940e60119038b29f008cca7595d896a4c22cadc587046610940f180b700b5528e23394a32461656601094b526415cde0199736b2af052c08c5955829653829d8c65d0cae09fc2c893b0b22b11b4c8a595388de00acb1bc52b2c6d654629684ef2a91653ea1290f4b29b11dc0308826b29711fc0499529248965261f2868514694cce23c93330f9a535400080050fd95b463e796d0aadf5c5487c44f789ee55baca3c435148521fe33a820b11c615ac43f97d8a4cf10d4933588f88c2623aae1c0232b856516231858b2baa4c1aca1c7f102bd65061429516b0d74c7401c829b2ec261aaa77d31d012653baa9dc2092a75533e23394ce905317b4414919ab27f093c0e1593d88f6126ac9dc437231564e690c82a0b26f195c90c92ceb26b211442687cf0f961f849f69560aadf17b4ab759338cde0a148e3593185b200dc01a889eb25f4724b5c8426b25b1bcc2ca8cb4afdb1f6496c546388f2518a86cc72d21b1587612a97ec990b326cb0e8c8493cf27a44f6860913cd64ae07a8143034964a63798cb6b24f04d429859258de614dc3c95923ac324cae99586478cc616542f684710c8d64862768523323f05649bb591d82964d0ac8dc01700b1646600c8058b22f5364151561dac4e325cb1399169937326c64b96272c39326e3bb877f0ee6326ac8bc7891a39589e3c6877b0f0a346a326d6272345169e32681fb0b4d512eba38131289621e400097dfa4e653521abc4f306ad58debef8486a6eb4f149ba9636b22b14ac2439913a93e4c62c88c5672e19643eb868623095e4f22c86c29b11e9642e21184210db2156c2c75909849201daa51c675230a528ac83d185235d641635984b50959640e3ed884510ba61b4ac459018bda19a4bbf58ff8d9e1c02c78d1ed128a109ac6dc53d0d02585c42e926b12225ed295dc2552c621f543e988b110ea4d5c21f92bab19f49b49755891905a0d3ac44c02100e5587e09f961eb0f707dc2b085a8b09b0534a35584580e21f543e988b110ea4ce699c8616a68f) (q (ReplayFast.packedGroup 6 0x49fc4008a052b9e004422e90450936442c290812588de0492008c24908ca11f482290c722163fc43988529029e4464008958d0fbe2204bc84011940e0014008814f1c46388413f979110fa221c3f587ff0ffa1f84083944506d20dbc778818d037e0384100993100a9281ea0c87eb10fa5e42502c737211527c6bcc927f13e2420a4f9d1e32b6127c6bcc845d2c5640f4bcc89f091b314bc27788d893e3117403c812113af13b429c89b7a1ea23660a7846f2f224dd443e800b2f9922f625b970c914f1a5c8f548378aba06da382c6ad0d4e13d2363d26b12224ce235ac46f24591a3e5d78b9d0c762ec22efc7ab0a95158e0db86ad0d4e158cc2845598b722fd210bc2170ab22fcc2d98bf68ab317042dd8cfe85e3325c37b42178b8616dc2de8bf0818b1174b1588012f324e4cae782ad24fe019410b874b23e21dbc06282f10bbe1d3438a855915062a1ca9887a508fa29a45118171136614449e590f506ca284a2acc2ad0e961dbc2ef874d0d1e0b242ac45df8da61b2c45e8a2514ea173e19288368ab31d2c35387150ab2173c38a87050d4e1ad4a98847b0bbd1ad61d883b313e5177e3b784830d6a0c9c5458a0714521e9431c83650602177c89b46b5914e1b1c50186b513fd229e5458a810d6b175c26245cf8e961dbc2d791ed098a1ad42d88a2113fe173c54046b5943e27f453c85cf914e48d4b2a45598e2a1c144a7874b0ede120c4f8855914320ecca9695310b9e23c423d85af1126091c8f68a112cda283a347c3d90e961dbc15682d90d6a22f43a686a70d1e0ec44db87a52796126c4df88d908f645c42dc8a10936f2854a98966106120c1c8da48bd8d961b5c50a46b58e961dbc19286b50e9a1b4c3658a2514ea20de4538365240259ba35ac74b0ede1c1434783b1114e0d94c4888368d1f1c5438286a70ede120c4e08a292a620edc23d9171144216e4193c6370b9d0bc606283d92f324e4c3a5876f08ba58ac8f895cf055a120c03286ef064e0b6445e868f080e27042e1984111ae234445f881d0d1a0bc431781bd143e47b4369874d0d4e45c421885e68d1f47c445e83310d1e0ec41db8a0914521b5c38a874c8d1f1d2c3b784830d1e26fc2e188d90e9a1ad434c86f711ae22fc346862f0e4245c4b9248d989061a9c38287152a62286423d85cf22e218dc50848bd8e961dbc511840714261a3e36b96610e9a0c2418391b52a61101e1988406864f0314198979927261d2c3b7845d2c5647c4ae782ad129e0c9c511840714250c9eae79799129e031419893930e961dbc22e962b23e20ab419385af0b7a47b450f8a0f080f1af491e4327ab9e5e644a788010592031419893930e961dbc22e962b23e20ab42418327080e1e6c38a83010e9a176435a86f711b21ef434788a713e251bc508468f93e651bc51044078662101c2ac817506ca28a431d89f28ab327c431d8a18880f1a3445e88bb11a648cc37b945f0d1e27c4a968a18864f573cbcc894f018a0f649c9874b0dde0cc43b782ad090647b419387b3080e1a3445e88d30dee517c35c8a0e880f5e649c995cf08ba0194203953131e1101e317824709220812193c6ef07b21d2c22e879b0e2a126c18089450e9a11ec34d938b062e47a4263805311910316bcc93930e961dbc22e962b23e22004ae782ad0906031416482cf129e27d451a8a1b14160c9c51b832b080e517ca3788d7146622fc346862f0c7628ec3cd83010bb2091a203c5af0b7a47b45184327877228d43a5876f09061e643d28a3b09360c04388863b08f6177c2e791ed048e28c42d88a32818b5e649c9874b08ba58ac8f888012b9e120c20380c506460cd41939661142a1e9c50544078e961dbc15689c313a227043ce82cb0f4e275c4de89d3077a1c4431d85cf0b5e16f48f689cc818b5e649c9874b0ede1174b1591f100f2573c156927f090601940628a3514360b642038a370b86156446788d7246622fc4db868d0f360f54317938a936f28d43b7848314760ef438885cf0c6e28cca1f964911d628b428a89a902e20f4c0458985af7e007a475c4a9003e037426445598b86610437b8a0b0d7602e45154407946a1d2c3b7845d09061e643d28a3b093628bc95a847b08fa1a9c0b89171135228ccb2385b90c6e1562062d79927261d2c3b7845d2c5647c440095cf24fe1e7416587a92cc61e9c203849b08f611f40b880c5150626d45458a0314d618ec288901120d2053485740c588ba58ac93f849b08fa05c406289f31402269c4fd89f1140e591c4759840818b0ab424180c51452288c504863b0b86325cc2040c583ce1174b15927f093611f40b882ad09060b7c1dc80c514d226cc543964711e245fc26b898123c62942062c3b905be079c2e180c50e221b1e31d85cf8eb215663468225917e23ca062c5c30dbe26e450c9841119e235c4118807018a031c10c8987007e03f210bc80124fe085c5448a850ab26624112455986620cd451c82cf13a908962ac8a8508ba16bc10b8a890dbe01e4b1588012f320ab493f84833136233c46b88bf0d1a18bc1128a3905960b3c50289d50d8e51bc31d81e7144e29fc54682df07720f2c41180c502e626dc065876d18aa2982112c2ad090615642d78a8508ba01e410b8a893136235c45f868d11b21ef440388cf0dbe2004bcc822514fe18e431b8a05151a0b2491f89d5144e) (ReplayFast.packedGroup 6 0x1dc60c8dc312b20a5464983f3015248047208dc70252361a900c33d2fe64804c0782d4a58f48147a3812d1f21481609a90f683bb06c40ee511da40a04d4c114c1998320cf488e85872709481618e831931ba04b46bd51cb824e3eea60ccdc30242156419e82e5045a47e434a8077183245a288ecdc305ca531488e85e1279607749dc81b1113d44769028dc382424d3c19e94670ab20a548e583f30332102c96382cf12b24ee46e19339025a0cf47a3911d31b94ce614a8d7b1f225fcc88ecb130bc1370e8e5855907e6066496380f50492038409a812b1b863ad4bf98021052644747dd52c7824259ca8e5c1210ab2472c22292c701520472963d1cb088e110c167895902420a5419e82e51eaa48f49b5938523f24f2ca6286990bc22c4cc3e85aca5875b0402780fca39704845bf916f80f23d525bfc1210ab20cf417280a900f230645b78b7f2fe525660348065016e45bc7aa81a312b145be19e80b700d20194b308f5508164e343a54101921a04025bfd673023a06648e5816e8db72cc45a7837316d90dfe1bf90f88203040436d80b70849179e8b7940e82030cf405b8101271a47e2080c33d23f22dfc20593b90bce156405981992ce64dac1f980a9052a1d2c08082cb059a4b0cbf98dc71b0e04ac5f952c3836207e4a0e81dc82032dfc205833d23f24ee42ac80b3033259cc0d1830107e60a5405b92c3195a0402961c2e50dd24b1a080c5e70cb24dac172810118164b0c963d8b705aa076421252c39ce639b4725967d1cd104067a38fa91f56612408045e7845a17a42f381d9240929665378a590a2a26c2902cd0305a9324e64998d11e8d324e6499057025e409a649c1290246426a5bfd2050ab202ccad4833d23f24dac60c898e8f0f324c96187870ee62dfa961cb970f162df291ed23d2136049c82b523d826604b48135205867a47e4902822b01f948161fa833d015202cc8fc82950ab2038490298771bd603f4046936b31c636ac6c385391b8e1fa6a0080050fd1481617283f5281e4fe214ac5af2c820a528e5c44b2ea525565b38b4d06e62cba482c905129a2c842db8b22929b170cac14905964a2e442dc8b8c82df0f240b74371920a25344aa83711271355658d85bb16c134f60278bfa916f1ba41e597f2852b0a5445b4a71809e00f496385aa852b0a545388d031aa934162dd8a7a91fb23f44e8429594e222dc6818295042d340e1e386eb03f65fca14ac8b714e216bc19e82e5052a34f2657c5b914f90a563758295239505bec71816e98330f241f996731ea92fee0d180fc916f22dc53882d4916f29c445b8bfb0b5e0cf417281cd03b2245c5e482170dd62c4cb60804f0b5216ac01e85fb08fe61f2538cbfb04564fe45fd81d7116e0cf417283f322f229c245bcbfb0b5e02dc19e82e50ace30641158caf07e645e445b8cb1a54610e2657cc1917f608ac9fc4c198ace16bc05b833d05ca30642138443088e32bc3758b1330fa16aa657c567042d32b63758b132fe531ce58d85c116c930662b380b70892109a5fdc0b717f6112419e8bfda70a109a5fdc33d23f21a6434a80b32cc64f2c9c285af0ab20b9496197f3113e0f2c60c8cad0b522fec5fe8c73170234046818d0506e21dc487e4bfda40a29d25fdd23d21fa2fec2da961a97f729f42e08bfb0ee22ff2656c33d23f21a649e593850b5e090c2d48053116e32c465685b7195d22de45b8a4098330cf49e593850b5e4ce4167824300a6306299cc33d23f21a649e593850b5e16a410b52c3867a02a49e59385143e2c4c10b5297971a16d4592523da47a0dcc1bf8b170b822d5a91ed23d06e22c9c2e08b96a47b31dc2da8bbea40b16ec4e64bf9970e2d4c1b98b34962707dc589474f86e653022acc33d078a1d3c91e91f8842f085c5fc8d070ab23402589c1fd2d811d3e1e2833d05ca02cc589835b0d3e1d3c97e91e089fb13fc27e8a4c8aa71afc30486430aa51d3e902833d078a1d3cb604bf39b0e39a4720825d0e6e2cf25bbc25d0e6e61125b7cb6f1ad204cc6bd4b6f826204d46ec4b13878a2c4c9918bd29627112c5f94b0d878a0d6a585cb0b161a2dbc28a8b7e961b14442878b7696172c34585850d16254a0e01d9592852700ec149808ea47b1a5c1ad4a5589f6265427c899089f7267c52a84fb14d948d602f942a8e9f06c43a7522da83a4e12900c33d05ca0c840f881ed2d81287e0f88a1ea3e34f1c9e251eb91c6527c8b251db80424b0a8dcd7df10f146d621a803314cd45fe28195cb285a50c24f9c46113e545c60aa84e908da14f43ed885d10fa021cb7d96169c4314dc396975699ff1cb49414c97896e504a62ac27500ed2fd6011821132f92fce222998297e30554c4b4bb1805a4cbc3369588973b17d4049829b2db655fc04a865d2312188a546c02d08e64ec2540c6fb23921b2c3114a7788fa5b0a519d4d702624a5a302c46d029a18140414a2982aa518a3cac47f0066024c02b805929b25a3c3ca4a25a8d6459428784869443074c4a74a1f83da007a2aec55d003d286e35c85bd0ded2856156830b0636103411e8dec941f1c743b24a0b897a14b426f4a07a3b60a2a502c06708fe46e24f8c4312cfd221ead6850a838b14f4a4d94a68383024401c84c8831b0e6c3a540c5a8b22342003c1c5000e0702008c0c513e21cdc9c9845d2c5601e409080c513e2))))) (q (q (q (ReplayFast.packedGroup 6 0xd4a059c5af067a04040278315081a067c0d180b72c821d3c2d7964116262412027c04f0b5e590402780b301520dd4080833d09f20fd422483af245a26e21d7c78706ea02a4059804f020213e42d783c9125e0ebc1fb8a7109f90ebe19e837501660ebc0274551963625545a18b2f055e439227cc5af067a08fc8f2804d00a60724496801e87ef0fdc94b8b8487ef0fdc58f85b316410fde2dd85c117010fd602780b306ea0cf41fa83af875e4e121fac0b7084d0ebe2d781d724062412112c80d0519013e19e804f0dae08943d383fa811f00cc04743738c7654b2112c101009e0dcc11280b306ea02dc4ca84d713210dce0d183718f52104a112c375016626720e8ca4d1321013e02788b7044a04040e880f50f5a104a0e8c0b3016e0dd43c3833d01fa0fdc52c404f867a074405983750f0e0c6417286d1279607341fd925301fa013c1a9c8ff2d81013e027898e844b074405983750f0e0f2449788b7020215640d184130ede1eac4c6833d016e0ebca33822506e22d4c5878b8916d22e145a88353163e074ccc0805316bd0dc61b8899a86a71c3416f86df03ce0cd4b3488cf105a48cc411965102ae0d4a1b8c33d016e0ebca338225016e268430486bf0c76488c47788f111e6223444988bf2cda1a2c159899d132213342b68551132626244cc916d131d08965ac8b9b16962db45c38b93172e1c44362863b0eb223c44699669164e03f40298b6683a325640598375125e22dc080855903a2159c1b88b4106e60fd40d184130c4a1dbc1128b3d1726182c8764225844a183c5728f8a844b2cfc59c863b24461824112868a87eb02dc36d856707ea13e459e8f750c4a2b921b9c559125e0dd44ac80b3020207441b88b41166a0ac45c9837316a92cd61ba80b313152cc687292db21f10dc6872856713164b6c31290f883a325640598375125e22dc080855903a243941b893cb166a075c5988b2b162a0acc59c4b35968a2cd41588b8286e3439405b833d132e4e140eb837116634b6c87c858121ed0dc659e8b31167e2cb459d8b150d821dc4cb688cf2cd1074605983750f0e156405b8bf90db607440d183f707ea4ee426b8b6483a30cf49c281d106e12dd62ed964086e315641ba80b306e20cf407e96c1009e25525b2cb57172e0dcc59d4b4196822d2c1b98b2a96a31aec3608b969667170cb34495986ea040405b89590826068c0cf8a5993224ee4ad04a4d89ae26724acc37501662934aa18101015201dc059827512b2263a526c33d05ca1e1c18c925301f90fd65a883f516f928866aa8b649373265c4ce85c113112566032804f003e073403b49398a52149484844fd98e62d7a1bac78707921564090967306ea068c09084fd088e45ba27ec33d02020dd40d184130f523d5427e8c1928ce24e4288c4630c4513f61ba81a31eaa30640808511067a519c08083750346104c7aa80650f5607340e984fd1a7a5b02288c60104e90dd60908787079215641ba96730a223d5249cd0f9026604b4814493783661aca493c0b709f5144605b84fb024204041ba84130f4e15643c383c92ce6048419e966100ca01dca338a21039a4b0c27ecbc90bd248f227dc12109fa13ea1bac559116e1e1c1e483f7277202dc09096730a2243d4499954324fe1d2c9248a1d06ea29b2288c50d22d61a6c35487490a22293427f8a6c8a23249c2888a8b09ae295a493c9ad09ae26d2286ca59124e26e428689ae92674b4487a49278a1e14445314787867a040420697f30ab206640cf9673034622dc49386ed0f0d24be45b81010ab20cf41e3840d2fe6068c0cc819f0dda59cc3c38927a6ce447214ac19904370f240b941ff878e07e4bf941018152086c0ff81010166249c4ac833d009e03f420584592492265210dc1ff089211142218447277e0404059934f124e256414a833d003e086c37686950d3e1ba48fc874d039a2fcc21a91e10f0f2c2c70d421b8ab202cc0ff84430892007c2228447277e11649a7892712b21e1c1f9840b2fe61d2c0d8827b2492086a3c3c1ff088a0404224801f01a6249c221855901660cf4172930b02de111c9df8459269e256414a80fd086a590449788b7113e2c2c3a5878722a124be0d8966304f6422410d853d21e64504bb2913882df06640b7492783fe04040d184930a911d3e497893687eb0dcc599421b96a22df43a78b3283ff0cf40ff80b717f907fe4ac80b303fe4ee41fa821b13390fd60598959016e264210dc4d7043625640598994843707fc9dc833d12b202cc08081a317f634f402988ff16ea5b020ffc33d12b202cc0dc80a902020a54156840b01fa00fc029804f03fe0fd449987a916ea007c493893512720cd4b32920d04352dd605b81cd0362620437695a492670fd419e80b712b202cc080840b01fa013c2ac80a9011a05bc029829505ca24bcb60922d036222dc44f86ed16162dfa497c92f09ae24ca1fac101067a102c07e8053009e07fc05b895901660fd45ba41ff85ca1b9cb2085db113e17540d881ff03b92dd61728b6b126e2decb6084cb03622dd4376889e87eb040419e840b01fa013c02983f5015202cc4ac82950ab21eac3d4893716ae2e5cb60922d039a2cec9008373298a39025bfd4c51cb107fe16581fe926324bc49b84cd126125664ac81210ab202a4b39811d033211145bf4c19824201da4accdc30242) (ReplayFast.packedGroup 6 0xddc1c8838106c65fcc0f284d7007e02cc306816f033206545de8c6f2cca0cd42e188c0832b07fc35b8cd5032a5484664882f1a0623bc9118c4883ff1c3439c8c5911ca0ef44698cd52cca2f720ccc12702563d4cb89909682df0ae41588bdd177a2edc681865f0c6e2f52059cbb31856309c6069665066a170c38386b7077a233c46b88d12466201c4518759043219a439c40a983460cf407e833d009e0fc4172917902ae013427f80b7149e013c1c9839100ee02a419e855907e20b940ab804d09fe07443d1876f034602dc1bb838106c602ccbf9823b02de287c1ba85b712b902ce03b84ff0166295c6338195877a18dca9088332a3d02ce093812b1ad1013602783f1080202dc0cc8395067a02cc4af819517b6075c0548a1f2fe608f4350804d07e906560278363072a068c05b815701660e0463887a319ae154c402837719a60e4461481d107e20cf415c83350b8603f401f821903ca07a4bf986eb199502ce0e887a3009e0fc4200876f06ee0e441c08395067a02cc6078c7b18fe06543048bbe832b013c1ca838101660cf42ac8c6a816707443d1804f07e210041bb8395016634740ca97f30dda13346784195863a013c1ca89690722310419e80a91626287c0ff8d15180619646298639057243ba059c1d102ae1e8c02783f108021dbc0d1839107260d8c1de8711052a233c16f875911de20bca90812702560d3c27d97f3032a07bc0548659016601f47af44fb80ee35a20cac04f072a0e443d183f10802065418e804f01521e8c0d1839107260cf403b81ff0cb23d7a1a7c04f07e2100419e82e522f213ea16fc377009e0e5431d863705be08042b68c511a06344a16fc04f072a0cf453f82e51a0645e45dc4295905a48cc2f141d182ae1e8c3b780b706ee013c1c0839506c60d3c16f88cf105a48cc0e884ff1a36178c63c41d199a231b4388952103a203fc14a8ba0869f345c27f8ccc85bf055c02780b7072a0cf416f834f09fe2f5c2ac8c9e869f30042ac8cb885bf013c1ca80b705be055c1f884010ede0804b3485bb069e13fc27d8cc6869f080402783f108021dbc05b83950ada333a16fc6bb0d6e333a0abc7a3009e0fc43b780b706ee0e441c98381072a0d8c19e868f0c1e24d45ca8157168e197c3218cad1715055e027836307261dbc20083f1067a0e541c0839106ee02dc3d1868f0c1e2e445ca8b930e1a055c46786b71a060b7c591855916c50b7e4a6966882af0ef436f82df105a48cc1a795212c921d645a380ff0c5e0a541518b1103ca07bc0ab8b23066a208a307c33d009e0d8c1ca838107260e441bb80b70ede1e8c347860f16762cf459f86b70e1a0ef434588cf24661d6491186371656340c59b468b96762ccc58a8559165d183e307833d009e0d8c1ca838107260e441bb80b70ede1e8c347868b17361b1446786d1164e15645b346c58e220ef44169233069e1d645a586371a062e3a345c70d0c1a1ce45a886b716d5183e19e804f06c60e541c0839307220ddc05b876f0f461a3c47288df11ce234c41688bf0c1e080436286d10e1a59941a78b491a06241434546d18402013c1f884010ede02dc1bb8393072a2e5c2b68b6c8d170ae4b32860d171a2e6431b868a8d8b2cecb328b3c8c1f237c416833d009e0d8c1ca838107260e441bb80b70ede1e8c347860f067a013c1c98559131d1a3e5968b5516b22d6c5a78b570c1a1c1c5a8873911ca234cb328b170ab22d32307d36916510d3e1dc834e8c130ae42e183350ada233c46b8809100e18246218d0318ee07a410c803f17f5182615c863b03ce0f0414645e3809e0e541b183bd0e220744a90875901fe0a543478baf1a0618dc5d5456d809e0e5435d8b332cd216ec27d8d0e8aa71c4441681d12a42154c5d1455980a62fea2a9c0ff05290dde0cc8b7506ed15461e5835883ff0f1c0ff953284433e3c3968f8a833302dc110842482df59cca1d816f25ca112c0cc450da3ee093c7b144fdb0d2422a1fdc3c9078e023a1bbc6d10dce013c19e82e52c820fec20183f101fa5fcc113940e8443013c1c98395067a088436883fb0f560d42110c22106ee0cf40d18bfb2dd2153a1bbc04f07260e541a84221809e0cf420180fd00a6013c20183f10802088422284268443013c1c884fd05ee13ec10b90c5072601dc1c0943b044106560ca921306ed13ee0278391072a1bac27d44fd809e0e441ca85e1298a13ee68197f316260ddc0ca445588aa007a27cd61d23ed135e0d193f8843f087c0ee43f585ee06dcb60422184420dd61ba8f470262409a1d7c31d2ea50dd6093812b1eb5066601d819886a73a1c7c482111ec90d4627d8a54844326244cb81bb1315066618a831d033107b629b85231f4d066603395332399040601d80908167112450f404f82020cf40278315081a068c05980b703da07c40548199003e58fc48f84d7121d06669e582212c8102ce19e8101009e15640598351062a10340cc819f081e1e740d183532ce64d9c499435381a614321a8c0b3067a04040278315081a068c49341d187760d42059c0b30202013c19e8315081a067c0d180b703a22652059c0b3067a04040278315081e10340cf81e5063a15649e586ff0f4e06e40d8964106a60dd4b6081ff075e2dd44cf899b131a26844cb855313310ebe2f194670aa10dd618a8015242647ca1a9c1b103fa)) (q (ReplayFast.packedGroup 6 0x1f96012889127f51eee2f6866320691eb612d92608f0f198ca49455f82e60f5c32c865d0abe16a23a7c58b28ea4e3239cc47b08b629dc5ce91ac8e3300acb5a80448dff14ecad746fd89da04ac29a805f090e21743e7926b109e01c430397568dbf1c649fe46db887228fa368c29b2ee211fc116931d012a0b6400c98628d8b473401c82d52ec262da35dc7992a251ac61a286fc8d570d143d58e108d4b0f2c967468f882259141e2811a8d170f4cbc7464d8d9e5b5a31eca1f00b50bfe19787e505fd18ee1978821103a1eec17fc83905fe03b206ec10d1241035e06e80d68c631cdcc0f460f895e6442304c0bd017e0bdc0a445ad897a10fc21e852b0b5a220428b86330c7a562ca4f84288b5b12f421e884910c218c2113c227006e00d4bed422780ae0164113918289f714b4aa4444f89d2148c28343938bda1ad2169c2112bb908662f6847910b107464b287cc833338340bc81d1011a0664b40843325ba12bc1c982191b66397ca258df2843302340cc96810866116424c817925ba12bc2279251004e0e4c17582e7306a0c4c1878177023e0c04290821905a604c4304886f230a553c6d3984d1b890b4e25e8de084330bac1738199086660d4189808d061e05e4b4092dd095e0e4c0bb811f0d561db435884c706221abc2d684fb0432366c6da8de084330c4c3588199098e0c4435796810b5a10cc22c8499011a0c3c0bc92dd095e113c9288027072605dc9f183010a4204c430482192a9e21e416993eb1c0a49cca888e5a87271aac187876d0602148434e830503ca606407a982d0242050c0d086fd0e9201741159855072613a4281887924e601cc0128df88727321473142199cae553c7354199811a06620e8c1d104320e4c70e421988b210c48d6845906220c4c10c84988c1304c417382eb2e8e140c27384ed023e37120e8c3931c3a383470a805102f20b4c0e8825b1bf1135e0b192e283a338340bc860f1c2a0b4c304818100a2135c6dd806f0f9a210c0288d331c325b8cbfe85910bd64c140e844d780be0b9c17584d702c6139c97181171082048403981d1104e1f32307c1991c1915b6394927487270e4c2b6460980420094697456d86220c4c01e86af0b5e16a434e83050e02494448e89190b6e247a0ccc19902f1086601e8218872716bc70686af0d560c441878305072611fc14d856d0b52196c32c844706b22374205990d05ae090c0ea93068adb11fc14d86af0b5e0c442d4865b088e15b4189830501fa1ac4263869d0e0205e404a86090936183621c84d08c13052c32d84510bd6196402f830f06260b9c17585212d4e1e8c0b982d9023a080409094530d6a37822b6c1811a8234a424e8095004e052c6a2855389d24dd21c9c0670b5e38340bc869d060a1ac418986a50726154c22c847d09365d1438084c724a2009c2b68d291aa21654997884524d6182467284bd1a8918266a284bd2e8e136c57a45e394fa63bc52d456d8a4216bc352805f0ada535c6f98595265e21244408de108e213a425e86b532e2145a2b6c0210f9a1f4442189072e7e4b046f9455383022f047284393872618040288e15062216bc1828d990486117c352869d0d620c4c23e849b0a8a1c0426385531aa239ec72f8e0b0ab31bcc25e821117c9154e18986b1098e1a7418285af0e0216545f084bd1c310e4e706806702f20e4c22c847d093614842a29251004e017c188830f060a0c4c2a985591a9a396cc6595491cf1156618986b1098e1a7418285af0e0250ac73d8e5f0de619dc25e8ce88aa7139c27684e909ae37121c9c05f1c9a0e4c33c85590ada154c09584670bc617b433c805f292252b42928d448bc752446a8456d9c9a017c4b988412986097439b81d129e9156627384ed09ae154e693950b1b95135e17382eb30a50e4e1c984e91c890fd62ca866319650e4e6a0942f1ca105e61c983f51afa116426b847d093614840bc84331a3e00ac18986b1098e1a7418284310e02361435783110b52360427493c5097a5734425814b1172025413f829b1b1e16543238be11b12090c16498c689af0e4c1fa8d7d02f20c4c182843306220c3c6ad803d24a201a4c6e99211b0105e61c983f51afa1164210839307ea35f422c86af0d560c4418786b10626462c24c98351b1e16b4263847d1b021db426b973b02f2301c25e84fb974e2ea431b8ba489af0e4c1fa8d7d08b212646c0847d06261ac4263844f06221abc8c585ad1b1e12f405a93e31b0a4944978803c87eb004470a43f1886a60b21dec595097a2f821cad16324c10e4e0c093671ae10e06151809486ef0084bfd43758a525bfa1a8c4592cf50d3e05a805c866b49848be919a85bf051c93b429584ee276211ec45d2c4908ee14284790c990866227925083ff00b4c8341e585ca0bac8db41d18bda389a0bac32b02e906660d48e14832b05149a7416f942e0d94513404b809655d20abc03700b102ce47e89d281533414541404f9272424a026c04f07260e5402680b706a1013602681a3067a02a45fd84330a9d02a602681a3016e4b742a7404d834602dc1bb804f07220e043b784010f46055c0e8804d09fe02a405986eb02de2ecc6158c27181a308cb3283bd0c6e595c467416f89fe0e441c0839506c618340b78e3d03325d54a1d8dbe816702a40ab804d09fe07443d1804f07e210043b781a3016e) (q (ReplayFast.packedGroup 6 0x15be09d84ed204115865c884388a87098c22f858b260e08b4b2f44a389062f02171c1372ce50b8617082e3002507ce0f985d32405122e9ad84228877056423b812b27fd0bee2519535098e158406b41778e5a19f40bb84af05f6185421e843f091622ac28042fb915e22c443a8863087614020bbc67d2e1a159cbea854281b302742b7811928b605dc4c480cf01b24f7417d80ba987f314c62090c10a72119c243885b10f630fa620cc411fb237ec0089277217a04840a38801217e09d41ef98e527d23b54cb38c5981d24a949754c51a6aa430a620cc51188240b2629d02b2059314609d92772182310e6218c4982aa430a621c02d01051fb601684730fda0014a004c4188e600b4a5487df110230fe5cb90c2987b2624c668176961b59cc9a184f3161907f619d81d7270907de0fb81fd003d30ae967996306b130a62b598b12d05308e233959e8b8329cc2e08a829833148c60ac4bd0a2d3046274930c981f05cc58b4c0d88f6125432b879f1795301e09193953099300e6ba880b8cf222448f58f670196202a503c3c1140d30063e6951097fb13a4a15480b877e202a5fdd9672252085410890cc97f35b8cc2f926097e7238c9bd948e9247008449198888e33008438c48bf84b222fa5eec12f04ba01c25edc02116b704c45ad4bc98eba1eba31ac48d02aa18d25dfc4673166527c21647a1a16640548a695992281104642d88e2868b0f2c1a287a10821205618588148def409487946b7827e574a1f3c2b507cd031635b8331018a1bda5dec7150d964e225dcc25321152ede186831908192ece5d99123228645025d9d7852f0e44ba5d7d62521c92eae78c87371e052ea68918595224d2e9637386e90f5d2e8e87382851fd52e86185831b04892e760f293268aeb17e42ba4b9b84ce590a5ccc4632d750df60468ee886870d0c5fd437b86f60df25cbc46f300d2e5623e9544831b1ea40c6493b879624ea5c8c45f29792e3e14e97708d631b2c3584b8d88664b725c5c7a30d490a9e1e582a6810b00840424b8988c6643a47dccdf11f52e1e07b97e8970b199cbbb4b8380764a325c0d87725bd2df621a995a96f719b4bec4b758dce5eb25b6c9512be12dae0ac902096d30e3491f4b678fe6203a1e3c3c730e12d961a491a496c75d642834b5fa81601ba5adc15527fd2d6634087d696af13b4be54b55a30a210cc364b53a44e4a1a5a8c0e9169f008488f4b4d8402038402a4b4b842a1f620e6c073238214220c1c1cd003d03b6063818301d92d2601a84c6968f515c2704b45b226562a5a1c447321521a6270886910ce49ac421924b2a712d062fa847b0cb92cfea029290967b14bc0924b3788b62cd62a2889c96671a0c8784b3188f61e9e0fd92030cad1ac63d386b0965f27a44dd82b313b12cb605f839d27952caeb208bc5017d2ca6b4d986110992c9e23384e12c1e121a345d83726ad0d1e1a3868a84d709ac03b44dda3ea136426e8c268ba31744b014b21886a16a21e4c3c9078e025250dc0c7076a208a0cfc19f25090b3e1a082cf08190f9e1d983e690770ce41c8840c87d70cc41f5883b14351f5e3eb80709637130c06f4b17a82e025a589c01b01751b0e8cc86c296230ca4177404d81de01320fdc65703f61972587c45f0b16189a53fc45f084129c6c3d801e8c6b13a423680610a7a45c4ab286350c66021cb19851c94b317d432b4a578a7e6262348c25121f115d639d86228ae315c4348857492b3092440084f98eea13e47bf493796622b941298f748eeb13e4286453b8eea2562025c53b00964d8a345c1ef0d151d0e39e8743271a162c25a89371299295629a846d1fed293e5368a6b0f0a28ba526c68104aa5232513c5ed104d285eb018ca294174cac9f349b98de6282a4d0c595233a5cfa4ccc6f30a5a138a4cbd44f0c452646126948c931f0a6c16b498986160c1c0bb4969860e0c2c0cb810d02e50e961d28c0521c91dd63ba8c130ee230423bac77b0eea30f24accc41182a1e1461f439d873a02f24aac3390682077a4a6c26d29d9184621f8610927313a439693f4926b082401187d8926704fc1328076925f0c541838244924f13a423a8440883f116420f49218bea116c540408388da62e40414919a4d6213ca7b8506921f149427494ac91ff139c28048fd8046534a473c02b008a16e4b7148e58e5a5fac67f48df8a4a13a4b4b48d788b2234e21891ac91a362dc16c48cf895e5a923c3c5ed0f0d230612a919b115222cc8c29273235e0004ae048bf849e439245bd23b29c1228e9d48163026e112c99f4891a8d652bcb4144fd89fa3d42082c1050fb5223634390b28dff095484586ff049a162c83946ff84a20934124907321061894394873d0e861d04847888d210a2244846853b08be4e34a5e84af21121bfc42e926b0a0213a484348918a7637546e894f910ba49aca7697570366408435984b52e6122369c390732de618943a0888d1d8a5abc846837721112236b79821f11222234449c03329b12236847908d0ce60ab47e382a511192246847908d0ce60ab415195f51f8e22361428a0090c3556c0bb4859a9b205ca420d69b278e4d72242d29b090920e698384d52565146623384bd0a5614623ecc02919821f648d7483389d24d8c3968527299222ba417c43732c920b629a8ff6904310043d7480788fe61aa402d51115d9) (ReplayFast.packedGroup 6 0x118c502810f00f10d7e392835e8947082c9af400b80160d949a791d50c024234251813f04ea499cc799088894755c4810860104ea499cbd5908910b6543a1b2c0c91d8906fe274851880174d3c09091d50492032476290812116423433a93eb23be5c4c84490732106082c471950910ba218c006800100161fac3ff8817037e0b1c1b29381193d08de11b98668377161c36840c997f206eca50908917f206ec011883901923d421dcd915210d032625181bb17f203241dc465198f21216011802b09090ee61dc8fc6890b216c170885b195a210c37196e2877318bc63c8061004600ac42d82e12942374c65640c9890a128c0dd860117f20a6c06480dd04071bacc1d40dd853611fc46a81810a1e099498e8039090622aa064c2ad0c5e01fc14d92e30302143c132934f01ba032433e908e8193008c015846711c657ec0f0891b1402288c42d885f0406083437182e10772210c48391dd019254e2287c47f100e01ec2238cc4894706ec5fc84a3004600ac84686672d66078442d86e31f8e01841708c84854f12f47ac41bb98ce2fe40dc81bb054e3d7485984fd27a50a9e5fc8023090a119c15385f50ca227bc53c8c6f27f60844afe93d30f821c6486988e70d0609244218c7f2e16121ca9c86550a1e0b5c3ce90b098df18bc6f48de5195a31ba53ccfd10422524422f95f931421a0c5cd8fd693df008c7ad8f252bfa239c6048f588ca30a9c5fc848500565b6c2c896e3109a1f2c8dd9088854f2fe48469303211106ee6338bf903763d740119611037213f20ddc5af18ce2fe4242802b0afe06ec3178b910bea09241338dc1054e29e44f798d324c24eb43e6820118fe25943288bbd0bc129e60118fcb1e4a52d4c9341bb890a2fe42518fc70376092453c8f51273e640a53cc5af0a6a27ba0ddc57f0b5e119c0dd8df11bea32ca4f7c02308ce3fdcacb8d671aca32b2153c4672db61644b718845108e1f3c42f926131a6121a0ddc023005618946518b550f82011410082d505b609fc15391d10fba211cb71863713de06ec53c4ca3804657ec4f481bb14e5319e6338bf9090a4e4c85993fb120e217c60490ac990b0184011846710ba216c8c2884316aa4644a3596e32a7257ec143863f0512032c106884f286e3212633c4851946319a659d55f195b0184011802b08ce217442d885f230a210c483919128d65b8ca9c804503d60efc065820d104a20ac3f888970b3a1554427956509da057a651cc932115327e815902098cf12145fc8c6708ce120c9c990b917823f4c5aa98b498cf008c6338c932c2642b2649c2691721319e63388e2990b2094276994298cf217c483885b10862174935908b211a09a42bf93ef0c4a048429a92f72e352fe66339073190a2fe4844968310be241c7a8949127a6048409a82493016420a633cc8520e62fe42428467007e120c6498c9f18ce4e8c7ae802111ce557a633c02b090600fc5fc907318ce327eb6690b2992732148398bf9090a238c42f890719264e8c7ae90b329224f4c090909d0492602a649cc8517f21214015803f0906324c633d5092172117c6334c9391c6217c483885b230a0784371846709063d6c6f290b50042523c5e08aed1fa1239e42d885f1086241c4734c85890a232c8394c7b887256c21e5c3cb0f3a544a5fcc48518f641cc64293a317f2422c7a88c930cfa52dc12e908f2e22420a649c02b11c6327c42d827f230a47447e34bf9890a4e8c116829b19263d4464f867d194616445fc824904ba423cc2c908299470084242829b0b0e08b401f84830bc26174a61825d2c21327e0108587045a0784a47859104ba1784c2e90829927654c8564c85890a41cc63d85af0056119c01f8483094642342a1908b0cce5acc0f0885b10be1b8c8c289071ea2017c0108edf05c22bb47e344a3890a128c8464c7f8056461442191d130fe5b8a63dc48529be41ca63cc4672abd31de0a584e729c120e6a5a95108aeb162c3124485a10212142ba8681211515d6b0990868adf584c87a4485907212142b78f5320ea00842338483009e557ca5a8ff710be4c841248907024204d4c0590e48adf121422f803f090631dc2ba856f004256547a7456f807e120c6e4856e8aeb17d422f8181090615fc3118c790042109c6b48f4f0daa15e425a86b30a6a15d47b0854f0d1229a263ccb910492119c41684672abe216c421969b1eb131de63c802118ed31e62338c770dfe20b263bcf5f0cea584c7ac4c738dfe523a242c839090931be60490aa9073119c637955f10b6210cb4d9092890b12142318467007e120c6398c7718f255e410a868710c6216c42f87b91086241ca9c8839009131e601f8483328a41d263bc03f090665148624c7388ce5754aaf885b108631c6b4d907a98df119c6364485890a31bc6388675210131c601195fb04124202637c467213231b6b4f91a8890b118c015803f0906121463395092b2a4312633d59520fd15beb6690c4890b12142bf970d0302319c1378b0f0c4a17e42fb86d50ade19d46eb933c8adf06046fb933c890b119c242826f20e512162bf970d095e01dc09085350ade1212635d0b50cea4252633d07f0cea41d2629c45f23665454033829b08fe5b6c50295312406513c18d8309062a13c46074c41a93230224c4c13525dd22aea7782d922d21d842a492b48c2b18640038379058d)))) (q (q (ReplayFast.packedGroup 6 0x5a8c31283b1824212bc5e6432d99323aea067c00b0d6e195463b80ce830f13a425e851708521d442c88a58819f033c86288fd1d1d033e241853d0bea2e446e08b0b06c61d041cf838f07320e842a78a0d14d228bc50e8995030e0ec40bf897d1362033c91b876914d60cb44e54b0b84e62e4232ac46318ce4facb6f90eb0016195423394a710ca1ff429e95ef02964e6c585935522112c2e00581330906327c7df92ad02765da42a4900d2d0e48fc5854c9f967a403232ac467294e21943fe885b108621743f5926b0a7a19548008c6fa6aa43d232ac463269e4e6c50286550242052c273917f20ad319e005853d08ce120c63790c50872319cad894a7095e217442f926b120e5c4c281813321ca46a47814c6f801614f42fa8467294e2174935857f172237045c496a304e21ca427484af038a04cc87a46b780161adc6378c77a7d63df2637cc6f11fa3a12639c133038a1ca46e04c6f9d063dc47b2802b0cea5f847b546b7801631bc9f590c521d6119ca5393eb0a7a1adc639902b208531ce23394a710ba19d443287fd10b6210c431881724d614f409397790f3a31ccb8990f698e70f7cb1781910c7e5ec235bc8650ffa217493593eb18e641b435b9137026657bc0a594e126624ab2639d3eb10b621ec5cb914e98df002c63790c511fa3bba637c00b18de31cc47e8ee698e7002c23394a710ba49ac5df857f2d4612bc64c853d2ef23ac2637c00b08ce529c42e926b0a7a31bc2bf96a3095e5de464c902e98df002c23394a710ca1ff442e926b0a7a15fcb5184af2ef231bc7578c730d6e3b62639d7791d5e04ccaf78c770a0531be23394a70a7a217c435890710b6210c07496e3009231ae272859104021bbc2f04a578266295a633c4e922522efc7884bf98e8217d441b8622979b1ca40e24bbfab3a52648d44b8f88c6281403c84e729d12c9e09991ca94f304cc0938eb4923749ac09384ed0f3a141c38488548f3b018ca4543b9a5562df21b2c25f30e9002e0058365011a0ee239ec2670e7a54522f2c02509ed169e21a82390b0e1094208c0b703bd002e00583b987723f1a078c6eb0dce1792064d53109e9002e84084110016032407886ff0d02523c00097e1210d03c607886ff0b4e1e74343845f140a17d49c684e7161e12bc29a826d2b6604d484d45a7a91e00042d397e12159169e233818108be28142fa938d0b16129425b88e30fae216c421842d0b225ee4095902109e61accbf08de281e31bfc23380f10d0e169c86240f194f2523a064c0c90066002c20893eb086a246c119858700b6571c2128445095e2c9c3408c9f00022e3c019924701e202d4bf084670302378c37e832128b64082593c0e10a6a2c9c25e90ac923703249f5800b12361a0464f8a7980020094bf0907a9237002c37f846720fa169e012882c8193002c20880c90b4e3b3c343891a8b4f1bfc2d38c6b1da1246e6338c728b4f34ac23f80670302117c50285f50afe3704a9885a7004a109c76184b7094a5eca2d3c6ff09ef119c41644118016032453c90810b4e1a048468bf9179a13dc2088fd089ef10d448d84f68b4f169c23386ff211a19d45fc8bcd18de4fac5df8fd098df19d437f8467177e3f4a5e6c6750dfe119c74c8bbf850a2f3424445a79d8e425c7e4909927d6169a53cc0c9001629e4637803300ce2efc84c95ff20ea328c84a98e921252efe53c800b0dfe1a046598bbf17f2523c00097e1215532ce53c800b019231bc019806709ee328e21a823300b6161c2128bcf036206ccb6c4c9f8d0231ca5dfd48f00022efa27bc6810dfe13dcae4907e89ef1a0437f805f08ce5acc3eb885d122213dcbe44c6f9d8e1bfc635c681291e319e00097e11d992fe6a84800118e529e600580c914f23b125dcc4af2d4529e68408bb914f21bfc233948d0912000442d8843085a42242ca8bbfafc242ba5dcd3eb211529e63438c6a93df10d448dc58704662334b808425016e503241ec3e9107a0a42466c435231d20e613687430c551e4612a90808da31f3c42e8c7885ab08ac04682630b0252fc16a821f2329002e0058f508c3319d4ca0446d919a4e72005c00b23aa09949a781211072246c815902109da420c39b85350da1002e23096dd1072002c30c90810d0211b230cc00b23aa0d9484b86190f3a499c13a45f38402001a005c83906ca4fac3c885f30015246e9c9908a91cf19e4b41856b2fa92356277991e8be742243438b45210d104691891850821115699285f2809f48fc32c400b88aa3f240168483001617d4027997b31662efc0a5885b0b2246148c8976929c209fc91f95028c3320e4845846d88da122442e926b1222420c5dc87372efe186421f85672e1a12bc29a850091574614446c85b2d9d20e622a8fc68f3b1a044464791a042115424187911f924394096804f2126565c7c9885a8f2311549f590211f8e420c09690892af2216c7c990868da35854acb45a79762425222ac0c9286a55c4005847f06ca51940199537273611848ea934f00ca120c3688655021e042c13a84570c9e11548b092670bfa169c0e78055084e4a14b1d8549128a085c3d78791216d1b46005847f06ca51948ea809300ca060436882751baa1c66019948128791b4600591df06ca00cc533843508fe51949cd809303023754341d43d047e0c2c0b946158ad6082c30a4655a736) (q (ReplayFast.packedGroup 6 0x150c1d8807f09061e842a1800b07624fc48df8cb28a87002c1d895d5237e40ac822450d8896114491f86608763119c005850d0a8640542fa93f10b164e341d88b988a8714f423395d50b0e5c34257848710ba49acbbc8cca8a1b002c0c0806508fe1184465850d0a6639a489785431e32519403d80930e31150e230959d10ca1ff4b128c668a6717d41378b0e8a1b11fc2c38467294e217493585792baa1434b8684af0a7a118403281330a06237c27384570bfa3974196450daf4243e2130c0cf001614cc2a182610a1a3ca2130c00b04c222f2308c61118d7183c4504baf895e5c3245ecfef00c200b429e8605117a576c42e885b2f924614273946b0296538482148bd805a500c8a7426188ce002c24184610b0e499c21384af117a00b429e8605294e217442d926b230a22848c8827f18d6528c5d78261045a53fca61812112666164a30904898d71184b12962b20b522f62c38461084e12bc233800b0a7a529c42e926b11425de423096252c563eea2a1c533019e22f47be8f7f0016120c9f5854318d633347c04c6ba71a12bc29e8467294e217c435885b10864fac2c38f371cfa3cacb7180e90cea31acad54ccda9463dd245ec00b0302118445e8ccd22b240548df94a320d644bc09d94fe999b119c9f8858b271a048425781c50e522e648898ccd29464e4c8754ccd8bee17e46d5832c917b14f4233858724ce477cb8684af294e21749359779117a332ca5194df21d9332e8158fc0917b3c7c80d802b2806454a299c0cf001614cc45e8f810cce120c664c53d2f3922f6005853d019e14cc45e890f09063dfc9c6968731f9243e7d08fa327d63a32455cfaf11563a4a45ec00b0a7a033c29984830056567442d8843117a2f049e284831f0e19d4bce48bda78a3e92299c467001614f445e85330cce576c42d890f09d25254bf04533801622f46648ccb119611840058467199a46d4898962b0a6641b2666ceff31b658947824ccba29e499c78a4cc9ab3a216c42184672d36243e465846121d2636cb1290f4917b232c6648ccb117a477c88848bd88c2002c29e84670906499c2c38549084e5a1c45e8f131dfa12f433a85ad12c2243a45ec4830a9222f2665ccc91196332c8ef91589997120c9338549117a3c7a664c00b090600fc66496cd22213326ace885b1086232c2418549117a5a6c88548bd830222f2659c13b208522f6137858708c2109c45e9625096a189c31294710bf24dc45db9826993f019c0198ca298cf588487c4c51a71a12dc25a845f1e82358c13687432e51184639b861102ed23f69aa8f6a91574fac7d540dd804654ea06cc3fb059d033e00580cf01b2037432ad3551ef518d6455919084b3096439b81330d8d14360168f810c6a3dea06ec0cf01b23df406780d91e52195406780d901ba02347ba40dd8caa037406780d9011a10d4340850d116d195600580cf01b2195245bc277183503760678f7f01b323f406c902b001646fc82140d98016037445b88fd18a2327c23095c7086a56c406c818118ce24cc7078bcc98cf623cb6440d9895e159c03f853d08ce060415694a30d0255d4127885d10b65adc8c28121232209fc03b806504ea32cc63380d8996738a45e64c9fa37e623c81d91bf005a1a04246904091fb22dc00580dd193e32cc81588fd170b3fbc04690ea91fb093c29e84672aea21943fe8863102e1a047f79043024e2e1447e847f222532ce230800b08ce10d4ae391b52b6232cc664818131b63fa46d18bcc996710d4ad884af08ce32cc664d88f1fcd32ce29e957510ba49acbbc8fb6993f43148da8fd8969b1cdc29e961710ba49ac488933a91fb00cc938926304fe052c1608b4d031514ce233853d2aea217427488650ffa216c43d87eb31b6049cbd5814f020e14ccb6248b781ba002c47e91bf116e327c815906a993f002c9aa988f225522de8888181086a327ca5184612b8e22aca359191029609fc45b4c5582762f3462a4c9f8a7a56c42579045309a5124bbc48b7916e5384633caeb247522de73b88b691fb037423088fd202a02345efc07b2ae209d247ed1b511fa623c7fe48fd801646d421a95b108c2571c0c08db1095e14f423384b52612529c42e886524d61ff4bbc8fc124760d5c47e90f8979b12d41ab930891fb6554af7413f8d02651a06ec0dd218a3bbc47e800a81bb002c06e8bcd1daa3bc45ef813f001614f42338ee904b21cdc0999597038a217425799110d8d312639b84612b62108c257856725c2228209fc13f269d2f7e01686051d612f36a5588fd18910376005853d08ce2f3463380dd170a576c42e89111daa2f7c64f8e9f1d2e24cc75082590c61327e2418bc11dcd2f7e127800b0a7a576c42e8911303a159cb8685ed001614f42418eed2d0e152425e97a881bb002c5ef80dc98ef0a6c10140dd81ba3bca0bbc73724d1037629e8ee71d3a34d48ea80dd049205dc77a4c738dc61b942144bdf8016119cc6d86810a7a120c77481471dda152425e8cdd2d0e2f7a633c00b1de22f3647e8c3e961712bc49c4a1d895e2282506c09d28b6508a4d8c4af2ef10cb6b8688bd2679033e067832d27d64e4c7be432d819e0cb432a800a92fb31cc74446b790864f147b546559d0a23f47b1432d801614f423384830caa431421c94a710ba49acad884af2ef223f4196465584d2119c005857f00ee) (ReplayFast.packedGroup 6 0x1e8476b8efb1dfa2e44012824914a91e8635b86512d9e21743e793ed1da91ade32883b101063a440418e8f0bea37045c88e870d6e1a244a48e948d6f020c233848910b6210c98c8e8c8ca3194431786b72d9e616c010802d00c2119c42e885b10be12143e7918505c2241c6fe95608d6f00b435b96cf0e13217442f87cf120e498415c925c8d6f008423395f911c6523442d82af15dd19463178083019e05ec3288f651aea35dc6568c091f0d19461d880cf02f618bc32890c50c5e033c0bd86510d6e1a24384465180c21942384c0831ede3dcc361c5f524be2e4235bc0cf02f600b4030862f0106238c42d84850d6d1b06b6895108d7b119c308c25516b10ec61d884670bc2184476b825b004a3fdc2928ef88c2309543408cbd1da917860418e848763119c1d8817b29ba09821d8c62f08ce17840108a4d0761178603080830c2203742f08f868c23020cc8a8f6a8c0b5f8487445f3a6a646a2260c5fb0ac9039e23386810912216c42188630f72205c42e87ff049e039a250d29308ad09ae0a2826a88db052c28c437d832a09d2195c1952d910bbecb3905082a300b423640e388ce58da041c08301c6181423382ef27260234bcc93670016529c42e8fe9122249ac0a88ff085df11840a0800b27265e6419588cb05de119ca53885f120e2174488926b02a2431c9fd8ef086575e649c9846708c2050400594a710be241c42e891124d6120c19594ff024204eca618467294e21743f5897d10b6210c488926b0a7a05447548daf1f82542ca9c96e309da1e74bbc85930a0e1c2436084a110a90cae1be815106550df675493fb1fc50cae85f93fb1d410bbe1be90bf294243e2071c4670c0a038c230962523be0bbc87293670016529c42e926b122243b40a8c53d02a10bbe24186050d0e4d9c664800a81c7038c0dfc46117bd039e2b580e682a319e430840e78d0e119c10595d10b8e001c2e682c705821b8c2cb82dd0d7a0cac17783b31036208c01784bf0855038e30280830f42119c300971300a2038c9b3800b0a7a529c42e886524d61ffc3fe80e721ca3f9c0a890ef31d243a20a8c46300f6092409985f5273654dc23f8a05171e024c47f814b053e33142738b89031e50f42b383790be5039e3d080830c0a038c9b3800b269e048409d8c3f0d0e119c9b3800b294e216c43d8863102e14f42319713041658a4073807b04920b0413f808f21ea052c0df40e79f7613b44db40e3ae26118c241930727e6002caa181210276038c85e8467294e217c483885d24d614f424193fb1d665de42578c7a81c7119ca5388650ffa217c483885b1086218c40b885d0fd614f4343815109820854a858dc92a725b8c02480050dca165c07380e30d8622fc818941921e922fe29e83df2bde0b141df91d88d875bbc6db44c19db23abcbc48edc82a31a1c23394a710b621ec43187b9102e2174935853d0ace18041058bbf2c522dec2e38d3f1a763ad42c984ed2ef243d428386c12ede130448d408391be1814041802d02a219e4b41885d24d6244423093672c4a002c29e94030c2243d20a8c02d02a1054ea01910a8107181446f846701065e640a9867926ce4754815800b049246fc5a6903c82a700b446f8151a6ce40ac0059403237e419a041c02d08ce11849b3800b0a7a529ca0191bf10ba49ac488910b0cf21844041824900fa04ec0a388bf2061020e01693670016500c23394a7221619e442e926b122214f430890e908ce529c42d88432ac6165c37188630f72205c42e87ff005a020c0a98151187e19e42b588e704160b1c00385cd06620b743614b7d8886111c4b2460580d6181246fc02d16fa118c23393930282002ca5388df2806218c40b90e92e261a1c105962921e92df6231806b028209824bed6ef1b2d23fe9c990bc91bf00b48df940318864fc409d9040917b5f9ca3f47a180d616bc302d36704c117862428c0889c31644b4e43b180c25b3cc8a848521990d16b8c8c0884c3033c13083b1068a27bc7be417d82fa13822b7d3eb04f22df22a1c26d2e110d1600580cf04c20ec42a1802d068a500c7d04345819e09841d88e85019e002c13085430b0e567442d918510864644b71827f0b2215bc1168c7f0bc20b64c2e83448adf119c005959d10b6210ca9c8543019e09841d88605090614f42b7957a8c0b119c3028e910bea2e449c6826d095e25f2302c02d2b3a52aca58940310b6052c7d185f51722259463f826d089648fcb4a8f448a87033c13083b11efa002c23394a7019e09841d88f29019e002c13083b10a86216c421885d24d614f424186050f421644b718e848f430a6c1168587260a1784223985d084e2874a6146058a86002c067826107623dd429e84830adf1a04bce4543819e09841d88467001606042a18d5f1e6a17d46e0938d0e521d0c25781c502663cb22a1c85b10862174935800b0a7a033c13083b10a863a44b4d8fa28a8711fc03385f5271a37049df84af0e5223fa1d8c00b0ade00b41d8940322110ec6a6f800b076215bc2a190eb005a1a0424691088a87499c016860508ce161c9a7970d024212bc0e287370a8515be465800b07621184233856f24ce1984c6d8b848adf11842b7846721d6636c330d62521ed15be23394a710ba49ac29e85872e1a12bcbbc88a10a8711842a186812076587c872454388c258942b78ee88763))) (q (ReplayFast.packedGroup 6 0x5741689953218511561248070809f1644c3c804f023d057622a991502b9149623387db108a2174512415d82ba0b4444543b19dc602347f2415d82ba0b4485e415d85a2231c22a80cf2af2216c43d884310ba1f3c1d8860100be119c29284e9068a20b431780e3097a1464000802f0852145ca7e93410b261c3c1e188530fde0572416c2d1019e63a486443b185a20ec485e471382c655321d8c2d121860b4423383b101c5115616890c2876300041d842d1819e119c168969f27f50b4623380cf05a20094a7e88ff0e26119c067802529fa002c6b080510b5e120c29a84f7090e092442e87cf00da4d0422a897d1236117c8d9857b105a368c7db8e9d0e7a538cb78497d8242023421c8eb1147e058c2a38293081652ccaa981a492373fcc2218fec8e27119c067802529fa0b4438988ff97625b3cc8a885d10b61f3c8c2884326824644a35956322ca032c1df8597051a2d9c0af471388ce033c01294fd00160b443898535090e21743e793411dce3f9c23f997520751c4e23382d121de110c874445591fe3bc20e2c13103890426471885d0fd61f3c233812b09da1e749a08001000a308cab581090b261c4c1dd845491ff02347f842d1804a1a1c4c84105820a51aa067c0cf05a2121604199531ef503760468f28819f0b440418f7d05a2178421a80dd05a260b406742d1890a616c06e82d11116231ec8a90c2916f2ddc87a488b9daa02347ec47bfad521f34b18473b9fc2023476e448585a2017c2338485005a1cec01094b72abe216c42f918510860b8448395c50dc62bb239dd9150016431406e83f11db9179676e93eb21b5121606e82d1218a430c00582ad0332038cca980272da634c474d816708863b8a168c02505a21efc06e800b0bca095c39d991521ea222c2428eee91170ffcb67992b3106216a39dc0dd22121cecca98eee8e770ab45c2463584ce5542168c0250e76622c06e800b0bca0b44242c4852d9d0b46124825b04ae0b44778857f116d0b469f5823921f20ffc31a82d0890b00b4012805f08ce216c242884305c25ce4642473b804a037444588bf0e7652dc124825730b6002c0158467296a14d4aaf9341299e217c070890724ba0804463857f08be597a463d0f907fe548c82248bfb2a63fb2455d953201d222e01288ab011a222ca52857f09ee22de22f82ad033262ac69a98329157009444588ab27d63a72455c4671d5214d421a848710ba60b43e794d50015222e23395672a2120b612b8fe890470a6c10181668e77096ca5b470b8a8e29a2368c525229d0ec652690c681bb020c1d88f750762037436891310e163bfcca9912c8e174344012846727d644cc12d882c8da30ec439d86d1116e3b5a368c73b07621c2c0128e0d0da2117c2bf8427096a12dc41194b70492095c87295b921e219c4b8f81e104021644a63482388863be239dc3b10e7642f23dfc46729f91cee1d880250da24fac385c44322511b4604184670a6a13e47fb46c3b2a63bf235fc59d118e17bc30945738e761eba1d8c3b10da243141d880dd219215cc35f8ed527d6110c86d46bf80a219d4a5b95f903c208042c88249218e117c2bf96a3096a12dca6345738cea575c42d884310c622e442e8911218a017c233825511be17b45269775303a607cc0680010e161afc61b842d097616642b9888b0f7e651c69645ad897a29721d8c651019e037404184670a6a121c42f890723520ec4455890f088716b436143b181060ec47d585ed0d863e821d8c24f08ce14d4243885f120e46a442d918501060ec491885ed2c4e159c79486c31d0a5d8c21a95c70066110c6c194d9044d1b0e2338535090e216cbdd80e287631a040418e93086a0ec479b80331f4a015c25e80d314790ec60418b451f49061e9b7974281bb0ec406e81870d8622fc2338823170a009448d94fd0015208e875802508ce208c29a8ff70492096c5c88efc904752dc124825b104522fe86284670a6a121c42e87cf116e3b5c48d93eb0016433cbf89630916f654c86646c3830e03741d884671fb63fec012882d0492096c5c88ffc830f037436186d1218a020c233818712364fac0058541090e21743e784f92c61061e23f8187116e2e4412494b71db922de76e8021296a5874930418788ce654c29580e3090e000442d8a4d108621ec0c38ee08d8703741d886c30da31b449f646c388ce431429a848710ba1f3c7f0995301c63a6c00093eb2b823f8a06ec3b1019e020c06e8f2b1f12246c743802b0106038c7c340dd8106037479990c508fe020c2338535090e216c42f887b120e46a474792651f42052ca3c40dd819e23fc48d865101ba020c2338c6d1d19037604184830d86151c92480dd117e117c2bf897d0d1222dc74a497d897a4d6466e96871985246e21a972e8d87020c06e86c3117d037604180dc91ff020c79448df88ce008452648bf81063a4445bcc41235121960418f7c90ab020c7bd4823972243b23fec24917211b069e28fa281bb0374742465181063d8a1d8c7fd0762645489443b18ffa19441d8991527d644ac36090cc903704d4c4e47fd8ca21ff440d90c48ffb645432883b127d61ff4411463584fe18d2411d0db10375b449f647fd886a4fac3408255010622da328c0830ca21e86c8a8f868ca30ec404186511efa1ade04193eb1efd19460418f7d027e0ec61d886510d6e) (q (ReplayFast.packedGroup 6 0x712130c1310015013e225827f009d06060288181222e09840288181001213040048007026204ac00580f52ed64112130c051030243b4028818104c2002487c825100e21f3c42e8007010613842c38233251e15ba130c00705ee09842c384350466503402c44e1aaf24442260c13521f1123e2c3823305ee5034466426180a20604bff8009000e119c471885d10b61f3c421806d000210b42c882610afa06cc260426186c6014400382611c4611a61ab94e32e6109860049111021241120c0c18104c2001c9c684af08be162c0048469091e439471f96cf0a6a04d442e87cf24d612d425b80710a164f44124947c891f060413084690012123c258c13521f5123e00480dd090911a60038e2908d90986130800908d2439409a85f5000e00245878249090b5b44038446984c2001c9c6858b096a12dc234888d0012001c8c2884328d6558c0a58591019e048409a812b1c2640f49e086b288d34fac2fa80070012119c58782490fae01c434387cf0a4a4422130c5f5000e117c2c5826d0c560024003858b08ce11a4394938d095e0714005418183020984877446da71a12dc25a93d108be162c41c4261800e4e34257845f0b160024233826121ca53cc09a853505bb1ca44434181800e4e3425793eb0012119c0c082dd01ba11b400584852ea25cdc09a9002890b1f5c038868724e61b44926446d826201c4939949685bb060400393eb0b1609b41ee80cf05b911a60a1894d05ee03d48cb4345b22e473216ece29000e09b43a1800708be4e342c5862b0bf2538a0c0c00708be4fac004846704c20b740c08345000e17d45878249001204d427b900121ea000434397e0868b001c00485f5271a12bc587824923fd06069eb869f03010b762fa938d095e117c2c5800b0c460b4639481c485234e3425b803308fe019c2fa845f0b1654c43a494e311b606ccbfc8b0f290202c40ef4261827e001a0c0d3d708fe2814351997509e904fe2fa826d161d037612890fa806303d4bb5402fa6aa3e82004c29101063ca424280dd005e05ec13080830062172c04182d11eea00bc23394a70cf218bc42d884318e6218c44280831ef635bc00486f32f7900c623f802f02f6098423394a710ba49ac29e80670b5e06040038083090618042fa8031277e4e342c5803309ce12bcb7585012ef204cc3948c512e5a0274279826d2ff235eca71402f81063decca980831ef600bc1568199000e03740058083322a04fa162c6f319d104fe2348e84805f1214003802f0b0e037404182c5027e3a1cb6795c716fa216a09fc2dd005e04fc2f042dd805e020c35b8e84858b00bc00380831e520b74742421389aa2912017c02f01063dd40418007090600fc21c93b504261a04b098f7a8427020c7d48f8b0d0e584c7d1402f842600ba148c083322a3dea109c0830f422194041868723d612f47bd403188724ed4748402f8106001c00580dd1d0a3ca4bb18468801314d4233848910be21ac42d887b10c6205c274851901c612f40048031005e546c1a283c30e1e1d6447888f3104a203410986f505220b1419784e288d33ca46b993d68853050c06143e989e64ea21f1c4ed2fad037604180dd1f010f06b6984350032169c97842dd886a600a145c45f28e64e32107d37902bb5314a7240dd88862152067c5f72f71023e25984b11149012e25384c2800f001c0ae8650800f033c00396a127f5001e025828b01ba001c025d915041d001e047828b08ce14d4243885b10f6001c0ae808308be012c795847f140a4994273846d1f0d012e003845f019e082c343862f0516119c29a848710b621ec4218863102e18040ae8083078235646ae8f3109d212f4071804b0852145c0048031005e16442c9875107860d14be282dc8783020c23f8a0524ca139c0a585191ef5023e107828b019e119c29a848710b621ec4218863102e001c300815d010613a425e8443322a038c28c84290a2e36346c88f8d1e6e0024018802f0296164c1e1868704160d1416e827f011d0b7638782c510a623bc3db83e30eb10a2e2338535090e216c421800702ba020c14582dd1d263a340ae808308ce12f4c8a8429305639f216ec15d0106110c746428b819e020c0ae84830b5e10e4743824108d1083e0ae885481cf10a42708516809714ac28c88e9091d001e3f7815d019e020c33c96830ad6218c42d87b91086083c00382ad0516202a003c0cf2d06218c3dc86790ad6083c42d884302ba020c41683c123d6558c372859718065a0c42d88432ac6164c33c91eb09761b94016951711220efc43187b90ad6083c40b885d0ffe2444233820b049e039c02586150b9a239c16380070de21cac1f482dd0d250f06067968310c61ee433c856b041e057404180cf105a3dd433c856b2d0621744888863102e1ffc233820b049e039c025861518520b041638597076620f2145d68310b6210c43188b910ba244433c84670b2a58642f695090a2660f485d86470c8a00c439583c10eb6473c145482d82ba033c041887f1aea35dc416480b911647acab186e50b2e35bc405488b82ba020c74280dd82ba020c06e420f841e1bd42e64513ad06216c4218863117219e423385950bda54249ea86450a265252416c6790ad65a0c42d884310c61ee445c84670b2a58642f6950916f6191c3228031005e083c50347ef82ba0b460418f7e82bb) (ReplayFast.packedGroup 6 0x894a018f13276a09b42b040e398f2057407180310012001c16883c11a4a3aac2f686672fc6496474b8ea1035b01a40d643c185a221743e7815d006200241e08181b0de06040384485a7520fa42229415094a110e99b930687830f0407183ff000e097c0338031075a62ec38d844306c234d40d64443852e0b5a1e0c00900ce119c0ae80e30062001c2418bc11aa606b437e8ebe85a300c474e80e310ba05741e080070f9e0ab40cc80310012110c00592e305a2058c124988500e1110e5ee8ee88783001c071806702ba00c400484670dfa34d40d68eb085a3024c69a948882bb038c018815d1de106b604e82ad0332097c17b84692ff215f4a95415d800e098c22f938d0b160ab40cc81ad045a05749b641ad8062120c98340e388ce559c018800908ce06b40718153830218443b3807081c706b4018800905a20f0403780010886054c0718ea482a700c477380070062002c004868102a6164469a8d3305ea6212221c13100110f060188009068f095477342d1835a00c400484670c223b9a0d6c00900620b4417c826100de00040d6800885f301c4130c2611dcd0bd69d4846908a215f4bdc42d180a200c40038ef11a6a11b2112c00b2c6208943488efc844b0924005858b271a12bc1688624810b0024010802b00be001c0dc84670f9a1f443e7918510860b84483885d232231ccae2925d09120acc2dc8084818f002493080210056017c00381b908ce216c42f918510860b84483919128d631cc92e8043055e079c06383bf15da0ccc181950b04490b7630c8ee6851b00c4778426184a23ba20c2c1ab035e0d1c16b4181826a3ba2078d69f3015032ec578b168107656400440318062001c1e080828063002406580f1240a032c0908007010608ac018968310b6210c0c088912ac6052c2c88185001603d497c805d26921074b5c8216830b00c40c080090cf200b407880cb025e06120c0c0f10196020c00380090302002c9e68027035b038c09a90f4830302340bd98a081e3032c00380830456048412f95ed304a0bdcc1c841d3231032e04182ad0332001c11580310012119c078818101960a3400580f5279a098403887d70f9a1f3c33e918510ba4644a35848704fe052c29082d9035a39cc980428d81e20024c7c826181e2060406580310c02302c00440cb805a020c15680310012119c33c8891176247ac7b38c230fae032c1df859704ba0a3440787f3030a645437e815e830b123487a418181e2020c1568199000e08ac12f98252bda15f400c93cd0016060400480071c3e1fb423490428303001c041822b04be57b400c93cd001660942be802d055a06640188679112212340a68e1b08d24102078c083055a06640048031011a001c23380f1030236ac800825d05ea01c400587d5098222c431890168303020c04680310012119c33c98310fad03c60038083045660942be82ad03320234018800908ce368c23486fd1f6d020e0788007010610d42c384250466123c2b7940d016e5c02078c26101e200240c280310302439412e8484830b0614130c00901e206041304185801200c4078818121ca09740c28e0d000e119c03887cf10ba5a0c71b8ffb27ae5e1c3eb4181830a03d40c041858012002c09880f100160be487282dd09065a440048467030a053481d8541027a0ee62a4899485f300c4004846705eb536c5ee42dd8016002409880f100620b7433c8b8485bb002c2a0800908ce550400080f10c09060600380f100625dac00484670dfa40ea078c0830062180400380f10466060407a843500b6161c955978d2885071617b81430175060623380090062095434096d5001503c6004803104aa1a0423396d5001603d4078812b026a06040e2991521e90716003976b322a41020c0c467001200c412a86812daa002c078812103ca04d4095818110ba1f3cae0800101ea001c0e2976b2fc243d20e2c0071b7a3edc82193d72a12411a0c0c4672dce00c20a9c00908ce2fca078c0310d7a0022018c009000e054c018822b030204c400580f5279a017401384352a1203c20c0c031011a001c11581c50012060421a982d00163fc4c7d82d58b0e0ee2078c1c5222100c60e281530c5e01440038009006210d4119858701e2571c2128449088a327c65192ab281a092417b82f5016e02e4abe945b20b201c43e7885d3206568c7fe4031838a0024003818105aa04ac09a813120d643e4018800a85ab054c31780070012119c33695090002523412483dd2f3506060e28153030244420e2c00705ba054c31782d5000e0b741158153001250442c5938d08be0be425784b5263e002c09880510012119c0c08e1f038a4f449c842dd85ba054c004800700a2138409a844321e913869f5938d0b164ed4317836304da150c23684e107ba014cb3386ed0b2a178a16ec007271a12dc25a84af08be4fac2c5815300a20024233818109ee38dc9e8853505ba188a27bd3eb0cea1f5c12884e19c3e11b487b4261826a43920c0c0092a12543c000949c82a701440c08261222e01440c08261011a001c0a9800b098236c4c8a8e5c898308ac97f934682a706040288261011a002423394fd0002054c7f842618982001c11582630b164aac00493cd04c11306003822b28224facb2093a304c60f749c686dd095e162c955845f0012119c25a80b9279a0fdc0058e6d2d96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ed43808bc3060a4f0c59640b38e3e09043cf809324060dbc10580b2873316dc4e7436f848235ac7418f6b0d66042425e84a713910bee22d8a051716561215fc00b01c606a40f0824108b628142fa847f00ce64bc17d96a30c4612d4a9883a1071e0e641b782bf06a60bd21b7c4f502c659ca15fc241057e082c17a42fb88b611fc2fa8067166208960288c2a83c3090422d8a0508fe17d466296f32a2a2cc402881e11ae25144b918f55029208947be42bf9ee665247a741a988b6281423f85f5198a019c8f78033113a06a404994d924a250f415f8b3717f2261215fc47f00ce152c61587130cae1c14262400ba3be17d423f806701c6116c6628a0506de002c018858b271a366431184af096a12dc39495310e921acc59b88db036615942c885a305f602b410081d3059e4794382809d0176048427382bf07d23a1cabd853901d221a215fc4e700ce04840a4810f2486009c1f483c10a42141404a887710de09fc40b8843057e10b41ef846f21e90fa67408f592d36148c23343c187820fa41ef844288cf4f1c28244438a7203a456d43e9a1ea14e407484bd15e50f067448e8d07be14a425e8c86815b06cc0338b832ff2077cb6080ad016222f2005c47f0bea331403397630066002c04994d90e310dbe22d85f508fe09b4b79951516620144b9142f996462c7c2de8b2485eb27444e685bd13a50a3614689d485bb118cb8685110daa0b46a988748851b26fc1b789c082a7054c7754225aa2a2ce458a8bbd0b862cea0f0cb37259d06a6139800a819f633c3e340858e2613d2004c007001202140678f3500224022067c007019e00447f540cfa746001c7978f331e4e5a0473e93fb0f82210cb4d8f30810b0924041c085019d0026003800904923fac4008f288013002412480070106200488140839efe0026124800702ba00248ea80828303092c86040838056001c0418f891eca4fec9a98f8682bb17d45874153b2ce448c10890ca8213659c1a940f1860a0c44122987281c7001c7bc40cf811a0a6c049971c818f5b6cb9386eb18a502169d191d5053611fc6c48d8b0d89020e2fa845f08fe09247bc96f32a2a2cc40288f6304965c8c7bb40098492021404180090016475474340858492475427c4083849247542fa845f08fe09247bc96f30016545459880511d06092cb918e88801711fc00591ee80a30c5490192188063162cb79400b88b65bcc2fa95850f4e4624a8a4009a24a3e14231807a800f038c2338085018e038c233800929ba002c02f800700a2020c090812b026a00c406797a509623fa481e977509ce4ea2067c00901c6237c87297e502a500c6233800901c6014446f8083026a04ac0cc94dd001600c40038483051a031c02880e30012237c0418121026a033c095819908ce5374005800702a6097c33c866707ba405c73682f520d9033e00480e311be5e1c0a990e480a300c400480070906042409a80f100a25e94a614051819e03c400385870012042409a812b00a2038c23394dd001600c4872815d0d8644aa0aec26d08da53c46d293a91b7d033e071802b0012119c06781a902b9033e07880070b0e002408481350256048402880e308ce5374005802b0352001c9c684b7096a038c0f081530b223fa4709903d019e0fa435940f18012042409a812b0242014406380e308ce53740058031000e120cb6690f902ba5e14455818104be03c2063c0e308ce0214233800901c6031c46f8083026a04ac090819929ba002c0188007090608941688fe903760a32168c007018e038c0048083024204ac09a846729ba002c112825f07fe263c45f428d9fd2384c242903c844b002407188df0332001c87281530cf243ac2bc903b1c1e11a20a9c00901c6008400384670912523442f82492ab1031e071846702a6021604280c72abd054e071846700125374005800702a64e8c041813521f2097c1ff898f1155054e02880e308ce00240158007044a15e4084812b026a0a340a990f9035238f4234905282a7038c0a98008851b0024071802108ce52343fe815c844b0144071846700125374005802b0062001c24196cd02ba042409588ab030206a6384955e83035b3471e848520a5057600480e30042001c23388ed09125234090813510be0924aac90f882a72e4412494b68213020c071c0090062038c0d4815d10ba1f3c0a98109000e3bcc5d881808353038cb6780e300fe002408481a90062001c241885b1086558c2c88ef1276a162c9c6845f04c610e425a84b7045a531a0c0c1812f4a3bba0a9c15302bb5b3c071415382a6001c08480e300fe00240d4803108ce120c42e885b0f9e46148c8946b04fe052c0c097a5044a1bf47584153800e04249d1828c82130424071802d00620b74779410981c65b3c08480e3000e00c4004846710ba216c3e79185232251ac0a5815302ba15e4773827f0c2234cc09583c11d610576773827f09061844699812b044a3ac2084c0e32d9e038c018802d0012001c233885d10b61f3c8c28843232251acab1827f029616440ae810905f262149a1850d05c5042642d918501c600c400382d10212161c778826d23650f06c3c8aeb08d10426168836328d6052c8c8827f00a218bc0188009000e120c11293070b163bf475e8f190d0e0422168c03108be3bc2112d87906ae5cc422284a515d6110a0aec4830016) (ReplayFast.packedGroup 6 0x4e8c0278453052210b2229d03332424352216c025268240fa0b0d34129aa4082027c0850012033c1f493a3033217d4003804f2de204dcb438141085a0584221c2dd0f990586c9390f31c2e0582216d3a3000e380c0b084bd21e604d44c94141800e43fa027c02d08e6001c0278141004a088e5ad908482834d5483c404f813a00b423985f5000e43548508025026253549ff87cd0296461442189652322013cab140cf8012001c0a096cd019e088c8808473000e4e4c7a18e8b1ed22fd47cb42d3a7f63baa111d6cd000e088c64c8f98844717d4003822327263a2c7b493fb05ba1f02111cc991eae3a2c7b482231f2d050600480070282033c9c98f4332423e5a0a0c009000e033c9c98d7f1f2e148c274935526ee3d5c0a580f5026e2e740d240cf88be00240428601000e033c890814126aa424211ac2113025088e01182d282c3117c1339705027218d48d98223046a0a64a28816085bb46144b2946b08966472063d05f087644e2004c085000e117c0cc80092246401c0468452801302140cc845f0c02002400380c721e610b49d182dd0886114e22993068887001c7ef84431d45114e23f829b290617d4662845f140a5b6c059805103e6480c967831b0612643460742dd85ba10b2221c2570fc9031e0428199000e10b413380c71fd510b604283e9800e439a16ec007011a3faa042c2dd010a4d9c1b7c007210a4d5487f42dd810a0b741b780e28783538cb51436f800e430414893ec85bb477c042800701c6063c8798251026a01c4148c7cd10864c6487f418f800e615c1b74085855a1804003800900d602148038291218a4fb43e887d3120e21d40c78f0902a64bb20c7c45f140a139c2fa82dd084e189c31184af04e61ca43a085010a6e4512042c0071fd61804004829107d2001c300800905220be422f8a0508fe019c03582ad0bea0b7421386270c46129413987412a6202140199085031e441a16ed7630066117c50280670af60f0447d82dc831f14e4342818e852317d423f8cc508be4ed42c5813f0872188cbb1829087d3001c17c93a51dd50f0622f85f508fe2814bb18cc50f4e1c7ca2884f485874b5cc44418f826258c43ea87d3102e49b41f282c3283e063a1ccc13132bd0dbe70b846c85f709044dd42f9849a4302177c00721810b76255801e819f17d400480e308f6116c16e82ef1d0e3e2454689650f824fec7b2813f0b164e3431186d5019d0bbe16e800901c60bbc23d85f5151a1d447d0836f26310bbe07185f508f6116c54689650ea21f0447b82f90c461c5417d8799151a1d4403f836f2ac6164432d82ef042d0dbe239884911023dec2748c1885f71ca417d836f1d2a4fec7b9436f8d0a649217dc13f26e24e3217cc0e308f617d44b28899151a01fc2c5824102120be48c685890ace17d423d845b083a0bec1b786ef0e021724184859100610dbe5e8893f0986129c22b42fb8f3e1e8c4e88ded13a6252c1cc42f988f617d4028847b08b6240c61542ef83de00c2084c10904163a0a16ed97301c50a763ae854a851b027c04e84f484d31c543cd874883c3240c48e82bd121506a60349242819f1c543a4879b2b0903163a88a8c806364e432d400980123fc40629393018a118c03285f50012049423d845700620654b8b82dd166201449674031824a00c4cb981a91ff63f448628ea70056008cb89900102660f7c06792c083533f9c092997300625c4c0d4824108f607841348fc732e600c40d493fb0f8e49b45939623329d09a6cb98e9c83c3082cb8984630bea019422b8453198a04ec95680b32d0e14440f0802b27f61f044218269278a3f3a134c20b329e04cc1ef82f90d622c620f0ce991d423a9409984bd163906a674d8fc51fba063610a813307be3162018c26f006104960038fea818b002479440b380d2514422b4009801202cc06280110105031604680071b123e6c7d48d8b1d2200ac0628f6f27f61f0442186c0818b0a6c24e803908fe025404980c5088e17ec24d85a90cb25a9c1eb87a311a1031601c829b08fe4c1432e920307ae62dc5c140b388fe020c7bf845d24fe200493b80932dba58ac05990ed08ba3bc4049847f327a422c87c83df2222085406289c3146a490496a8a370b7a28c2062c3c9059e20ec0c68bd3051902ce22e96dd100209d403394652ec6388c38c4083800e440a005c211219d0026004800b0e72020c13480e2801717d423f800b0166118cb8993f3140a06a404995852c5614840f08241053a1dbc46d8bd30e0a16a432b8b8b0f3e1e6c09289d513a2270c4e089cf13a61c341b485b70189049615f80a9024a659c5fd82ef167a4252092cecf1d76049478840a98152170c65742bfaade439214ec54b2b090786b15806723de00cca3285632f7e2bc20d4c0b32e26118c50293f3001617d423f800721e607841208153260e06a446d87a7247e0a7430f82bf0c3e5c4c23f85f50f4e48fc00390f313aa270c1b489c0857f20ec146429d8e3e59d409d84f5096a31ea0d4c5f508fe01440d441e188c64fcc2fa847f00ce00cca9b926328ca494414e962b198a1a0a0d4c463140a17d423f806705ba4b3c3d340b38016038c0d481e104e63df400580e303520784120845b140a11fc2fa8cc5057e1d0431185890af62cc438f82fb06de02cc7ba436f88423034a718311240502ce38f841d0166)) (q (ReplayFast.packedGroup 6 0x11e40ac95552c660222157d6332aa908c626e85a281f71a241b9823101f6002431240fb81f60abc11991a52772172a157d1fd0c0903ee2c0861f2442487446280fa8517113c338910084630dcc004823104da18849c6854726e2492448a857084630abc1458009054a0dcc2c08009242e151c924823114d215cc15842af80120dcc90b82af0c3e1a042a38573249229a45328a6b0b7a4452157c28b00120a941b992170b16117c9c686810a8e1b5425a857328e243c430882ae823704e408d4571890254c2145c5710b0208b4a62837304c616141454687990232dc3bd8cba8ae3098c0048373242e4e343408b0f0e2e4dc41ff85710d11189690b86908ae349242a3951886e71a1c00495bd054a16042d781b90c0237042a39249141e29a44fd8a6d14ca29bc38385710ee618941b94693800e43ca344c007220d1a1e00486892f8e15d434085470ae61a1a07dc88901f515d613185748d23151c2b94689801215d413186810b16117c3118a0f0a561a1e8788007229645148d8900a8ce319ac3429126889f1a24227867122611a0e2898bd300d2115a340d6b9271915ce340857315061de4543468194de29ac3bb8a688cfb112cc9b42d388a20b4a33cc137161911c623889a08ceb04c4ba742d584660b52236d85708d903b619780ec8cdb248400443af86220eba333c6c91621194618b8a148c8f180449b464580c2289a31ec6010ee918c61978a1a87d71e341f5462b806e18f210cc06104310ebe18d83ae8c4b20d4478461983c243c2118d3b9234a08c40f146158d321a9c3a44611861a0c741224605918a4874a06834b00a917865218a450b6e29022e5d40d01f51706058959a845f08bc97e94808b4f2bc425643c792b6259c26d892485430f1c15045a3903e2af2293c5a32e92149c29f90a085630ac4878456d99ee15b467c45638ac6169c3c4878d1511169e51b878314710ac64f282b113f5168eba48f6d2151167e95e87812a321e3c545459182c60462157c2af165d0ae64cf899d0f06266a157c2b913a20abc500457995062a1c3b88a848ae71e2c3be8a8a85730ae415889bc898b1314536456f946a288c1b48a848adb1dc467d437b86f615b43c6877f151515b6541877b150d158e5428a830f0a28d22b0c3d71855150e5238a450ee2292200ec01d2bc115060b695808a7b02749d5811c8a6b2b0461c84d5185d14c62b9873f0f5d0dee51a8a370eee28ea17ac2f50b82170c2df8a74854307ec150865c82df36e40b7836906f2282211ac23521e50dae1eb83d30cb908d609a823486cf0d9c602837b18b60dac632452b99365c1a292cc212bd64a021b3c3d906ce301228cc7a90f461e9cac345138e4a0d6a286d23f2c9e0d6a282d967212913de3e88907198113863d18dec898b29a43c18a6a898354c431144b1805246ea247c859012112367cc86f31f3d0dd63e9887524da1f3443d813102aa11dc1ba974689131fdc3fa87eb230a55b2243d8c90bba1eba1bad42d06e91216aad80de88cf5cac7ee82511fb5113e3438b32888709cc31240ef85ee050c0778c68885b0a641f982d6821304247474291826a14c48e0935c82cf04d40958fba82a312cc42b4129943e08fa063c4ed025655a2004c0090252324c0634129818e4e8c06381290012099c5c8412981c600240948069018e0ab40cc80070bea05440b3845f27d615fc6e08291053611fcb6d8a05040654c42cf84f10d661b54b5142919f9a4014cb78ea282cf0544004800721e6031c15681990bea059c7ef81350a621f3442193eb30523a8a0a8c0090252001c87985f502a204d49f58dc12eba1ca40168473000e0a4403880250fa21f4c4838875089e42849748f0682a3001c879975d026a01c42fa84428253001c0948f432066002421687cd1086001c9f58eb72d364172094c129000e3de400390f3204a00242fa975d02a23fac033847f08be15fc6e093bf090a5a8a0a8c00702a21fb48504129818e002415681990bea059c0038f79000e43ccbae81290249059e23f8cc502cd04a6094800702a24354b9e842d0fa621d42bf8dc10ada5a8a0a8c1511f2600149c74235825a3d0a063c23508c658ac003823508c6019406380090bea119c2bf8dc11fd65a8c23f8a05090b12d40644467800e119c87f4235846a038a241c02b0be5119e016800707164e743ee884708a75a6c775438b800e40fa16ec15516d508d6063823485a7112c352865c846b00245c88249000e08d477b802100de1f34421969b224108d611a806b03724fb43e687d10fa6241c43a83db1086002400382d31d464c6478342d38afe117c21384af0bea37043948b91140a139c280853704e61d047874235800e3bac00380090afe117c21384af2182001c09f90f3026a210487f422384da071400e94ec819f058c17140c7a7d60022042c09d026e4f3a027c14521e500260428007001200b4067804f2d9a088c1698025018e00940168007046a10ec81f42359e0e08d482e42d39db640cc86a80210875088eb66845f260e06640038223220204dc2fa800705ba1f343e082d3013a117c76d8e0300424984994945100da0924070811d026a545405d838b21e5088eb66802d08e6001c1488025044644e45ad90a2844700940168473000e088c78390a104226252148cedb20f22f6c86a404f800e021400480cf07d2) (q (ReplayFast.packedGroup 6 0x944966807080a7120400480530ede4fac145876f24921c2a240c0070902440a29ac4bd0589120600390e7000e1202119c43504651206029872d00a61dbc2b48481086a596429a448180a61dbc240823323ae14d633f8535150515a633f8a848a6b1bcc88042338466161cb7685e927721934a2144818656001c873800709011376379856b1a0d120607a80530cfe1a042b4872d0d0219fc3b7814309ba14d421a859b0d0212022cdc6810cfe1dbc7b48f99091a082c2b585cd11364d8a240c53709021cb49f687d50fa622c443a93632eae15ac82f45358ede306c65c95df073e02ec0619485096e1d1438a8b650d0d120681984810a6915a63b790f30e5e09f43a58c3a8a6b579c71044dd828602741ab92490a8e4f743a28cf889b31d2c1ab8744890304ac81941ff83fe1f32123c73709da1e74413884510de188207dc66f1765014e21493f3000e3de4003805281db260452e84d5099e2a0cb338a5080a7017c2148053224213a429191210012449c23a93eb22462ea429a84bd27ce2114424884f1102145c319864119c65fdc625405388524fac00480f50a6a03b489e91390cde16548d890052e5e4b24123805319c503b621480090a6a137407d97372e7a03b20acc595097a338a076d3eb01ea4b241239737007e148c25e80ed0cde417c09581590f9a21bc9ae84af271a4314117c0252cf1056623a887b2fea5d02076ccdd15ee338c371859b0b2a392482f812b16e6065c0d080ec81f710a426e93eb01f608bc27493eb0a6a16b4337900720be00b40ac812b08760014082422fade212d425b89510a4613a422f93eb0012120429a822f0cde392c9e880b30c4e092426c422fa7d65bc425a84b712a204dc22f9441083a12f45b98ce1026a08bc87993d1317d14d6b43938d0d4903b65d38c890c621f8c07644d988be5bc425784b7096a56cc9e8813521e61d041ab899681f74514004914b0cde395480580fb050a471c86b44b9909a1f84ac64453a90e01c2224c007224910a6003804f21cd102633195e487df19ec16343c789125e021cdd45b10c10c4e237913486230c4c1888b9e86fb018c35a43298b9648c2176c39b022d09ae105856b327d013e003804e83cb50e40e041d389aa3292084d9670211013e881826b08a6013a0a9c7150b79013e364936704d61b240f2804f02a643cc129927882a71a248808eeb042a0d8c0dc817b13d227440e992d5142629cc2b48f792386471419283b305d9013e135845303ca09ac12081530d920ca4027837d17690ca613581e502a60904340867083cb09ac22981e485ff04d422441e58d924d9c0a0826b0a6a1a441e381e5097a1a2461741e58d9203d413581410d9214d434883c7081210a413c84bd19c20794117c6eb0dce1bb472541e586c612f457b8ce112c600fc0bd8143038a0bdc0f285c118ba08bc194966f07de207417f8c88885303d42144449abce2622214c03f02f612f43728af7197e590426c8c5d19ba151c3d587a5097232241bc8cea881310742c684090d1227a2204c0f503b21b948e48701081210a422444b995ee32fc62e8c890c76199a224d0f3097a2bdc65f8c5d191213641bc8cdd0f4a33aa1e3d6870986132425480d30d361ab4185831b006a1c0459083c7084e112434484b9042e440225cc1c70d6230921e3c4c30d361324185870101a65a1c1e3968709721a2435e860a8d231b240a086810d4a1a42376cce90b66338a372c4bd15ee33a426d8cbe8a6b050436485350dda03d402d80190dc91bb637684252d0e5102376c1cb0dcb5104b4384c90842112406b45358d0214d421296870d22050229ac681028214d435684c30d2114d613586c90b1e1a6c36684c30d0203d429a411b82ca0d5408d46c984d6114c36443fb8b2a2fda0cfc3fb033d1b2636481408dbb0554bb346d181d2412a364c5232f391af6261869b0d5a1af42c746c3aa1a4f9a35ec0d309920c2c06b8701039e1ac661c84db1581182e6128cbf039e12a400f4603838e4b22241d7c9108a4f9a229c67b2201055e90181f302ad09ae22986b10282120c2308587084e12bc3018eeb04d643ccb4d884524d6182a301c5870c06118421384af2d362114935962521e6182e27485230e6e1402301c461084e5a1c257846f097a3b2c297854919ba13a435e44838d62050477584832181013e1248253009e01da2f9c4e90731114e7bc81410d62180c2f98453262a1f34421969b0281114e2c38e8b04aa35046a184e90a46114c3e6886f00e2262409590f31d6e0bdc034809d08d25dacb7081b32ff24bd40f881de8be71ac40a0860b00561b042f98f688c173a2c76d93ed0f9a114e42184528c071ac40a086c30d92161c2a4852f122629a4532860b0c061ad43df8e8a8d93050435886c30d0214a42a498008d873b2c7ab86c1ad324c52358c6b126ce10d435881412b6215242919687097a328235eccd912c2552a358c9ef0d611adeb1996fe8d6310d434097ee8a6b09dc29a46a589920c2cc044691897a09dc617468984aa3de2340c24f04aa3da2029c053160a133c26a8cc7178a3432338c277176918960a697808c430f8ca2385088c0b59045e281de8b971f8410c45bd8e9a25142c684268b4703d40e245858b164e122c0c13d16f115c650787650e3e115a26ec0092209113e1528a0086e7649c8e0881a8563) (ReplayFast.packedGroup 6 0x4d0c7a641699f4e1cbc2ca866b0de605a2487c2110c5e1514205878b05b25fdcc528f7b0a462fac5f485b10b6e2f9c5f685890e0122fe23c8e8d2c3213a429184bd32424ddc4248e7f029622049a1851708961d54b6185451d2913ae9f4860108665ba45c6981923ae055cb43803f09d6243c6c3992116da3d1a275c4eb0cd664a23dbc0610bda1ad47bd463f8bda091a2ccc59908b23d8c030863f0f0a10c41a88301303210842c18521095e1edc27488bf122b13a4b4d84fb108a5f247d848bf88f2018474896f91d291ede23c80611f463e9c2f6872d0cca32e422084d90b351e167478fa907263e8231fc02d08b2018439a84e90f0a1edc27d863e8f6f0184016873509d21e142a2849b0896148c274909f32424ddcc8e8f488f0b50ac74847359d1a427c7d1463f8f0a3ec22ccc4590c5e60bc21996e9171a03ccc0c91d70ace229c0ab86d92d0e0fcc3a287650b3214ac7d6459989d619ac379891489d74f947d344bb8e5a249a144c7a105de038c144805307d24fb43e69185269a1df2144c0e305de0ab40cc88bf051212ec275885b307e207a275c0610efa020c2f686b50281134e23c806109da04ac9a093730f9a4614413863f250d12ee0a183ff08f2018431780f507e264ac0d7814b0a4220d42a384e928f2121c43e97c911550a2645f869313fa1df4143c02500c2649c3e6802d05c21f4c43a87d1120e210c8c28257026a11e494397432b8a011497b8043050e0a2463984bb097e134c2cc820d2b66142c3db84eb0e6927f61f8881e917f4c0cb0c88450f9e649c349877d07fe5864424888108f203d4c95989f02961484a3c8140891b22fc246992f0a8e581a428c47900c22144b0c45c58cd61bcc2e249cdb2c248c24dececf23623b1a037d0b300de42524dbd68d1e412686029877c8fb3659c3ec499f8f0e422a4ced3e5212503ce219848b0d4203ca4cdd68727c9265e22d8008932711ec0044991804600a410493ba869f49dc4008433171a5ba40ea834e931f46c41f44985ac7220ea25cc4b92c3125f621895d892c310ccaec495b8ace0d424a8d34d1ee9253606680fc8e8f1d1c4a5c52b06ce43f249bc155126d107e218857f083d24fe5f894cd126f05347a2478f97e23dea3c1c0230f1d0b063c18f7c8477082c337824f0582000411d42c184160a14337824f058124967d099231f452486c6a90c492374d3407497ec922b4beca8296188c9b605c9184007800e193211ac0070469060600381809227001cb9e448d800e123217cc00705f1240e0038ba28def001c37b42f1800e0bc2193c007064d23fe003965a91f7001c8a348f7800e393a479c0071af923c60038f9c91df001c7cd48ed800e391a474c0071c85239e00390a691c7001c6ed48df800e3772466c0071d15231e0038f56918b001c7a148bf800e3e7a45ec0071ca522ce0038dde8d1b001c34648ab800e4502452c0071e15226e003913a9133001c8a44891800e4292446c007224d222e0038e309113001c7174887800e38ca43fc0071f2d21de00390a090d3001c7834865800e44f2431c0071e192186003912090bf001c848485d800e42a242dc0071c2d2166003906090af001c8314855800e40ca429c00720b920f60038eb69077001c8264839800e448a41ac007227120b60038e4a903f001c880481d800e441240cc0071e1d204e0038ef6901f001c86a480d800e432a405c00720f11ffe0038f688ffb001c70047f3800e380a3f7c0071f091fae0038f988fc7001c6bf47d78cd64c423e4d6e90866580c52047bf897a297a157c52d055d1e8600390848efb001c77542c184760b04006877d10251b8e16d86e305ad1e3e379878e8f332e3421996e92d0e285a3c7c2110ad6011c3e485cc8f1747a457c47859d2a427c7b947839d0a427c7b14781804e49ea0c2c40b2966609c0c2477d8ffe09aa0a8c15111e11deeabe883701991de60a698048eeb08acb064773890e151a047c08f0f6d0f1e276814d078d1dc6a25910c856f02d4210407784920adc03b812125d51cd639a88a48b6727f450185b313fd1d9e15684f904ee659c1208bb485f70ab427c827732ce0bea3adc2ad32ce09044e8475990f61d62340c68105c5121e13383a90e82121c9cb475989d25fd4a1b412d825a29e47644743a8ba123a39fc3d903491cbeb9f8fa08e570a5ca9341dd843a0772392c4ef26e91c8e0128ee08e330534a03944483a732dc0e98ae88e2f62943804713ad3612f45a3470f849251da386d1e90ed50ea61e896710e820ea2385c3cd0d051c263698426825b04cc09690208813008420446fdadba439237ac7cf0fd65e7ca6a46f1a71a3b8a2c2d6a32aee1614060419f8e46067a376c0e91eb91b2622f85890d911a0e1ad87230d051b969d593428dc747a490d46c9a7a202ca35ed6a314fe15fc21c462184ba1882358c4612a6225148f6970c8d5b4d0c2738aeb32d2505217fc25d05fd1a96c1c94ec8d2301249c6858b27051a26274994c8d030d5497a419f8e4a115a06cc03301b2067c02a46718cd2640414288b310324ae2333c76f085118ee09985290c75193612882531f3518ee0aa8b3f1451086627682188c6313a41944621a4b210fc17f460b84a24b4a2f4c01f0b971ab40db406f84aa07fc03745c1850a3e022cdc4ed1e8915a64708ae51efd0abe15793de8903)))) (q (q (ReplayFast.packedGroup 6 0x93683d85ed0a4613a46e68dcf08f20184be497cb0d6a21f44378ec328f22624b748b8d05ba2f3483b411b80860a240b28287049a0ca4844811b08b60f8429184e92c320abc42884eb108a17ac3aa87cf1da6649c5cd8ec887c34c0c76643298c5e5ba45c69603095e0ca4855829121360f844e6909487c310cc22d8961060211345cd854a86532e34b43843308b60ca44b08301089a152c5cd961927c6211425e87cf324e43d2126d0c520f613a4291824d1d860abe23c83e0849b41ec862862f08665ba41268b8c850f0abc1434329b2662672157c99f21110a1e862907d121e41ea126d6031335089e218816988b212620b2c0431ea1046e4de9303126a4252021c043051211e4030811b02d20a1c1428165055e093419484e90a464fb41ca87cd0fa64614c54864510ea518c0a594370bd6089c20f84af27923702113cebd1a9e35341139342865309341428479072a3bb2157d3e9050a11e426e84b8844f48ec1a84165850a10c4b748b8d3042159c36c857711820ca49f5803f0bca382470390e1055e089c81b81650dc90a1e14481690086046c0cc8287088243a49f484e900c212ec03085998d6a17b487644bb9dfa5f2c6004441886211648668ed71bfe13a42918029004210ec817835108424fa45e690cf05fe4392143c0612dd22e349f59821095e43c4143844109d243c43aa852d08f2018425e851710fa5f248764441804a38d489585ed04b6199439695e5249e43940958bcd209d0a1e86690cf0a4612ea0b4c2890086046c1438441139a05a476a444188660ac4194d3ed0f9a46143c091ae856346c486242878512010c08d828705620ca427485230882148c23c84bd0b325864b4d8efa8b3313a442288490f9e2204c93851721ca1d443aa90f10a8a1d043d8444188f2431476b83e190a213acb0c864116a50ca677c90cd260644a2158c02d056213a4194847900c24c64608884d0bda1f2c89784b11df90ca6862968d219d0ac6866844122510a1e21996e9171a055c36c98190df643c429b82870eaa13a427590ea850f64b4894411b8b320a1c08d82b127d200b41f091af244e13a4b4d83291d210f8649a8e8c85630a1c9f48f870b320a1c08d8e8700c20e4c7c542218a8a4a6208dc43100c25ba45c693eb3042159c36c8577095e07b411087470ce60a149f58479005a3dec27484bd0eaa0ac428b887d110649ac442893907c236246c58f4921f2089c9d5811a8e8f11e40308fb11f4e093c274882884433e1c7c582210bda249a143c5990e8e09043ac893504820a1c3acce8d1d0e3a3c2748523041619bc5f585451d2a1d5427547478c5e10ccb749603171a5a1c18085452d7203d44ff8f7c86bb2e34b4396e90866229c07a927b26c2017400a8037025217749f08307067613443b680bb312615140a1835d04fa1d1a2cccf651ed61664741934d0e5f1f74423969a8b333dac29184e908f2018421996e9171a12bcb43859927d660847b796f91ee51666317960312411376b0e839489733b5c770895b118111063c3912a850f4c0c7c4416980421f62042c72d09ba15acb2c8d08808705a415681990512010c21883010a4211642109687303260bc0428021147a290c25e8b550f9a1f04930806d1982092409a82012e0a43d2042c4590862108425783510ace4fa40308085050e009422084af08f201843328d4f1e2612f41b9875921f221bc5e6988526b9110622c843108420d449f49441095e11e40308f131a8e17b439695e5088243d45e6974c850f3b7425d8ee0810b00b423c80611e423b9478b85ed04b613a425e96a9109e22a4422887d2d15010e22c862f0b3212e4390878b325e18bc016872f218a0094777828709a6445429b84c50fae2d543e687c124c23304021824904020384b8282db20ae101404247d794862474248857106f615e41ff82d08e5f5864422884d0f9e1f843eb926104921cba3ebc7d71de91e2e2a2840b0f161c8e16c87178e2e1712390c589096e5a8a2e2c7b30e421ed225cc45900c218bc25c992f0b8a283c3918421084612dc45387650e8a150a391c061141e14dc31784c5092215cc33291108ae724742b8837b242a15e2262c573242e13122e2c62f2c32165442687cb0e4617142588069013a26dc379866b14123432391c7d7140d12e623c862f0a8a102c4fe878b05b2092413f84b9072a284a25cc4b93246008439144bb8bda12ea509c02d08f2018478c88bf1e21283e78e915b07264542504c1f70b5526de78b84e9136d281e87090df121f13a4b4645c5804a58642ca8845109621343e787b90f9612c4c42807304b61714790459988662e34b4380f530325ae4b74815713fe442425e8b8d2d0e10cc48787510b3127fe2ca93e3196a135457349fd8a8a102c3c594b2921f2e34b4384330c5e1e646548ca50c72594c62348bf8bda3042397c4790042621caf9470d9506596454244b9ac3212e4422814b0f9e60422ccc47900c200b425e8c11194a18cc6544169855a06640b4828889d711e4b0c84bd2a0d05a62cc93e909d605a47d08e8f324213a42918f4726ee13ec0a58fad2686151422596c282d316649f484eb08b63d8c31788bf0422243cc9781690e5e19ac379875517fe1c3468c472f9b2a1cbc81c9921089611440708f4d016649bc27984f10c46628c9b8472f8a4613a4ae699210296) (q (ReplayFast.packedGroup 6 0x18fc23c865501d25e643498539026619f4a0482c1101e53fc09d838a85831cdc099853900464fdc3e1926b04b2183c28542478d26408437b8246849b18fc0548479058209343768f5d1b1614e433e8f49035a1b92126c2c10c7e00fc0548491049a1c5e0d6976b0da70c7c18680fc89230b0407184590c7e08e420596af00fe14e40748179007e02a4030824d0f0a198c4c095a732d603340d997030da6144c341932309220ada369c09d2ce6606c09094091b0512462488a68819b01a406681a8849b18fc16080e32d5e11e411c80e90a7219f412642c180fe18fc23c804301d214e433e80e305821b4c6c58d891e921164218842308422f34372d0f9026650247d146d9a80e4c5a369c2c101c611e431f807f008603a429c867d08b205e4218835108421b4c36c802317e224fc6c18bcc8db335b45e68f3a8da70d442b3807f008603a429c88fd00464fdc5f887c304b243d2160c63f05823dbc9818fa8858318fc01f82c08cfb049c38c424d9e9209347a3465581521e8231fc6550c7e5abc33e46cf84c61d3a33ec6550c7e573c7428459081605e403f95cf015208acb748b8d0866464c0ab805d323664642be8035016a02dc0ed825f0cfa193418c869f06b6638a326d40f2756516a11cc0a91ea1089e2188459084212d41a885770b06089c11c91a1306a0c0402e991b30ee00dc01a8b49320a152ca078b810ebe227cb87864d1279195632a863e8d6363acbbc465580fe004432a80428d4b21d4450469d827a60d4a2d467d815205247aa8f7d0b2a2d82326c3cd05b118fe05480e327265e64230962b0d261bdc23c8061005a020c31f838a8c8b4df49ae4643b2423cf2320c5bb138918d638d87450daa1b4c352463184be0ab40cc81430309013e90f804e8bcb640404145c58cde3c62054c17b00fe4d9c05445a380ca1ac206cc39701b1166e01f875a8b3303bcaf1457388de51e2027c2ad009d15a615685688a4b114433e440b8d3a102a26ed973001113164cb873c8977264c52c43af86120eba25cc9972a29029627880a488832d04004442f8e72002220fd6f300110f864cb8a0485575614004421da31a00220eec46f1821054e17485248167117c05940ad8d4202b208dc5ed1f0102a6021821d02365abc054815319fa07741558021269a2d2c3ee88472d364422155c64d044746c478841dd9dce43ac0ebc59526e6383c09a846d21c9054eb5781d702a607720ebc4590332102c0eb8ee700c2166487441d7ad5e10ccb748b8d24f603d49459687002e017438085a303ae134405d8545034243c43a5856283bb0774010934d16961f6c3ee87cf108e4c54b4d914c83bb46c478886311e31054e21996e924f603d400b805d0b46075430589de8153046c22c821d008618bc156819902a602a42c58263271a15d4587874f03ba17e418c9371055618d2054d6af08b264bc31782890152547496e96032d0e0f843178a4504462904521878d2f8e594c31c8c4487c301842f08a0e81535abc22c992f0c5e02a429b84c5092215cc332866b22210abea98874481530a24b578459325e0f84010862f00c20abc1ee8a0f015257ca157c4790492097c157839521fa18e409a937288171a5434d8697192d0f86b5783e114261bcc3358cb72d5e18bc1f0866b08b2102c248857288175abc1f0866b0de614dc67b42af8042097c87e95e52231088e157841e82a75abc22c85450816088c2138153178a1b3c3914223ad5e163411142af88f20aba20fd6ad14250336066803c87c326dc78e42238a8a088a157ca41148a28f452484d50c862d3a111c40b0e2e613c0ea82d882a711642a2840b04461ecc3da826304be054a111c54508161714c27411b843a010c23c811b00a61df401082af0b16240c9438b4f0fb603843e7822300da04d434942af80a61df423c83e9050a0e54143c255010508b6349820f90b606b41c5411b855a0664021811b0b0e08b4143938d08be083a143c0830bda00b423c80611822050208dc0430236087402182af103e10e423c80612c32212442688810fc20a1c452889b277a12f435a84e90a460b763208516850f586442289110b2a18bc33182870d26097ca6842af805a11e403082af115622fc41a42af8c5e58642ca884512224f3400b8015003200dc2d188eb0b561a4c09a8287113612f4c908b71026e2162143c5ed0cc6097495b421d8086038c14396af043a33f47be9619109a1f844a88e84850f0874b5782872d5e018415782dd0f0a10cc194c5a3002e49ea16ec5ed005a11e4030992318220a147c342af805a01841578f8917fa3e1a157c47900c20a14492992309d25dec7c842879f1646c47d4421d88b218bc0bc82870b16098c9c68575161e4e1c2fc96c30a8a4dc4c0a8635043a0aac18c874e850f05e422c828704be0ffc0a183ad3176061438d87450d2a1a6c36a9412850f0a1c03087b71f4613a4291891532424ddc2a2840b1e92052c09b81aa850f0a24b5782871d210a262198774850f00b423c80610bda0a1c6088d831d1a10cc5b642878bda00b423c8061049a3e447a392c7048d09362f6802d08f20184b468c110b3506162a2818482374ed498f84388087046c14493e90512010c08d8165049a421c845852309d2096c2f6847900c200b425e97c92f96211443e88a906a210bc28b85672d11093612693e920f9) (ReplayFast.packedGroup 6 0x55435b8a28810306b40ed823b2e261a4c1ef828501024fac126881e81035c4c03780a9193220f40968539010108ee0d6823b03b50a5633789d08477010403f80a9050a01bc317877d27d608ec2c5938d096a0a9414a846d0dd61b9c2d9882c852b14e44fd854f0d260f7c09989f5131a20543d580b5098e280c4b884d513f108ee8d887eb218a48c40989187045d076e0ed829508ba06b4037823b2c4a0d3c15890f90c763c4a158c34f0ce25abc22e962500de46c4781423b852a076c0d6845d050a01bc29c823b0562200493b84330492051c15b8a6721f2017401383df040220448d742b180de14e4778823b8cd208ec40092772dd22e3421982490242159c2578a672d6e009c3ed91ae847719c42f6847905623bbc11d8ed4856310c41a895b1095e1ac47748d351a662f347584295835a076c29c829505625ba45c685670afa12bc1ee83f72d5e46c488843f788f217b446086b11ae635c42348f3c87bb0a14020862f00fe0a9413c856913b10ac614a96af050a01bc020862f00fe0a9450086690b89076e0ed81ad0a721184142902b2dba1a4c1ef86712bd221620edc1ad008201bc0ed807f050a18bc14a89ef089e03ee31780fa852b010403f82850c5e07ca0ffc127026223120f9c2a509f20a520edc8a5119a09540ff9630835b06b40f982b108c618bc9f481db24ee5ba45c684332c0612d48f180af14ce01745958b4913fe010487542b183e60104037881327d620e4126c041131d07ce12681ad08ba01040ed92772dd22e34219813b028e12bc25a91e314ce439402e8027169207cc2ee85e30a72010423c8a430c7218dc8d187db0fbe49ac44088a120a65f04895424d835a0104224846100de204c126962524ce1a4c41c81330e6e198c4c284612c4a04ec04e8b930dbe16f2126c041089214e42f6806f102611e4406824d107226142b5813b005a64243dd424d88c2221c70684352b8e56c425786b118aa20ea0d6c041035a08669aa8f86835b06b402081db171a12bca2590e883b701040378ee683af198c53d416596ee439203bc041210101be03781d700ee059449a91df27d20ac203bc165269a1f840378077015240ac845821920410596054804100ee4202037c1d700ee01bc02080a900fe05947a996af050a58147ad407781d2075c03b81db27d2093448d899123be4312126c07703b60104b898247a1ca04cca0490e880ef075c22c81db00ee5abc123934d0fbe49b448d96210cc1091e07484791c7614e4b578459007e0104054962521ca04cca0486d9029644a489584592c4a198c4c095a7207608e609d809d0232144cbb4407783b603a40eb823912364d344c887db0fba1f7c8628911120e49b41a880490ace01dc8cd90c6847303a4020822da17a008c5f890e883b7075c037822d2d5e076c48d8f7c845b00fc020807f015203a40eb862f03b60a1448d8991218a10c44bb89f72b4e65ac15441db80de01047ba41d780de00a402080a908f201840eb88c710be24d440591df2f4240ac44885ed048d075e03781d703b64d343ef926d01c64d3cbd081212c461a4a0edc0e9008211e43f78e3b08c258ac41d41d781d211e40d689910ffe40ac71d8854835b01041f4406f835a476c035807f0086008402080a92d5e01bc8448b4b03ad01be035807f00865abc0108041015201bc5a59080835b0104054847923b6217c14286ff072901061ee8041045a09340d68459055a066469a86cf1de106b61fb83dd008208b411c81db0bda198c69a925926663ba40d68eb087ef01041ee822d049a5abc777424d849a0f760ed91db0471081607485391465010611c81db040a03a4010802908f22d4413f853929ae28cc3e883d9120e4d94020422d807e08b410242d5a2fa5a12126c2050efa08b616a822d045618bcb5796e9086633f42c6805d1786093488842d5845a08e40ed862f026214e411596af2dd22e3421985670b1a0174c8c8b771786093487b80b72c9908b611c81db0a7208b49f58083086a161c21284af05aa092412f96310d261a943e9422d903e08b411c81db026208ac317808304c650442c5938d07ba590405c83f6845b08e40ed85ed2666207c3319259045908162f0823903b608143078eef1daa18fc9f48ef08c7f0094a6a87cd0bda1a24776460f8472076c054862f171a089c257944b2211089e1568199044d1786102877d103e17849f580828bc308e40ed85ed11fe58c43e686890281134e0b889aa840b134c11c81db015208143078ed4840b16bc31796e90866580c180854b0bc2290c3cf820489a70bbc11c802509a6076a055c433171a16bc055963b049a24341d5460f804a134eb0c985f29a9093621985af138a32ac3e441db847201ac03f8043055a0664054865508b2076c1318dd50e9d076e11c806b00fe010c32a96af0152422411c806b00fe010c0ed80a904990b0623490f8849b422c010803f0cc6579426990830e2e40820edc0a91d8a08e4035807f0086195422c840b2d5e0ab40cc80a90c5e08acb748b8d086664642be960300ba02d405b963b03b6097c1268a21211109360358f3916de193211cc2392726093211cc24d08be05e411c82631ae61d3a11cc63f049a08e40718f6327d203a481c8f7c847308e40088654849b0934008824d0c7e02a4160889109235e6434981332812226a160c24d08c2))) (q (ReplayFast.packedGroup 6 0xe74815807f02e243d41ef9041029a05da017c03501320e7487a83df031600fc102802e82ef00fc15689a9259605da1cec4790315091e10589ba8317062c9aa910a8317026403e80350316091c1ce418b813201f401a839d2dd2159c29c818b26aa04c445b439d9dda1b74774439bac620dd487a418b9ef61b747bb409981320b7c03e409986c602641cd813100fa11ec01a818b04aa01c43e683750fda113c126439b813200be03e8035055a27c4017817901d2085402487c1230a06ccb5f867b1f4506ce4c0996b23ca2742066c13d306a0e6cc3c4099ad0201f601a807d01321a4c066902b23aa1bdc124853903661fdc1b8c083050b49ac39b8c6b0d8d06ce29c96210c4a20f2066c03506e20266ab8807d0a7202641ee8035013218ec04c81ff0a7201f401a860f019a053427680e3050a02aa066c83d0da2231204cc07d0a7201fc04c8035055a182409e827709f2262a04cc13d31da5daccb583b902621f8c23481b3019901f601a83ab00fa14e404c4147829a0416276862508e6122204cc6930dee11cc1e3838a80fb0eac31c8539028e118403e838b029a049c276984d020a14c43ed809901c249ac4d8839c8c730eac31c88ef0fda216231cc035075618e231dc2ad04ee18f41c5814d134a50e44f180e309da14e43f484cf073118e630780e3180e0e2a142d22b050a0e62307c25501c50eae815803507560dc629c80830d26001c1ef82ad0e6e0dc4156827886e327744f2837113d90eae09e8539075623bc09883b8875700d403f813d31da0eac15682770c7a262c304c13101c50eae42d809d00d211a417b976b0afa06cc1d581de87c70f8c43886248bc303e41a480548b8b26cc4d182bd13510f76477885907ba22922dec6d7018516ce1ba96308b0f0f7cbbe41ad897a08ea0bbc0e912d904a639686770de61c3201ac12907d204a401a81ad02ed091e2199964845b4954a304177806a04a4116817708ba5894123422d82ee03a411645698cee1e0a248c0e90ff50866a9885bc82ef4d5477c4035825200d410c416588b243c4c978164825305dc01a84910251157622385fd0bf6538c2134531a80e51aa248c01100825a0411cd3551f4905de0bb8035047223bc24888a4847300440bb803526aa3e8a042c677010905de11c801102ed134e68b8967055d096622c843106a265742104177806a05dc0bcd3551d1905de29c803501d205dc0bc871726aa1fec7a2417981d223f4011878e82ef00d4298817904b205dc7aa94091ef505de22c840b08f631bc04e806901d214e409994091b0611cc36c814b02ee11442fe85fb023e64141ad8317099105de22b896509ce21bc0bb425984b203a4014853911fa008c0178bf109a643d212cd6af06a223f42b3947b004614e487a825925d114c600884eb80823e02271c53900823e9474981550135134e2b591bb04b309643e14239806a4d5411c44798e5e5afa11cc54910fe21a4239853901d219f442989330d2604cc36c814b027608e4ad38a9687ef01049aa8864806b00d409483f72d0201045c684af2896454a1fbc03503174d548ed8f12806b04a40c596810fda00d21eec12301d200849048778806b00d48ed8eb0849b476c75c418b806a062c0948b8d095e10cc03f824d029a134a126c041289641a20c5c18b00820934a6b8ef2849b14e403587cd0fa21f4c8c0890710ea09343f4988d2ef20a160708099095e1822126c0412d263afa0c5c041050a0dd40208f1520d203a429c87e882cb19dc98840aba41601c201ac03503165a040944035831604a4020803503325ba42b3857d015638fc234853902620592055d6af2dd215f422c840b086608ac02e991901560adc736864c806b062c0cc812900822e342578035289644b201ac4332dd2116404e806900d6089c24586a10aba00d4c2585e70d3a5ac20c5c18b23b63b9a0c5c12903161c5cb5785390262476cc3796310fa621d412683dd1962159c5bb8ee887bb58c43e988750a7212bc1cc88a11e01093696e84af289609320c5c18b056204a40cc91db2cfe0fdc8ed8459026214e423d80690f9a1f4c43a83dd084e159c5bb8375089f461404e90f512ca51ac09e845132ad0f7625784b7096a107428184e708ae4a4c375830d063a1b9c6a58243042d062e09481310a720664218835125ba159c2578b772896062c1ee887924e60fdea888ed487bb10c496e84af06a2518428590f50e522f3437386e91042355a0c5c1310a7203a4a6b87d324da21d40c585030296139cc3c90f4856301048ed93551e290a16a8894d71dc5093645090f4847710ac424886d09c5088e8e0963083b71fb442b4129a6aa0502054c12f0a722ddc89f88a0810304f413d407791fe4982037c7ad25ae12c2021c81d008302a4040804300ee076c03792770276408427680a924ee477c020845d00ca4fa4b748b8d086615ec25a91e3015e0c04315805d0a42177409493e10a960c3418285310ea20204054908909d6421a0edc0770086010403781ada4ee20040a3834f04e901be040806f01523b1203bc0810ca9010e04080a900fe010c03b87a1010201bc0548cfd1d8901de040807700de02a43d08f511d8a422c46085672dd101de0548077010306b404081db050a0104317807f044610ccb3b42238a72088c25e823a83b7076c9f48080844701bc111423b88f2) (q (ReplayFast.packedGroup 6 0x1a4c107969900ed04ee291877d02fe07442a380130a4613a407a81370276069a0bfc17f0a46074646a838a82ff004c29184e901ea04dc9a4813b82964dda094c013055a0664071847b08b25a0424c88dd13e2126c016812903a2360c7d08fa7258a1cb433b992f02fe345c070874b0ad204ec7b541f380d204dc04e84d92a62564491241d181c65a04009845911ba27c423d812900c2190c7be992f03a107a68f492fe83a301a435a84bd0bd6115c7c184f10de619dc2618ce882533a3c0948e94835f00a4b4d8845109a1f3c3e587e124c2497438793bc8113004c07a82ad033204dc5ce81af034a151c0a5930f03a202220c6d69b108a21343e787cb0fc206320edc7cf0f5a43120e8c27f11e9031635a80c52d3506364029260831710ac0ee80c5909217ac44080c50a2d05fe24989671a2e1d2ca988745028656442de415fb24e47044c4413b87fe097c077813a829b597434285cc820b1cb429b868a805f050ca9e4013820a004c0a6836f27d200bc844414d80260dbc0c580290bea11ec0a696b523750536009814d005e14cc839414d829a062c00985f506de11ec6628459005e0aac54689650f9a1f049fd815f256249840cc907504921d3a0afcf4f0b1611b439082690c4505360c580130bea0dbc23d802f029a5ad49fd414d855a06649d185f5198a3d3c01089650f9a058493080b30492107a081c7490a55004e017814d1d8a00a4081801320e6570c3e088432d36421a009c02f06de004c0089080820700bc1b7817f005e422c0c58029005e004c1b7847b0206004484090730ad646ec12787c30f822444b7285eb12c9040e017836f0026040c33d806508b211ecb12908304321cdc5424103805e0dbc00995cf2101033637f93a480fb008498a821509ed00c62fe825880270334017807d09fa053402080611d8a00a4018802124c21f343e891851086241c239919128d65a6c63992ed05c25714a9c904b077e07a419984bf1056209444b87f10b3a057c2ab85550026040c41340cd805e01f427e814d019a3d7483e87e51da10336017807d03163d44037907280fb0dbc01796af211201f40a6802f019a422c0178f512d5642020c5c02f029a3b1203ec14d005e03340c58f51210e148c274807d05fe1c5c841418b805205340178f5d215a008421d93192042211438b87cf213a01b20bfd6af211105e660b8ab709aa30720b8c47b03a254420a6d68106dd04160178041211903360178ec480fb00bc810802f3242421a018cf51005f0104017807d006203340829713029a4fa49c981710a7212440bbc0411de505c675f906d20b6063482a414d819a00c403e804110ae062c431410580fa00c406681050fda01048ed8ebe820b01047a5818b1d250336017845f006201f4020807f27d605c403297132726041493b96e9086633f45c68801056e02bc180805d096a187c31582a5047e12641868305060e48e4a278bd302ee03342a5893d02fe269a082c02f02e24e4cb89803100fa010442b86f70d2622340a68539020905c603e803103b610cc020807f02e205e20edc04103b623c20c5c0e90a721fea0bcc1771355051e0aa8148806305e4017807d00fe051c155800908f6116c2fa806508ae331438293e900220c44cbb829d051a538c19695b1006207dcabf40318cae196c018829d03f207d4146801e828f00bc155802f00124fa4390807f00fa05c40bc85f508f6331422d81470a96240422b83110e0a65dc3ae879f29c61acc4da89ad094e13344d7417989ba00ba0aac00908b617d420f83a10c4503260648456828f05340aa824d126d04ee16b82db053262da093c7a700a2544a043c7a706b2149418a920280fb021c09d927700fa010a066c04126aa44b2043c07d010e0ac4271408780fa01041fb8b8d095e1dc40c5407d805e01fc03e8363010e14cc2fa800908b601a423d845709e6027409d850d0199021e03e802f0bea002422d806908f6115c273813309ba021c09385f5001211ec66291db1a8a02cc4b2841f0f9a1152093c02f0bea002422d806908f6115c273807d026613740438539198a360405986230e5225944378bb90a15021e017940902f2055429c944b06ea021ca6a87f5000250b4b00408788ee461443d80870a3a09fc3a88440819b5da41b58c3c80fb00bc2fa800908b601a423d8457198a01fc26e83110166188c06690f50e8201f2066c4e728d101f62a582aa806b08e4b10402f806a00bc03e80cd024e07cc637804124ee048429c8205028e41ba102c53907c6081211cc2850fed07ce093807d027649da093c127006a00bc06681f30c1601043688ef283e7033403e802f006a010411c860b0cea0e6c0f985b322a507ce29c80710fa621d40f988a084733ebc7ca86dd1f49033603e82df01990816020904683e712bc5c64127808200bc7c040cd808200d401780cd024e062c3f6817720de09542294127824e04c47a5417f8f4626a415a89b2819b01f409e9277019a5dac09e802f006a0ab403f827709f207cc4c581310b81033603f802f006a0ab406695a732d60aa409e80412e0608e4b9884af02fe1dc42e0417f8082269c4c6815502fe3e941028f1484730ab413b84f904722692066c07d00fe10cc066439d886625da11cc1552219062e020823882ef05340aa9068813319ec3428f20805f00d404c818b005e) (ReplayFast.packedGroup 6 0x4dcc3ea85b90b6a5e9a016c3ad0c6200b2030c041003a444c2748523004211dc020801d1c4a018498c84bd16521ad4ae688451092213407580e50bde17c40ad87cf24d622043e592610a2e469c30386e1040e023c280403d807a0352079c4af137100f600e8041008610cc5c69687007a0074020910d01e604a40208013003a010cb748433171a12bcb4381552e2a03d402e85dd03fa1344c4985212ea213a4ad941558ace3e947ca8f8d01ea094c419805d1f6617742a284d08253010cb74843300262e34079812901ea01742ee96af2d0e09dc4ac8178825303cc009801d008610cc194835c81e7010c2198013003a01040798e7722a62db429188d520dd03ce0208013003a010c1568199086660645c696872dd21164094874b05120fc407a91d701e6229c26883f30eca14842958fb322ae438c87e84e902bd04a60208013003a010c2199819171a5ba41ff828907e264ac8eb88a724225644295911a8087007402140d5803a05da05ec04121dd01fe00e84ea807b28f425e9152803b004c00e817f003a04a400e803d05550136353871532ed00f600e821d003a0024009804d27d2151423d85f5024e5a8c36a807f02aa00f203fc269017900f6009801d0bea002423d804d0a8a01fc01e93e9086603540b88127083e592c48b817b027e0e7c1208b130336242448e891f121624040f083bb07d500f601e821c81a3002423d845b0bea15fc0c5403d801215142fa847b277e14942188127007a055430a99770b520c54a89403d8bea002423d8545277e10c4093841f0a4a61ec219845b2a6206349b892e7051a0e7c0d481f70176034401e418d8012151423d85f50862049cb5140d58012151423d85f50862049c20f8433274607a41339513017b1854cbb404d803a0aac00e821d034e063400e8009002615142fa8dc108b6188c25c847b086610743d3805125aa0d6435484c3009a068406a404d8036004c49891d3018202f402681e0834f0634034801b003a002400985450a42116c2fa86230b1612e41248dc108f618040bd8961231607a4133841d0d0616140d091e7034e07440ed904b09b6247a0edcf1711aa3b020e8cfa711aa3d320d3c95d12a6257c41f8956831b00742fa800908f6004c2a2845b0c4637040c5c2250f4d05fe93f80088253004c155800908b617d42a28a81025208720b8c3cb0541034e06993b682cb4e9c1c3844082774794208412b84da62ea094c00908f6116c2fa85d50bb612ec90c86bb0c4503568f38618818b2924343877f0eee320a044d6b923925c32043d7c306be115a00ec0770039021633f842880ef4d9c009402d805a00c634d9846805b0ab40cc83ff04be0eb40a182f731761c6c3a29337096e50a200ec01d221600c44f88477005a007403b81af010a021c7338e65225e64d4b4d40878042004cb4d8b29108a213407087cf24d61f2c3f092b109624ef47158199219e09fc0a585232ed61ab4930837f00d90216042992120d50216b4d9921109a414c3e592b080ef00747bf4031803a020a016c01d002600b422c80311e2610cc46e89f122aa58d48a64031803a00b40428ef0805b0074452801d0026014c44d9319109a1f84016847711ee64840448858803b01dc043801d0b5e0354062802902525abc01893150fa2241cae190c2806316bc09496af033238d4866803102e104a6020886111da23a42398255262a412c1ca87d50f9a1f4407580e505060a044588843120e0c0cab192ed112a0acc35f40c5802627c406240d5803a021c03b80d50d8216bc4f884771112222c0c640d5803a27c403b89a1002500760438077003a43a406a807d2211035603b801d00260314776845908f6021c03b801d21d2095400988dd006e64bc06a9108818b014c434401d80ee021c00e80c5097a00b429184e908f611dc030818a806f11642198b43091603d493d805d002a00dc11f84570676624c38240d5add210cc0ab89df148a29040ea8640818b004c02986c10ef9007604380770026031406a8029004213a4291843b05fe43940948e3720a25a6c00e81db108904a629184e905fe439401081650a4613a400985450806004c59495cd0286582a00ec19900d204e404e80ef2ed611a4b9896e1262600745e7857d03e2166206ac0c508b2004c23b88dd21e214b406a802d1df612f433b86f322ca06b4422884b10920384935888511021cb467f85730f2e04840a5873e81ab116400988dd21e22e34257893910e621ac4dc90ea818b004c0298439097a648451e883b2d0e034c937408781c627c47bd8f7d00ee021c062867b01c61164c9793111f050316016852308ee004c7c490f10de64c6446a81ad108a3cfc070926b026e027458580bc810f3df427480e300261514043807708f6148c062867b1d0a08545f58ba109926382062c47700c23a1cabd80c4810f038c042cb8d2d0e10cc9cc4077802604a403b847b08b25a0446e89f1093614840428eed004264bc0439041221e04ac276872d2b75021e009807f03e6035404391510ac60ffc0ce8678810f01bc8614085835e05fc09d84e90a42004c030802d26ee07740a585eb26863bbc76a8ef509e6021c042417f802601fc06a813bb2423ac206ac069026e02740f983ad141a114427985250a1a61ec53881f72ce6035401e4077828204a42748523027600a4010843b05fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc06b81191192036c21a80a2823311fcb4740d78636019c06b85cb0985036e18f831b062e0c2cbb180670ef61092050c013014201ba051d6412bd5028609280a3088a036c0b580a12ee60464af5831707120d6c3548b1a81b70494046805301461184bc581492f2d028e0928041271a0c2cbb1808d00a6109c2c685490e02028c2288667024a11fc033818a8147049423f831f062e0c2c04680530066019c22b9293014612b406d91770c9e10a43b784150b3d078633786c282a706c40a941db8b6e16e45f241d1824a06be046842883570a2c00481a7115619fc41c41a78d0a19dc224419b945628dc2668a2c832b292c52f84db12f5063e0c78a5309aa25e20c7c4cf099a260a0b0c9dd0f5627aa092c0130249001629c891303fe140c4378879230221ec9398005118a2e5c43f400582c2001401288552832203a022d4d70fa649b4022418d802e02ea0a8c05f00e611bc25e852309d21f343e9887b2d5221d42b985170bde17c49ae8cff0a0e0f0c0a8951e8303004c004806e82ff258c2b88cec82f311f41d78b9525ca05ac2a582292e65036643e88b508d64aa406c4177897a541c9e24171897a50e4671415f886e05a20adc47d257d05562f6866308e104a643788a92176233c49c40d98bda0362084c25107d103ee3ae997681df11342288a0c81bb17b412e91aa81b3199432440d5ae7e44a2065c6690cc63bea05ec013202902a66f682d921c901f6012807b84b615ac16a807280ef228492a990080df001c092406d82c60a4c451813707fe1a040d2403589de0c4a003c007006a4d9c027cbc1103900d6003803500de01b4adf804e80df2f04478406d811a2f04431404f9782239a022c539253900d601a80e3011a1df40a0881d00be0e4c0414035806a0ffc0a1806d008a013a036c03502860ffc15681990fc660fc478826708be121c43f83a903da1232027c26702860ffc04684870752013c92485471032218cc42954710d1013e0a183ff1226121c92485470356052cae68140806b228c046877d046a1a4c0a088412d3612bc422938d0f9e00d2022c1630ee606aa01ac0e30716064c177400787d2011440e8035000e55c43d0853900da013c2a486090b0101b6ab881ff0106183c07180710f9a017c5ab838a806b0fa4003971301c600d400387a1103a063c9f582f92c621f34421806e806b001cb8980e3000e1e8435e818f05f212bc2f98140800f0fa403b806d0d261e8429c83df000e00d49a791b523aa03642a4807b191900d6349806d00ee1e8429c8007026601f401a84610a72020cc8082530bda3124457843910ea2874a5d407d8d2614e403e87f72c421df203ec18102660dc201ac86311f6094c01a407b81f6450c47d400791de23c400385ed0cd2495c43f407787d21a4c3d083df0a7201b403b80e308c601ec03c854901b228ba03bc7a100da01f43be80e90d2658843fc890725b21fdc935853900ee4fc4137869080ef1c84099881f0afe5a8c02484b504121ff43f993d100ed01f634981330a7223cc46687e32c4203a439087f70ff249ac48392d90fd615fc03b94eb2d4501b6349813500da1a4c03e888d10be1124b8a853900e218845bb87cd0fa21f4c33185671086241c43a8839114212bc21284351026008497b407d8c161a4c03887d50f9a1f4c458926d10ea01f429c9621017a4a9c06588fb2f6a02a421a914281970f7c29c990110f6017c027889b090213a4b5484bd05b902f6452990110c501f64739901112101b61f48693026a094403887cd108601b49f5881d00df207c9f3814080db1a4c09a877d004201b43e8890700de4ba442f406f804201b43e9926d2c421e82022c06f008a06540714045808a01bc029877d103a01f407780bd12e6058cbb593a9013a0b8c1aa80f70896216c062c067019502f6010805f071613b49a087cd2f96020a03ec0530efa0fa403584f900f9011603780451252038a022c06f031e011203ed2610fa2241c1ed82ee80df01bc03f881d07d21a4c029807d114a17b4334925880fb1a4c305807c80ff4d9c071407d826a008403987d511621792037c06f00fa477c071407d80a61df49c684af00421a4c09a8645028101be022806e80ef15fcb5199791b8101be9f980e2808b014c17783e927661df2021c66932020f7cbb64041886a5bb201bc45908f664ec01b403d84a60fba016c5f5198a02ca014cd451a8e1b24789401d82120d4a009c041003a00b4021803d27d2004c014802100ee01bccb380450f861f3c9f690c880ef00f4009802d00864fa400e804100ee01be00e806f017901de714911308da03749d2406f807a004c00e8041035e4432009c01d00823bcc016804327d2116c0098433171a03d4c0c9687325e0e74030c213147900f6021801d0026010493f8f80805b01dc0168041003a445a016c043005a5abc218807f003a010401e802900c24b74257968700de4c543e688432d3601f2037c01d00260104896806f097a148c2a28ca080fb4ebc86e406f803a010489690d121e21eb48e0893880c35abc2188459003a004c0209819093211941a88583035e43748ab825b0e5a0e544ef8a4704fe577c3f380c50e9608dc8d2402d807a01fc016801d0082444c00e804100fa43ba016c07f008600740098041007a0184730914f00de437401690f504ba1cdc09a92612842) (q (ReplayFast.packedGroup 6 0x65dc8158704872717d428c438989c219720fac6930152022487e81af08fa5c5c8ef93e927260afc12090e501f2194404a8ded2056086a07cc1af08fa5c5c05491d524ee4fa48ef939308c6019407c928301220a8cbe98017060e569c1ea902b0e4247e438080bf0f5e12d430e80c881f35174045848f068a042c0fa801e815306bc23e926324e2137421980f8811306bc34991df27d24e4c15f82410ede49dc23e846300ca056c91780a901120dec1bfc3d518550a1e23e8743093909f6a7d876d07aa0252138d1f9017d09ae1a2803902e60e02127c5a90a49092e4979206838701940338282836b023409241af824a2004092927f047e049422e962b046a09c416a8b3d05fd0516276942e80870494006c1b5008606e40e8824f035e051401182090496466c4568907093e070c00692ae8497159c8ba4145828a081a0e8c0110499010e021823d0561010e02181d100220b1a0e8d5cf0499010e0a28207036a0ac411682d5042a010a0dad27f047d05160a28011024905160a28125086645d42b395b1095e49dc09081ad049217b40da90e50e6e185c45788750a1213a411c41b58496049421991750ace56c42579277024206b4124919b115e21d40da81d0828b049493b8145049608fa0fec6630cca07f2125c125086645d4ad885ed049619a44f98a67096a01745a485dd03a5092e0928011086606b4124845d0a72312437e41d1a6ba08da0d7c1af00d610c4125996703a107c693f81f0849710cc21881fe83a30a0c0d786690c020ab40e88247056204941278431046609d460d423385be0492116c2472d5e04920e8c283036a08fc092845d2c4a0b54021c253008506d693f8124835f06bc9978845122206d4230962532020b520dac6690b2a06bc997884b0f72128c15841af8b2a19a4013802b035e0ac4000800d041615ac401826a835f049410388012dd210cc0ea8058835b200409241ab92ce345c084c6d5055d037e23781ac801f003cbe740db84aa093206bd1b92e8d025e11697b6800b001406b86932ae2038a020c28707d1001629c806f0efa01040bd8125096a11fc035803300ce494425780d70d26130c06d8005027a02740d483570a8254fc04b80df25ca06d4a7140df863a635a04bc033035202740339251012e037c06286a128d9036e3be81250012023406d86670465036e3be80db2a6e049206dc77d008205ec09280090a9212dc23f8067011a0a7c06d841902121dbcc9781ab055e30ac2b64109824a00240d740db82f6336a06bc77d01ae0bbc09280670066010406d934f23aa02bc05a860281b7038c092808d0302036c02084af2c621f4c43a8a5703a1036e08480e281af1df4092806f001202340dc80db049601bc0048125011a0d8c06d827d00825a1c0bd854901ad092e1b1972b04961fba1bac29b08fe4c7404a94ef007205b446843718ed225aa009c01331590dbe00995f682cf004c0b3436b8026119a1afc0130e750d7600983b086b7004cc504355802636b21a9c0131b450cce0098db08653004c6d3431b80263aa218ac0131d550a3e009828e8623004c7fe430380263f4a180c0131d3d0bfe0098fb685f3004c7e142e380263ed2170c0131f790b760098ffa85ab004c7f442c780263f6a15ac0131d410ace0098d248563004c7ec42a980263672152c0131d350a860098d9e8533004c7eb429380263f22145c0131cf90a160098fc08507004c794428180264042137c0131ffd09b6009901e84d3004c7f9425d80263f52126c0131fcd091e0098fee847f004c7e3423980263fe211bc0131f9d08d60098fec8453004c806422580263a9210fc013201d087600990128427004c80d420f80263fd2103c0131d390816009901683ff004c75341fd802640620fcc0131fa107de0098fe483e7004c7f141f180263f120f4c0132039069e0098ff082a7004c75640a780263f82051c0131a4502860098da880b7004c6d04055841619bc1634041824a00cc03380a300824d3cb8691d5039e075405380548083028c020881f00b6159c03780a3271a02840929763034e1f8c0f881e902a507c6092808d04f207a40f841a780b6159c03780a3271a02840929763011a014c0d3869304f22b940f481f10d2a1a7c47b88b3110e2edc3a6873707be304a0f8c21f2f2a408c19041a7824a01bc0f4885b034d07a623f8892834f016c2b380a301420494bb18153af2a0bdc0a981de8317163420d84a080b70494051938d011a199c02d41198fde183c477405b80b60494037847f014601049c6808d00a6019c2a784290a4e069c679858d08364724157818b149e15b42fe855080b710842238425024a01bc051804101420234029803300b615f423f976300ce3314cbb80512f2a2f2c8b98a712f7e45da037c01300dd03e6019808d07a64a5402c40a380260494bb1806f08fe028c2108447198a1e5202dd5250d9a2f0c02d40a3802604940468435014201bc00480db09f209dc23f97630066019c04994d9014604640f4832101f207b60f68abb1862136c60f41ed83da2ae426a8c2683db133c2668ac283d30494046830d110e20b43f9823f048d046637385e10641036e04681be81af1e840a085391859028e25485e9098d02860098125014201bc08c831b06160234029854901ae232405185dd266a08fa051c013024a023402985490142) (ReplayFast.packedGroup 6 0x82e2748482816719dc162407b833e0d8202ac77d040e34cc03d805501663b1423e829b012a052c98e80270aa63bb2059c47d05360254033882308b223742b082870cb901ee1038d351a66012c7428131310a01b4762405580963a1402a8ed5004a00a47788ef30efa081c03d88d71ddd01563be96af00523bc47798eef0cc6081c3be847d075e019c02a825f1dd21cdc22c82190b5616546874055840e1df423e8d351a661b1413f8eef00523bc47798a0b1dd900a6014805501663b14002804b27d23bb47428ef31dde04c49c684af27b100a60598ec500520012079c73104a20c6202aced50efa4fa43be805500523b9c0dc82411de63bbc105829480ab1df407980550372081c22d847d00523ba4097c3af0e82099c5cd840131925d842fc824306924d2a079c2070efa29dc2a580b381e61df202ac77d040e0cbc014847d00aa649c3e98875055a06640798ec5025e116c77696bd04ae1ca431183691aa602cc59e8eb086d31f3442193e71ddd095e2f599270f9a017cb544055865e00940798ec504ae04bc77380730faa205c1ef836900aa3bba1b4c0291de50d9e77a83731dd9040623e8163012a0404bc180ce863314fc111c1310446141a138d531237900a607980291d8a089429780a304e2264c2fa8cc508b612f4a198eb10166107c213824906310cde033847d08ad0cc60e9968731850cbe0258e84825b1a0c0b683cd0129012e3be927f1d8a001416f845d2c563b14758812d00962cf47764319895e17ca108c211042a41d2187c30f191e0cdc56d430f865e0cc457e4187830e4bb215fce911ede40e47d7400bb2ce002a152c341128e0d9a146c9450e121d3208cc6cb0e890106020811885170f141c18682850f11341d79529053617f42fd83590b521962135c451089a2e540b18017012a047c1e698c08383198c0ac417f836a252420f413988de5132025c9d71d6900a6079847d00520f8402593e90e0a17d4cbb871f25ce13d4255938d09ce3b1404981b70b4e009c09c8eec82cb05242c24139b2ee1d44294817680530f842fa847d00ce03cc4be82ab0a96236c0148091022604e40da917b14e2195a09cd251005900a6155852107c211f4079897d09e2139c2fa8601004e04e40148b31027f1d440bb4139804e005c2fa854b11b614841f084e700ca06d420f96a30e5245ec3a0888f049212bc220808b022e048409c8e8d23e2142a09cd5b51d8903ce776820701e6117c23e8b9502c6005c04a813f0b22047c09c870a827f2cdc23e897d01e6058c0e08b95027e00ec2d5816508be11442788a8102a6109c3648199050e35220b2cd4b1aae354c335815882a7114423e8163012a117c8d6841d019e189c31183cd071e1a0a09fc06908be17d41f080d129e2188c0b280ce81e7081c145820708fa25f459b813f08be054cc42817f113a14840798f1d1e464f649f384af108a4e343e799271dc903ce274881b06e621bc439887b10d609ac7718f1b01e64e32135c4750eaa30520bfcf0321fa05fc782413f827e117c135828d08fa25f41528eff05170a2c1f042a588fa079459b8067085e099c1ff82db2bb23c8c2b88f1b125612f43798c8b19d21dfc677428d88be0c0418a84c504ce2374216841f0bea0d645c88b3084d713a409f845f08ea09ac180827104ce017cc428523123221149f393e903fd09ae09f845f08fa2cdc4be826a82ff148c0bf426b88fa18bc03385711dce0ebc2d58ef51a223bba0bfc75504d504fe09f817f040e019c23e8153277e62142f5828d08ea0a9476a938d095e621402f944c854b08bc3e697fd1d610a36c42805f1d7e11bcbfe944d0f9a12bc11786f082ff05fc09f870527d20c540ff866f009616940ac417f88a2112c09f845f166e46b4218870503ca2a042d2817f050f0a1c79186850a690a1e337815882ff3c6c78e86730eaa12f40bf415380ca3a4c59b80651d2a14b43aa845f235a10c41358e8e827f0a1c09f85f508f60ab41f093bf054a4fa412081ff0416250c34281530a8a148c4a0428b8e0a093a143c705040e093e59b809313e2093a0ebc59503ad09c60d7828a84d711d425e859527ce212c42488b91102145c28f843f029652e432541f588ba5b74008997e83b71dbc39686770de61bec269412989d25f2c09441b5ab0e0f8207cc52301f211f411a40f9824a11fc0034053836a014a054c01912aa103c12292ab07225032044cf1321b6453481c9152810f65447d04065830240ac054970d035e11f42318065096a021c2fa80c90a21021e0d7927701525c3405c84b50e424fcc044836308c6019423e808727d24e4c1438019007616ac135950106320c3c1e486b32a6205ba054c1db035e118cb1593f308fa12640ad841d0b1202a48ef939301120d8c2a5828701f2005c01d809504d66314183827083b702241b1846300ca06bc23e962b010e475424c861b277e056c20e852109ce187c9f493930152477c12080931662014441b875117164b3c38f88eb051a1e7c00f802703b643a40bbc46f02ed076e0ed819b057a15ba0edc41713820da44ea4089ae2606bc9c984630d26439423e91df27d202a412082bf011243f4b8b815b093243d40f281f50bea0f84049838907260e543ae879f0f36194cac3841d106e40ac27a828d0b4e022c2e2839b213612f45f081db17c50e6e0a7903c872b))) (q (ReplayFast.packedGroup 6 0xc1c380916700ee0d741408e2504a101de9ec807d06bd017610285ed027208a202dc1252dd210ccb40822702ae2e3425b84590456017415b8bc3144208b201bc04b047d005602d8125002a0c0c10f8077000210cc5c696e901ea0174b4384bd014600dc0ea8c16806f00540928077000210cc5c680a300b60c0c07a805d040202ac0f496e90ace12bc10f852306220ccc1aa81f3006e00941488213018e43e433986c3050a2f3405e4077802a01dc051926080ef5a6410f4015802a000412693150f9a1f4442189072d560494976969b041201da00ac12500b62e34b7484af0ace005406082930dfe20cc11b40c1824a2e3425796e90866116402f80f500ba5a1c0608239127204a4439826f10d664ec4dc82dc8183177433f81d2802b0494b748567171a12dc219845900b6017c06090f10532095407a927b221e01749b09687002a13a423784bd105209b423d8037055e07140ea90d91865030602d812508662e3411f80ab824a03d4c10854500ba4d84b438b2b09a1016e12680a30156069c2b396310fa621d429c8131024a2ddc0608003095e5de402d835305fe2f3416a40c1ac621f54458812500962e3425785f3073210fcb72822881570494b74804a80d3139c27484ed08ae01a417040a381b6069a050c52101f2125a04cc52b23ce30aa01ec03d046901de05396af045100f613484e9008617b401e82830002017c189407182860ffc12f82f731760eb40c286348087010c0008269007a0a0c0388077048d010e0008269007a0a0c02f81a7008613a4037845b013201c412384752e7e211442784fb0bd62e6c107409980e2091c000803d050609a404c82b105aa649c3e688432e7d02660d38043007a0a0c000805f04d21ad42f58b0f04c601de1bb824c80e301bc9f481a680ab18cc0bb4043834e010c9f4806e809756fc0004043807a0a0c134800100de116c050832904520ddc11c86cf000209a401e828304520ddc11c95bf046e5cfc42287cf014e649c87a826707fe1b8a01ec269035e010c0d34029842a4b643e2803c8003081c12b8055009600a40008099027a09e4197877d1a6a003c7628131058a01dc03889e10fa649b40518f1321f213a429480f307be2794790819109b60582051c32f00aa1df40008d35001e3b1409882c500e21f4c43a8077009600a404c813d04f227a433d800301450266000809d00ee55dc06082e5000201dc3be847d1a6a02640b6816b013a019c972803b2a66127204cc09d01220254b39803905ce0f34abb80c4801f11f4080897502c604dc5c3994a800334d4ba6832f310a0b1402a80291dda3b9c7788eb100023ba40078ec50a4600a477880551dce3bb419782c50efa01dc04c8ef50cfe23942b392a28133050c2a28994801f4aec294814f2aba17cc37a922b01561f3443e9181001e041c32f84cf0a3500060148ef11dda5d3419782c50e6e0004762852904450006197988500523bc41b180011de6015402582791a663bb416295293296024c5e9830b0132032c77a874b06ce23941528ed50ace408a065c77d0052015402582791dda0cbc16285450a4630d204cc0f70efa00a477880551dce0cbc16280770cf619fc7778ef50df21514118400180020cba001c45908621082000c09900be1df422c807700aa00048728f0121ea11d421385671051000604c877d08b201dc02a84270ace108406e84311152032caf2800100061eec78840a3826200a45d596bd1e21026602a826080ef06ac04c84af0052012c3be80a31d22348468f8e8d1d2613a406c8ec50a5201dc74481ff10ce21bc9bf97791cfe0d5c12c8e8f097a05f4c7341ff8146012c3be80991d2612bc0148e91035603647628e8d0a5201dc7448d1f1a42210c00793511cfe0d5c12c93e71d1d000e00197ce81b3012c04c80a31d1a13a43be804b050611f47498e8d00523a4418a8e7f00c65f2406c88451d2a4f9c1108e8e814702643be802900be0c041178131310a04d476283150566028c11282b509d20d5c12c81ff27ce2114be4831a862b0154080422f835608bc18a82551d8a12bc18c43159d8a12bc1628360845f0c043be81ab095e00a418a8f1326ba21bc43c884324e608bc77096af27ce3c6218ac1ab04aa12bc18a80730fa621d49ae8eec862b0c0404c805f0efa01540008025062a089476e81012d5e5d34a158f10862b17b4257847528990c0604c81ab095e00a478f8f1504aa17cc762830126ba21bc43c884324e63ee40394301862a1df40258e9300aa0404c4241ab813212bc02a80291df23bf477f85ed08ea0d1c02a8301102611f4706804b1d0e34e40d58121026204d4762809d21ca2e540b196e100722e1c062434780aa3be423a80291dfa17b40258e87310a06ae02580551d0e017ca268ef881330264762832f095e0d1a04cc1ab00aa0c0404c812483571df404c805510263be469c8e0d32960c2c914845913e22374b5c8efb21e21bcc3df40998132116446e409993e23bd401481ab0cfe026478c41ab840e5a1c033952908fe116461596b90052126c0d58f131e2212dc0ed41ab80523bbc37981ab1a3233a43948c9b0a2a06745d640fb8e0a03ec9734361805217cc7894347858a0c662f98eec858b015401483471de104561e7811502e50a5634b98bc850f1164c9e425780aa3b9a128c25b004a0542040c0810319) (q (ReplayFast.packedGroup 6 0x16ac2a2876f01fe023400082ad035220dc10b90c500fa02f40608c5f1776318c62b8c612a4220c4b3540c182ea341c0de8bfe817b02f431b8a1902ea31f468585cf193902f65088175192a31d42e78d00814b000c02e840108fa024422c849b0a8a0ab40cc806d008a019c1d78ba5064202f419b80a5287502f6001806d09e6045413e83a7067e1eba055cb05156616d458140a78b6216e455740a380060174200847d239a024422c849b0a8a01b402282c901460e8c08a8337014b5bf40d440a3800611f404888d708b201b40228067075e023419d803d04860cdc0e4811315e102862f681dc80d314bc04d405d800601a423e829b00ba025203ed14f1f5665bc85a40718056037a034c00311ae01a2036c003007205ac0484069855a0664001805b0a96033c001847d00d2024402d807100ce01f42a58427008a005c05084f32b225ae428983ff013238b403640a18026047c0cf98c080fb000c02d854b088a4ea2038c4590006016c2a580cf0006016c2a580710d4201b2038c00308fa01140348091002e01f419b80670a26016c2a5806d00e21a542c7407d8026111c228855b023e067c2ff407780ee2c2455985bb160901de03b8ab10b6e2ad203bc5b90b862c1a02dc00308fa016a034c00300bb058c23e854b00b7116424d40458006019c23e845b14ee4fa402d816b02c6011403b854a808b000c02d816314ee152c001801300b6058c0a593e914ee148423e95d9075e023400082ad0332019403484af083a1c8425a805d02420db49df93d100fa37ac0228d8680fb000c373830d085e16ac032808d0002085c12185750e52142c9e3973f1bee56fc6c9405d800611f422d805b00d24fa421783af0b56576420e809d00ca052c53b8521011a283407784e729e2188c12482630e521e9402e82172aa6253c05d405d80060234000807d2b9a01747d0407d8006023400095cd21e901a604e800300b650e423e83af055a06640b1808d2d46004c052938d106e1b242c480a080b7000c03393e908fa576453b845b085e0ebc04682ad012202542d5801700324e4c034812d022e047c0cc807d166e1c8402d858b083a028a02dc003023e139c22881170242148404680010c4e188c2b2824905921ca43d2981b042e016c6c340a380261c84213945101430c348fc894d017d01f600184f308a2116c23e8a810a9606840a9842728a2483c04c8e2c80d3000c133847d012200e403393e914ee116c1d7807700d256dc8fd807d0a9501a6001847d00ce116c9f48091007201dc1338a7700d218a42fc826b0a9501a6001847d00ce116c9f48091007201dc53b808d04ce005c1d780a105b6554c03440a1870a0bb203ec00304d62c3a03bc003085e02340978d3731921d042008ba5316d01a6a91854a80cf000c23e829702da025202ec13500b700845b140518b1615fc12040438086000a026c2110a09010e14d82d8807b000c1d791fb0bfe1a84357930a806f3d4c10a8f5a805b2b943238f7e804b1e447a8401380ce000e001812527d2091c0098036803711bc25e884310f6039a009c03d0026000c0d78283004a000401085f5024a11ec22d806900b6099c00d96a30c4612bc394804d26e223741ad81cc8037000c02d8267024a11ec22d85f500d20ab40cc8025000200ac66281af05062cc4028802d0c3e1d440b380430eba19b4068801b00ba24b420e858480bb000c0d7812502925b0c0d0852123ce05dc10e4043800615ec1568199024a116c0d7944f00860d6202dc2ad0332049423d80030bea331422d81af0972107c0268b3100a215ec0168127289e5c8c021d4e311ba027c0b2401380064e8c092847b0bea06bc14182490972107c59880512e46004a01ec003035e0a0c0128001024a11ec2fa8043007a09241b584b9083e1d04093404380060aac0d78283004a0004390812508f617d4662845b08da162c0ae8623049201343a493a50a8a56fc149403d800606bc14193a50fca0b1a01bc24700061804092804308662e3411a84bd2d0e1e6465285b90b6e2f1ca928ca6804b5a04092401584aa0cd2001c01505060494001834f03e9000e0928015050649fc11f8003002a0a0c0e88124800700040748003034e16bc0928015050649fc008867b042a06ca001c1a7000606e409280150506004411982750359003609985868007005414181c3048e0494006927f08ba5abc001843106a207c415081f7055212d425b84950aee14e423d882f04b24a4c1388001053a067c39384f300d2029cb0482e2802b049400a803d13e2091c02d8015024a00f423d803713e2116446e992f046a083c25e81db0cee1bcc674869b09850056092803701ea0054c17803f00b611642198b8d05125a040509819095e122cc9786a116da00940fe833080b70054092803708b2016c1f88433171a5ba4b4080f5017a6064b438157042664bc4ff405b806e087c29184e9024a116402f8001007a11ec46e89f103d202f4015969b062605dc42485eb0ea221b43d39359137100de01b8303009600dc1818131024a00545c69681095e089c10980bd27b2087a01bc125002a00dc21996e92d02089c0ab805b04ba0fd40fc405b824a00dcb74801508665a041138157171a12dc25a84af08b20ab40cc805f0262016c24586a100ee0172012c35d05f2009412d80c680ef00fc26184850bce) (ReplayFast.packedGroup 6 0x116001871d055a066423f93050ec6168402240318006007c03385270a9a16bc1568199011a01bc317847f00120a6c101805d00624ee404080892a5e01da044c00300ce007c0378009053600c4040808d0a9a149c1568199040611fc02e93b9011218bc00080e901ca238c46f885d11221cb46278c9106de079c0f58bef0bae33d203bcafb15a22b6c56a807715fd0206001847f02321c54040407787660de43c480768113000419180eb01fa2b6c1928ad48063000c156801f033201bc14d820308fe017400480670a4e15342d7808d000200c442e80e90116022419180fd061d022e00182ad03320a6c101847f00ba023457d95a7263500c6527859f0062544c38a84c72b4e1d1436a88c88113000c00f806f0536002431780670a4e15340468001055a217488788990d1a13a407488bb10120224178873309661404be8886e8113000c04682ad15fa323c626876907664d145f640818bfa197203bc68d1176230c40487bd051e0bf41f340738a72148c43b406780060ab400f819900de0a6c101847f00ba01cc2a4808d263a4b8c0498067287205b402291690ed20d2430640738006007c0b192e3000d019e001803b30c90176001830b062e05ac58b404580064b9458b404380062f0463b88bc807b000c23e83af05360254b5385a90d4e17ecb7b401f8006007c23e806d00ba116424d85450536028c156819904060dd41d7889f05ae019c021894700064c7402280110101007e001805d08fa116424d854511ae0ab40cc806d008a0ebc0468001003e0064013803d02424d3c039808b00ee029404480a1217242cc81c907c814302847a780a71eb5028602f80a1014e41ec105907e814301f405090aa814f427c8464089807a04c400188d7007a04849a78f7d0006011402e88d708b2007c00c803d02424d3c23e83af00da0ab40cc849b0a8a01cc0458077014a023404485ab03ae3e02052c013000611f403683af055a0664033832100ba116424d854502424d3c03988d7008a56dc10c8a0d000613c4279827d282a4cdc30287ae81130004044996f057e3ea2045c00308fa0ebc036805d08b2126c2a2803d02424d3c00f802711ae16ac29081e5008a0234000830d0d3e1a8407e85ff066e139c04580e9014a39a40628e5c814b04c46c38d930382360a045cdef1ad237ac91a8df680e710045b7889e807b000c02e847d08b2126c2a288d7055a06640368045075e0234000803d01d20044045840100e6227a045c00300ba11f422c849b0a8a00f4046800101d2375403bc00308fa004400f82ad033201b403383af064201dc0708017027a54f203bc003003e005c23e8459055a0664036804500ce04b403b808b014e047c16d84f109e609ec99b8b8280ef0b6416b98b704f501ce6ec8def1ad237ac2048df6807b00f409e800300ba01cc23e845909361514046806d075e235c15681990b560dc403b403d8006017423e845909361514046806d075e011446b82ad033216ac03980770ed2007c3b7812d014e025416b80a507b2227c3d587a912762b5c34f86a10bfe0cdc0878b5d15322a7454f8aa10b6e00f2053c00300ba11f422c849b0a8a02340368769002e235c022808b059a047c279827d051a029a03bc003011a0b6c44f87ab068601da053cb2b0f5d01ce0018249003e009c46b847d075e16ac02e84590936151429081e5055a0664036804500ce023403980950296028c05582d9040202f419098b70692029c832934f0b46043c3d783370e3a09f2053c0010182031406580a71ed5032e01082c3008d031625e807115ee16dc57a40c18002431401180470f861f3cc4480a70aa63d6a05ec003011a0c345ba825f048502ae2d58401113e1eac167807780ee387a052c00308fa01b402e8459235a126c2a280a3012a079415681990ede01141d78acf152604340878ac9066e029444f869f0d4217fa052c295055a0b64565862d15a6133456680b9080e2b1a051c003011a0d0c3b482d880e7000c00f801711ae11f41d785ab00ba116424d854503ca0ab40cc876f00da0114033808d01160b2416580730146047c27884f304fa029407e80b5002204f4186941304f502964b780ab15c22b7456f8aa5014a2b62055c2ad01562aac5548aa715461c441db85b9064d02ae4c0897b12fe261c052c5b90a2a18dc8a740a380060e3409640738ede045c1e893a70f5e2e94190834b151e2a5454d8a9915222a8454f83b50b7200f63838326803f000c46b847d075e16ac02e84590936151429082ad033201b40228067011a00048e680a3025a007cae7803d05962dd419080130492116404e81a908165fe40e38183039e109c29e84af024202d41a686ef0156029407480bd004201cc3e8886b09be12f484340bd90823d62055c0ab31123df2055c7d110d6629c272403d8006573c23e91cd0122235c1d785ab00ba116424d8545055a0664036804500ce05e418686e716ea2dbc01e82cd066e043c482898b1816361a00fc003014611f41d7805d08b246b4156819900da011400f827b035206dc35086990d4e4a2444f827d05b618b43d7401f8026000c23e809108b24d3c087810b003e515419b40a3827a028a053cfa50e6a3e82052c0ab014e2ac42df8b008147000c02e840101460b6c052839f08fa47349d3845909361e94033917b06ca41941b188d7075e)))) (q (q (ReplayFast.packedGroup 6 0x4cbb180332c7a5ba45c6831d00ae467c0e58bce800f013c01a8017210e000c018847d005e5b0c046854b08b610bc00388d7025d001e001800720420044046800120e6420cb4c8192802f000c01888d700060ab40cc8035006200bc03c847d075e5b0c01c840507fe068c0d0819d248a024434a801727b500e60098003055a066401a802f0062116c23e842f011215c403c83af011a00e41218703248a0b6c34a869f1c5a099c0814039800600d4018847d075e023418680392aa60cec1568199005e00f42fb85f929c6011201ec003006200bc22d8007066e1c1401e8045800600c423e802f2d86030c05f81972e6900f60018013006200bc22d847d008a576201cc00300260c341568199005e00c423e95d908b602240038039066e2a04382803d008b107426094e2807b000c017803105b611f41d7842f0b56079422d808900f25a8c30f8099221e00f41de9114807b000c018802f08b60224217911a807300bc16d82ad033217dc2fc861b078100d60018013005e00c413182ad009e066422d847d271a15d458795310bd600e49b880890e9e000c00390210022017c0468001006a378a01cc013000600c423e802f2d86162c003845b04c65d8403d93970a960ffc0954031800600bc217806e805f00bc0a0802f00de000c971814b006213bc04680010a465732018c007071600be001803900f20ab40cc847d075e116446b8089325e011492292f50616101401798b72fb900be001801308fa001c01c807908b20ab40cc8045075e4bd403d9245080a022446b992f007a15c40178017013e12740188427096e02c405782af069a0e9c164894a8063000c45398f509ea0cda017c013000611f401c8459075e001c1568199008a01e497a807b248a1014185808911ae64bc01e857100620044035802f0e964bcc13d853b21fa0a9416d4045800600e422c803d000e011201cc0030072001c027902111ae0044018805f011a00040a290888073013c01c908c809f000c008808d000200840278123284d013e001808d00020044003996f208100c60418039000611f41d7804f0062454c22c88d7011216ac8a6910f0b2a1bccc978a7c8063000c04680010022008401887cd0fa2210c48392e900b900c60018031011a0004008802100aa58b402ec003011a000485c973f11ae42ca02ac84d0f96422c001808d0002004401092e8809f013c0418039800600f446b8038809f000c01884ef00220234000804f1cea39dc47d845911ae11f4b4d84bd32de45641d78845109242e4935886d00f20224922915f080a14b44cc95cd01c2052c0d28143103643e2027c083000611f40f283af006213bc008805f011a0004015996f009e116446b889d216616ac290815900aa0772027c4590026000c03c808d0002004401884ef09f612f4015847d03ca0ebc0448c2b11ae16ac8ad859519ce017c0ac863303b900c60018011000e0234000885908fa116446b83af20d6419ccb7902100f200f4044876b20de16ac68890708023013c001803108fa004414d809502964c74013842f007a01740038f491eba1c947d140118062004402e8f7f000600c446b8003002600c423e8a770a42116c1d78007011a0004156806303323e946c98f4b00ce026c01584ed166e01e4922814b02ee3ecc2028721325e5c841688c9a80c7000c018847d075e16ac001803108fa0794001803114ee1484003808d00023cf4015806309da3dec7be803502ee18cc0ac405d8006021c0348031011a00f40088007000201740018087006201a422c808901021bcc045808d007a0044003800100ea0df47a5408b806201a4008803d023501d6001803100d211640448081010e19dc01e88d70022016c29085ed08ea1d5403a872d0f261e7447c4087800600c4034845901120204008803d11ae001c04680011f56021c7a34089966a000a040c003006201a4008803d08fa0ebc46b85ab03ca3ecc7d398f71f5901e6001847d0e55011634f86a10d4613d4022403d88b2000ca9482ad0332208c46e803c80d3013c7bd80030062235c03440758006001c04680011e9605547a34069800600c401c804f08fa023400080790bda01a40a5837d012a09fc03a40698006001c0468001010201a481040818006013c018803900f217b4046837d000101e67af852f00cd01d60018007011a00049968f468073000c23e83af000e0a6c98e80950072157a033c003000e02340008f4b2f263d7a02ecf451f4a018c0a2404f802200c2022c5ff066d010e38283368063038c9b388cb0006013c0018043055a0664003808d05364b8c98e8093003e00e4190821b07ae0b6432c91e90ba617648ba401f8616506a003c0030102135c001801f000e019c046854d0a4e1b6a003c003055a007c0cc8007104601ba003c003003e001c00180750062007c03385270a9a0ab40cc847f00120a6c101805d05a6011432c865d0b42111c03c830707f20ce43a586930d06062203cc00300ce0ab40cc92e506420fb41e2975b0d1d011600182ad003e066414d82030012019c2a8804507f2000c14d8203100e06ec13d40758006004c0188067055a007c0cc8181010211fc14d8203263a143c049805d07920b4c00b82652bbe5fcc3498079070e30ac03a811c80f3000c23f85270a9a1974223807905160622040c003003e001a03bc02101ad) (q (ReplayFast.packedGroup 6 0xde001845908fa49f4003803d0062002c8e490f1006e63648944037800e00d687884e909f500c60018007007e002c23e9133225a162c028857f166e434489881e523921564878400f8006116423e800f0006001c018912d0016116423e913103ca12f401a8545239202cc8784035913a000a018c00308fa00b402f800b0ace116493e800721e242ec45488432f9e0352016c8d70005007e00380368037001c84a8f5b25da1bfc9d0400b800611f422c800b001f10c424c400b8006001c007801f2a3a002c01e847d08b2109c00d96e9042e009c8f28217084e5a1c2f180ed0b625d7a00dd641178a00b2007c01f001611642139687095e016c29096e90002003c00d80652c4a4d9c006802fa15600d42d6400d81d21c4c8a6800d21e9006e007800b08b2109cb4384af00b600f4b748001006200bcadf801a8063000c009800f003e002c22c84272d0e016cb74800108fa1514c97857100620dec8ae8fad007212f4887403994ba28b415e81868063000c003854508fa06741e48091250602a2017c07d1eb642ac25e818714b6297415e86730c6e28b485b87a314c5003e00391290006001c71b8459084e12bc02d85212dd20004b4d8713108a03a4935909526ce003c7c494cb20a1007e003805b0a425ba400080310072151400f9095225256fc0748f89175e1c4a00fc003000e016c01c854500625ba4120800b007a116423e82172c821eac3d2842731fe0c2c1848307003e0b7c81590e502e60254bc1816e803f000c003847d00b600e42a296e90482002c01e82172c8200c422c84272c7663fc183803b06121e943d58381000e25a400f813d088609cc01783a48077000c0c680bb2f7e024201cc00700625ba4120800b007a11648788039325e085a01cc0070062002c02d9131007644bc02691d52e1a4d3c12484af0072048404b9094809b001c00591310bda5ba4000802b1f12017c0ee91288077000c00396e9000243140118e371c1a148422c80651f12109c25a84b7095e51c49e895bf04920cdc84a80c702a64142018c003000e00c4b74800132ce0904005803d08b211f410b803b29b21274151830931fe109a01dc003000e002c01e821700b6116401d842731fe1aac18382a31bd900f600197f70b5600ec24e4031add200048628023001611640158031007a4ebc021c0031f5619a43398fa91f5a2cdc7d094251eb500f6003800132ce0904032970d007200d407491e312dd00e60038065065500d685a8669216500c6b74859b000100be0038ae2805b000c00381df281a06c41a24027800600ec0f7849c80373d6c7d0853901d21c4a005c00b050d006600980030ac20dfc04a400b80164d9c0018013000e002c9a7970d012627c422c91d500ca5ba423e854b05be09d401c8219017240ac021801b00325034302892f0c220b3c3d7829d0659006e001800720565c34048848f003e0c7c40a98ff17920cb2005c003007a152c22c8427095e00bc05c81210a425ba423e800b083e0f842fa8147036a015c12484e7021e1ca40488027281a0804016800100364a84439850a80373d64285801b10dd00b649180008017000c003803d0a961dbc22c8093084e12bc1a8802f017202d431796e9000211f402787a90f46177c026800b027a0ff41cb8043048a078c2d49977042e00c401a855d01d2379a005c003000e11f41e4809308b2109c25783512dd2092c2068bb704f200b418294e313ce002a027c003000e00f42a584590846024c21384af06a200bc05c96e908fa017402786e72cce1e943cf98ff0aba0c1c19b997701f6044400580ad0c7a09dc02a83a4809f000c00996e906a21164049805d084e12dc25a802f08fa018ca98874d027a010c06485a929c617ac02740638006001cb74835108b2024c02e803d0a9600bc21380b9016a11f45d287af053a1d84a71855d00860cdc09e806d021e09e419080912a565bd202ec1990072015201ec0030026001c22c8351005e109c05c84b708fa050c0d0952911ba1a0c615992f007a0abc13c894a80ab0bec0004035800e09dc27c90c5155a2b0c55f8ac132ce083402a402f88b2109c00380350a8a5ba400084af005e55cc1a8855d0dd61b9c30882170061015635c82f0805f000c22c8337094a00d446d847d198a12bc2a296e913e2024c07d806d09e612dcab9809d0d6600bc056805700aa002a02bc003000e05fa017c00723ca251c05d400b8006001c00080ad04ee13e4017800b13750156001800711b6024c6629573064212dc3b7860100aa015cb1d91e5016e02b413b84f900ba1d341b182f513d605d44ed405d800e180427c827713cd015e003860101760bcc1468279005a2b1202ac0070c02038405d82f3051a09e401689e6806b116401a84268087000c2fd8042809b1a9c2fe9976806b000c22c847d006a1a9c2fe83370a4a1c7c0fd83510b5100e60038038806b000c0098007007a5ba422c847d096a12dc2a583510df654a40498c2b009a13d403d84570bd617ec2d4804f25260bac17282e9017604ec0d18034809f001c0008611042e2dfc1be8dc6809b001c001800f19be4ea2022c013021100f600980070006116423e83e10bea129466f86230a96003c0644039860a0914bd14035800e564413b83a7129500c66c38deb00ee2dfa017d0b31f5217cc8a64017800e0132008c003000e) (ReplayFast.packedGroup 6 0x1c446c86ef077a00d200ec04331be011200dd02b002500663dd803a80270054020802d001e0044000800b002e006400e80e90026580c00d85952072008c2c5804d0bda198c996817104fe007a009c041002a00740078011000200ac0168019278a21244408b97006221343e5852f01d21c4c2578071007a06640058459002e4fec02480230b861084a0a898101a6004a00ac015005a00440008039001e010401290c528f63e82012c02d001e00440008039004a659c025817b002e03a496c896f0f820164421974b2d36270c1ef90f480970d8c0168011000200e4cb38025001e05ec0058017009665ac02c974b01fa480c4e1834b067a273c1f289d3137e05d42db859a8097003c0088001005a00e4012996729cd005600a8039802200040258215001e00b40bd80e900722604cb5805113a100e601c800f00220004074804b25b21f1c93696210016162c020867b21f208f47a4929f1f4500e60078011000203a402592d90f8e49b4b10800b0b1615f4016803900ea260402e80770cf6017c1604039801e0044000804b205603a496c87c724da58843e189110016162c2be858d02f6159c22c80170da65d1423493ab21f200e433d85eb11c2184a03bc04b0022000400780e9042a25ba03ac00f00220004025821501d2002c016805712dd012e016800b0b16444403a84592c4a00b4005800f002200042b3804b21ed01d601680411ef9012e29c825302661cdcb1086c70fed010600780110095000e0ad8002800f001c02040138026062a036c1e5000501a6003866680cf001c042406380260862030c007037d017e003861080bb001c078405b800e439202cd68f0005015e00392d480ab024c0014051800e4792027c47f000501360038f8a808f001c8954045800e44a2021c00720a100f60038d788077001c89640398026115a01bc00710c100d600390548063001c79f402f800e104a013c00707d1009600382408047001c7b2401f812a000a00ec0071f0d006e0038f8c8033001c7c4401788fa000a007c01726ce000c22c91ad000e005c0088001001e002c218801900363e2c01b857b0006093c1f0401b800e000c009800b0022000400784310032006c00b847d03ca107400e8fa90b1601442c48b370076431406880230085007600380030026002c0088001001e10c400c801b002e11f40f2841d0ace00740288589166e034400f86850075007e88781e11f650076001800b0022000400784310032006c22c80170ace3e8cb4d884b0f72053459a8fb08037001c000801d0b165ebc7c540198006001c009800b002210c4000800f003600742c6860108b211f401391c90032009400f82af0af1009e001801708b22cd2012c00721e208547d6401f800e19fc33b8f888037000c003801708fa0794005841d08620044000800f007200c4013924123ca55ec0ca40178006235c001845908fa126c00f8003000e005c0088001001e006c005858b08fa07942e8858d083a009401a802f007a011484b866f217100be003802f21290116003803d0cf6198c84c403d800e00ec10a909302b2426201dcbd717c6133c2668ab317862ffa012c007049247540128f5c803f000c003801b08fa079400580170b1610740088001001e00ec7a98f5b003e3d74153867b17c6009401a403b8006004c00d800b0126480c23e81e50a42005c2c5858d083a004400084592c4a40ac2a58219204200cc3a8802b210e13bc0bb403380061964598829f08a24edc0198ba50f5e563c9494033800e2edc20683052525005e00a8003000e00cc00880010036003c0158f5b1ea6090400b800b08b211f424d8521007617447af866f07f500ee001857b0bea0f84cbb8f5909ce04fa019c007002200040078f5b1ea63d7433d87668037000c23e8168802b01940fa4011800611f4019843300b2057c008400f80061164007801b11a600fc00580150b16659c01840158006116444e80030026002c01f8031042a659c01d841d0b1a11f40f2856708b215148e48019055e005429581a30342063c01e82b8802b00848ad91511ce239bc12a8015097a054401eca4b09fe298201dc00308fa079400584592aae4b742908545095e01148e480190a86018438991508063000c003847d03ca002c018803b138a009c2ee91e500c225da01dc003000e11f40f2800b083a00e401385dd23ca09141a0818f03360aec52e4031800611f40f2800b0062107401a80399392271c26584cf099a272c4b789d30a8a2f6201ac007004e4b542ee91e503d900c600389c525aa277a00dc035001e01ac00580310b16659c066801a806b002c2bf8031a11600c400793150f9a210c638800f262a1f4448383da80635abc00793150f9a210c066969b2155003e00780310026000c00389f10016024c901847d03ca116446e8019239203448788035000e43ac00386f30cee33a425e90e8806b000c00391671c1a44ac71e8e39225e14b4b4d84bd08de00acca586f3109233bc11d832319ca21b43ab875301ca164c2cb808f137100c60039080801f000c0038021007e002c2b3845908fa003c84c802d007a42542ca802b2e7e212c42687b90f9600c42e480470b8e136c3318499212e10740288bd48063001c84a973f108a24440358567002e162c84b80252d09003e0018007001611f40078031006e15fc11080352255))) (q (ReplayFast.packedGroup 3 0x6037936700fe001c0048001087a11bc01b889b00161cb4007400180a600040138021001249843ea87cd0fa21f4c4588843120e21d4b4d96c711360414007c069221d001e00480068017014c000802100ce496a001c01300ca07d4007800b0026116400b91d5269e019400a817b2c4a076402d8063000600442a587a316d205ba008c00f02f6004c001854b00161164008918b083a589400b806500c616340168055240601b40194011802e01b400a802d001e0044000801b003a0044000802b002647541248065002a002c2b3801f0032011a00fc00f00220004074802d0016580c009934f0242475402b80150a5e) (q (ReplayFast.packedGroup 2 0x2c34983df000e11840048005007e10e421084af00ca03a40398713001a00a444d400b80021e84002800708c25894177947b02810026003806500c2001c037804f08c2019400087a12c4a52ec349806307be01a42a496870a4e00bc6488c870e6e12f444d400781c601bc00087a1000a0084035800716bd) (ReplayFast.packedGroup 0 0xc01380010f42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38685 : (runProg 6 (evenMask 217) (s38685,get4 s38685 0) p38685).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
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
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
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
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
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
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h35 h36 h38 h44 h46 h72 h74 h85 h98 h99 h108 h110 h111 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s38685 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,Z7124,(R u1 Z3 1)⟩,⟨Z989,(R (R (R Z4822 u8 8) u72 72) u120 120),Z989,Z989⟩,⟨Z1647,(R Z5413 u120 120),Z1647,Z1647⟩,⟨Z2753,Z6370,Z2753,Z2753⟩⟩,⟨⟨(R Z321 u8 8),Z3754,(R (R Z7411 u21 21) u85 85),(R Z321 u8 8)⟩,⟨Z1154,(R (R Z4897 u8 8) u72 72),Z1154,Z1154⟩,⟨(R (R Z2009 u99 99) u111 111),(R (R Z5713 u36 36) u120 120),(R (R Z2009 u99 99) u111 111),(R (R Z2009 u99 99) u111 111)⟩,⟨Z2875,Z6716,Z2875,Z2875⟩⟩,⟨⟨Z621,(R (R Z3982 u8 8) u72 72),(R (R Z7608 u21 21) u85 85),Z621⟩,⟨(R u27 Z1372 27),Z5042,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u46 (R Z2350 u38 38) 46),Z5854,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨(R Z3102 u108 108),(R Z6834 u111 111),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z781,(R (R (R Z4747 u8 8) u72 72) u120 120),Z781,Z781⟩,⟨Z1527,Z5178,Z1527,Z1527⟩,⟨Z2580,(R Z6082 u111 111),Z2580,Z2580⟩,⟨Z3274,(R (R Z6969 u21 21) u85 85),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3569,(R (R Z7294 u21 21) u85 85),(R u1 Z36 1)⟩,⟨Z1019,(R (R Z4844 u8 8) u72 72),Z1019,Z1019⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5474,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨Z2799,(R (R Z6438 u21 21) u85 85),Z2799,Z2799⟩⟩,⟨⟨(R u65 Z443 65),Z3800,(R Z7463 u111 111),(R u65 Z443 65)⟩,⟨(R Z1195 u85 85),Z4920,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u57 Z2067 57),(R Z5761 u36 36),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2936 121),Z6737,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z671,(R (R Z4042 u8 8) u72 72),(R Z7662 u111 111),Z671⟩,⟨(R u91 Z1393 91),Z5083,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2435,Z5956,Z2435,Z2435⟩,⟨(R u121 Z3144 121),Z6882,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z819,(R (R Z4767 u8 8) u72 72),Z819,Z819⟩,⟨Z1546,(R Z5281 u120 120),Z1546,Z1546⟩,⟨Z2627,(R (R Z6118 u21 21) u85 85),Z2627,Z2627⟩,⟨Z3297,(R Z7027 u111 111),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3620,(R (R (R Z7327 u21 21) u85 85) u111 111),(R Z162 u8 8)⟩,⟨Z1038,(R (R (R Z4863 u8 8) u36 36) u72 72),Z1038,Z1038⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z5508,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2821,Z6520,Z2821,Z2821⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3830,(R (R Z7493 u21 21) u85 85),(R u74 (R Z510 u66 66) 74)⟩,⟨(R Z1224 u8 8),(R Z4962 u120 120),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u35 Z2181 35),Z5793,(R u35 Z2181 35),(R u35 Z2181 35)⟩,⟨(R u57 Z2952 57),Z6778,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z708 74),Z4286,Z7812,(R u74 Z708 74)⟩,⟨(R u91 Z1425 91),Z5103,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2453 44),Z5998,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3199,Z6921,Z3199,Z3199⟩⟩,⟨⟨Z905,(R (R Z4787 u8 8) u72 72),Z905,Z905⟩,⟨(R u27 Z1571 27),Z5364,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2662,Z6250,Z2662,Z2662⟩,⟨Z3351,Z7065,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3692,Z7374,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1133,(R (R Z4881 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u101 (R u98 Z1938 98) 101),(R Z5647 u120 120),(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨Z2858,(R Z6684 u111 111),Z2858,Z2858⟩⟩,⟨⟨Z565,Z3874,Z7565,Z565⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5011,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z5824 u120 120),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6803,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z751,Z4621,Z751,Z751⟩,⟨(R Z1499 u85 85),(R Z5152 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2529 121),Z6038,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3246,Z6945,Z3246,Z3246⟩⟩,⟨⟨(R Z934 u66 66),(R (R Z4804 u8 8) u72 72),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1621,Z5392,Z1621,Z1621⟩,⟨(R Z2695 u120 120),(R Z6330 u111 111),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3390,(R Z7090 u111 111),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3536,Z7149,(R u1 Z8 1)⟩,⟨Z1001,(R (R Z4826 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1651,Z5441,Z1651,Z1651⟩,⟨Z2764,Z6392,Z2764,Z2764⟩⟩,⟨⟨Z326,Z3763,(R (R Z7419 u21 21) u85 85),Z326⟩,⟨Z1168,(R (R Z4901 u8 8) u72 72),Z1168,Z1168⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z5728 u120 120),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2879,Z6720,Z2879,Z2879⟩⟩,⟨⟨Z643,(R (R Z4002 u8 8) u72 72),(R (R (R Z7623 u21 21) u85 85) u111 111),Z643⟩,⟨(R u91 Z1380 91),(R Z5051 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u46 (R Z2354 u38 38) 46),(R Z5858 u120 120),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨(R u57 Z3110 57),Z6859,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z790,(R (R Z4752 u8 8) u72 72),Z790,Z790⟩,⟨Z1532,Z5182,Z1532,Z1532⟩,⟨(R u98 Z2584 98),Z6090,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3279,Z6978,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3577,Z7304,(R u1 Z89 1)⟩,⟨Z1026,(R (R Z4848 u8 8) u72 72),Z1026,Z1026⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u36 36),Z5479,(R (R u35 (R Z1786 u33 33) 35) u36 36),(R (R u35 (R Z1786 u33 33) 35) u36 36)⟩,⟨(R Z2803 u120 120),(R (R Z6444 u21 21) u85 85),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u74 Z488 74),Z3810,Z7467,(R u74 Z488 74)⟩,⟨Z1199,(R Z4933 u120 120),Z1199,Z1199⟩,⟨(R u121 Z2106 121),(R Z5767 u36 36),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2940 121),Z6745,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z679,Z4130,(R Z7678 u111 111),Z679⟩,⟨(R u27 Z1397 27),Z5087,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u46 Z2439 46),Z5970,(R u46 Z2439 46),(R u46 Z2439 46)⟩,⟨Z3158,(R (R Z6888 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z826,(R (R Z4773 u8 8) u72 72),Z826,Z826⟩,⟨Z1550,Z5291,Z1550,Z1550⟩,⟨(R Z2644 u99 99),(R Z6152 u111 111),(R Z2644 u99 99),(R Z2644 u99 99)⟩,⟨Z3306,Z7031,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3647,(R (R Z7331 u21 21) u85 85),(R (R Z166 u8 8) u36 36)⟩,⟨Z1095,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1095,Z1095⟩,⟨(R u101 Z1893 101),Z5556,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2830,Z6613,Z2830,Z2830⟩⟩,⟨⟨(R u27 Z522 27),Z3837,(R (R Z7499 u21 21) u85 85),(R u27 Z522 27)⟩,⟨Z1228,Z4967,Z1228,Z1228⟩,⟨(R (R (R Z2221 u99 99) u108 108) u111 111),Z5808,(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R (R Z2221 u99 99) u108 108) u111 111)⟩,⟨(R u57 Z2956 57),Z6782,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z721 u110 110),Z4322,Z7816,(R Z721 u110 110)⟩,⟨(R u91 Z1429 91),Z5112,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R (R Z2483 u108 108) u110 110) u111 111),Z6014,(R (R (R Z2483 u108 108) u110 110) u111 111),(R (R (R Z2483 u108 108) u110 110) u111 111)⟩,⟨(R Z3207 u110 110),Z6929,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z911,(R (R Z4791 u8 8) u72 72),Z911,Z911⟩,⟨(R u91 Z1585 91),(R Z5376 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2671 u36 36),Z6282,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3357,Z7070,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3726,(R Z7390 u111 111),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1137,(R (R (R Z4885 u8 8) u72 72) u120 120),Z1137,Z1137⟩,⟨(R u37 Z1960 37),(R (R Z5668 u36 36) u120 120),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2863,Z6692,Z2863,Z2863⟩⟩,⟨⟨(R u44 Z583 44),Z3879,(R (R (R Z7573 u21 21) u85 85) u111 111),(R u44 Z583 44)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5017 u36 36) u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u46 (R u37 Z2278 37) 46),(R Z5832 u120 120),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6807 u21 21) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z758,Z4730,Z758,Z758⟩,⟨Z1504,Z5159,Z1504,Z1504⟩,⟨Z2552,Z6044,Z2552,Z2552⟩,⟨(R Z3260 u111 111),Z6951,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u27 Z945 27),(R (R (R Z4809 u8 8) u72 72) u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1629,Z5398,Z1629,Z1629⟩,⟨(R Z2699 u120 120),Z6335,(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3441,(R (R Z7096 u21 21) u85 85),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3545,(R Z7165 u111 111),(R u1 Z15 1)⟩,⟨Z1005,(R (R Z4833 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1655,Z5461,Z1655,Z1655⟩,⟨(R Z2774 u38 38),(R (R Z6406 u21 21) u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z348 u72 72),Z3786,Z7426,(R Z348 u72 72)⟩,⟨(R Z1174 u21 21),Z4905,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2042,Z5736,Z2042,Z2042⟩,⟨(R u57 Z2916 57),Z6728,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z654,(R (R Z4018 u8 8) u72 72),(R (R Z7627 u21 21) u85 85),Z654⟩,⟨(R u91 Z1384 91),(R Z5069 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2392,(R Z5865 u120 120),Z2392,Z2392⟩,⟨(R u57 Z3118 57),(R Z6874 u111 111),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4759 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1537,(R Z5187 u120 120),Z1537,Z1537⟩,⟨Z2594,Z6095,Z2594,Z2594⟩,⟨Z3284,Z6988,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3593,Z7309,(R u35 (R u1 Z104 1) 35)⟩,⟨Z1030,(R (R Z4853 u8 8) u72 72),Z1030,Z1030⟩,⟨(R u98 Z1856 98),Z5485,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2807,Z6463,Z2807,Z2807⟩⟩,⟨⟨(R u74 Z495 74),Z3816,(R Z7482 u111 111),(R u74 Z495 74)⟩,⟨Z1205,Z4947,Z1205,Z1205⟩,⟨(R u46 (R u44 Z2118 44) 46),(R Z5776 u36 36),(R u46 (R u44 Z2118 44) 46),(R u46 (R u44 Z2118 44) 46)⟩,⟨(R u121 Z2944 121),(R (R Z6766 u21 21) u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u46 Z686 46),Z4158,Z7683,(R u46 Z686 46)⟩,⟨(R u27 Z1401 27),Z5093,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2444,Z5976,Z2444,Z2444⟩,⟨(R u46 Z3174 46),(R Z6896 u111 111),(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4777 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1554 27),Z5312,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2648,Z6160,Z2648,Z2648⟩,⟨(R Z3314 u120 120),Z7035,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨Z177,Z3663,Z7339,Z177⟩,⟨Z1109,(R (R (R Z4872 u8 8) u72 72) u120 120),Z1109,Z1109⟩,⟨(R u101 Z1901 101),Z5584,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2849,Z6622,Z2849,Z2849⟩⟩,⟨⟨(R u91 Z546 91),Z3859,Z7510,(R u91 Z546 91)⟩,⟨(R Z1248 u72 72),Z4972,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 Z2229 44),(R Z5813 u120 120),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2976 121),Z6790,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z729,Z4438,(R Z7845 u111 111),Z729⟩,⟨Z1470,Z5131,Z1470,Z1470⟩,⟨Z2488,Z6022,Z2488,Z2488⟩,⟨Z3211,(R (R Z6933 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z918,(R (R (R Z4795 u8 8) u72 72) u120 120),Z918,Z918⟩,⟨(R u91 Z1592 91),Z5382,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2676,(R (R Z6298 u21 21) u85 85),Z2676,Z2676⟩,⟨Z3375,Z7078,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3743,Z7396,(R (R Z271 u8 8) u38 38)⟩,⟨Z1141,(R (R Z4889 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u37 (R u35 Z1970 35) 37),Z5678,(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,⟨Z2867,Z6699,Z2867,Z2867⟩⟩,⟨⟨(R u74 Z593 74),Z3883,(R (R Z7577 u21 21) u85 85),(R u74 Z593 74)⟩,⟨(R Z1331 u10 10),Z5026,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2320 101),Z5837,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u44 Z3066 44),(R (R Z6815 u21 21) u85 85),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R Z772 u111 111),(R (R Z4737 u8 8) u72 72),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1508,Z5167,Z1508,Z1508⟩,⟨(R Z2564 u34 34),(R (R Z6050 u21 21) u85 85),(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨Z3265,Z6957,Z3265,Z3265⟩⟩,⟨⟨(R u91 Z970 91),(R (R Z4813 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1636,Z5403,Z1636,Z1636⟩,⟨(R u37 Z2708 37),Z6341,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3463,(R (R Z7104 u21 21) u85 85),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3551,Z7169,(R u65 Z26 65)⟩,⟨Z1014,(R (R Z4837 u8 8) u72 72),Z1014,Z1014⟩,⟨(R u98 Z1749 98),(R Z5467 u36 36),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R Z2779 u38 38),(R (R (R Z6430 u21 21) u85 85) u111 111),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z406,Z3793,Z7432,Z406⟩,⟨Z1183,Z4916,Z1183,Z1183⟩,⟨(R (R Z2060 u72 72) u120 120),(R Z5749 u120 120),(R (R Z2060 u72 72) u120 120),(R (R Z2060 u72 72) u120 120)⟩,⟨(R u121 Z2932 121),Z6733,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z666,(R (R Z4030 u8 8) u72 72),(R (R Z7631 u21 21) u85 85),Z666⟩,⟨(R u91 Z1389 91),Z5077,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2404,(R Z5870 u120 120),Z2404,Z2404⟩,⟨(R u121 Z3137 121),Z6878,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z809,(R (R Z4763 u8 8) u72 72),Z809,Z809⟩,⟨Z1541,Z5191,Z1541,Z1541⟩,⟨(R u35 Z2606 35),Z6106,(R u35 Z2606 35),(R u35 Z2606 35)⟩,⟨Z3291,Z7012,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,Z7318,(R u65 Z125 65)⟩,⟨Z1034,(R (R Z4857 u8 8) u72 72),Z1034,Z1034⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5503 u120 120),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2813,Z6481,Z2813,Z2813⟩⟩,⟨⟨(R u74 Z504 74),Z3824,Z7486,(R u74 Z504 74)⟩,⟨Z1214,Z4957,Z1214,Z1214⟩,⟨Z2170,(R (R Z5784 u36 36) u120 120),Z2170,Z2170⟩,⟨(R u57 Z2948 57),(R Z6774 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z700,Z4182,(R Z7808 u111 111),Z700⟩,⟨(R u91 Z1421 91),(R Z5098 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u46 (R u44 Z2448 44) 46),Z5984,(R u46 (R u44 Z2448 44) 46),(R u46 (R u44 Z2448 44) 46)⟩,⟨Z3180,Z6917,Z3180,Z3180⟩⟩,⟨⟨Z883,(R (R Z4783 u8 8) u72 72),Z883,Z883⟩,⟨(R u27 Z1564 27),Z5338,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2654,Z6238,Z2654,Z2654⟩,⟨Z3326,Z7056,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z3670,Z7350,(R (R Z190 u66 66) u72 72)⟩,⟨Z1113,(R (R Z4876 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u101 (R u98 Z1932 98) 101),Z5596,(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,⟨(R Z2854 u120 120),(R Z6676 u111 111),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u91 Z555 91),Z3864,(R Z7557 u111 111),(R u91 Z555 91)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5004,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u44 Z2236 44),Z5817,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2980 121),Z6795,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z739,Z4594,Z7849,Z739⟩,⟨(R Z1494 u85 85),Z5136,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u121 Z2516 121),Z6029,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3233,(R Z6941 u111 111),Z3233,Z3233⟩⟩,⟨⟨Z927,(R (R Z4799 u8 8) u72 72),Z927,Z927⟩,⟨Z1606,Z5387,Z1606,Z1606⟩,⟨Z2683,Z6308,Z2683,Z2683⟩,⟨Z3382,(R (R Z7082 u21 21) u85 85),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z3749,Z7403,(R (R Z295 u66 66) u72 72)⟩,⟨(R Z1145 u85 85),(R (R Z4893 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1974 37),(R Z5703 u120 120),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2871,Z6706,Z2871,Z2871⟩⟩,⟨⟨(R u74 Z605 74),Z3888,(R (R Z7585 u21 21) u85 85),(R u74 Z605 74)⟩,⟨(R u74 Z1353 74),Z5033,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u46 Z2341 46),(R Z5848 u120 120),(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨Z3096,(R Z6824 u111 111),Z3096,Z3096⟩⟩,⟨⟨(R Z776 u111 111),(R (R Z4742 u8 8) u72 72),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1513,(R Z5174 u120 120),Z1513,Z1513⟩,⟨Z2571,Z6056,Z2571,Z2571⟩,⟨Z3270,(R (R Z6963 u21 21) u85 85),Z3270,Z3270⟩⟩,⟨⟨(R u91 Z979 91),(R (R Z4818 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1643,Z5409,Z1643,Z1643⟩,⟨(R u101 Z2734 101),(R (R Z6350 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3471,(R Z7113 u111 111),Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3496,Z7126,(R u1 Z4 1)⟩,⟨Z992,(R (R Z4823 u8 8) u72 72),Z992,Z992⟩,⟨Z1648,Z5417,Z1648,Z1648⟩,⟨Z2754,Z6372,Z2754,Z2754⟩⟩,⟨⟨(R Z322 u8 8),Z3755,(R (R Z7412 u21 21) u85 85),(R Z322 u8 8)⟩,⟨Z1156,(R (R (R Z4898 u8 8) u72 72) u120 120),Z1156,Z1156⟩,⟨Z2011,(R Z5714 u36 36),Z2011,Z2011⟩,⟨Z2876,Z6717,Z2876,Z2876⟩⟩,⟨⟨Z631,(R (R Z3986 u8 8) u72 72),(R (R Z7609 u21 21) u85 85),Z631⟩,⟨(R u27 Z1377 27),(R Z5043 u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u46 (R Z2351 u38 38) 46),Z5855,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨(R Z3103 u108 108),Z6835,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z783,(R (R Z4748 u8 8) u72 72),Z783,Z783⟩,⟨Z1529,(R Z5179 u120 120),Z1529,Z1529⟩,⟨(R u98 Z2581 98),(R Z6084 u111 111),(R u98 Z2581 98),(R u98 Z2581 98)⟩,⟨Z3275,(R (R Z6970 u21 21) u85 85),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,Z7296,(R u1 Z38 1)⟩,⟨Z1021,(R (R (R Z4845 u8 8) u72 72) u120 120),Z1021,Z1021⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z5476,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨(R Z2800 u120 120),(R (R Z6440 u21 21) u85 85),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z3803,Z7464,(R u65 Z447 65)⟩,⟨(R Z1196 u85 85),Z4925,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2093 121),(R Z5763 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2937 121),Z6740,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z673,(R (R Z4046 u8 8) u72 72),Z7663,Z673⟩,⟨Z1394,(R Z5084 u120 120),Z1394,Z1394⟩,⟨(R u46 (R u44 Z2436 44) 46),Z5958,(R u46 (R u44 Z2436 44) 46),(R u46 (R u44 Z2436 44) 46)⟩,⟨(R u121 Z3149 121),Z6883,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z822,(R (R Z4768 u8 8) u72 72),Z822,Z822⟩,⟨Z1547,Z5283,Z1547,Z1547⟩,⟨Z2633,(R (R Z6120 u21 21) u85 85),Z2633,Z2633⟩,⟨Z3300,(R Z7028 u111 111),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3642,(R (R Z7328 u21 21) u85 85),(R (R Z163 u8 8) u36 36)⟩,⟨Z1039,(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),Z1039,Z1039⟩,⟨(R u101 Z1889 101),Z5530,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2824,(R Z6609 u111 111),Z2824,Z2824⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3832,(R (R (R Z7496 u21 21) u85 85) u111 111),(R u74 (R Z511 u66 66) 74)⟩,⟨(R Z1225 u8 8),Z4963,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R (R Z2217 u99 99) u108 108) u111 111),(R Z5798 u120 120),(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R (R Z2217 u99 99) u108 108) u111 111)⟩,⟨(R u57 Z2953 57),Z6779,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z709 74),(R Z4298 u120 120),Z7813,(R u74 Z709 74)⟩,⟨(R u91 Z1426 91),(R Z5105 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2455,Z6000,Z2455,Z2455⟩,⟨Z3202,Z6924,Z3202,Z3202⟩⟩,⟨⟨Z906,(R (R Z4788 u8 8) u72 72),Z906,Z906⟩,⟨(R u27 Z1572 27),Z5365,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2665,Z6252,Z2665,Z2665⟩,⟨Z3352,Z7066,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3694,Z7375,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1134,(R (R Z4882 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u101 Z1941 101),(R Z5649 u120 120),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2860,(R Z6686 u111 111),Z2860,Z2860⟩⟩,⟨⟨Z570,Z3875,Z7566,Z570⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5013 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z5828 u120 120),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6804,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z752,(R Z4634 u120 120),Z752,Z752⟩,⟨Z1500,(R (R Z5153 u36 36) u120 120),Z1500,Z1500⟩,⟨(R u121 Z2532 121),Z6040,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3252,(R (R Z6946 u21 21) u85 85),Z3252,Z3252⟩⟩,⟨⟨(R Z935 u66 66),(R (R Z4805 u8 8) u72 72),(R Z935 u66 66),(R Z935 u66 66)⟩,⟨Z1624,(R Z5393 u120 120),Z1624,Z1624⟩,⟨(R Z2696 u120 120),(R Z6332 u111 111),(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3432,Z7092,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3539,Z7151,(R u1 Z9 1)⟩,⟨Z1002,(R (R Z4827 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1652,Z5443,Z1652,Z1652⟩,⟨Z2766,Z6394,Z2766,Z2766⟩⟩,⟨⟨Z343,Z3775,(R (R Z7420 u21 21) u85 85),Z343⟩,⟨(R Z1169 u21 21),(R (R Z4902 u8 8) u72 72),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R Z2035 u8 8) u38 38),Z5729,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2881,Z6723,Z2881,Z2881⟩⟩,⟨⟨Z645,(R (R Z4006 u8 8) u72 72),(R (R (R Z7624 u21 21) u85 85) u111 111),Z645⟩,⟨(R u91 Z1381 91),Z5065,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z5861,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨(R u57 Z3111 57),Z6860,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4753 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1533,(R Z5183 u120 120),Z1533,Z1533⟩,⟨(R u98 Z2586 98),Z6092,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3281,Z6979,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3579,Z7305,(R u35 (R u1 Z92 1) 35)⟩,⟨Z1027,(R (R Z4850 u8 8) u72 72),Z1027,Z1027⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u36 36),Z5480,(R (R u35 (R Z1787 u33 33) 35) u36 36),(R (R u35 (R Z1787 u33 33) 35) u36 36)⟩,⟨Z2804,(R (R Z6446 u21 21) u85 85),Z2804,Z2804⟩⟩,⟨⟨(R u74 Z489 74),Z3811,(R Z7479 u111 111),(R u74 Z489 74)⟩,⟨(R Z1200 u85 85),Z4936,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2109 121),(R Z5771 u36 36),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2941 121),Z6746,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u46 Z680 46),Z4142,(R Z7679 u111 111),(R u46 Z680 46)⟩,⟨(R u27 Z1398 27),Z5088,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2440 44),Z5972,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u46 Z3166 46),Z6889,(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨(R Z827 u72 72),(R (R (R Z4774 u8 8) u36 36) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1551,Z5305,Z1551,Z1551⟩,⟨(R Z2645 u99 99),Z6156,(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨Z3309,Z7032,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3649,Z7332,(R (R Z167 u8 8) u36 36)⟩,⟨Z1106,(R (R Z4868 u8 8) u72 72),Z1106,Z1106⟩,⟨(R u101 Z1895 101),(R Z5562 u120 120),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2832,Z6616,Z2832,Z2832⟩⟩,⟨⟨(R u27 Z531 27),Z3841,Z7504,(R u27 Z531 27)⟩,⟨Z1229,Z4968,Z1229,Z1229⟩,⟨(R u44 Z2224 44),Z5809,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2973 121),Z6785,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z724,(R Z4354 u120 120),Z7817,Z724⟩,⟨(R u91 Z1430 91),Z5113,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R (R Z2484 u108 108) u110 110) u111 111),Z6016,(R (R (R Z2484 u108 108) u110 110) u111 111),(R (R (R Z2484 u108 108) u110 110) u111 111)⟩,⟨(R Z3208 u110 110),Z6930,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z913,(R (R Z4792 u8 8) u72 72),Z913,Z913⟩,⟨(R u91 Z1586 91),(R Z5377 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2672 u36 36),Z6286,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3359,Z7071,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z247,Z3727,Z7392,Z247⟩,⟨Z1138,(R (R Z4886 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u37 Z1961 37),(R Z5670 u36 36),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2864,Z6694,Z2864,Z2864⟩⟩,⟨⟨(R u44 Z585 44),Z3880,(R (R Z7574 u21 21) u85 85),(R u44 Z585 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5018 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u46 (R u37 Z2284 37) 46),(R Z5833 u120 120),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6810 u21 21) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z761,(R (R Z4733 u8 8) u72 72),Z761,Z761⟩,⟨Z1505,Z5162,Z1505,Z1505⟩,⟨Z2554,Z6046,Z2554,Z2554⟩,⟨(R Z3262 u111 111),(R Z6954 u111 111),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R u27 Z954 27),(R (R Z4810 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1631,(R Z5399 u120 120),Z1631,Z1631⟩,⟨Z2700,Z6336,Z2700,Z2700⟩,⟨Z3443,(R (R Z7099 u21 21) u85 85),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3546,(R Z7166 u111 111),(R (R u1 Z18 1) u33 33)⟩,⟨Z1007,(R (R (R Z4834 u8 8) u72 72) u120 120),Z1007,Z1007⟩,⟨Z1656,Z5462,Z1656,Z1656⟩,⟨(R Z2776 u38 38),(R (R Z6408 u21 21) u85 85),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z349 u72 72),Z3787,(R Z7429 u111 111),(R Z349 u72 72)⟩,⟨Z1180,Z4907,Z1180,Z1180⟩,⟨Z2048,Z5737,Z2048,Z2048⟩,⟨(R u57 Z2929 57),Z6729,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z657,(R (R Z4021 u8 8) u72 72),(R (R Z7628 u21 21) u85 85),Z657⟩,⟨(R u91 Z1385 91),Z5072,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2394,Z5866,Z2394,Z2394⟩,⟨(R u57 Z3123 57),(R Z6875 u111 111),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z804,(R (R Z4760 u8 8) u72 72),Z804,Z804⟩,⟨Z1538,(R Z5188 u120 120),Z1538,Z1538⟩,⟨(R u35 Z2597 35),Z6096,(R u35 Z2597 35),(R u35 Z2597 35)⟩,⟨Z3285,Z6989,Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3596,Z7312,(R u65 Z115 65)⟩,⟨Z1031,(R (R Z4854 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u98 Z1857 98),Z5486,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2808,Z6464,Z2808,Z2808⟩⟩,⟨⟨(R u74 Z497 74),Z3817,Z7483,(R u74 Z497 74)⟩,⟨Z1208,(R Z4948 u120 120),Z1208,Z1208⟩,⟨(R u46 (R u44 Z2129 44) 46),(R (R Z5779 u36 36) u120 120),(R u46 (R u44 Z2129 44) 46),(R u46 (R u44 Z2129 44) 46)⟩,⟨(R u121 Z2945 121),Z6767,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u46 Z687 46),Z4162,Z7685,(R u46 Z687 46)⟩,⟨(R u27 Z1402 27),Z5095,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2445,(R (R Z5978 u21 21) u85 85),Z2445,Z2445⟩,⟨(R u46 Z3175 46),Z6897,(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨(R u65 Z866 65),(R (R (R Z4780 u8 8) u72 72) u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1558 27),Z5318,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2649,Z6162,Z2649,Z2649⟩,⟨(R Z3315 u120 120),Z7036,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨Z187,Z3665,Z7340,Z187⟩,⟨Z1110,(R (R Z4873 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u101 Z1902 101),Z5586,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2850,Z6624,Z2850,Z2850⟩⟩,⟨⟨(R u91 Z548 91),Z3860,Z7519,(R u91 Z548 91)⟩,⟨(R Z1249 u120 120),Z4976,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u44 Z2230 44),Z5814,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2977 121),Z6792,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z732,Z4478,(R Z7846 u111 111),Z732⟩,⟨(R Z1473 u21 21),Z5132,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u57 Z2490 57),Z6024,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3214,Z6934,Z3214,Z3214⟩⟩,⟨⟨Z920,(R (R Z4796 u8 8) u72 72),Z920,Z920⟩,⟨(R u91 Z1596 91),Z5383,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2677,(R (R Z6299 u21 21) u85 85),Z2677,Z2677⟩,⟨Z3376,Z7079,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3745,(R (R Z7398 u21 21) u85 85),(R Z272 u38 38)⟩,⟨(R Z1142 u85 85),(R (R (R Z4890 u8 8) u72 72) u120 120),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 (R u35 Z1971 35) 37),Z5693,(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,⟨Z2868,Z6700,Z2868,Z2868⟩⟩,⟨⟨Z596,Z3884,(R (R Z7580 u21 21) u85 85),Z596⟩,⟨(R u74 Z1345 74),Z5029,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u101 Z2322 101),(R Z5839 u120 120),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u44 Z3069 44),(R (R Z6816 u21 21) u85 85),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R Z773 u111 111),(R (R Z4738 u8 8) u72 72),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1509,(R Z5168 u120 120),Z1509,Z1509⟩,⟨(R Z2565 u34 34),(R (R Z6052 u21 21) u85 85),(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3266,Z6958,Z3266,Z3266⟩⟩,⟨⟨(R u91 Z971 91),(R (R Z4814 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1640,(R Z5404 u120 120),Z1640,Z1640⟩,⟨(R Z2722 u21 21),Z6342,(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3465,(R (R Z7105 u21 21) u85 85),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3563,Z7170,(R u65 Z28 65)⟩,⟨Z1015,(R (R Z4838 u8 8) u72 72),Z1015,Z1015⟩,⟨(R u98 Z1750 98),(R (R Z5469 u36 36) u120 120),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2786,(R (R (R Z6432 u21 21) u85 85) u111 111),Z2786,Z2786⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3794,Z7440,(R u74 (R u65 Z434 65) 74)⟩,⟨Z1184,(R Z4917 u120 120),Z1184,Z1184⟩,⟨(R (R Z2061 u72 72) u120 120),Z5750,(R (R Z2061 u72 72) u120 120),(R (R Z2061 u72 72) u120 120)⟩,⟨(R u121 Z2933 121),Z6734,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z668,(R (R (R Z4033 u8 8) u72 72) u120 120),(R (R Z7632 u21 21) u85 85),Z668⟩,⟨(R u91 Z1390 91),(R Z5078 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2405,(R Z5871 u120 120),Z2405,Z2405⟩,⟨(R u121 Z3138 121),Z6879,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z810,(R (R (R Z4764 u8 8) u72 72) u120 120),Z810,Z810⟩,⟨Z1542,Z5192,Z1542,Z1542⟩,⟨(R u35 Z2613 35),Z6110,(R u35 Z2613 35),(R u35 Z2613 35)⟩,⟨Z3293,Z7013,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R (R Z7320 u21 21) u85 85),(R u65 Z126 65)⟩,⟨Z1035,(R (R Z4858 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u37 Z1879 37),(R Z5504 u120 120),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2815,Z6482,Z2815,Z2815⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3826,Z7488,(R u74 (R Z506 u66 66) 74)⟩,⟨Z1216,Z4958,Z1216,Z1216⟩,⟨(R u44 (R u35 Z2172 35) 44),(R (R Z5785 u36 36) u120 120),(R u44 (R u35 Z2172 35) 44),(R u44 (R u35 Z2172 35) 44)⟩,⟨(R u57 Z2949 57),Z6775,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4254,(R Z7809 u111 111),(R u74 Z702 74)⟩,⟨(R u91 Z1422 91),Z5099,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 Z2449 46),Z5985,(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨Z3186,Z6918,Z3186,Z3186⟩⟩,⟨⟨Z896,(R (R Z4784 u8 8) u72 72),Z896,Z896⟩,⟨(R u27 Z1565 27),(R Z5348 u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2656,(R (R Z6242 u21 21) u85 85),Z2656,Z2656⟩,⟨Z3337,Z7057,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3689,Z7351,(R Z191 u66 66)⟩,⟨Z1114,(R (R Z4878 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u101 Z1934 101),Z5606,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R Z2855 u120 120),(R Z6678 u111 111),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u91 Z557 91),Z3866,(R Z7558 u111 111),(R u91 Z557 91)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5005,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u44 Z2239 44),Z5818,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2981 121),Z6798,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z744,(R Z4606 u120 120),Z7850,Z744⟩,⟨(R Z1495 u85 85),Z5137,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u121 Z2519 121),Z6030,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3234,Z6942,Z3234,Z3234⟩⟩,⟨⟨(R Z930 u66 66),(R (R Z4800 u8 8) u72 72),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1609,Z5388,Z1609,Z1609⟩,⟨Z2687,Z6317,Z2687,Z2687⟩,⟨Z3384,Z7083,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z3750,(R Z7406 u111 111),(R (R Z296 u66 66) u72 72)⟩,⟨(R Z1146 u85 85),(R (R (R Z4894 u8 8) u72 72) u120 120),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1987 101),Z5705,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2872,Z6710,Z2872,Z2872⟩⟩,⟨⟨Z608,Z3891,(R (R Z7586 u21 21) u85 85),Z608⟩,⟨Z1355,(R Z5038 u120 120),Z1355,Z1355⟩,⟨(R u46 Z2342 46),(R Z5849 u120 120),(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨(R Z3099 u108 108),Z6825,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z777,(R (R Z4743 u8 8) u72 72),Z777,Z777⟩,⟨Z1515,Z5175,Z1515,Z1515⟩,⟨(R u98 Z2573 98),Z6060,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3271,(R (R (R Z6966 u21 21) u85 85) u111 111),Z3271,Z3271⟩⟩,⟨⟨(R u91 Z980 91),(R (R Z4819 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1644,Z5410,Z1644,Z1644⟩,⟨(R u101 Z2738 101),(R (R Z6352 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3472,Z7114,Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3508,(R Z7147 u111 111),(R u1 Z5 1)⟩,⟨Z995,(R (R Z4824 u8 8) u72 72),Z995,Z995⟩,⟨Z1649,Z5431,Z1649,Z1649⟩,⟨Z2755,(R Z6382 u111 111),Z2755,Z2755⟩⟩,⟨⟨(R Z323 u8 8),Z3756,(R (R Z7415 u21 21) u85 85),(R Z323 u8 8)⟩,⟨Z1158,(R (R (R Z4899 u8 8) u72 72) u120 120),Z1158,Z1158⟩,⟨(R (R Z2032 u36 36) u38 38),(R Z5716 u36 36),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2877,(R (R Z6718 u21 21) u85 85),Z2877,Z2877⟩⟩,⟨⟨Z640,(R (R Z3990 u8 8) u72 72),(R (R Z7610 u21 21) u85 85),Z640⟩,⟨(R u91 Z1378 91),(R Z5047 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u46 Z2352 46),Z5856,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨Z3105,Z6837,Z3105,Z3105⟩⟩,⟨⟨Z784,(R (R Z4749 u8 8) u72 72),Z784,Z784⟩,⟨Z1530,Z5180,Z1530,Z1530⟩,⟨Z2582,Z6086,Z2582,Z2582⟩,⟨Z3277,Z6974,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,Z7299,(R u1 Z41 1)⟩,⟨Z1022,(R (R Z4846 u8 8) u72 72),Z1022,Z1022⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),(R Z5477 u120 120),(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨(R Z2801 u120 120),(R (R Z6441 u21 21) u85 85),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3805,Z7465,(R u65 Z450 65)⟩,⟨(R Z1197 u85 85),Z4926,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2096 121),(R (R Z5764 u36 36) u120 120),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2938 121),(R Z6743 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z674,(R Z4106 u120 120),Z7664,Z674⟩,⟨(R u27 Z1395 27),Z5085,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u46 Z2437 46),Z5960,(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨(R u121 Z3150 121),Z6886,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4769 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1548,Z5287,Z1548,Z1548⟩,⟨(R Z2641 u99 99),Z6124,(R Z2641 u99 99),(R Z2641 u99 99)⟩,⟨Z3302,(R Z7029 u111 111),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3644,(R (R Z7329 u21 21) u85 85),(R (R Z164 u8 8) u36 36)⟩,⟨Z1040,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1040,Z1040⟩,⟨(R u101 Z1891 101),(R Z5532 u36 36),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2827,(R Z6610 u111 111),Z2827,Z2827⟩⟩,⟨⟨Z512,Z3833,(R (R Z7497 u21 21) u85 85),Z512⟩,⟨(R Z1226 u8 8),Z4964,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R (R Z2219 u108 108) u111 111),Z5799,(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,⟨(R u57 Z2954 57),(R (R Z6780 u21 21) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z711,Z4302,Z7814,Z711⟩,⟨(R u91 Z1427 91),Z5109,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2481,(R Z6010 u111 111),Z2481,Z2481⟩,⟨(R Z3205 u110 110),(R Z6927 u111 111),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z909,(R (R (R Z4789 u8 8) u36 36) u72 72),Z909,Z909⟩,⟨(R u91 Z1580 91),Z5370,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2668 u36 36),(R Z6274 u111 111),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3353,Z7068,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3696,(R Z7388 u111 111),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1135,(R (R Z4883 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1958,Z5661,Z1958,Z1958⟩,⟨Z2861,Z6689,Z2861,Z2861⟩⟩,⟨⟨(R u44 Z574 44),Z3876,(R (R Z7567 u21 21) u85 85),(R u44 Z574 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5014 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z5829,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6805,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z753,Z4666,Z753,Z753⟩,⟨Z1501,(R Z5154 u36 36),Z1501,Z1501⟩,⟨(R Z2537 u97 97),Z6041,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨(R Z3258 u111 111),Z6947,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z936,(R (R Z4806 u8 8) u72 72),Z936,Z936⟩,⟨Z1626,Z5394,Z1626,Z1626⟩,⟨Z2697,Z6333,Z2697,Z2697⟩,⟨Z3433,Z7093,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3540,(R Z7163 u111 111),(R u1 Z10 1)⟩,⟨Z1003,(R (R Z4831 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1653,Z5445,Z1653,Z1653⟩,⟨Z2768,(R (R Z6402 u21 21) u85 85),Z2768,Z2768⟩⟩,⟨⟨Z346,Z3776,(R (R Z7421 u21 21) u85 85),Z346⟩,⟨(R Z1170 u21 21),(R (R Z4903 u8 8) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2036 u8 8) u36 36),(R Z5734 u120 120),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨Z2884,(R Z6726 u111 111),Z2884,Z2884⟩⟩,⟨⟨Z647,(R (R (R Z4010 u8 8) u36 36) u72 72),(R (R (R Z7625 u21 21) u85 85) u111 111),Z647⟩,⟨(R u91 Z1382 91),Z5066,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2388,(R Z5863 u120 120),Z2388,Z2388⟩,⟨(R u57 Z3112 57),Z6861,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z800,(R (R Z4754 u8 8) u72 72),Z800,Z800⟩,⟨Z1534,Z5184,Z1534,Z1534⟩,⟨(R u98 Z2587 98),Z6093,(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3282,Z6980,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3589,(R (R Z7307 u21 21) u85 85),(R u35 (R u1 Z101 1) 35)⟩,⟨Z1028,(R (R Z4851 u8 8) u72 72),Z1028,Z1028⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u36 36),Z5481,(R (R u35 (R Z1788 u33 33) 35) u36 36),(R (R u35 (R Z1788 u33 33) 35) u36 36)⟩,⟨(R Z2805 u120 120),(R (R Z6448 u21 21) u85 85),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u74 Z491 74),Z3813,(R Z7480 u111 111),(R u74 Z491 74)⟩,⟨Z1201,Z4937,Z1201,Z1201⟩,⟨(R Z2112 u97 97),(R Z5774 u36 36),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2942 121),Z6747,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u46 Z681 46),(R Z4150 u36 36),(R Z7680 u111 111),(R u46 Z681 46)⟩,⟨(R u27 Z1399 27),Z5090,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2441 44),Z5973,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R u46 Z3172 46),Z6890,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4775 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1552,(R Z5307 u120 120),Z1552,Z1552⟩,⟨(R Z2646 u99 99),Z6158,(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨(R Z3311 u120 120),Z7033,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨Z175,Z3651,Z7335,Z175⟩,⟨Z1107,(R (R Z4869 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u101 Z1896 101),Z5569,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2845,Z6618,Z2845,Z2845⟩⟩,⟨⟨(R u91 Z541 91),Z3854,(R Z7507 u111 111),(R u91 Z541 91)⟩,⟨Z1232,Z4970,Z1232,Z1232⟩,⟨(R u44 Z2226 44),(R Z5811 u120 120),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2974 121),(R Z6788 u111 111),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z726,Z4362,(R Z7843 u111 111),Z726⟩,⟨Z1446,(R Z5128 u36 36),Z1446,Z1446⟩,⟨(R (R Z2485 u110 110) u111 111),Z6018,(R (R Z2485 u110 110) u111 111),(R (R Z2485 u110 110) u111 111)⟩,⟨(R Z3209 u110 110),Z6931,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z914,(R (R Z4793 u8 8) u72 72),Z914,Z914⟩,⟨(R u91 Z1590 91),(R (R Z5378 u36 36) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2673 u36 36),Z6294,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3372,Z7074,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3729,Z7393,(R (R Z269 u8 8) u38 38)⟩,⟨Z1139,(R (R Z4887 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u37 Z1962 37),(R Z5676 u120 120),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2865,Z6696,Z2865,Z2865⟩⟩,⟨⟨(R Z586 u10 10),Z3881,(R (R Z7575 u21 21) u85 85),(R Z586 u10 10)⟩,⟨Z1329,Z5021,Z1329,Z1329⟩,⟨(R u46 (R u37 Z2285 37) 46),(R Z5834 u120 120),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z6813 u21 21) u85 85) u111 111),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z764,(R (R Z4734 u8 8) u72 72),Z764,Z764⟩,⟨Z1506,Z5163,Z1506,Z1506⟩,⟨(R Z2562 u34 34),Z6048,(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨(R Z3263 u111 111),Z6955,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u91 Z964 91),(R (R Z4811 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1634,Z5400,Z1634,Z1634⟩,⟨(R u37 Z2703 37),Z6338,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3446,(R (R (R Z7102 u21 21) u85 85) u111 111),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3547,Z7167,(R u65 Z24 65)⟩,⟨Z1008,(R (R Z4835 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1657,Z5463,Z1657,Z1657⟩,⟨(R Z2777 u38 38),(R (R Z6418 u21 21) u85 85),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z350 u72 72),Z3789,Z7430,(R Z350 u72 72)⟩,⟨Z1181,Z4910,Z1181,Z1181⟩,⟨(R Z2058 u120 120),Z5744,(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨(R u121 Z2930 121),Z6730,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z660,(R (R Z4022 u8 8) u72 72),(R (R Z7629 u21 21) u85 85),Z660⟩,⟨(R u91 Z1387 91),Z5073,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2401,Z5868,Z2401,Z2401⟩,⟨(R u121 Z3132 121),(R Z6876 u111 111),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z806,(R (R Z4761 u8 8) u72 72),Z806,Z806⟩,⟨Z1539,(R Z5189 u120 120),Z1539,Z1539⟩,⟨(R u35 Z2600 35),Z6100,(R u35 Z2600 35),(R u35 Z2600 35)⟩,⟨Z3288,Z6990,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,(R Z7315 u111 111),(R u65 Z116 65)⟩,⟨Z1032,(R (R (R Z4855 u8 8) u72 72) u120 120),Z1032,Z1032⟩,⟨(R u98 Z1860 98),(R Z5490 u120 120),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2810,(R Z6476 u111 111),Z2810,Z2810⟩⟩,⟨⟨(R u74 Z498 74),Z3820,Z7484,(R u74 Z498 74)⟩,⟨Z1210,Z4949,Z1210,Z1210⟩,⟨(R u98 (R u74 Z2152 74) 98),(R Z5780 u36 36),(R u98 (R u74 Z2152 74) 98),(R u98 (R u74 Z2152 74) 98)⟩,⟨Z2946,Z6768,Z2946,Z2946⟩⟩,⟨⟨(R u46 Z691 46),(R Z4174 u120 120),Z7727,(R u46 Z691 46)⟩,⟨(R u27 Z1403 27),Z5096,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u46 (R u44 Z2446 44) 46),(R (R Z5980 u21 21) u85 85),(R u46 (R u44 Z2446 44) 46),(R u46 (R u44 Z2446 44) 46)⟩,⟨(R u46 Z3177 46),Z6898,(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z4781 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1559 27),(R Z5323 u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2651,Z6234,Z2651,Z2651⟩,⟨(R Z3316 u120 120),Z7054,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z3666,Z7341,(R (R Z188 u66 66) u72 72)⟩,⟨Z1111,(R (R Z4874 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u101 Z1903 101),Z5587,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2852,Z6626,Z2852,Z2852⟩⟩,⟨⟨(R u91 Z550 91),Z3861,(R Z7541 u111 111),(R u91 Z550 91)⟩,⟨(R (R Z1250 u72 72) u120 120),Z4984,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u44 Z2233 44),Z5815,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2978 121),(R (R Z6793 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z733,Z4506,(R Z7847 u111 111),Z733⟩,⟨Z1476,(R Z5134 u120 120),Z1476,Z1476⟩,⟨(R u57 Z2499 57),Z6026,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3219,Z6935,Z3219,Z3219⟩⟩,⟨⟨Z922,(R (R Z4797 u8 8) u72 72),Z922,Z922⟩,⟨(R u91 Z1597 91),Z5385,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2681,(R (R Z6300 u21 21) u85 85),Z2681,Z2681⟩,⟨Z3378,Z7080,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z293,Z3746,Z7399,Z293⟩,⟨(R Z1143 u85 85),(R (R Z4891 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1972 37),Z5699,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2869,Z6702,Z2869,Z2869⟩⟩,⟨⟨(R u74 Z602 74),Z3886,(R (R (R Z7583 u21 21) u85 85) u111 111),(R u74 Z602 74)⟩,⟨(R u74 Z1347 74),Z5031,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R Z2325 u110 110) u111 111),Z5845,(R (R Z2325 u110 110) u111 111),(R (R Z2325 u110 110) u111 111)⟩,⟨(R u44 Z3072 44),(R (R Z6817 u21 21) u85 85),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R Z774 u111 111),(R (R Z4739 u8 8) u72 72),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1510,Z5169,Z1510,Z1510⟩,⟨(R Z2567 u34 34),Z6053,(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨Z3268,(R (R Z6959 u21 21) u85 85),Z3268,Z3268⟩⟩,⟨⟨(R u91 Z973 91),(R (R Z4815 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1641,Z5405,Z1641,Z1641⟩,⟨(R u101 Z2729 101),Z6343,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3469,(R (R Z7106 u21 21) u85 85),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3564,Z7171,(R u65 Z31 65)⟩,⟨Z1016,(R (R Z4842 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u98 Z1752 98),(R Z5470 u36 36),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2788,(R (R Z6434 u21 21) u85 85),Z2788,Z2788⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3795,Z7441,(R u74 (R u65 Z437 65) 74)⟩,⟨Z1193,Z4918,Z1193,Z1193⟩,⟨(R (R Z2062 u72 72) u120 120),Z5751,(R (R Z2062 u72 72) u120 120),(R (R Z2062 u72 72) u120 120)⟩,⟨(R u121 Z2934 121),(R (R Z6735 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z669,(R (R (R Z4034 u8 8) u72 72) u120 120),(R Z7638 u111 111),Z669⟩,⟨(R u91 Z1391 91),Z5080,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2406,Z5872,Z2406,Z2406⟩,⟨(R u121 Z3142 121),Z6880,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z813,(R (R Z4765 u8 8) u72 72),Z813,Z813⟩,⟨Z1543,Z5233,Z1543,Z1543⟩,⟨Z2616,Z6114,Z2616,Z2616⟩,⟨Z3294,Z7014,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3617,(R (R Z7321 u21 21) u85 85),(R Z139 u99 99)⟩,⟨Z1036,(R (R (R Z4860 u8 8) u36 36) u72 72),Z1036,Z1036⟩,⟨(R u37 Z1880 37),Z5506,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2817,Z6484,Z2817,Z2817⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3828,(R (R Z7489 u21 21) u85 85),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1219,Z4959,Z1219,Z1219⟩,⟨(R u44 (R u35 Z2175 35) 44),Z5789,(R u44 (R u35 Z2175 35) 44),(R u44 (R u35 Z2175 35) 44)⟩,⟨(R u57 Z2950 57),Z6776,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4258,(R Z7810 u111 111),(R u74 Z703 74)⟩,⟨(R u91 Z1423 91),Z5100,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 Z2450 46),Z5986,(R u46 Z2450 46),(R u46 Z2450 46)⟩,⟨Z3193,(R (R Z6919 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨Z898,(R (R Z4785 u8 8) u72 72),Z898,Z898⟩,⟨(R u27 Z1566 27),Z5354,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2658,(R (R Z6244 u21 21) u85 85),Z2658,Z2658⟩,⟨Z3339,(R Z7063 u111 111),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z3690,(R Z7372 u111 111),(R (R Z193 u66 66) u72 72)⟩,⟨Z1115,(R (R (R Z4879 u8 8) u72 72) u120 120),Z1115,Z1115⟩,⟨(R u101 Z1935 101),(R Z5628 u120 120),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R Z2856 u120 120),(R Z6680 u111 111),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u91 Z558 91),Z3868,(R Z7559 u111 111),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5007,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2242 44),(R Z5819 u120 120),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2982 121),(R Z6801 u111 111),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z745,Z4610,Z7851,Z745⟩,⟨Z1496,(R Z5144 u120 120),Z1496,Z1496⟩,⟨(R u121 Z2523 121),Z6031,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3239,Z6943,Z3239,Z3239⟩⟩,⟨⟨(R Z932 u66 66),(R (R Z4802 u8 8) u72 72),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1618,Z5389,Z1618,Z1618⟩,⟨Z2688,Z6319,Z2688,Z2688⟩,⟨Z3385,Z7084,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3752,Z7408,(R Z298 u66 66)⟩,⟨Z1147,(R (R Z4895 u8 8) u72 72),Z1147,Z1147⟩,⟨(R u101 Z1988 101),Z5706,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2873,Z6713,Z2873,Z2873⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z3974 u8 8) u72 72),(R (R Z7587 u21 21) u85 85),(R Z616 u108 108)⟩,⟨(R u27 Z1364 27),Z5039,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u46 Z2345 46),Z5851,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨Z3100,Z6826,Z3100,Z3100⟩⟩,⟨⟨Z778,(R (R Z4744 u8 8) u72 72),Z778,Z778⟩,⟨Z1518,Z5176,Z1518,Z1518⟩,⟨(R u98 Z2577 98),Z6070,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3272,(R (R Z6967 u21 21) u85 85),Z3272,Z3272⟩⟩,⟨⟨(R u91 Z982 91),(R (R Z4820 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1645,Z5411,Z1645,Z1645⟩,⟨(R u101 Z2740 101),Z6355,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3475,Z7115,Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3512,Z7148,(R u1 Z6 1)⟩,⟨Z999,(R (R Z4825 u8 8) u72 72),Z999,Z999⟩,⟨Z1650,Z5432,Z1650,Z1650⟩,⟨Z2762,Z6390,Z2762,Z2762⟩⟩,⟨⟨(R Z324 u8 8),Z3757,(R (R (R Z7418 u21 21) u85 85) u111 111),(R Z324 u8 8)⟩,⟨Z1167,(R (R (R Z4900 u8 8) u72 72) u120 120),Z1167,Z1167⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5725,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2878,Z6719,Z2878,Z2878⟩⟩,⟨⟨Z642,(R (R Z3998 u8 8) u72 72),(R (R Z7611 u21 21) u85 85),Z642⟩,⟨(R u91 Z1379 91),Z5048,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u46 (R Z2353 u38 38) 46),(R Z5857 u120 120),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨(R u57 Z3106 57),(R Z6858 u111 111),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z789,(R (R Z4750 u8 8) u72 72),Z789,Z789⟩,⟨Z1531,Z5181,Z1531,Z1531⟩,⟨(R u98 Z2583 98),Z6088,(R u98 Z2583 98),(R u98 Z2583 98)⟩,⟨Z3278,(R Z6977 u111 111),Z3278,Z3278⟩⟩⟩,⟨⟨⟨Z88,Z3575,Z7303,Z88⟩,⟨Z1025,(R (R Z4847 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z5478,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨(R Z2802 u120 120),(R (R Z6442 u21 21) u85 85),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u74 Z486 74),Z3809,Z7466,(R u74 Z486 74)⟩,⟨(R Z1198 u85 85),Z4932,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2102 121),(R Z5765 u36 36),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2939 121),Z6744,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u46 Z675 46),Z4126,Z7665,(R u46 Z675 46)⟩,⟨(R u27 Z1396 27),Z5086,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u46 Z2438 46),Z5966,(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3155,Z6887,Z3155,Z3155⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4770 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1549,(R Z5288 u120 120),Z1549,Z1549⟩,⟨Z2642,(R Z6150 u111 111),Z2642,Z2642⟩,⟨Z3303,(R Z7030 u111 111),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3645,(R (R Z7330 u21 21) u85 85),(R Z165 u36 36)⟩,⟨Z1041,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1041,Z1041⟩,⟨(R u101 Z1892 101),(R Z5543 u36 36),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2829,(R Z6611 u111 111),Z2829,Z2829⟩⟩,⟨⟨(R u27 Z518 27),Z3835,(R (R Z7498 u21 21) u85 85),(R u27 Z518 27)⟩,⟨(R Z1227 u8 8),Z4966,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R Z2220 u99 99) u108 108),(R Z5807 u120 120),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u57 Z2955 57),Z6781,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z714 74),Z4314,Z7815,(R u74 Z714 74)⟩,⟨(R u91 Z1428 91),(R Z5111 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R (R Z2482 u108 108) u110 110) u111 111),(R Z6012 u111 111),(R (R (R Z2482 u108 108) u110 110) u111 111),(R (R (R Z2482 u108 108) u110 110) u111 111)⟩,⟨Z3206,Z6928,Z3206,Z3206⟩⟩,⟨⟨Z910,(R (R Z4790 u8 8) u72 72),Z910,Z910⟩,⟨(R u91 Z1584 91),(R Z5374 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2670 u36 36),Z6280,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3355,(R (R Z7069 u21 21) u85 85),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3725,(R Z7389 u111 111),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1136,(R (R Z4884 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u37 (R u35 Z1959 35) 37),(R Z5663 u36 36),(R u37 (R u35 Z1959 35) 37),(R u37 (R u35 Z1959 35) 37)⟩,⟨Z2862,Z6691,Z2862,Z2862⟩⟩,⟨⟨Z582,Z3877,(R (R Z7570 u21 21) u85 85),Z582⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5016 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2276,Z5831,Z2276,Z2276⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6806 u21 21) u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z755,(R Z4710 u120 120),Z755,Z755⟩,⟨Z1502,(R Z5155 u36 36),Z1502,Z1502⟩,⟨Z2541,Z6043,Z2541,Z2541⟩,⟨Z3259,Z6948,Z3259,Z3259⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4807 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1628,Z5397,Z1628,Z1628⟩,⟨(R Z2698 u120 120),Z6334,(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3437,(R (R Z7095 u21 21) u85 85),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3542,(R Z7164 u111 111),(R u1 Z12 1)⟩,⟨Z1004,(R (R Z4832 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1654,Z5452,Z1654,Z1654⟩,⟨Z2771,(R (R Z6404 u21 21) u85 85),Z2771,Z2771⟩⟩,⟨⟨(R Z347 u72 72),Z3778,(R (R Z7422 u21 21) u85 85),(R Z347 u72 72)⟩,⟨Z1173,Z4904,Z1173,Z1173⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z5735,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2915 57),Z6727,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z648,(R (R Z4014 u8 8) u72 72),(R (R (R Z7626 u21 21) u85 85) u111 111),Z648⟩,⟨(R u91 Z1383 91),Z5067,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2389,(R Z5864 u120 120),Z2389,Z2389⟩,⟨(R u57 Z3116 57),Z6862,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R Z801 u8 8),(R (R (R Z4758 u8 8) u36 36) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1535,Z5185,Z1535,Z1535⟩,⟨Z2589,Z6094,Z2589,Z2589⟩,⟨Z3283,Z6981,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3591,Z7308,(R u35 (R u1 Z103 1) 35)⟩,⟨Z1029,(R (R Z4852 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u35 (R Z1791 u33 33) 35),(R Z5484 u120 120),(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨Z2806,Z6461,Z2806,Z2806⟩⟩,⟨⟨(R u74 Z492 74),Z3814,(R Z7481 u111 111),(R u74 Z492 74)⟩,⟨Z1202,Z4946,Z1202,Z1202⟩,⟨Z2117,(R (R Z5775 u36 36) u120 120),Z2117,Z2117⟩,⟨(R u121 Z2943 121),Z6765,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z685,Z4154,Z7682,Z685⟩,⟨(R u27 Z1400 27),(R Z5092 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2442 44),Z5974,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3173,Z6893,Z3173,Z3173⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4776 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1553,(R Z5308 u120 120),Z1553,Z1553⟩,⟨Z2647,Z6159,Z2647,Z2647⟩,⟨(R Z3312 u120 120),Z7034,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨Z176,Z3661,(R Z7338 u111 111),Z176⟩,⟨Z1108,(R (R Z4871 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u101 Z1897 101),Z5570,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2847,Z6620,Z2847,Z2847⟩⟩,⟨⟨(R u91 Z544 91),Z3858,Z7509,(R u91 Z544 91)⟩,⟨Z1238,Z4971,Z1238,Z1238⟩,⟨(R u44 Z2227 44),(R Z5812 u120 120),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2975 121),Z6789,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z728,(R Z4406 u120 120),(R Z7844 u111 111),Z728⟩,⟨(R Z1469 u21 21),Z5129,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R (R Z2487 u108 108) u110 110),Z6020,(R (R Z2487 u108 108) u110 110),(R (R Z2487 u108 108) u110 110)⟩,⟨(R Z3210 u110 110),Z6932,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z916,(R (R Z4794 u8 8) u72 72),Z916,Z916⟩,⟨(R u91 Z1591 91),(R Z5379 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2675,Z6296,Z2675,Z2675⟩,⟨Z3373,(R Z7077 u111 111),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3742,Z7395,(R (R Z270 u8 8) u38 38)⟩,⟨Z1140,(R (R Z4888 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u37 (R u35 Z1969 35) 37),Z5677,(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,⟨Z2866,Z6697,Z2866,Z2866⟩⟩,⟨⟨(R u74 Z592 74),Z3882,(R (R Z7576 u21 21) u85 85),(R u74 Z592 74)⟩,⟨(R Z1330 u10 10),Z5022,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u37 Z2291 37),Z5836,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3052,(R (R Z6814 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z771,(R (R Z4735 u8 8) u72 72),Z771,Z771⟩,⟨Z1507,Z5165,Z1507,Z1507⟩,⟨Z2563,(R (R Z6049 u21 21) u85 85),Z2563,Z2563⟩,⟨Z3264,Z6956,Z3264,Z3264⟩⟩,⟨⟨(R u91 Z967 91),(R (R Z4812 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1635,Z5401,Z1635,Z1635⟩,⟨(R u37 Z2706 37),Z6340,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3462,(R (R Z7103 u21 21) u85 85),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3550,Z7168,(R u65 Z25 65)⟩,⟨Z1011,(R (R Z4836 u8 8) u72 72),Z1011,Z1011⟩,⟨Z1658,(R Z5465 u36 36),Z1658,Z1658⟩,⟨(R Z2778 u38 38),(R (R Z6420 u21 21) u85 85),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z352,Z3792,Z7431,Z352⟩,⟨Z1182,Z4914,Z1182,Z1182⟩,⟨(R Z2059 u72 72),(R Z5747 u120 120),(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R u121 Z2931 121),Z6732,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z665,(R (R Z4026 u8 8) u72 72),(R (R Z7630 u21 21) u85 85),Z665⟩,⟨(R u91 Z1388 91),Z5076,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2403,(R Z5869 u120 120),Z2403,Z2403⟩,⟨(R u121 Z3136 121),(R Z6877 u111 111),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z807,(R (R Z4762 u8 8) u72 72),Z807,Z807⟩,⟨Z1540,Z5190,Z1540,Z1540⟩,⟨(R u35 Z2604 35),Z6105,(R u35 Z2604 35),(R u35 Z2604 35)⟩,⟨Z3290,(R Z7011 u111 111),Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3614,Z7317,(R u65 Z117 65)⟩,⟨Z1033,(R (R Z4856 u8 8) u72 72),Z1033,Z1033⟩,⟨Z1863,Z5491,Z1863,Z1863⟩,⟨Z2811,Z6480,Z2811,Z2811⟩⟩,⟨⟨(R u74 Z501 74),Z3823,Z7485,(R u74 Z501 74)⟩,⟨Z1212,(R Z4956 u36 36),Z1212,Z1212⟩,⟨(R u98 (R u74 Z2163 74) 98),(R (R Z5783 u36 36) u120 120),(R u98 (R u74 Z2163 74) 98),(R u98 (R u74 Z2163 74) 98)⟩,⟨(R u57 Z2947 57),Z6771,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z698 74),Z4178,Z7728,(R u74 Z698 74)⟩,⟨(R u27 Z1404 27),Z5097,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u46 (R u44 Z2447 44) 46),Z5982,(R u46 (R u44 Z2447 44) 46),(R u46 (R u44 Z2447 44) 46)⟩,⟨(R u46 Z3178 46),Z6899,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R Z878 u85 85),(R (R Z4782 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1560 27),Z5331,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2652,Z6237,Z2652,Z2652⟩,⟨Z3317,(R (R Z7055 u21 21) u85 85),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z3668,Z7349,(R (R Z189 u66 66) u72 72)⟩,⟨Z1112,(R (R Z4875 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u101 (R Z1904 u97 97) 101),(R Z5594 u120 120),(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨(R Z2853 u120 120),(R Z6674 u111 111),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u91 Z554 91),Z3862,Z7545,(R u91 Z554 91)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5001,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u44 Z2235 44),Z5816,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2979 121),Z6794,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z737,Z4518,(R Z7848 u111 111),Z737⟩,⟨Z1483,Z5135,Z1483,Z1483⟩,⟨(R u57 Z2503 57),Z6028,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3221,Z6938,Z3221,Z3221⟩⟩,⟨⟨Z924,(R (R Z4798 u8 8) u72 72),Z924,Z924⟩,⟨(R u91 Z1598 91),(R Z5386 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2682,Z6304,Z2682,Z2682⟩,⟨Z3380,Z7081,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z3747,Z7400,(R (R Z294 u66 66) u72 72)⟩,⟨(R Z1144 u85 85),(R (R Z4892 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1973 37),Z5700,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2870,Z6704,Z2870,Z2870⟩⟩,⟨⟨(R u74 Z603 74),Z3887,(R (R Z7584 u21 21) u85 85),(R u74 Z603 74)⟩,⟨(R u74 Z1350 74),(R Z5032 u120 120),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u46 Z2339 46),(R Z5847 u120 120),(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨Z3074,Z6821,Z3074,Z3074⟩⟩,⟨⟨(R Z775 u111 111),(R (R (R Z4741 u8 8) u36 36) u72 72),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1511,Z5171,Z1511,Z1511⟩,⟨(R u98 Z2570 98),Z6055,(R u98 Z2570 98),(R u98 Z2570 98)⟩,⟨Z3269,(R (R Z6960 u21 21) u85 85),Z3269,Z3269⟩⟩,⟨⟨(R u91 Z977 91),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1642,(R Z5408 u120 120),Z1642,Z1642⟩,⟨(R u101 Z2732 101),Z6344,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3470,Z7107,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3568,Z7172,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1018,(R (R Z4843 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5473,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2797,(R (R Z6436 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3799,Z7442,(R u74 (R u65 Z441 65) 74)⟩,⟨Z1194,Z4919,Z1194,Z1194⟩,⟨(R (R Z2063 u72 72) u120 120),(R (R Z5757 u36 36) u120 120),(R (R Z2063 u72 72) u120 120),(R (R Z2063 u72 72) u120 120)⟩,⟨(R u121 Z2935 121),Z6736,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z670,(R (R Z4038 u8 8) u72 72),Z7640,Z670⟩,⟨(R u91 Z1392 91),Z5082,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2407,Z5954,Z2407,Z2407⟩,⟨(R u121 Z3143 121),Z6881,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z815,(R (R Z4766 u8 8) u72 72),Z815,Z815⟩,⟨Z1544,(R (R Z5273 u36 36) u120 120),Z1544,Z1544⟩,⟨Z2621,Z6116,Z2621,Z2621⟩,⟨Z3296,Z7015,Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z141,Z3619,(R (R Z7324 u21 21) u85 85),Z141⟩,⟨Z1037,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1037,Z1037⟩,⟨(R u37 Z1885 37),Z5507,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2819,Z6488,Z2819,Z2819⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3829,(R (R Z7490 u21 21) u85 85),(R u74 (R Z509 u66 66) 74)⟩,⟨(R Z1222 u8 8),Z4960,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 (R u35 Z2179 35) 44),(R Z5792 u120 120),(R u44 (R u35 Z2179 35) 44),(R u44 (R u35 Z2179 35) 44)⟩,⟨(R u57 Z2951 57),Z6777,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z705,Z4278,(R Z7811 u111 111),Z705⟩,⟨(R u91 Z1424 91),Z5101,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u46 Z2451 46),Z5987,(R u46 Z2451 46),(R u46 Z2451 46)⟩,⟨Z3195,Z6920,Z3195,Z3195⟩⟩,⟨⟨Z904,(R (R Z4786 u8 8) u72 72),Z904,Z904⟩,⟨(R u27 Z1570 27),Z5361,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2660,Z6248,Z2660,Z2660⟩,⟨Z3341,Z7064,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3691,Z7373,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1132,(R (R Z4880 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u101 (R u98 Z1937 98) 101),(R Z5639 u120 120),(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨(R Z2857 u120 120),(R Z6682 u111 111),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z560,Z3873,(R Z7560 u111 111),Z560⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5008 u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z5820,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6802,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z747,Z4614,Z7852,Z747⟩,⟨(R Z1498 u85 85),(R Z5151 u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u121 Z2525 121),Z6032,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3241,Z6944,Z3241,Z3241⟩⟩,⟨⟨(R Z933 u66 66),(R (R (R Z4803 u8 8) u36 36) u72 72),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1620,Z5390,Z1620,Z1620⟩,⟨Z2693,Z6320,Z2693,Z2693⟩,⟨Z3386,Z7087,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z300,Z3753,Z7409,Z300⟩,⟨Z1148,(R (R Z4896 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u101 Z2000 101),Z5707,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2874,Z6715,Z2874,Z2874⟩⟩,⟨⟨Z618,(R (R Z3978 u8 8) u72 72),(R (R (R Z7607 u21 21) u85 85) u111 111),Z618⟩,⟨(R u27 Z1365 27),Z5040,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u46 Z2348 46),(R Z5853 u120 120),(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨(R Z3101 u108 108),Z6827,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z780,(R (R Z4746 u8 8) u72 72),Z780,Z780⟩,⟨Z1520,Z5177,Z1520,Z1520⟩,⟨(R u98 Z2579 98),Z6072,(R u98 Z2579 98),(R u98 Z2579 98)⟩,⟨Z3273,(R (R Z6968 u21 21) u85 85),Z3273,Z3273⟩⟩,⟨⟨Z985,(R (R Z4821 u8 8) u72 72),Z985,Z985⟩,⟨Z1646,(R Z5412 u120 120),Z1646,Z1646⟩,⟨(R Z2748 u85 85),Z6356,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3489,Z7116,Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38685 ok38685)
