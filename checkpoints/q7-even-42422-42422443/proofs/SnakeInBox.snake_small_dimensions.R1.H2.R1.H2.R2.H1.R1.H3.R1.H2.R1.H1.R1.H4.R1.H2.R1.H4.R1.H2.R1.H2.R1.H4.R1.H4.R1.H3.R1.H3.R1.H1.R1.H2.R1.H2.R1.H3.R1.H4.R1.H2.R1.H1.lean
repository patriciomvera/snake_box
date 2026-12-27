import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s18100 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8456503350) (lf 155653) (lf 155653)) (node (lf 62125695688745) (lf 7674701296663068655630) (lf 62125695688745) (lf 62125695688745)) (lf 132506789404901) (lf 131950321729580)) (node (node (lf 1140973581) (lf 1117018059967332448) (lf 1140973581) (lf 1140973581)) (node (lf 34638710399003) (lf 6493974572352735019030) (lf 34638710399003) (lf 34638710399003)) (lf 132507057660081) (lf 102263507877946)) (node (node (lf 4093911067) (lf 127558583386138) (lf 4093911067) (lf 4093911067)) (node (lf 1630279) (lf 13288128538) (lf 1630279) (lf 1630279)) (lf 3195139) (lf 126450682740780)) (node (node (lf 7046766631) (lf 82472767504396) (lf 7046766631) (lf 7046766631)) (node (lf 1777753) (lf 107763951239216) (lf 1777753) (lf 1777753)) (lf 3211609) (lf 1080959575597432878))) (node (node (node (lf 106501) (lf 102260353368122) (lf 106501) (lf 106501)) (node (lf 3959873587) (lf 828743699054936084) (lf 3959873587) (lf 3959873587)) (lf 909421) (lf 1080959577006932014)) (node (node (lf 14026940557) (lf 1080990362728530022) (lf 14026940557) (lf 14026940557)) (node (lf 68723570860085) (lf 96767089967126) (lf 68723570860085) (lf 68723570860085)) (lf 1859763) (lf 136348368306272)) (node (node (lf 4228128783) (lf 1022420480646676518) (lf 4228128783) (lf 4228128783)) (node (lf 7047094345) (lf 7969822190140798730272) (lf 7047094345) (lf 7047094345)) (lf 3326229) (lf 136347495530540)) (node (node (lf 15637881001) (lf 6125057699778824273932) (lf 15637881001) (lf 15637881001)) (node (lf 193520556703776) (lf 114361826410556) (lf 193520556703776) (lf 193520556703776)) (lf 3457383) (lf 1026919677798301748))) (node (node (node (lf 79791760605869320014184452) (lf 9150620990736868098106) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 99517816152213) (lf 6789149498030877360148) (lf 99517816152213) (lf 99517816152213)) (lf 8389533805) (lf 98964368424965)) (node (node (lf 5838675991) (lf 1022431474018287628) (lf 5838675991) (lf 5838675991)) (node (lf 8523341883) (lf 828750296124751898) (lf 8523341883) (lf 8523341883)) (lf 7986798647) (lf 126452763689062)) (node (node (lf 11476967587) (lf 1022435875286089788) (lf 11476967587) (lf 11476967587)) (node (lf 12249124497688531337228) (lf 6936723459416915230756) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 3522861) (lf 1080990361923141676)) (node (node (lf 33538393350157) (lf 7305757406889440149516) (lf 33538393350157) (lf 33538393350157)) (lf 1062977070778040484) (lf 3187075) (lf 1116991671688233012))) (node (node (node (lf 9597722763) (lf 131949851967564) (lf 9597722763) (lf 9597722763)) (node (lf 1515577) (lf 103364025614356) (lf 1515577) (lf 1515577)) (lf 7449927727) (lf 131950455947318)) (node (node (lf 5972959257) (lf 1022435872601735188) (lf 5972959257) (lf 5972959257)) (node (lf 12416589985) (lf 846777889042399258) (lf 12416589985) (lf 12416589985)) (lf 1121531562716496056) (lf 1026916379263352876)) (node (node (lf 30239724216359) (lf 5903624713299868942348) (lf 30239724216359) (lf 30239724216359)) (node (lf 12396716473473078722576) (lf 7010591501604692099110) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 3473723) (lf 1080959575597170734)) (node (node (lf 97318524510351) (lf 7305586271203111387150) (lf 97318524510351) (lf 97318524510351)) (lf 9076843046387410583718) (lf 95666437472263) (lf 1080966172666970166)))) (node (node (node (node (lf 1138821) (lf 125352647884854) (lf 1138821) (lf 1138821)) (node (lf 11216124826914795094032) (lf 114358739402766) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 136904835915945) (lf 8926511148)) (node (node (lf 2214731789) (lf 126452293746784) (lf 2214731789) (lf 2214731789)) (node (lf 94905178124557991190806554) (lf 7969714098252183502870) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 8892402629997261095088) (lf 125353251864652)) (node (node (lf 2214764557) (lf 1022420480244023328) (lf 2214764557) (lf 2214764557)) (node (lf 15503794375) (lf 6125057710773940551712) (lf 15503794375) (lf 15503794375)) (lf 3383707) (lf 8456159276)) (node (node (lf 3825606697) (lf 846753699786342412) (lf 3825606697) (lf 3825606697)) (node (lf 66526426882073) (lf 127555160834096) (lf 66526426882073) (lf 66526426882073)) (lf 3342681) (lf 95665968119854))) (node (node (node (lf 1155205) (lf 1116994970222952506) (lf 1155205) (lf 1155205)) (node (lf 12550824099) (lf 9932324884) (lf 12550824099) (lf 12550824099)) (lf 909355) (lf 95666572345390)) (node (node (lf 1543675923) (lf 126452293927014) (lf 1543675923) (lf 1543675923)) (node (lf 4094074925) (lf 103364159832086) (lf 4094074925) (lf 4094074925)) (lf 8121131061) (lf 8926494816)) (node (node (lf 4228046863) (lf 15235072038) (lf 4228046863) (lf 4228046863)) (node (lf 14564270279) (lf 7674701306558673305632) (lf 14564270279) (lf 14564270279)) (lf 3391773) (lf 126450683002924)) (node (node (lf 3959791659) (lf 7010510422517748121612) (lf 3959791659) (lf 3959791659)) (node (lf 1892579) (lf 114361960628286) (lf 1892579) (lf 1892579)) (lf 3285391) (lf 837768491838160948))) (node (node (node (lf 1187973) (lf 1080966173472718906) (lf 1187973) (lf 1187973)) (node (lf 846777897163571364) (lf 6936768486617095995412) (lf 846777897163571364) (lf 846777897163571364)) (lf 7315693645) (lf 98964502642695)) (node (node (lf 83573018345606) (lf 1022407284896333838) (lf 83573018345606) (lf 83573018345606)) (node (lf 8523341871) (lf 972865486348091418) (lf 8523341871) (lf 8523341871)) (lf 2039929) (lf 131950321827952)) (node (node (lf 8338730055520019054755) (lf 15235268670) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1712271) (lf 6936768495413189017636) (lf 1712271) (lf 1712271)) (lf 3309873) (lf 131949717749804)) (node (node (lf 90673421238057828838834188) (lf 7969849200743446724620) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1892455) (lf 3416479) (lf 8855464075059188760628))) (node (node (node (lf 5167751181) (lf 131948912312406) (lf 5167751181) (lf 5167751181)) (node (lf 66524279136297) (lf 7305793440084505690132) (lf 66524279136297) (lf 66524279136297)) (lf 16175194287) (lf 8926494774)) (node (node (lf 12416393367) (lf 1022420479572934678) (lf 12416393367) (lf 12416393367)) (node (lf 104465954111648) (lf 855787287454646298) (lf 104465954111648) (lf 104465954111648)) (lf 1007675) (lf 837768490630152236)) (node (node (lf 56628540203047) (lf 6789068428839538032652) (lf 56628540203047) (lf 56628540203047)) (node (lf 5839151171) (lf 103365233573926) (lf 5839151171) (lf 5839151171)) (lf 3547567) (lf 837765193303277614)) (node (node (lf 131403519221903) (lf 747675606019424270) (lf 131403519221903) (lf 131403519221903)) (lf 66527500755045) (lf 98964972404780) (lf 131948912148534)))) (node (node (node (node (lf 1204363) (lf 126452159529014) (lf 1204363) (lf 1204363)) (node (lf 16174686383) (lf 6051207677487115059220) (lf 16174686383) (lf 16174686383)) (lf 136905372803273) (lf 95666437537838)) (node (node (lf 5436088337) (lf 136347764326496) (lf 5436088337) (lf 5436088337)) (node (lf 855787295844221098) (lf 6936714444521079078934) (lf 855787295844221098) (lf 855787295844221098)) (lf 974965) (lf 8322121733)) (node (node (lf 1279055281669750804) (lf 1022408385884373028) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 4899528773) (lf 90170691190816) (lf 4899528773) (lf 4899528773)) (lf 3260681) (lf 1035930175722176556)) (node (node (lf 11879653543) (lf 9395453964) (lf 11879653543) (lf 11879653543)) (node (lf 12691900407449987383320) (lf 108863999754296) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3473761) (lf 9150620984139798331438))) (node (node (node (lf 122887) (lf 1035930175722405946) (lf 122887) (lf 122887)) (node (lf 33538930286613) (lf 6936696429023057936404) (lf 33538930286613) (lf 33538930286613)) (lf 1941731) (lf 98964972601396)) (node (node (lf 12013723795) (lf 1022398488668962828) (lf 12013723795) (lf 12013723795)) (node (lf 12685107381) (lf 7674728322658879438870) (lf 12685107381) (lf 12685107381)) (lf 2023543) (lf 1117018059967332357)) (node (node (lf 270361) (lf 1022420481854636088) (lf 270361) (lf 270361)) (node (lf 14564335817) (lf 7969876233336327274528) (lf 14564335817) (lf 14564335817)) (lf 3522847) (lf 131948912312364)) (node (node (lf 3959775243) (lf 7010555458514021908492) (lf 3959775243) (lf 3959775243)) (node (lf 57731139018789) (lf 118760409858116) (lf 57731139018789) (lf 57731139018789)) (lf 3457393) (lf 837768495193604148))) (node (node (node (lf 1253521) (lf 8456421452) (lf 1253521) (lf 1253521)) (node (lf 846777897163456660) (lf 7010591491709087449108) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315497005) (lf 8926183478)) (node (node (lf 1677910037) (lf 1022399588717477908) (lf 1677910037) (lf 1677910037)) (node (lf 12819341489) (lf 846767993437601818) (lf 12819341489) (lf 12819341489)) (lf 13872496543863466164280) (lf 136348502573176)) (node (node (lf 88255274378863047984037892) (lf 1044959922079203408) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130855843971214) (lf 7674692301558441803812) (lf 130855843971214) (lf 130855843971214)) (lf 3424567) (lf 810743594062610478)) (node (node (lf 26941189316623) (lf 114358605185036) (lf 26941189316623) (lf 26941189316623)) (lf 108203214782563297027211302) (lf 3539325) (lf 9150666023434607001652))) (node (node (node (lf 1171471) (lf 126452159529046) (lf 1171471) (lf 1171471)) (node (lf 11511308765289616048152) (lf 127553281785876) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 1974385) (lf 9060728886)) (node (node (lf 14563877013) (lf 124805575901210) (lf 14563877013) (lf 14563877013)) (node (lf 13356277955) (lf 882809985133166618) (lf 13356277955) (lf 13356277955)) (lf 1711436586065690684) (lf 1080962874132037676)) (node (node (lf 8486285992611741450374) (lf 8559955859918876213260) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564237461) (lf 118758396592166) (lf 14564237461) (lf 14564237461)) (lf 3260743) (lf 8486340039101441851438)) (node (node (lf 7010555477762724118670) (lf 9529671694) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 62129454243881) (lf 5100634117) (lf 125351037157430)))) (node (node (node (node (lf 1597587) (lf 131949851967542) (lf 1597587) (lf 1597587)) (node (lf 1080961229026295952) (lf 82473304375316) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 8855486620552901755048) (lf 95663954444293)) (node (node (lf 11879456911) (lf 1080989263351119972) (lf 11879456911) (lf 11879456911)) (node (lf 104466155454634) (lf 7305658333195195957270) (lf 104466155454634) (lf 104466155454634)) (lf 679987) (lf 8926511190)) (node (node (lf 2214813711) (lf 1022421580024102948) (lf 2214813711) (lf 2214813711)) (node (lf 5436416069) (lf 7674638256163890004000) (lf 5436416069) (lf 5436416069)) (lf 3178773) (lf 5771984940)) (node (node (lf 12416524453) (lf 6936696424625011425292) (lf 12416524453) (lf 12416524453)) (node (lf 53332287299617) (lf 8560145037491505184828) (lf 53332287299617) (lf 53332287299617)) (lf 3424613) (lf 1080959576402952238))) (node (node (node (lf 1171591) (lf 102263037886522) (lf 1171591) (lf 1171591)) (node (lf 93091568025196665124454420) (lf 6125057704176870785044) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1859755) (lf 1035926879268028468)) (node (node (lf 10182836929063844724740) (lf 1022407284762116108) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4228341815) (lf 114359276273686) (lf 4228341815) (lf 4228341815)) (lf 8523800679) (lf 125353252077668)) (node (node (lf 6509830161) (lf 15235219512) (lf 6509830161) (lf 6509830161)) (node (lf 44535388872717) (lf 114359947362336) (lf 44535388872717) (lf 44535388872717)) (lf 3375405) (lf 1035953265466703916)) (node (node (lf 12550758563) (lf 7010591487311040937996) (lf 12550758563) (lf 12550758563)) (node (lf 130307766132933) (lf 118761215164496) (lf 130307766132933) (lf 130307766132933)) (lf 3375481) (lf 98964368703540))) (node (node (node (lf 1646745) (lf 125352782102604) (lf 1646745) (lf 1646745)) (node (lf 34638307581975) (lf 7010609506107596963860) (lf 34638307581975) (lf 34638307581975)) (lf 7584211047) (lf 126452763508790)) (node (node (lf 2214797333) (lf 1022418280415428628) (lf 2214797333) (lf 2214797333)) (node (lf 12819243169) (lf 846773490995822618) (lf 12819243169) (lf 12819243169)) (lf 136904835801273) (lf 810743593928343596)) (node (node (lf 8412526037914533249156) (lf 15571116136) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 53331750395921) (lf 6789194543922755797030) (lf 53331750395921) (lf 53331750395921)) (lf 3277113) (lf 95662612332590)) (node (node (lf 91277957943850287122169870) (lf 6124985643284297842702) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 135805189808295) (lf 3441023) (lf 102259682132022))) (node (node (node (lf 11745239183) (lf 136347764326486) (lf 11745239183) (lf 11745239183)) (node (lf 16711622825) (lf 936831191234068502) (lf 16711622825) (lf 16711622825)) (lf 13577312605488510795824) (lf 1026922978548154426)) (node (node (lf 7969822190145161576596) (lf 124807320944666) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11953832472922519257092) (lf 1044939574134423578) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1720444884832141374) (lf 5100716076)) (node (node (lf 1384489) (lf 6493929530858903093260) (lf 1384489) (lf 1384489)) (node (lf 12618104419557713788998) (lf 101166881374256) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3490125) (lf 837765196658720814)) (node (node (lf 8781505959783715618958) (lf 6936768483318561112078) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 62129454227529) (lf 125351036813317) (lf 125351037239350))))) (node (node (node (node (node (lf 548869) (lf 1035953265466703926) (lf 548869) (lf 548869)) (node (lf 62125695688721) (lf 7969849201842958352398) (lf 62125695688721) (lf 62125695688721)) (lf 136904835916005) (lf 136348368306220)) (node (node (lf 2214731791) (lf 125352782102624) (lf 2214731791) (lf 2214731791)) (node (lf 94905178124558541550665770) (lf 6789122477532624715798) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 132506789224625) (lf 102263507894330)) (node (node (lf 1812111373) (lf 1859610) (lf 1812111373) (lf 1812111373)) (node (lf 56630687899719) (lf 13959299098) (lf 56630687899719) (lf 56630687899719)) (lf 3293443) (lf 131948911968300)) (node (node (lf 3288670245) (lf 720652908340920332) (lf 3288670245) (lf 3288670245)) (node (lf 53332287348809) (lf 108863462883376) (lf 53332287348809) (lf 53332287348809)) (lf 3227993) (lf 95665833820206))) (node (node (node (lf 172037) (lf 1026922976333365306) (lf 172037) (lf 172037)) (node (lf 12550840499) (lf 846758097832853524) (lf 12550840499) (lf 12550840499)) (lf 893003) (lf 95665833492485)) (node (node (lf 11879587985) (lf 1080990362862747750) (lf 11879587985) (lf 11879587985)) (node (lf 4094124077) (lf 7969822184643240591382) (lf 4094124077) (lf 4094124077)) (lf 16510632114) (lf 136347495694343)) (node (node (lf 1812127759) (lf 1022421580158320678) (lf 1812127759) (lf 1812127759)) (node (lf 7047159881) (lf 101165807632416) (lf 7047159881) (lf 7047159881)) (lf 3162391) (lf 8322121772)) (node (node (lf 8560118009301034123428) (lf 6936714439023520940044) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 827491) (lf 118759872987196) (lf 827491) (lf 827491)) (lf 3539303) (lf 1080962874132054068))) (node (node (node (lf 1106053) (lf 1035930177198932026) (lf 1106053) (lf 1106053)) (node (lf 103916265447573) (lf 7010510426915794632724) (lf 103916265447573) (lf 103916265447573)) (lf 7584194637) (lf 98964972994612)) (node (node (lf 5838659603) (lf 1022435872064864268) (lf 5838659603) (lf 5838659603)) (node (lf 4228309039) (lf 846764694902669338) (lf 4228309039) (lf 4228309039)) (lf 7986667575) (lf 126452763705446)) (node (node (lf 12013838499) (lf 1044959920737026108) (lf 12013838499) (lf 12013838499)) (node (lf 1712327) (lf 7010510435711887654948) (lf 1712327) (lf 1712327)) (lf 3440943) (lf 126452159529004)) (node (node (lf 33538124849165) (lf 7969840193544191967244) (lf 33538124849165) (lf 33538124849165)) (lf 8707908163813707907236) (lf 3219847) (lf 98964368785460))) (node (node (node (lf 11476770955) (lf 136347764326476) (lf 11476770955) (lf 11476770955)) (node (lf 31339772813353) (lf 7674701299961603538964) (lf 31339772813353) (lf 31339772813353)) (lf 8523735087) (lf 136347495350277)) (node (node (lf 5973155865) (lf 1044959918052671508) (lf 5973155865) (lf 5973155865)) (node (lf 104466222612656) (lf 855785088431357978) (lf 104466222612656) (lf 104466222612656)) (lf 136904768684216) (lf 1080959575597105196)) (node (node (lf 56628003282983) (lf 6051198665889813790732) (lf 56628003282983) (lf 56628003282983)) (node (lf 16174948553) (lf 8560118003799113007142) (lf 16174948553) (lf 16174948553)) (lf 3506491) (lf 1116988373153005614)) (node (node (lf 105015240155303) (lf 7674521152677973508110) (lf 105015240155303) (lf 105015240155303)) (lf 9076870067985174806694) (lf 131950321729543) (lf 102262903357494)))) (node (node (node (node (lf 1204357) (lf 125352782102582) (lf 1204357) (lf 1204357)) (node (lf 11216124826914660876304) (lf 118756785979406) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 136905372803301) (lf 9060728876)) (node (node (lf 3288473613) (lf 1117024657037197408) (lf 3288473613) (lf 3288473613)) (node (lf 105016045559987) (lf 87970996813846) (lf 105016045559987) (lf 105016045559987)) (lf 1085498367919390896) (lf 126452763508812)) (node (node (lf 4093911061) (lf 1022421579755667488) (lf 4093911061) (lf 4093911061)) (node (lf 15503777987) (lf 6493992592248802672672) (lf 15503777987) (lf 15503777987)) (lf 3178761) (lf 102259682132012)) (node (node (lf 7046832169) (lf 855760899175301132) (lf 7046832169) (lf 7046832169)) (node (lf 12691792317210438467608) (lf 7674692312553558081592) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3318163) (lf 8855464071760653877294))) (node (node (node (lf 1220741) (lf 102262903504954) (lf 1220741) (lf 1220741)) (node (lf 12550824083) (lf 6125039689778361270292) (lf 12550824083) (lf 12550824083)) (lf 614443) (lf 98959670804485)) (node (node (lf 1812127763) (lf 1117024657305698416) (lf 1812127763) (lf 1812127763)) (node (lf 68723570810925) (lf 7674701301061115166742) (lf 68723570810925) (lf 68723570810925)) (lf 8389566565) (lf 8926511200)) (node (node (lf 1288063580436119574) (lf 1022420481317765168) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 15638012103) (lf 7969849211738563002400) (lf 15638012103) (lf 15638012103)) (lf 3490077) (lf 8322203692)) (node (node (lf 3959808043) (lf 7231871351402665394188) (lf 3959808043) (lf 3959808043)) (node (lf 1859779) (lf 118760007204926) (lf 1859779) (lf 1859779)) (lf 3375473) (lf 8486340042399976734772))) (node (node (node (lf 1253509) (lf 1080966173606936634) (lf 1253509) (lf 1253509)) (node (lf 846777897163571348) (lf 7010555462912068419604) (lf 846777897163571348) (lf 846777897163571348)) (lf 7315693613) (lf 98965107228724)) (node (node (lf 10201784454) (lf 1022420479036063758) (lf 10201784454) (lf 10201784454)) (node (lf 12819325103) (lf 10737680410) (lf 12819325103) (lf 12819325103)) (lf 66528305946681) (lf 131950321844336)) (node (node (lf 1351717) (lf 15235317828) (lf 1351717) (lf 1351717)) (node (lf 1958087) (lf 96768029491236) (lf 1958087) (lf 1958087)) (lf 3424565) (lf 131949851967532)) (node (node (lf 90673421238059478307602444) (lf 104463000387596) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 57731273252903) (lf 3441021) (lf 1026919679543509044))) (node (node (node (lf 79174300680324) (lf 136347495694422) (lf 79174300680324) (lf 79174300680324)) (node (lf 66524279136281) (lf 8560172037099036901396) (lf 66524279136281) (lf 66524279136281)) (lf 1958119) (lf 8456159237)) (node (node (lf 14563877015) (lf 1022421579084578838) (lf 14563877015) (lf 14563877015)) (node (lf 103366442483872) (lf 891816085010481178) (lf 103366442483872) (lf 103366442483872)) (lf 1711436586065756268) (lf 98961818288172)) (node (node (lf 88859811084653856798556166) (lf 6936642381429482881036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5839151123) (lf 7231979452087373643814) (lf 5839151123) (lf 5839151123)) (lf 3342661) (lf 837765193974366254)) (node (node (lf 105015105904783) (lf 855761998686928910) (lf 105015105904783) (lf 105015105904783)) (lf 57731273498697) (lf 3624239109) (lf 8322121782)))) (node (node (node (node (lf 1335435) (lf 126452293746742) (lf 1335435) (lf 1335435)) (node (lf 132503030849681) (lf 6124994653782087483412) (lf 132503030849681) (lf 132503030849681)) (lf 136905372803241) (lf 837765197128482862)) (node (node (lf 5436219409) (lf 136347898544224) (lf 5436219409) (lf 5436219409)) (node (lf 104466222637234) (lf 90170020102166) (lf 104466222637234) (lf 104466222637234)) (lf 958547) (lf 8926494796)) (node (node (lf 1279055281669750796) (lf 1022413883442593828) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 5436416071) (lf 6936723457217891975200) (lf 5436416071) (lf 5436416071)) (lf 3293449) (lf 1080966172666970156)) (node (node (lf 12416524455) (lf 6051252709085342334988) (lf 12416524455) (lf 12416524455)) (node (lf 16711885001) (lf 114361557975096) (lf 16711885001) (lf 16711885001)) (lf 3490145) (lf 1035923580129165358))) (node (node (node (lf 188423) (lf 1035930175722487866) (lf 188423) (lf 188423)) (node (lf 31339638464533) (lf 7010483405318030360596) (lf 31339638464533) (lf 31339638464533)) (lf 1941675) (lf 98962489376773)) (node (node (lf 97866602414227) (lf 1022399588180606988) (lf 97866602414227) (lf 97866602414227)) (node (lf 12685099188) (lf 107762206408726) (lf 12685099188) (lf 12685099188)) (lf 8523817079) (lf 1117018059967332359)) (node (node (lf 270353) (lf 1022421581366280248) (lf 270353) (lf 270353)) (node (lf 15638077641) (lf 107762877497376) (lf 15638077641) (lf 15638077641)) (lf 3178789) (lf 136347495694380)) (node (node (lf 11745452195) (lf 7674638245168773726220) (lf 11745452195) (lf 11745452195)) (node (lf 107598678076773038304280644) (lf 114362497499206) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3482023) (lf 98961818484788))) (node (node (node (lf 1384593) (lf 126450683084876) (lf 1384593) (lf 1384593)) (node (lf 34638441930791) (lf 7674674278363839266836) (lf 34638441930791) (lf 34638441930791)) (lf 16175177957) (lf 6442893317)) (node (node (lf 2214797335) (lf 124804502077460) (lf 2214797335) (lf 2214797335)) (node (lf 12819341473) (lf 855775192826560538) (lf 12819341473) (lf 12819341473)) (lf 13872496543863466033208) (lf 8456732677)) (node (node (lf 125906229469349) (lf 15235416144) (lf 125906229469349) (lf 125906229469349)) (node (lf 1712209) (lf 103365099356196) (lf 1712209) (lf 1712209)) (lf 3473719) (lf 810743598760230958)) (node (node (lf 34637904994319) (lf 118756651761676) (lf 34637904994319) (lf 34637904994319)) (lf 135805324288199) (lf 3359103) (lf 1080962874937835572))) (node (node (node (lf 3154255887) (lf 1117024657037197398) (lf 3154255887) (lf 3154255887)) (node (lf 16711622837) (lf 720658405899059222) (lf 16711622837) (lf 16711622837)) (lf 62129454063665) (lf 102259682131973)) (node (node (lf 12416458905) (lf 124805710135322) (lf 12416458905) (lf 12416458905)) (node (lf 124258103099587) (lf 891817184522125338) (lf 124258103099587) (lf 124258103099587)) (lf 14020088513050675347516) (lf 98964368425004)) (node (node (lf 1035920284480454790) (lf 81373255860236) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1613973) (lf 127554489745446) (lf 1613973) (lf 1613973)) (lf 3342663) (lf 8855274920576303972398)) (node (node (lf 8781505959783715651750) (lf 87970459942926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 66527500755017) (lf 8926101548) (lf 126450683002934)))) (node (node (node (node (lf 1597603) (lf 136347764326454) (lf 1597603) (lf 1597603)) (node (lf 1466419) (lf 720657306387431444) (lf 1466419) (lf 1466419)) (lf 9150634525732254580904) (lf 95666437881902)) (node (node (lf 14026940559) (lf 1117018060370149476) (lf 14026940559) (lf 14026940559)) (node (lf 1548349) (lf 91269531746326) (lf 1548349) (lf 1548349)) (lf 111830139851395718072385586) (lf 125351037239301)) (node (node (lf 4228128795) (lf 1022424878559035428) (lf 4228128795) (lf 4228128795)) (node (lf 5973286981) (lf 8560081971703559094304) (lf 5973286981) (lf 5973286981)) (lf 3195157) (lf 125351037075500)) (node (node (lf 15637749925) (lf 7010483400919983849484) (lf 15637749925) (lf 15637749925)) (node (lf 193520556769360) (lf 104466221613116) (lf 193520556769360) (lf 193520556769360)) (lf 3457381) (lf 1080959576537169966))) (node (node (node (lf 1237127) (lf 8486529196882861523002) (lf 1237127) (lf 1237127)) (node (lf 103916265447603) (lf 6493992585651732906004) (lf 103916265447603) (lf 103916265447603)) (lf 130857723248810) (lf 1080962874132037637)) (node (node (lf 12147925139) (lf 1022418279878557708) (lf 12147925139) (lf 12147925139)) (node (lf 69823216705591) (lf 118757322850326) (lf 69823216705591) (lf 69823216705591)) (lf 8523800663) (lf 125353386295396)) (node (node (lf 10805772432) (lf 1022421581634715708) (lf 10805772432) (lf 10805772432)) (node (lf 12248998395249496195084) (lf 118757993938976) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 3440941) (lf 1117018059967332396)) (node (node (lf 12550758539) (lf 7969822179145682452492) (lf 12550758539) (lf 12550758539)) (node (lf 130307766132901) (lf 127557308317776) (lf 130307766132901) (lf 130307766132901)) (lf 3408249) (lf 98964502921268))) (node (node (node (lf 1646761) (lf 126452159529036) (lf 1646761) (lf 1646761)) (node (lf 93696104730989123407855654) (lf 7305757411287486660628) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 8523751535) (lf 131948911968261)) (node (node (lf 3825410069) (lf 1022420479438716948) (lf 3825410069) (lf 3825410069)) (node (lf 12685090993) (lf 855780690384781338) (lf 12685090993) (lf 12685090993)) (lf 136905708339416) (lf 837765192095219756)) (node (node (lf 1026919682161262724) (lf 6493893502061884063756) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 62128917192777) (lf 7010555472807673069606) (lf 62128917192777) (lf 62128917192777)) (lf 3309881) (lf 95663283421230)) (node (node (lf 91277957943850287122137102) (lf 5903633721598635327502) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 9076870068535266394310) (lf 3473791) (lf 102261024309302))) (node (node (node (lf 11745222795) (lf 8456732758) (lf 11745222795) (lf 11745222795)) (node (lf 16711622809) (lf 972859988789903382) (lf 16711622809) (lf 16711622809)) (lf 132507192074417) (lf 1035930177802911802)) (node (node (lf 483355) (lf 124807857881114) (lf 483355) (lf 483355)) (node (lf 15369543875) (lf 12751192090) (lf 15369543875) (lf 15369543875)) (lf 1720444884832075838) (lf 5771804716)) (node (node (lf 2751782949) (lf 6936651388628737638412) (lf 2751782949) (lf 2751782949)) (node (lf 12618104419557713788950) (lf 7010609521500759752752) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3244369) (lf 95663283601454)) (node (node (lf 8781505959233624260750) (lf 96766553096206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 66527500738633) (lf 125353251864620) (lf 131948912312374))))) (node (node (node (node (node (lf 548883) (lf 1080989262411497526) (lf 548883) (lf 548883)) (node (lf 11215841098488869093392) (lf 104463134605326) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 136905372803303) (lf 8321859589)) (node (node (lf 3288473615) (lf 1080990361923141728) (lf 3288473615) (lf 3288473615)) (node (lf 94905178124558541550665754) (lf 7010483406417541988374) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1085498367919587536) (lf 102263642112058)) (node (node (lf 4093861909) (lf 1022407286104293408) (lf 4093861909) (lf 4093861909)) (node (lf 56630687883331) (lf 14496235546) (lf 56630687883331) (lf 56630687883331)) (lf 3416479) (lf 136347495350316)) (node (node (lf 3825541157) (lf 792710503452590092) (lf 3825541157) (lf 3825541157)) (node (lf 66526963769431) (lf 114361021104176) (lf 66526963769431) (lf 66526963769431)) (lf 3277145) (lf 1080959575597514798))) (node (node (node (lf 303109) (lf 1035930175722324026) (lf 303109) (lf 303109)) (node (lf 12148170915) (lf 855765297221812244) (lf 12148170915) (lf 12148170915)) (lf 892971) (lf 95666438111278)) (node (node (lf 14027071633) (lf 1117019159747559526) (lf 14027071633) (lf 14027071633)) (node (lf 68723570860077) (lf 101165136543766) (lf 68723570860077) (lf 68723570860077)) (lf 8389599349) (lf 136348502524000)) (node (node (lf 4228079639) (lf 1022425978204897318) (lf 4228079639) (lf 4228079639)) (node (lf 13490512069) (lf 7010609512704666730528) (lf 13490512069) (lf 13490512069)) (lf 3211543) (lf 8456339500)) (node (node (lf 1400875) (lf 7231862344203410636812) (lf 1400875) (lf 1400875)) (node (lf 843875) (lf 127555966140476) (lf 843875) (lf 843875)) (lf 3309929) (lf 98964368441396))) (node (node (node (lf 1187975) (lf 1035930177333149754) (lf 1187975) (lf 1187975)) (node (lf 101716973625493) (lf 7231871355800711905300) (lf 101716973625493) (lf 101716973625493)) (lf 7584194605) (lf 98964502642693)) (node (node (lf 5838921751) (lf 15234859020) (lf 5838921751) (lf 5838921751)) (node (lf 69823216672815) (lf 855771894291628058) (lf 69823216672815) (lf 69823216672815)) (lf 16712130791) (lf 126452897923174)) (node (node (lf 11476983971) (lf 15235252284) (lf 11476983971) (lf 11476983971)) (node (lf 16040730823) (lf 91270471270436) (lf 16040730823) (lf 16040730823)) (lf 3457327) (lf 126452293746732)) (node (node (lf 90671650296583557193433100) (lf 103363488743436) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 1044961022799544484) (lf 3375485) (lf 98964503003188))) (node (node (node (lf 11476787339) (lf 136347898544204) (lf 11476787339) (lf 11476787339)) (node (lf 31339772813337) (lf 7969849205141493235732) (lf 31339772813337) (lf 31339772813337)) (lf 16175194343) (lf 136347495350279)) (node (node (lf 10268893333) (lf 15234924564) (lf 10268893333) (lf 10268893333)) (node (lf 104466222612640) (lf 972878680487821338) (lf 104466222612640) (lf 104466222612640)) (lf 1024123) (lf 95665833492524)) (node (node (lf 30239724199971) (lf 6124985642184786214924) (lf 30239724199971) (lf 30239724199971)) (node (lf 16174948497) (lf 101166210285606) (lf 16174948497) (lf 16174948497)) (lf 3522875) (lf 95665833558062)) (node (node (lf 97318524477583) (lf 7969669057857863204878) (lf 97318524477583) (lf 97318524477583)) (lf 1908841) (lf 95666437472300) (lf 102263037575222)))) (node (node (node (node (lf 1335429) (lf 1080990361923141686) (lf 1335429) (lf 1335429)) (node (lf 132503030849705) (lf 127552879132686) (lf 132503030849705) (lf 132503030849705)) (lf 136904835899593) (lf 810743593928343557)) (node (node (lf 5435957261) (lf 131949717749856) (lf 5435957261) (lf 5435957261)) (node (lf 105016045559979) (lf 6125057705276382412822) (lf 105016045559979) (lf 105016045559979)) (lf 1085498367650955440) (lf 131950321729612)) (node (node (lf 4093911053) (lf 1022431475360464928) (lf 4093911053) (lf 4093911053)) (node (lf 1035937878814244998) (lf 6789140497428692369440) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 3211529) (lf 102261024309292)) (node (node (lf 7046897705) (lf 891789696731136012) (lf 7046897705) (lf 7046897705)) (node (lf 12691900403601495359512) (lf 103366441533496) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3375457) (lf 1026916381008625710))) (node (node (node (lf 1351813) (lf 102263037722682) (lf 1351813) (lf 1351813)) (node (lf 1482805) (lf 6493974571253223391252) (lf 1482805) (lf 1482805)) (lf 109412288176133264657432618) (lf 98964972421172)) (node (node (lf 10134659219) (lf 1117024657439916144) (lf 10134659219) (lf 10134659219)) (node (lf 8389107765) (lf 7969849206241004863510) (lf 8389107765) (lf 8389107765)) (lf 8389566517) (lf 1035953267547095140)) (node (node (lf 1288063580436086798) (lf 11811971120) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 14027399365) (lf 104464342564896) (lf 14027399365) (lf 14027399365)) (lf 3408159) (lf 8456421420)) (node (node (lf 3154468875) (lf 7969741114352389636108) (lf 3154468875) (lf 3154468875)) (node (lf 1859747) (lf 7969885260326791331908) (lf 1859747) (lf 1859747)) (lf 3408241) (lf 8855274923874838855732))) (node (node (node (lf 1384581) (lf 102263038115898) (lf 1384581) (lf 1384581)) (node (lf 828761849185206420) (lf 96766955749396) (lf 828761849185206420) (lf 828761849185206420)) (lf 8389501005) (lf 102263507337270)) (node (node (lf 10134634630) (lf 1022431474152505358) (lf 10134634630) (lf 10134634630)) (node (lf 12819316910) (lf 846766893925957658) (lf 12819316910) (lf 12819316910)) (lf 66527500640313) (lf 131950456062064)) (node (node (lf 55528894341157) (lf 1044959921408114758) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630351) (lf 7674674287159932289060) (lf 1630351) (lf 1630351)) (lf 3473717) (lf 136347898544172)) (node (node (lf 1433647) (lf 108861046964236) (lf 1433647) (lf 1433647)) (lf 108203214782563847118798918) (lf 3473789) (lf 1035926878664048692))) (node (node (node (lf 9463480452) (lf 8456503382) (lf 9463480452) (lf 9463480452)) (node (lf 11511025036863824265240) (lf 114359142055956) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 16040911023) (lf 8926511158)) (node (node (lf 10805780629) (lf 15234940950) (lf 10805780629) (lf 10805780629)) (node (lf 1597507) (lf 972880879511109658) (lf 1597507) (lf 1597507)) (lf 14020088513050675347516) (lf 98962489376812)) (node (node (lf 127005338443943) (lf 7010429357724455305228) (lf 127005338443943) (lf 127005338443943)) (node (lf 1777861) (lf 104464745218086) (lf 1777861) (lf 1777861)) (lf 3162439) (lf 837765194645454894)) (node (node (lf 105015105872015) (lf 936826793187557390) (lf 105015105872015) (lf 105015105872015)) (lf 66528037642343) (lf 8925921324) (lf 8456339510)))) (node (node (node (node (lf 1597579) (lf 1117024657037197366) (lf 1597579) (lf 1597579)) (node (lf 16174686377) (lf 6936651393026784149524) (lf 16174686377) (lf 16174686377)) (lf 9150666052579048063176) (lf 95666437718062)) (node (node (lf 9731956877) (lf 8456732768) (lf 9731956877) (lf 9731956877)) (node (lf 104466222637226) (lf 6494001593950499291158) (lf 104466222637226) (lf 104466222637226)) (lf 958515) (lf 8926265430)) (node (node (lf 1279055281669701644) (lf 1022418281489170468) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 5973286983) (lf 91270202834976) (lf 5973286983) (lf 5973286983)) (lf 3326217) (lf 102262903357484)) (node (node (lf 15637749927) (lf 6493974566855176880140) (lf 15637749927) (lf 15637749927)) (node (lf 16711884953) (lf 127555697705016) (lf 16711884953) (lf 16711884953)) (lf 3514795) (lf 1035923580263383086))) (node (node (node (lf 319495) (lf 1116994970223116346) (lf 319495) (lf 319495)) (node (lf 33538661720085) (lf 7969714097152671875092) (lf 33538661720085) (lf 33538661720085)) (lf 1958115) (lf 1026919677798285317)) (node (node (lf 1220629) (lf 124803965206540) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 7674737329858134196246) (lf 1564735) (lf 1564735)) (lf 8121147495) (lf 125352647884805)) (node (node (lf 794657) (lf 1022435875017654328) (lf 794657) (lf 794657)) (node (lf 15638143177) (lf 108862389141536) (lf 15638143177) (lf 15638143177)) (lf 3195173) (lf 8322285612)) (node (node (lf 12550791339) (lf 96766418878476) (lf 12550791339) (lf 12550791339)) (node (lf 107598678076773038304280612) (lf 118760544075846) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424627) (lf 1080962874132234292))) (node (node (node (lf 1646737) (lf 131948912312396) (lf 1646737) (lf 1646737)) (node (lf 34638441930775) (lf 7969822183543728963604) (lf 34638441930775) (lf 34638441930775)) (lf 16108069092) (lf 8926265398)) (node (node (lf 3825410071) (lf 1022405086275698708) (lf 3825410071) (lf 3825410071)) (node (lf 12819308721) (lf 972868784883023898) (lf 12819308721) (lf 12819308721)) (lf 136905775456473) (lf 8926511228)) (node (node (lf 810740302977712260) (lf 1044959922616074328) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 53331750395977) (lf 104464611000356) (lf 53331750395977) (lf 53331750395977)) (lf 3522871) (lf 810743598894448686)) (node (node (lf 34637770711055) (lf 127552744914956) (lf 34637770711055) (lf 34637770711055)) (lf 135805324288167) (lf 3383707) (lf 1080962875072053300))) (node (node (node (lf 3154239499) (lf 131949717749846) (lf 3154239499) (lf 3154239499)) (node (lf 136901614280873) (lf 846759197344481302) (lf 136901614280873) (lf 136901614280873)) (lf 13577312605488510992464) (lf 102263507484730)) (node (node (lf 14563942553) (lf 124806918242330) (lf 14563942553) (lf 14563942553)) (node (lf 1613893) (lf 936853181466918938) (lf 1613893) (lf 1613893)) (lf 1720444884832141422) (lf 98964502642732)) (node (node (lf 1035923583082487942) (lf 5903633720499123699724) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14497120404) (lf 6936804530807277813808) (lf 14497120404) (lf 14497120404)) (lf 3440973) (lf 9150422825756193669166)) (node (node (lf 8781442908838841073806) (lf 6125057700878335901710) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 66527500754985) (lf 6442811397) (lf 131948912230454)))) (node (node (node (node (lf 7158066364012550996100) (lf 136347898544182) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3691421747) (lf 747678904554307604) (lf 3691421747) (lf 3691421747)) (lf 9150666052579047833768) (lf 1026916381478387758)) (node (node (lf 10805715085) (lf 125352782299236) (lf 10805715085) (lf 10805715085)) (node (lf 33539064504365) (lf 6936768487716607623190) (lf 33539064504365) (lf 33539064504365)) (lf 2023651) (lf 131950321729632)) (node (node (lf 2214780943) (lf 1044959919126413348) (lf 2214780943) (lf 2214780943)) (node (lf 7047028805) (lf 96767761055776) (lf 7047028805) (lf 7047028805)) (lf 3227925) (lf 126450682921004)) (node (node (lf 12416589993) (lf 7674566187574735667212) (lf 12416589993) (lf 12416589993)) (node (lf 1585320401054597152) (lf 107764756545596) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3359079) (lf 1116988373421981742))) (node (node (node (lf 1368199) (lf 1026922978078392378) (lf 1368199) (lf 1368199)) (node (lf 101716973740181) (lf 6936714443421567451156) (lf 101716973740181) (lf 101716973740181)) (lf 1941613) (lf 1080962875541815348)) (node (node (lf 12147957909) (lf 1022420478901846028) (lf 12147957909) (lf 12147957909)) (node (lf 4228341807) (lf 127553416003606) (lf 4228341807) (lf 4228341807)) (lf 8523800631) (lf 1117019159478976517)) (node (node (lf 2617548835) (lf 1022425979681292348) (lf 2617548835) (lf 2617548835)) (node (lf 12249124497688531386380) (lf 127554087092256) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 3457325) (lf 125352647884844)) (node (node (lf 33538393350181) (lf 101164465455116) (lf 33538393350181) (lf 33538393350181)) (node (lf 128108474179749) (lf 127557845188696) (lf 128108474179749) (lf 128108474179749)) (lf 3424633) (lf 1035926877187604532))) (node (node (node (lf 7379454317793767374980) (lf 126452293746764) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 93696104730989123407855638) (lf 7674692292762348781588) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7584210991) (lf 131950321729590)) (node (node (lf 5972893717) (lf 1022425976996937748) (lf 5972893717) (lf 5972893717)) (node (lf 12685090977) (lf 1044931877552914458) (lf 12685090977) (lf 12685090977)) (lf 136905708339384) (lf 95662612267052)) (node (node (lf 1026919682362613892) (lf 6936615359831718608908) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 62128917192721) (lf 8560081975002093977638) (lf 62128917192721) (lf 62128917192721)) (lf 3359035) (lf 95663954509870)) (node (node (lf 91277957943849737030778894) (lf 6051207674188580175886) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 9076870068535266394278) (lf 3506559) (lf 1026922976333217846))) (node (node (node (lf 783705509597364358) (lf 1035953265466703968) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1116994424494424216) (lf 10066542614) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 132507191877809) (lf 1080966174076698682)) (node (node (lf 2214813717) (lf 124808529051674) (lf 2214813717) (lf 2214813717)) (node (lf 15369576645) (lf 936856480001851418) (lf 15369576645) (lf 15369576645)) (lf 14093884496544902529086) (lf 6442893356)) (node (node (lf 3288670247) (lf 7010438364923710062604) (lf 3288670247) (lf 3288670247)) (node (lf 12618104419557713690646) (lf 103365904662576) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3424599) (lf 1080959575597350958)) (node (node (lf 1450033) (lf 101164599672846) (lf 1450033) (lf 1450033)) (lf 66527500738601) (lf 126452763508780) (lf 136347495694390))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1117018059967332406) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 91882494582086001678942224) (lf 108861181181966) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 136904835915977) (lf 8926494764)) (node (node (lf 5435957263) (lf 1117019159478976608) (lf 5435957263) (lf 5435957263)) (node (lf 94905178124558541550600218) (lf 7674566193072293806102) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1085498367919587504) (lf 6443073541)) (node (node (lf 4093861901) (lf 1022413883174158368) (lf 4093861901) (lf 4093861901)) (node (lf 12027664485213765386246) (lf 15570108442) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 3514795) (lf 8321941548)) (node (node (lf 7046766629) (lf 828739301008424972) (lf 7046766629) (lf 7046766629)) (node (lf 53332287348761) (lf 118759067680816) (lf 53332287348761) (lf 53332287348761)) (lf 3293529) (lf 1116988373153349678))) (node (node (node (lf 565253) (lf 1080966172667117626) (lf 565253) (lf 565253)) (node (lf 12148170899) (lf 1044916484389945364) (lf 12148170899) (lf 12148170899)) (lf 909387) (lf 95666438127662)) (node (node (lf 1204243) (lf 1117019159881777254) (lf 1204243) (lf 1204243)) (node (lf 8389107771) (lf 7010609507207108591638) (lf 8389107771) (lf 8389107771)) (lf 8121131109) (lf 8322285573)) (node (node (lf 4228079631) (lf 1044959919260631078) (lf 4228079631) (lf 4228079631)) (node (lf 14027399367) (lf 103364830920736) (lf 14027399367) (lf 14027399367)) (lf 3277079) (lf 125351037157420)) (node (node (lf 3154485291) (lf 90169349013516) (lf 3154485291) (lf 3154485291)) (node (lf 1876195) (lf 108864402407486) (lf 1876195) (lf 1876195)) (lf 3391851) (lf 98964502659124))) (node (node (node (lf 1253511) (lf 9150666026733141884986) (lf 1253511) (lf 1253511)) (node (lf 103915996881045) (lf 6789194534027151147028) (lf 103915996881045) (lf 103915996881045)) (lf 8389501029) (lf 98964973010996)) (node (node (lf 84023517546404981246148614) (lf 1022398488803180558) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8523341879) (lf 936836688792256538) (lf 8523341879) (lf 8523341879)) (lf 16645021926) (lf 131949717749765)) (node (node (lf 12013854883) (lf 1044959920871243838) (lf 12013854883) (lf 12013854883)) (node (lf 14027382927) (lf 6789194542823244169252) (lf 14027382927) (lf 14027382927)) (lf 3244337) (lf 1117024657037197356)) (node (node (lf 90673421238059478307651620) (lf 7674701295563557027852) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1062975421309026468) (lf 3391869) (lf 8486529193584326639668))) (node (node (node (lf 93468018966667) (lf 8456732748) (lf 93468018966667) (lf 93468018966667)) (node (lf 66524279136309) (lf 104463537258516) (lf 66524279136309) (lf 66524279136309)) (lf 1974511) (lf 8321941509)) (node (node (lf 10805780631) (lf 124804636295190) (lf 10805780631) (lf 10805780631)) (node (lf 104466222547104) (lf 12348489754) (lf 104466222547104) (lf 104466222547104)) (lf 1040507) (lf 95665967710252)) (node (node (lf 56628003266595) (lf 6493920523659648335884) (lf 56628003266595) (lf 56628003266595)) (node (lf 131955422724240) (lf 7010609516003201613862) (lf 131955422724240) (lf 131955422724240)) (lf 3350935) (lf 95665967775790)) (node (node (lf 105015240155279) (lf 82472901722126) (lf 105015240155279) (lf 105015240155279)) (lf 62129454243941) (lf 98959536521221) (lf 5771984950)))) (node (node (node (node (lf 1138823) (lf 1117019159478976566) (lf 1138823) (lf 1138823)) (node (lf 11879702673) (lf 5903633724897170210836) (lf 11879702673) (lf 11879702673)) (lf 136904835899561) (lf 810743599364210734)) (node (node (lf 3288604689) (lf 131949851967584) (lf 3288604689) (lf 3288604689)) (node (lf 105015911276715) (lf 6493992586751244533782) (lf 105015911276715) (lf 105015911276715)) (lf 1085497268139327664) (lf 136348368306252)) (node (node (lf 4093812749) (lf 15235022880) (lf 4093812749) (lf 4093812749)) (node (lf 1646665) (lf 7674584212968361459744) (lf 1646665) (lf 1646665)) (lf 3227913) (lf 1026922976333217836)) (node (node (lf 11342766245) (lf 1044912086343434252) (lf 11342766245) (lf 11342766245)) (node (lf 103972048137830297584074776) (lf 104465953177656) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3408225) (lf 8855473078959908634670))) (node (node (node (lf 1613957) (lf 102261024538682) (lf 1613957) (lf 1613957)) (node (lf 33538930286629) (lf 6789122476433113088020) (lf 33538930286629) (lf 33538930286629)) (lf 1958125) (lf 837768495663366196)) (node (node (lf 12013707411) (lf 131949852065904) (lf 12013707411) (lf 12013707411)) (node (lf 8389107757) (lf 104463671476246) (lf 8389107757) (lf 8389107757)) (lf 7852564533) (lf 1080989263820882020)) (node (node (lf 1318945) (lf 15235153968) (lf 1318945) (lf 1318945)) (node (lf 15638012101) (lf 7674728328156437577760) (lf 15638012101) (lf 15638012101)) (lf 3490079) (lf 126450683084844)) (node (node (lf 3959775267) (lf 6936768482219049484300) (lf 3959775267) (lf 3959775267)) (node (lf 1876069) (lf 108864805060676) (lf 1876069) (lf 1876069)) (lf 3441009) (lf 837768495059386420))) (node (node (node (lf 1646725) (lf 8322203724) (lf 1646725) (lf 1646725)) (node (lf 846776247694688404) (lf 6936804515414115024916) (lf 846776247694688404) (lf 846776247694688404)) (lf 8389500973) (lf 8926101558)) (node (node (lf 1253401) (lf 1022435872199081998) (lf 1253401) (lf 1253401)) (node (lf 12819341497) (lf 855774093314916378) (lf 12819341497) (lf 12819341497)) (lf 13872496543863466164312) (lf 136348368339064)) (node (node (lf 88253503491431971867082756) (lf 1022435876628267088) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1958031) (lf 7010609514903689986084) (lf 1958031) (lf 1958031)) (lf 3522869) (lf 8456732716)) (node (node (lf 34637904994343) (lf 7969930265536739541004) (lf 34637904994343) (lf 34637904994343)) (lf 108203214782563847118798886) (lf 3506557) (lf 1035926878798266420))) (node (node (node (lf 9664831620) (lf 1080990361923141718) (lf 9664831620) (lf 9664831620)) (node (lf 11511308765289750265880) (lf 118757188632596) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 1958063) (lf 8456159239)) (node (node (lf 12416393365) (lf 124805307432986) (lf 12416393365) (lf 12416393365)) (node (lf 4765294659) (lf 12616957978) (lf 4765294659) (lf 4765294659)) (lf 1711436586065756220) (lf 1026919677798285356)) (node (node (lf 783718705347707014) (lf 7231790286609372577804) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1777813) (lf 114360350015526) (lf 1777813) (lf 1777813)) (lf 3211591) (lf 8412553062806469427246)) (node (node (lf 131404458745999) (lf 972855590743392270) (lf 131404458745999) (lf 131404458745999)) (lf 62129454243913) (lf 102263507337260) (lf 6443155510)))) (node (node (node (node (lf 1335443) (lf 131949717749814) (lf 1335443) (lf 1335443)) (node (lf 16174686353) (lf 7010438369321756573716) (lf 16174686353) (lf 16174686353)) (lf 9150666052579048063144) (lf 95666437799982)) (node (node (lf 10805715087) (lf 1035953267077333092) (lf 10805715087) (lf 10805715087)) (node (lf 103366643826858) (lf 6936723451720333836310) (lf 103366643826858) (lf 103366643826858)) (lf 974899) (lf 126452763508822)) (node (node (lf 2214813719) (lf 1022420480512458788) (lf 2214813719) (lf 2214813719)) (node (lf 7047028807) (lf 6789194540624220913696) (lf 7047028807) (lf 7047028807)) (lf 3162383) (lf 102263037575212)) (node (node (lf 11879653541) (lf 6789122472035066576908) (lf 11879653541) (lf 11879653541)) (node (lf 136354006106264) (lf 7231979464182001549372) (lf 136354006106264) (lf 136354006106264)) (lf 3375461) (lf 9150666020136072118318))) (node (node (node (lf 581639) (lf 102262903668794) (lf 581639) (lf 581639)) (node (lf 93091568025198314593337380) (lf 87970862596116) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1958059) (lf 1026919680013271092)) (node (node (lf 3556974613) (lf 1022405085738827788) (lf 3556974613) (lf 3556974613)) (node (lf 34638576148527) (lf 108861718052886) (lf 34638576148527) (lf 34638576148527)) (lf 8121147447) (lf 125353252061284)) (node (node (lf 6509830169) (lf 1044959920468590648) (lf 6509830169) (lf 6509830169)) (node (lf 42336231399437) (lf 7969930276531855818784) (lf 42336231399437) (lf 42336231399437)) (lf 3162407) (lf 8456503340)) (node (node (lf 11745452171) (lf 6936804511016068513804) (lf 11745452171) (lf 11745452171)) (node (lf 107598678076771388835266596) (lf 127556637229126) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3252619) (lf 1080962874132316212))) (node (node (node (lf 1384601) (lf 1035953265466703948) (lf 1384601) (lf 1384601)) (node (lf 31339772698647) (lf 101165002326036) (lf 31339772698647) (lf 31339772698647)) (lf 1957999) (lf 125353251864630)) (node (node (lf 5972893719) (lf 1022407285298987028) (lf 5972893719) (lf 5972893719)) (node (lf 12819308705) (lf 11140382746) (lf 12819308705) (lf 12819308705)) (lf 136905775456441) (lf 9060728956)) (node (node (lf 1026913085091496068) (lf 15235481688) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 62128917192781) (lf 7969930278730879074340) (lf 62128917192781) (lf 62128917192781)) (lf 3227961) (lf 837765192095285294)) (node (node (lf 91277957943850287122169894) (lf 666610811921399822) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 128108608413863) (lf 3408255) (lf 98964503232564))) (node (node (node (lf 9961448974183116652550) (lf 131949851967574) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 136901614280857) (lf 855766396733440022) (lf 136901614280857) (lf 136901614280857)) (lf 13577312605488510992432) (lf 102263507648570)) (node (node (lf 14564139161) (lf 124807186710554) (lf 14564139161) (lf 14564139161)) (node (lf 55530505183301) (lf 972881979022753818) (lf 55530505183301) (lf 55530505183301)) (lf 14093884496544902529086) (lf 102258474139692)) (node (node (lf 1035923583015338118) (lf 6051207673089068548108) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48934106488855) (lf 8560118009296671146032) (lf 48934106488855) (lf 48934106488855)) (lf 3457357) (lf 837765196524503086)) (node (node (lf 8781505959783715651726) (lf 91268994875406) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 66528037642341) (lf 8926265388) (lf 136347495612470)))) (node (node (node (node (lf 1089541) (lf 8456732726) (lf 1089541) (lf 1089541)) (node (lf 3959857203) (lf 792714901499101204) (lf 3959857203) (lf 3959857203)) (lf 9150666052578913616040) (lf 1035923580733145134)) (node (node (lf 11879456909) (lf 9150666050922397696102) (lf 11879456909) (lf 11879456909)) (node (lf 4094124085) (lf 8560081966206000955414) (lf 4094124085) (lf 4094124085)) (lf 2023603) (lf 136347495694341)) (node (node (lf 4228128791) (lf 15235055652) (lf 4228128791) (lf 4228128791)) (node (lf 5973352521) (lf 7010591498306157215776) (lf 5973352521) (lf 5973352521)) (lf 3277077) (lf 131948912148524)) (node (node (lf 15637815465) (lf 87970325725196) (lf 15637815465) (lf 15637815465)) (node (lf 193520556769312) (lf 108864268189756) (lf 193520556769312) (lf 193520556769312)) (lf 3424615) (lf 95665968349230))) (node (node (node (lf 1630343) (lf 8855473085556978401338) (lf 1630343) (lf 1630343)) (node (lf 103915996995733) (lf 7674584206371291693076) (lf 103915996995733) (lf 103915996995733)) (lf 7584194661) (lf 1116991672560844852)) (node (node (lf 810731505810817156) (lf 1022421578413490188) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 69823216705583) (lf 792721498568917018) (lf 69823216705583) (lf 69823216705583)) (lf 7986798679) (lf 1117019159478976519)) (node (node (lf 11208532131) (lf 1022431477239513148) (lf 11208532131) (lf 11208532131)) (node (lf 12249124496039062568972) (lf 6789149506826970382372) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3506477) (lf 125352782102572)) (node (node (lf 26941055082509) (lf 7010609501709550452748) (lf 26941055082509) (lf 26941055082509)) (lf 1062977070778040516) (lf 3449251) (lf 1080962874132398132))) (node (node (node (lf 1006739467) (lf 131949717749836) (lf 1006739467) (lf 1006739467)) (node (lf 93696104730988573316399126) (lf 7969840197942238478356) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 8523735143) (lf 131948911968263)) (node (node (lf 3825475609) (lf 1022431474555158548) (lf 3825475609) (lf 3825475609)) (node (lf 12685025441) (lf 11811553306) (lf 12685025441) (lf 12685025441)) (lf 136905708208312) (lf 95663954444332)) (node (node (lf 1368103) (lf 666609712409772044) (lf 1368103) (lf 1368103)) (node (lf 12396644407632368042000) (lf 96768163708966) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3391803) (lf 1035923578652377134)) (node (node (lf 97318524510375) (lf 6124994650483552600078) (lf 97318524510375) (lf 97318524510375)) (lf 8781695141208057757862) (lf 3539327) (lf 1035930175722176566))) (node (node (node (lf 1187857) (lf 1080989262411497568) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 6051252714582900473878) (lf 1531963) (lf 1531963)) (lf 132507057856689) (lf 102262903357445)) (node (node (lf 2214813709) (lf 124809065988122) (lf 2214813709) (lf 2214813709)) (node (lf 1026930679425286276) (lf 936857579513495578) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 3162371) (lf 125351036895276)) (node (node (lf 3825541159) (lf 7969669056758351577100) (lf 3825541159) (lf 3825541159)) (node (lf 12618104419007622332438) (lf 104465416306736) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3178841) (lf 95665967956014)) (node (node (lf 62125695688749) (lf 103363622961166) (lf 62125695688749) (lf 62125695688749)) (lf 108807751456828358694338600) (lf 131948911886341) (lf 8322285622))))))
set_option maxRecDepth 524288 in
private def p18100 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x69c23181bd17f500260048049008601f4015802d0bca17a42fe8169168a08bc11a8a4113b2284c16b811d1455164e0178c69009a0034021816f0aee2a3415a84e50b26187431b85fb17a2118c25e8c5d0b89164e0178c69009a0034021804b005a05bc2bb8a8d097a002c0648009009201f415a84e5088e12ac2c9861f0c1e18e4231816913ea1a5c2d985cd09d91a5e0d383a3005200bc2a285a103ae0f3c0df83b11355187e0048049008601f4016814d13ea25dc30f8697018a2a444ee82d103a22a3a4bbc02b005200b40b48617018a2a444bb8a1105a6042453f45938956111c25e80090092010c03e82b50aee139401685e50bd217f4231816913ea1546276821d074617342e585b30b7e16842a883d1079e096c18083e5076208cc2c94c77895631d62238c6789ca13b232cca8d09ca195c31686110bda196422384ab08c60aac0d3814d0972119c15a8c0118bb17542e984fc951b002c025804301920024024807d009a00340b7802d0c4e191c35c866d0c121b0c155814d02d227d22bbc3a90aed27d65a08a8d13ea0b4c08e8b0898030e8c2cb8539076a071c1f281fd090d15362a6853d8b6614f25cccb5314c208cc5c64b97820623ba55fc467090d28b655f8a2d02062652277c4e509dd15de20284c50aed2b0e51b899f02062b2a24bc4ed1802125a4cccb9907622e5a4c4c7a51332040c56147a581fa04244c446d58a1215722cdc02b005a319a143c04b009204ec14344278bbe305a143c427080a1b041f2802f18d21adc1d18c5d08d2181c22582110daa12e422f82870c8612bc0a683b50b2e166c2ea85b30aba16742a683cf02be31d417382e903e60a6c13081b5046e1e943404c75859619a434081a9053a3012143c6d5005600b4139825105620a1c3404c73846e31c62cd85b30a99317662e804d0086109c202800d02e21894360802d0cd205a45a24c6f8b3216fc29d4c5d884e1014360862508c20f940178c690d6e0e8c015802d18de190c1398251049a19a414d82b1043613040b486070d020f3c0d384e9056e3172637c02f18d21adc0a6860698db0f3c62ecc5d050529ae21b848a94d3053448b4a4582f6249a2c9c02b005e291453483cb14d516462ea855d050515de23283dc884f1b54233848506a61aa421384b1098a1b0422f84f50ba617542c68449805600bc1ba83810735109e0178c690d6e119c242835309b60e0434984490d5204d41ce85910b2616cc2ca85770bba31b42138bdb0cd131b619e80690c0d31ae2348211090d31a61d3840b077d319e139824c8af716cc2cd45358b6e143c020436186c215ec020414f808214d40a74c578b3216fc2e54c5598ae315426f45238b82148a62ac0f318a9146e2e1851a98cb1bd4150871698c70c6c1c84c618aae151a3d2c21f04421e922dac5bf0aa1126e2df85b50935145e2e0851698bf12e422f8351060213f460383cc98bb30ec2b04c5b810e2fda62cc25717ed315e07a8c5581460172629c2a5054217a2628c19d04e60552627c0a500b9313602081510a6b14d42864c4b862a31261c88bf580822fd42c2457b8af6143a2c1c5830af716dc2bd4c4785b6121a35dc6b90d760172622c217042a0172621c1350741310627482bb184130de2618c36987f16fc2be4c3d8ad2159261dc5b30b41301627482bb180913de274822105720a0a24bc5d30aba139c27b8497050530e625c845f09e930de062825e986b2fd402045578b6e155a2c3c5870ab7162c2ad4c3387ae106a618c45b09e930be234848a985b11a40f945058a0a171a284c5090b8a13b2615c1b505960a52614c1b5087513ee27384fa984f06ec14b4c2580aa016409d4c2388ce1212610c4bd09f1141e28385929827113c60984f4983f118c27384bd058a13da60ec4670875306e27384eb1833302460bc4e70972117c27b4c15874a0f42609cc0909e130460ca818f0781303e1d483ad02e115e62bc85950a7d301e60385d8981b16cc2bb4c0b89ce13da604cc010ba5150e2a18c078b7e167a2d3c1a703fe075a216c5a708592fee27e8bfb03ad30161108282980706ac110828889eb139c27a4c018baa17125ffc4e709fa2fec0ed4bfd8b6615125fdc5450b66176a5fcc16f08da05ca5fbc26f008215645fac5a90a212fce05784a297e3088c1484bef836e10ea5f3c3d706562f9a5f6c13f049605525f5c13f02ad2f9e01e8be697d30154029804517cf05cc00d830c97cb2cf42398b3880d700a403545358b8614d25f0c03d17c12f8e0c7803d027e05ca0f1c1e317bd2f860b9800d00b92f7e01e819102e915b62e0856c97bb09e413d805c97b7139c25e82c709f90a1e27382c1050e2f3427e45758a7615d45e4842b067d2f662ea855c979311445e44bc5874612bc2258bc497af0dbc1254bd58446093a5e9c3a7077d0a1e27382c101f60a8c0d48286978f09cc12544179146105c4504bc3977e16323a0c0c50255105e2738bc3082e171428485d3178d105e27384170e812f46256844f055613b25e7c4e709f213ec248842109d92f2e27380fb179614242e284ef0922125427c8285179b175c2afc5c90abd2f2e273855d0ba60a1424b84f8979301a40e44bc789f212ec4374bc5829a0eda5e1c2c710192f0609a839e8b4f17242d34bbf8baa174a20bc44f055e13c2089c0690225105620a805b082d) (ReplayFast.packedGroup 6 0x2dc21dfc30d05e20efa1f8c0cb02ea10741f88761157a2dcc0e88a0d012e1b0a276c31306c10fc60ba841d0c8d080e0628780840305d427685c700a2033c2cd8763101e198c332820117120fbc1f8817516be2e141e58b83061a005400c807d019a27ec043861e8403189c101820103a218bc23983ef17ee2e4a317cbbb172a28345fb807d062600541868bb68b3701442cd80e7019a0064008830d00fa18bc58e8adf023227ea317c62717ca18bc2398bb314120f2c0e887908b8f13b40ba80cb00ba01fc2cd8763101e198c33285c717120fbc1f8861f96f2187c55045c78196166c3328663101e01fc313820103a2171c23983ef17262ae430fc0d517ed171e06585c70fed166e2cd867b0d05166e313867b172a095c55e44ed82ea13b430f859b01ea03ac31ccb1d1542045c56f461f80a21ae431386d50c72039c30f80cc8dab0fb4239875f12a60744504806580fa019421d4639957a18e407a86c3967a045c58346398d8607fc0e886390df513b60ba86b900ba13b42cd8b89125e0fb41fb880306da0efa276c6b90c4e13b41f6875f03fe1c02276c0cb09da1d7c3f981d10b8f0e5c31c44ed8196129422084e5096a1b540e88a0d012e025459e89d50e860e0426785bb0b92171c08684ec8e872cf45dd8639177a0e643f746d5872e1b0e3ad8bbd070a1d7235cc6470cf6032c075859b08e62e4c2668bb88cf719ec356cb5f16f2095c550467b8c4e11cc5c982571571191e5b98b9504ae2af406580e7019a014430fc6b9167918260ba841d0c12014430f88a10f32205c33d816901ce0334008807d15ae2c5408c89f68c3f187c3ce881b114a05a45af862796e611cc5b7461f8c3e166c07a80eb0d5a20441f68a9f1636045c56e461f8c8e189c02883ed0c3e039c0668be50d73004403e862f941a0464583460982ea1074065867b0c5e1824356881107da2e22356c68307da21c40628aa08d072d745bb8257153d19ee4508799102e196443a462f819618bc3ce88791036229432cc169018a2a6a317c0cb0c5e191e3b281ff0e0d18e655e8bbd141a0ddc1a68bb68c5f187c313c79303fe1d0a30fc3ed16e605a43c180c5157918263ce8879103622942fec0c502d22a522cdcb89170e13345bc459192ea283c0818a728acb2c9c5d083991745158622f83ce8a87127426d4509807200f40fa44fd889605340e344f388c212e427e4427872a137a143cadf01fe26d2021c46706ca122a004c04f009a00b4015804900960a1c0048c6b080a010c213829b0c3e09cc1284427809e0134024804b001231ac2028043050e00bc634854304e6166c10d850909e619e432b86ad0d7206a415d8c050aca15a421344f3889e13942558561035213cc2c882c105051646255855d89ca1b52279c4e50cda13cc27bc5c50baa157427b4561889e013c02680490096010c10886830ac204ec1744561856a1962284c02f18d217f42f785fb0c1217b425585088a87013c026804900960024635840500860a1c0178c690a86113c2b086790c6e195c35686b9035212b415d86268ac30124026804b18d61014027846900860f942c8862f0c8e18e431682bb0ac118e625583a3089e139431c464789560e8c22784e50c8e18e60a683b50b3216fc2e584f28b2312ac2278c6b080a0f9423484e5056a1644317c4ab0746113c317867b0d0605341da8c39177e165a2b0c44f09ca12ac2b085918352164432386390c4f117c24b45918352053410f85911801158601686c30c5d150e027804d0092012c0048c6b080a010c14385e90bfa17bc30484ad0bda142615d8c19005e31a463a85fa8087084423481b505962f840f94009850e00bc634802b00860034016804d0a860024139859b04a2086c24f816f053613742bb83e50ac226a428489ab0c220aec31349ab857e0adc33649a98bda179415b85ee8ac313944d4844f0a1206a4141855d0ac217542d985c50b4227644d5861c93b3276432b86ad0d2f0e9434b49d989ca26ae25584f28d2f118426086968a13113c27286790c26193433d83a3095605a423084c1079e14242ce49a98bfa17b42f285ef074a11842608169035631b2004c009050d25de25581ab0b270afc2c946c3829a2d5234bc169079d196660d867a8c3f314c31782ab0bdd164e231849789ca125a2a8c0db17ed150e00482230b350026021804d001a05bc2bb802d005200bc63480090c3e150c2a882ab0c1e191c31c82c502d22d0c0e189a88aa300ac01685e50c1217a42fe82c502d22d0c11a8a428a87010c026800d02de00a4016802f0aa2196425e85930c1e18dc31c8463034e0b141d1816916d62d0c4d483b1037e0f3c2a181d68b27010c026800d02de00ac014802d0b26187435682c502d22d0c5b389a9148606fc1198b5b05b62d822c9c44f029a08742568043009a00340b7802d0b261a5c11b825316891a5e272854f0ad217442794659805a189c32386b90d8605340b482c316851546272802d0bca18242f485fb0bfa118c16284bd095a111c0b485511685187e32b862d0c2217b4223814d034e0aac30f81c70c22010c026800d02de00b42c981cf1689187e27285410ad217445e84593805a2d52004c043009a0034025816f0aee00b401484e5005e31a400582b501922a3432c84bd0b260024155860f0c72118c0d381690c3e26840e08bfa8c3f)) (q (ReplayFast.packedGroup 6 0x142c02040078a06001a1f0c501000d0a0e2748282851313a4144428589d20a121efc4e509d50f7627284f0876b0e8c1da43b787460eda01ec03d17f10f6e04f806a87a3063c5f5430d832a2f9a0b7c03d02dd05c601e817082e700f40b94177807a05da01fc03f061905d601e817482af00b40ab406d805201b20a4c3ad02910bce1d582f2817f00ac05f43c787520f8a066c03b0199032e01d80ca80fb00e403e406f805201ba064c03b01910f061d383c0878b0e9c1e243c387520f821dfc3a907bd0e261d483dc86e30ea41ed4155805a05520aec02d02b90566016815882b700b40ad42ff805e0bfa18bc4e517a108061d383c283b70e9c1e341ad88a631a20d1c03d181d054e40b8153087a20343fa84e50ec2032c40c82c907e2174c2ea85c5034606b40ed8815094a13aa0edc80d079606041f287f50ec2139440c83f10bb216fc2be84bf0cbe196c26484e3070218241be8b79170a2e0c0608321069a0fd20d6c5db0b6616842a2842f097e11841d283d106020d44038859a834720343b084e510320fc42ed85b30b42174c2ea85b9097e11841d2865f0cb60f342b08163035a205425284cf07120ddc1c281a2835b139440683a50ec22064164842f097e11841f885db0b66168462f80710ac2059c0b183cd060a151432f865b0992076c5bc8aa103b2030406181ad000e140c2ad826e83b7196c32f880d097e1d8423084e510320fc42ed85b30b420e941e68303059215840b184c90b3a10bc62f85d30baa171421e81db00a6025420c83bb0e0613c40dec1c1037a269a0edc4e50cba01742078805095613aa0a9c80d0fea12fc3b08461074a205c065820102a620641648c170ba6176c2ea85b30b1a16841df83e509c60e040ed83d1062e0d2c5c143178ff61d840e8855883b7032c40687f502a60efc3b088190592305c2ed85b30a8a1324230865f0cb60c5c1e5837116f22a840ed818d01820fca1b8c0cb101a1fd40a983bf07960c5c264865f0cb6062c1b8805302ea19ec5b24371819620343fa8153077e062c1e5876110320b2460b85db0b66151421a84610cba01742cf8085101a0f2c18b83e509c613243fa865f0cb6171c54d8aa517c630445fb8a93100a036c1d88a1906e22aca2e3c0c1023a2fdc09d8b228b3f20643b082c90b370774287c1a70e050efe3b088190592305c2ed85b30b42132425f8461074a197c32d83cd0ac20c0c0b183bf16f22a84060834f07eb27ec1f9c07317ed0efe32d865f09921d8440c82c9074a305c2ed85b30b4212fc2b0816308c20f34181859d0cba07442cf8805081e017403f8203869e27f433189e682a710d440687f5097e1d8423083a50cbe196c0658815094a20641648c170ba6176c2ea85b30b7216840a983cd099e13442b080e306ee0e140b181a3957218bc5504153901a1d8440c82c9182e17642df857d0ba617542e2858d102a068c0a981750b35054e40a880d07d220141f28c1102a5068e40a880d07ea0fcc1f287f5097e057c1e583bf03a2171c266837d0182080c2fe87fa82a713940d181530c3d080640688170a1e0804065865b0cbe1fd4264876110320b241d284bf182e176c2d985a10ac2058c23083cd06061674272865d0b3e20141d3840f00ba01fc3138aaf0cc62e3a313c3a5059a317c21d8097051a0baa30fc70317a21e8a2cfc4470956306a2cecbbb172a2e243328abc87e30b2427942018a1e20343fa84bf0ec211841d2881709ca1974065881504021294029859d082a06541d3862707e20f3c54d859f00ca16fc4fb85d90252187a313c8150fea0e5c3fd8385170d0fc640a880d0fea12fc3b08461074a032c0e781d107e2206427985d30bb617542d985b90b42133c1bb83cc8b3b12fc23083a512b22e2455e8065141a07445b983cf02ee167400d85d5061a16e45db8377099d143e40b850f0c4e19645af892f0c8d196626487f50cbe196c065818b0cb2014c03f817516de2d9454d83210cc519660c584c9101a1fd425f876108c20e94272865f0cb6032c32c8819059213cc2ed85b30b420f4418083170cf605dc009807d06a119ee5b78a9b0ccb024c331c0c117ed19665b289390c8f05dc0a2843a89ff13fc003462f812613b2313c50f0cba20541008397101a0fa440283a70c4e13346088b708c4f0e9c6088b648a1f203440b865f0cb6032c0c083cb0a1e13243048b79170a2a845c180d506420d3462d89fa8c130f942718381101a0f2c3b084e503a2073c40c84f30ba617542c687fb0ab315642fec12f073d156609a8b35069a27ca288c09317ed143e406876102be0f9440b84e50cba205410083bf07d2068c0e7880502a61e8c313870287e3279c47680648407143c04780931671080620e8609040205d4065805d040614441f88b888a23227c40a87970bfa21ca1f8c0cb02ea107435683bf901a0fa440283a716be0f2c1df8b828407032c0ba8203113e20543cb865910e5080e1f880cb02ea080c3b0859b101a0fcc3fa818b00fe0f2c0e881cf0b8e1334323850f01be0304545450f8cbe196c020850f0a2216dc2d485470ab218ba323c097072e282a317c4e5041609b4313cbd10b8a17542e9861f982e20622e3c9fd069a2e42101c3f1019605d420e859b0b8e1e3c10183e9079623b43c583bf156d171e0b4886f018a2a9426683971575166e5b284cd072e) (ReplayFast.packedGroup 6 0x4543cb879b059606d42378299093e08ac06080cd150a049c2c547a3911e166c456458b93b625d403c806e8183171c16e82df084e162c06081f68f3b02740374797843a0b0c0d3825d04662f223c9c877111e04d46158793115a12941c2839f0b1e141433083de8f27021c3cd82c310ee130c06281350f261f5410e8861089a0be42e585b5187e097461b826102be05a44518609898a11ac30447938f36021c1118297087206e4251874b098a0abc20b817702d22a5c589879181ce032a3c7cb9b05ae2e323c5c09500dd1e0e0c38c348f0330d43c044f9896613e23c0c58507191d863a180868eb7053425783b48e870b1c2a5471f859213e2378c66107b91b56051813a8cc3113433046c382d230da35cc5470aae09c2356c3df181213e2341c3e50d2d19ee22783de8ccb1314332462f859618ba17cc4ad05f1199613984de8cc703940644661889e1c7a32fcc070d2d196e11182928cb30ae4425464783760a52317c1b50a1d189e15684ad09dd187e08b811b1559182626f83c707020c041be45d5894a0e1a075c0eb0195174e2e987d3053e21222e9c2ad054e1eb22e4c19302e9171e02980570275170e2e182ad05521d222e1c7d3055e1bc22e0c0f30b7f04ec029827c84173184105428581f60a122dec223049516e607380c88b6f11bc21d45b3858215622d8c223094516a62eb850507bd169e22384ab07bd1696031806a8b4312942cc859f870a2f022cec599073d143e1588bf087870b2c28740878ff6021c40a88170fea0e14252859c810f205c04383a9098a128c2cf87fb0b3a0e0426d84df07ca100c1e188048b3f021c26284ad09561e8c402840304e613722cec8190fea12ec2cc8bc08b370e141cf45998b1e16342828bbf07be108427a45719812319a1e1c4ab088e15c4139827b0b9a15ec1d982f506ea0de605780be8287050c0aa403d898a100c26d84dd070209e41bc830106e20f0c217803d027e0f02281c117155d10360ca816e847b08f405f42f9855a319a0b1c2f90a060102043c817101a021c40a84a5103230e42eb850502c5021e043880d0726206461c85d70a0a1fa41c384ad09561e8c402840d04e6138a2cacb3b166a0ddc545458b8726137a2c4c0ad019115f607480c8879b068420c4087810e203440c8c390bae14141e68571102d0f364068c390bae14141e688148ae309cc3d183170e0506ce0fb81f9036605ca2b4c0ef017d143e0da829089e72fcc05f440f87e613ac1044087901a021c40a88191872175c28283cd879a205a043c0871032103c40b44bf872a138a207c80d1872175c2828427093e1fa4226838707ba12b414d87a3017a092a1e7c0c70a460f8a1e6c4a502c70e1c3f44087810e058c40b4113826a044a0b1c80d103230e42eb85050fd211341c383dd095a0a6c3d181630e060a943f082cb17e1058e0da81630e050e1e22683de860b029409d4087810e1fec1a98761101a206416484f3060717742838c42840727cc08f89e682cf06245fb4153833e1062061c3f309d6082a060c09700b9021e40b8153010e0304061881482c70a943f040c3894a2f7c40687f5097e032c3b0846110320b2427985db0bb2030c5fe8c3b0a26058c1f483cb100a059c2b98bd3087a306a0b3c76110320b245d38ab70a1e0b64503811d1669058e25f83cd099e0ddc55e40c1833e1072043c087087a054c5ef880d0fea12fc065876110320b2427985db0bb2175c5fe8c3b187e141406083e509c60e0406183cb06f2124c1ef40c18ec22064164842f097e11841e683010a1e0d42043c4c902a62f7c0fe880d0fea12fc065876108c2206416484f30bb617645fe8c3f010e0f94271838101860f2c0b3816306f20df41b480c1040615cc1f28819059213cc2ed8bfd0fea118432d865f09ba12741a5843b17a6069440281d907d601d4039857084071d8440c82c90cb6197c5d98b91174e0c8416c850f166a2fdc0418a0681870b240fe8b6d0ad22a6c16c811d1629021e3b088190592203427985db1876054c3fa84bf08c20e94330865d079e0f340b3816306060c1404380c300ba067c4ac80650ad5030e40c83a5013215aa043c7f501961d8432d865f069e080c55e8bbb141a0304061808700ea103a101c5d709921fd406587610cc2196c32f865d033e017403f857d0ff6080c03a8571154a2aec1c38bf68afb1974330819f00ba01fc21a85050ec2206416484c90fea032c32d865f09aa128c101870300ea0c5c2b887a3155e088c166450f83fa01c428781d882a719840a9457385e200fa2b8c0c10186103e20783e28ad7139c62f44ed806e13b2272c4e51825019601c80648ad3118c5ff4567805a2fb22b0c02d18a115661538bca89e7139c279455582161e9222ec45d0b4d153e15b8c028a97139c61043b387460eca1e6c3a507990546012815085f3009c17c40c78066031a05cc023017101de018807682d700d40b54307806e0c1a27cc4e709f10f3e1d283ce8a53172429445498b5215c228ec5b70a3915162b485548a8315a42a745378ad21502298c5690a6114be2ca852e8a57165429545158b6616c2289c5bf0b7914362df854a8a1716fc2cc45038ace15aa280c5670b1113fe2b3857289e3162c2d244eb8b1615221f0c5c307c1103e2e084fe87eb170429b40418a2a01021f9c51300810fc6286804087c7))) (q (q (ReplayFast.packedGroup 6 0x7fc3ad8c6f09f9290e6388238948308446174a3d83fe11da2cbcbd90b2d28ae20084868e832efc5ec874094270fa43ad4593854a06a4227859294230e9c1e88248941f000c04f848a89ef06a427b4a0b805a00ac1274a0796762aec08b8b0493eb11a46144983821e260a4eec02f005a076a4edc09700c921761f4885c8a8315042e849d98b0e01b24d7c323117d26ae39f83e70e890dc6262837092bf127c27047fb80a21fea4a8c05900ae107a499c1b50529027e04f806e871313141c447ef86421fba3cbc3e711510fb61f688968aa7076c3cb815484b706ac11081d782d2096c0eb8bfd0aa5248e1f28476923b03a448dc0cb01ca092a1dac44709560ed227bc4f718cd237e2af82888dbb319c60487428b5f16bc23b45a980d20aa44d145378a6e17422b8c5711815166e10f829d0db9134613384b709a1156e071855a8a671044299456b8752166a1d2c3a50ad5149e2208526884311042104001862a00020b1c31102c5124e07084928b4712f42d445678982168a0c7c18f0acd14a6110852887230c8c1c841f9807607e244fc0d707f1162e199858a8f0b02ec1ba4077834201da2a4c32f0a911d1e0ca889e8de3114c378405f8102017a0cbc19702ad153e274854e87a300b41e845a985761d1c602452983520aec14145278b521e12212c22711bd10862b88784800b10842128528800702840374001806e0ddc00280030002149c063490d8066035c29a48fd97a6055a476c46f06a123ae07185348723038c266839086cf02941b348df844a007246ec01b02ad15ce09f857283f3039c62741cb8396026604c806483e307e421b81f08a6314c436648d184460ac45e345318a62177c5ed48cd880a138a460c5cd0af60eda45fcc350b0a0e3a3f7c7ef07fd229604089ae914308b405c407781ee01da44fc3d702e50cae195803e910b0274035487983420172439c40b0f4b114c2434163806e0bbc0b1458780c610ea2adc3910b0e09c22a4c3bd05fd07a60c787a483c3015c06541cb83c207a421d41c5838a10940e543f3806a0fcc2ad826c8007152461a8003060d15562aa895f020225aa430c861021a040445a487191fe0e6447e486f928e22fc499892311d60634010808901be3162434c85f122a24c411a88d88107020c466485590aa291448e4095812a018403e486191ee03fc45e44c3874e0eb4261485f90be236c11788d690bf08c4119891690ab061c0c08910829f009c012891a827b04f40a7481b81120244460400f801e01140354245848a1f42194c3290fd12056470839911bd204648680fd11f9203e46e837711a11ede07287b68fa30e9c1d687d0901b203443e83f7110920361f483ed10fd1fee008806a8fef25644ab84cd12711fd61d383ad033605623f7c4f107e51fa61d483ab007d1f864ab89530732243a3e9c32d05fd1f460cc81588f6b0cac3da47c997ea0e2a3dfc42f086607da3dbc0ad017d1ed60ca8c328f5b064c0b94663815a198a3d2c13f02a91e8e11481b905211e661e3840d06e11e5e0ed819b17a51e4e56689a3020628f23c2c4bd18151df62b884f4891f3114246c48f085e12320a8c18702a103a607480ca8ec3173428a84748e8f30f42ef8c0a8e83302c21482828b5f134428985ae8de3100423284848dc7066c0ae46df8ad2137a36ec1a905051b3616387408a5f127c124412b8a5e04aa181c30308820f7415786de8d2f0ef41ba43038d2e0e1c248835708b60c0c27a46cb854e0f7234bc44107ba0abc36e468388820be22d1c69702d215162d1854504bd14ce209800900b9135626a84a289d702c425143f9815202e21fac22903720a5a1f7c32f0b15081e229841a82d70fcc275820682a300d4012813d07de05ac1fa853307c60fe40a8466181ea0e5a1f7c02507de0f9c6264609830a009401980d51869166e1cb84c50945162e1dc82fe8ae7063c0b7407789b209f202fc05f00ed14a660584ff979a0a0a261c19702b1001661a80410a4e13fc0638005060d124e18f839901220d820fdc31f12a104b61928572822713ec060cbc3074101c6157844f07b900f6060803d111a21d409a84bb02260a6c15887d30e92021c163885f0e8601a4228821d018a176c2ec85d70bba14f42da85290a5e30dc12e8115025a057c3cb823300e21e640e581b508de07f40fa4113897630ac0438799058e1c7c2ed85d90bba30ec2da8c3f0a0e044c2cd88aa8227031408987d3043a30dc12e815f02d2098430484168227088c2c5827317ad00f6060803d10d212ec08982b10f7e1cc418b85cb0b8a16d45df871f0f0a0b2c0da846f0532086c24f8087058e2f6c61b845f02be22140fd834d078d044e25d8c2b0f0a1c7c2ed85d70a7a1414089888b094a13bc15787308227215422682f90f7e088c1398297049206940a58731055e2f2201ec03d0536130c378403d826a021c3a185dd0a0e175c28285d9187e16d42ed8c3b097a0b1c1cf8627185600f43be844d07ba0abc371403d8702021c08987b70f6a0e141c387d1092612542558c370f9205a401e8416822719842c583dd07be1294089458b84e619942718683082d130e2e28bbf0ec1044e1578746818322bc447813510ee1e4c15887d50e960c5c2e685cb0b9e14f42da852b0a0e1e8c3a582b10faa0a6c43b888f026a1b343658087018a130c43080690226) (ReplayFast.packedGroup 6 0x15ce3cb85730fad1e5e632878785560a943d84763874e0ea40d087628f0b10d4218848a8ec70cbc20d475b916e241c0df890482e306540b8474d972e2352399c4350862283a368c3a9075a085410881708d8b10d421884868d4b127426f46a390ba2192350c2ab14d11a7e3a683e90e89191e36283e90da1177e3cb889c853b15cc3a7829d122d15ce44e814d0e9d156e1d383a90f960f9c3e7454d923e24bc0df88c4834706540d14545874e0ea402a8053083115061ab873687db0ea41f643f7874e0ea44d543ed87da0fdc1f388a687db0e9c1d483ed113514a6239892e832f0e9c1d681968a2305343a544ff829a247a10fc21f095e06a40a684fd0a9a08da278c3e907e112661d483a7082a1274175849789be0cd40a9445d8312144221fc3350831108e0d3843e88270ccc0b24401886610dc24343ff9622267c0df8b1c87fb0aa432143c98822104c02e43bf93a22c0c0818a6c875f0f9c22b437f880a0dc21bec2ad0c4e150411c437b858e0b243b1436984461d6a1a0c341007a211a1a0c8ad0b6622aa19dc54518290c9e231816084bf191c03e425d8f220ba2003c00711210776193803e83b30d04211833a82cb0ea41d3841a800f001c2278732800f001c41a82a702c9064e41885c482cb224c00388350f56224c003883502ca10a43fe8c05187a17442ef8bce82cb224c003883502c2001c41a81a90e65058624b8161092a13fa0b0cc0b0922125a03ac2a50a51001e4498845000e01d4111829708720ff203ac8450ffa1f0410e8c2b0f0e001c443816907ea05dc25e84630e66069c42181610b6a097c50885db17fa0774091807515a105864228c2b0f0e118c2ec8a1080eb0aac4484073834209f2003c8450ffa12f4615878708c60fd40038a110bb617642bd85b5187e01cc3e08223052e21ac21b807502ca05841df41658ae605bc0c9824882c321143fe80c504460a5c0dd87331102112c1fa88430d4a1a841f2815f0492098412e8499092a0dec1d9838105ea0bcc3c2801c82bf066c0ab4075908a1ff403987c1044621ac062891d18561e1c2318a110bb230fc2da84bd10860c041be837f093230dc12e816104c2156c2de834306360c7c1b98ab080e72114615878708c628442eb85050e66001c440844b05f22242003c3af079221143fe84bd18561e1c2318733034e0fd442186a50d421a8c34f8a110bb617645fe8515187e01cc3e08223052e21ac48e843703760314200888b088a07fc22e847908ee07640af816502c20c841f283ff00ea0efc18584f1060200741bf80a706d2001a200c84504460a5c0dd843708661a8435283f5185610041e08bd30ae60efc178801d029702ec0594073908a30ac3c384631422176c039814b03fa28aa0a5c453080214f4399884518561e1c0d383c11122052c22782ab038d01ce42287fd043a30ac3c38463142217642da85db0a2a2ff41d783c9097a1ccc0d388430d461a7c445844503fe11740ec816100e621ac062825d04ca11e43f78476837308a40dc829894232f6c3fe484585621f044488733062e17145df8843108a224a4ccc9b901fe2c7a48ccaa9023a27fa43cc14d123121162a587fc9087224c16387fc90830bec2a9483f88ca1e62031c06307b520ee15882cc90670b1c3ac4831977e307a3f5c1af0fd520961518706800b0a9400247df93322d3a3d5c2bb0ff913ee22d84fa8ee30c2c3cc475b85620a4a3a4c09700f91c4602c80570832138a36ec21d0a1a08e222bc833026a115c41f882506ae1b742e7850707411b764218457107e11041ee82af0e21115e22b883089eb0b1c3564457908a20cc412813508ae12ec1cf8385108220cc4218135104a115c1cf8381089a13d441d84ab0e221f7c15786dc88af210c2c78505070e124422b4723866621e22c6c4bb186113d63ef840b08a6138c4128c6b04e611343b887ab058a12b435644578b1a16645df84a5095613d4420883b08ae118c43982110ee115d619983cc827b05ec09e457184560a622a7c51f017113a603484510ae9134e613806c896f004424dc051017d0ff626385b087f70ed462b85a687e7112c50943f1874e29121f0c4a114210e8e225875a873700941f9436b88961d6c0a68c7285130fa444c420188020802142c22105720a12141c1ab050509ae17882fe8363119c1a841af98820aec2b881af0bae157c07d854e835f310427482210bb21d241d184b7094e126c15d85b51626177428385130ae22a5c14481b1035e06a4391826b151e133a135c605094e12dc1fe83fb0e560e141b583690736134c1f0835904d60fc2547c3850e551d263a48b1b05111d262b885d70abe1d242ee8507152e0a240d4872306ae2b5c395428984420aec2eb855f01f60a223a4ca8f0e912c6e2b881a503521cf41d384530b6d2c4e01a803304bd2a5e54b8571854e15c254bc73505462a5a268c4a909a1153e11082890a9e06a43724add818a1caa56bc38507352a5e2948c3d0bbe31022b8c4b7094a001611082bb000a319c54b8570959b014c028827c9567041c4cf4a9f859a0b8a2b8c0050ae12a5e2e2842917b2301254ac0b1019915762ae828294571194515442188b610821efc44107bd2a4e0288218952303cc09d4a8f854614a2546c1a90b451d062e282a70e8129ce15585709457114c5154a45875210544ac443f887e)) (q (ReplayFast.packedGroup 6 0xeb40bd84dd09be053c0cf8411042e01740ab80f1049221a43d3417b903e0e9c00484a1075a251404d82150e12055c15582490f4d026e1d48813074e202c278881c80b7016c04d815985a225220a7c49d074e0ea424b84dc81cb0ea41d6819102e5026e21c84350136056404d80e500b6026c0bd82cb05a6026c02d800909420acc3c5824d0cc6053c07d87170eb6045c07f88b282f702b4004849d086a0e9c21883ad02be137424383f082b307d405380ad12b1039605680e4829f23e40f6819c81cb10d421c81f3014e251a056c009093a10c41f28c6b09ba0a2204dc09b0f3e0e9c3c684470956016c14d86e7015a1d541588779044206a42ae40ad81361b9c3cf83a70f1a12ac33d85cd0af610d421883a307ca121c2cb40a787520eb40ca817280b7026c0a7817b1276096c00484a1015a23a448d805b015a23a43aa81591256029c04787911211029e004893100b61d5405688e902b224ac0c487d7074e1f2c22384ab0f62029c2a384f70409029e00489310eaa056449581890cc6236c06d86490c8a0e9c2ab851d01ca14d41388943061e13240b280b900ae029c0644159874e1f2c00482d90422126419087d481cb19143e583eb0a6902b602d8009126212841d383a9075a00cc12b80d5124205cc0bb81ed03c62f8c0bc8195119624ac1248943010a19143e5855b07d6103a02dc00907520eb402d892102e605dc0f68be300ae232c434858911d2048c47b405b801224c411683a7075a095c474805b0192015c072815910bd016e116800912620e9c1d483ad075602b442f87f502b2250c02d83cb007e24f20bdc09b02f60a9c151874e82f705ec37382af0f3d05ee25083c302f61c5a0cec8f311ce095c47a414f875222a404d8795001212840a78931033a092c1f08663043d06761d48745074e225c1d6815b14d21f3a0a7c3a909420f0c153845681370ea41d681cd02ee24a40a7809b074e0ea41d68169112e067412d82b105a61f3c0ad8745029a244c48288f103a203fc464878b1171096e21c84a1052d053e04d81cd087212840a78169033a0b4414b414f87520eb407b409b829e0ea41d681cd02ee026c494421f91d2095c490419d87520e9c44b8439075a143c3e7874502b621e20a7c3a9029e05a40ce894905a2251415388a8833b073413f8009153e0ea40a783a702d2225c110829b050630f42e88c771151053e1d483ad039a03de0bb89288137115c0b487788013026c4ac8509013610d41d3843107520ebc0a78009090e0a24451881904e605a43e8829d122100260a783af0d3e098421c84a1075207f416a8291043e002445188191096130423082b704b500260ce857501ee09f4250869f08720b5414881fd0862026c1308435074e121410b80090662311435d86d70c161e1c325421f833a1a7c2ba80f7013610d425083a708620ea41398a0b0512121410b8331188a191c35d414f875e1a7c2ba80f7013610d42508431079a06740a7827314160a242428c6b042e0cc4314805c829f128434f843905aa0a440ce81fd0aea03dc13083a70986053c13e83ed1132212c3ea82a1043e1d2a1f6c4310aea026c21a848518d6085c00483310c522f721e6c3af08621a7c284809b086a0e9c1d6848705121ccc3cd827904e6177c0ac87d510960a8414e8916875f1a7c284847107da09cc1d785970bbe1a8c1e643af87da09cc2ad83a70d3e0f3421c84a107520fdc16a82910e6e0a841d7883c8e6f1a7c4a246a38f2e25121fbc3f70d460aac495469f81362564284869f059e0b6c04d87ab0b2e166e494859b12911cce1e688ae8d4707fc1fb4597874e0ea43ca879b07ce1e322bac09b093a136c2cb85748d3f10d421c82db059e07ca2efc435087212841e182cb05b607ca2cbc4a101361eac21c8431086a121c16a8291093a136c39989590d3e1a8c034817b117915d6144895886430f9c4a1428987da0e9c1d483410512228a0fdc1fb06460c844a741fb83f625522b9c3a707561f4a288c447095623042d3450987520eb43d644ff86ee22fa1e6c3a70752177a1b5c95912960ec448f429d913214443ea414f874e1f5c14e884c81370dac15a83a70136220c27f814f07ca09cc16587c51072165c39b436b886a13fc21c83a9075a06840b981f3013620041d38883029e0f9413084a104e60b6c3e282910e6e087425788950f2e0daa04dc4ff029e13641d483ad034205cc21a8439074e10c413d857305aa0b5c28481f50fc2026c1998533079915ce1d483ad034205cc21a8439074e07cc2b982110ae9166e0e7892e89ff053c13987f509fe053c13987f507520eb40d08173074e1d8c494891f02d2166c3c64763874e202c0a782730fea1e9c48f814d0e1113fe1d383a9112e1f3c27f87448d0b068424e83a707520f3462a87848ae7053c13987f509b210e425083a70fc20b7414889450ae6247a2cdc755029a1b9a0a7c3a9074e10540d0841308361f0419a830f08e21d8c1d68173086a10e425084310916057c17082d50fc20a440a7817b0e9e0a9c38b417b85460abc426414f829e24244a0893f122e24840708091006a05ec1b045978746165c2cd464b8c96087c3424843866a1fba3a6c74d106b042407f88d28ffb068420947ef833e059234fc3a707521a7c39f46a3874e0ea435188588f8310d421882db09151eae21a8431188d) (ReplayFast.packedGroup 6 0x2d041698109161108de025802d005e0e6c3478631062e087413382ab0b9617142868513177e08dc2688c1f029a0f941e2861c87371294256863e85df0cbc31b420188a60802150c02b005a0ac45ea4201805a00bc10041fd805600b430181af03e62f542f741f3856217ba0edcc0907bd01d622d82c70a4d001625e800480970eac02582a1005e002c01686570cd219441e281ad07ca193c32e82ef08b616342ed851508ea0d5c32a404f805e1adc0d686c88097012c01782a10756002c024802d009a013c03a86b7078a06b40ed83e508061b242178433087a2f8422d860707361a0416581f303fa0ed21cdc45b05462a3203ac3ab00ea0e6c2f983b30bee17741ab850708910e6e150802f0bf606b4300407587560f3c03a85d7076501d6150800b005e157c2828075062e0f2c0d6839a879f0eac1e782af07c10ed623b83b50b550f86005845b089e0a840258049005a00bc026804f151a0e6c1e2840303b60f945f0842f08660f8423a847703fa07cc165867506ae19da1f0c5ad0a0a0f721e7c00b055612b41638420875f131420284da87570ebc1d585a70cd10eae1d585a70d510eae1d985dd0a0e0eaa1e6c0ff01fa25ca1d5c02b005e0eaa1e5c67d0d9218bc18b863c878712ac1c343af875e17141dacbbf07671d0c00543af805e00ac2e785070caa0eae1ba838117810e6e31b862f0cf10e4601983ce86db05341fd42a1809600ac017804f05410cbe016802f08a6076a192c14d0b51002e355800b009600ac0648699009200a409d81350b220314336432187ca0f12177c43d088e11044ee86ae85430e5c1ba428992d628c407f8a2284d7037c52a41fb888e113c2fd41e38cd2190c13386ce830f0c941354153833e0dd204dc04105ea0dd2041c33302a5018617783068083252c1b6894b074e0eac020832f05fd0106030817900820e9c1d681570a122152030c94b06e6018447083b303c501860f18061129615cc1cd81e300c2252c2b9837310290186020894b0ae607ec04d808303c60384130837300c20a240c387c9053a03a4407429d81fa240a144c94b0ae607ec020809b07560e9c1b9806105fe016402a808303c603843c5806b00220a2401180fd0f9223ec1bb80c911cd0a264698119118d061e011802500420c8445840838a120a82030c94b0ae6078c03f808310360184035409b92960ea409640419296078c020837311c603f448040419296078c1b9804111b203f447a4041929615cc1b98289030e127427081e3053a07ec04d894b06e615cc0f18391129e23840488041073703f4438439192960dcc2b981e3025e1334003839910222052144c49d09c210d41d384310752008c14488e1032e1334244839a8137252c1d7849d09c215cc21a83a708620ea40188391099a1acc35f848501350e46461878b119d01060f180410a020e4447083b381fa23fa0c3c3a7075a05e41d9818d030e055c48a43b382f20ea41d6893702fe05cc49343af875e078c4a5810906e6238a1d7c1e312960ebc084837311b10ebe1d7849d09c2252c1d983b506e623821dac4cd000d0ebe0f1894b0ae60ebc40a83b38212078a1d7c37312950e6e35e809b0d610c8645c824511750c3e1bb838a854300dc01a8924853b038406f89348107024404142898046009446b4283813a067a0acc159000d09fe22582a512ed09f621a835082a70e9c1d4815284e30c5447541538906054a12dc4710831078e4a581e304b60e9c1d582ff00aa01ba12dc8b706e61d3210fc9590a52254a0f1c94b074e0eac61282fe83bb10d41d38431075210543f7848a834702940cfc0f50275067604e813a82f703b409d40f181e20cc41cb4159874e0ea4406414f87520eac0ee40f7812e04ea056c3a7075a057a053c4af095a1cf202dc43508621b4402d81a3090d016e02d843118d629040ca841280b71274284805a81370fa41f3834080b7029c26e4009801224e404d805b04a60ea41d680f700b60ad400480ad12b210d421c83a70752029c0f98211029e105204dc15902f606743d382b10fca016c04d82bd0ecd067604d876702b2207c38481a702f60a6c0fe83a910260e9c4058009093a053427e853b0a160ed41f983e50339026e0ac821102b200240a7809a833b137440e415980b60ad41d483ad02b205dc2cd876682b3002402d82b5093a10d421c843103e6029c26e84870135016e02d8159033a207c0cf849d001213743388431084e010c299419f874e016c0ac819d033e0a6c24e800909ba137c19a84c9075219ac3378819083205e40f1821f100224bc49c890f12a6023c06f835b17ed087e1d4881308b20e9c405844707ca0d4c3b08c7683c7016c0ac819d033e0b4c4a4419f893a002426e84df066a19c41d3880b09420ea4175881f01ea078c0cf841883c710d4218848b014a14ca0cec159074e016c4058009086a1284218819d103e026c243848b0826067e0cd82490e121a843d3419d8752016c40983a7101620741f483f112920b4c02d881d02b210d421884710d8a122c053841302f2066c0ce829b074e202c25383a910260fa4335866f001224bc49c891f1252243c4ab808f01be207c2238c770b9a15ec1d9831b07360534061419d85360ea402d8813096a0e9c40584a707d20e0426785bb0a0a31dc40f415980b605640bdc66d0ce2002424e84a1074e)))) (q (q (q (ReplayFast.packedGroup 6 0x175c2da85050c4e1bbc11182970e3610e40da83870baa16c437084950e76131437f8727035e1ce210ec73d05361c6c22683dd0b8a2efc053c0a7056a1cfc2a586fe81830d5c06042038e7e16cc39e4157844a055a053c6ff014e1c3c110873f057612f439e871b0e7e11343a086ca814f1cf439f86ff097a0da4377871b014e113427a420190321fb41ab880083fb150439241f796660ce459c41db86ca084c03c814d091507660ed858c8393035c18a830e835306d416581f6834f131420184dc834b0f545f1419385e6007208ac01702a900be14d8025004606a4158802f0d4e190430281150cce08740c986b5040212bc52141938c0a064c36386d30e86176c60682030d21064e01080250816114c3698c6b0cce188c0d381c9106214e208ac4510d2100be012802303fa00bc22785e7095a17ac10e837c805f00940138023005e069408a86330bea1a1c25684e90dba194a08ac1930042008c08a82f8832718ec20584530c8a31ac315860d03260f720d2c021004617e431a869b062e045608a85ce805f07640108025004618cc2fa84ad062e17342e5853d0a1a07240178239034a186410d82cb053107661ee85cf0a5608f20d4c29b004200940d486910be219cc2278270835300840128027054206a4226851107ba1734606853d03b20cfc1a9842b039217e42058453184506a6010802500461a9c33f8605035211440e4853f022b14ac08a42a18542008401286a70cfe1b1c30281a90886080c2bc81c8854300840128027089a0f742e68c0d0a7a0cfc21581c90bea080c2ff4271835209c41ee428588161212101c021004e080a13fc98113a60ddc4e642718a6e07220fec44703fa31da11ec0210046045609a811484070d5c0ec4201804a009c25783b683fb315c012802709560eda002c0050d0907e600283c883e7001424741e9800a07e20f1c0050849075e0028c44803b001400e405d800a01720e3c1c10185058e06a8162838b27140df8b52832b05d42e4819509c5070e101812902422a2a0d7c2c30d85013607a804c835700dc138416b81ce04ea030c31100c1000606b800082c7009c0b14161848e07a20a8c2a7050905362178350827b0d3c21d4099869e026209cc00517b904de0028722816f05f401980d7064605440b5404d984a0e5a025c0ef04790126010808107c500be22281a703fe071a016c0250f0500a60db807b00cd002e229840b07810016002800a803f2df44da81c31695003608480fd130900160028029003e012c024802d009a08645a54005800a007c364802f001900a6002801f0d920034014802f83fe181a015c10315bd00a605b800d08c60014015802d0052190c15082730cd21a0412881ab0536168a014c0050c0e001400f86c9001a118c273804b009200a4017804d034e11140a682190d6e2e044da892d026e16b43498337085902de002801f0d920034231802b005200b401786cf096604f452689b50272181c0d381c3016e190c2548233029a16bc19086b6816f02dc006413d8092007c025804d043104e6002801f0d9211143034137805a00bc4ee83c5087a248a027c235046626da00fc005003e013c09b86430272053419786b68273001400f8029005a269c0348692809f013c00f8029005a06f2027c04f05360014015802d0272190c1288bd50cd209cc34081af0d9d04e6002804f003e08b41fe404f801a007c0d38471000a04dc09c804f0d6e080436080050d9e12cc32184630cd2078c162821d03ad04e600281370c86003400f802d029a04e45a582d105922d5209cc02d16a504de006801f034e02de2318005054219a42d18680803f0014303400d80961894002c04b001a00142e28bbf0c2a307c3274005801a0014220845b0b4e007c2ed8515009600b401786150d120f141f28a3d0be5007e00283df092230c2006c01f000a116c05b858d0096003205bc3570882012c016802f0bb6175c28a850508ea11e41e183e5078a18740ff85fa803f0014220801f0bae14141ee82af0bed007e34a84bb18620012006c617183e1942002c005001a18f425681fd070e17145df804b0c42307c32e400d845a012c00286210bc607f4226802b0052007c006802d005e01340b7865d183e175c2ee85050a0e0dd434e8381073e0f74224810b021a04e409b82af06aa258c09e8964800b0cbc00281fd0096058430785e50c3a0c5c0a685cd0af62f141d182f70096179430783170b9a14f460682ab0bc211340158029003e00b40348bc912c6071421580b703160cf430d8359081d058600281610bf617a41568c770b8a2efc60f85ec82c300140b082ef062e17145df8c1f0cad058615781fd00d231dc2e28bbf183e173429e81fd034e11340e4814d0c590016025832f0542058400285e482c307f419782a1089a118c0f985fb0cf2069c152816083e70cbc15081f3055e12ac2c98c770b8a2efc60f864c846f12ec3be41fd846e17ca0fdc46506fd07ce02582a103fa0a6c0f981fb0bca26a40d5832683fb00ac01682510bda09cc0fe4237846e09fc3464161857e058213fc32f00960a8413f80058c3a184c30884ab000909fe197868904fe19d211bc44f0096193c25e82370c4218f41628463095a29ca11bc04d009600340b7802b005200b401782370aee06b430a86310d121a2c16282ab029a05a44d08b431472) (ReplayFast.packedGroup 6 0x145e0c589ae81fb2c9457480fd14b1145657689c30206297a289ca1514ea040c4bd451190c22422286c19b02a90e3e18f838e8a13295c5738103137913f627e8aee8a0703b427944fd889a2982060c0c10b1912a653789d302062c12231c2a70951102623184e4850b114c142438988120e22151c29f05461eba14fc2a9053e0ab438a4407880e0abc15686f4896f01b425b806e88130ab415786ea880f1f5c154874e87131ee4154872a86e32c9c4e280ff15dd0a8e14f82a30de50c262358309080e0dc20b6c16d08120e220d3c273034d13de24f84de87db0fb427b42ef94c22c9c07e8aee850f0a1c58e420583120812150c2ef0542266c07e896c89ef28bc4cb81031581012611e83fb01fe10b2018c031009113c6125849f09b90a3e1478b7a89d72ba452c8103137d11e64db8a4f02062b821e0c3c108f210b21fbc17f03122d7a033c1bb00cd013e4b5804f1345047e08f83f684bf24cc12f409181222b2459581251511120624084eb155a048c50144eb824a049c4f242bb85762b2a1cdc99f073227420aec19b02b90a3e3ef8b4f073626fa0e3c189038d02ce1fa828f037602cc00e448193de2bdc0948a7a88fb120423e81ca89d3119c3d287d289af135c25144e7959627cc0938b2c823f047c08d81171555047e57a811f14f1024630f8090899f133c15682af0dd9138627082af054e1c32270c735054620da03ac4ad00e9134625586ac847308e441c82c70fb5133e39a82a90f85130e12a80008973035c0718a8281a7037c0698aa2896b12d432c8086896b0b1c043433f95ba1c1a15ec357067d074e0e982bc896726ec4bf8257135912be06a8a8889530abc37442c190561fac43141d3858212a20e7c4af039e074c4f444af93d6074456942a58efe0a9441643358ffe099c3e141dd886a10c40ee848486630cd41988488863b279c0e88a9a8427010418e831112990836106821300b912a61648772857b212c15e879a894f095452b449994ce272c0818afa805700ac526449795ea271c0818a628923124424ac495024a049c4f3449593e204a453e4491940a2abc0918afa891f2bf408b8ab0890707ac09e4479820608f21f9c991130204944e5426b94ce28a40928a1883b726741f98b1881b3036413540af88d2076a025c0af00950fe606883f886ff03441bf419d81da0672193c19b064d02de01280b688ef25d40df8a7e82c72c8c58e8a8b166a2ccc0c4816280bf017c5858185162d0f8e0f182b303720f8a23ac0230aa105760ab815c88cb169414a445984e60baa22bc2b305d50f36045808d1709042656183cd021228a21f6c3ed01fe03f44b443e992322c9a117c22f07d111565918a8b04ae2c52228c0fd02162bba11ac0d101b62a92006c00d145908be11a8a47045e28ea226c103020a2712225ca27021e263a084c1091321112655e8aa108e62ae2223c25904ae2e3a129caaf1536094c5524413882629e44f6812915e9104e223841313c5111e0938123155511164fc8ad902462a72221ca091606048c55c442f87f608f408b83b30c7211cc55e4425884a2b2c5458125165910b64da89d508e62742212c42515f6047c53e44258236140a1e0ca4d14e211cc53641198232281208ec3c1084a0472215c47107520e9c21f821e8287066c0a1411d93e2047453e44258232045c4f34421834e2f8a1fec3fd1639104e0928a0087fb293407e8ade87f72f9458e43f796522a1c0928ac687e706fc587400d87e6003407f896682af092c0ab8250846b0fa411a8231168d0cf6437890a811f00cc0474173803605ca144c33d038a0a244c18a1a87e7003450f43ed930e042451043298e9a22dc41a88b101fa22d213ec32904f90fae12a8bf687d32d245ba823314910f9e3ac83570eb90f8e115801c87c30f8c1f08a5d04662d421f1c3e1046208bc51f43e1969a294c11a8b8a872f008c013802112dd022604483e0811f00dc1cb4089811e02221f0c0890126022c4ce43df804600940108962879700cc1e543cf80660f3a1eecab5022e2bfa02fc18303122c32024c0490a2e017a1e7c037006a2a621e5c0350062277a1e4c9fb15be048c55043c592b625e409189848387070c5028b2d023a2aba135c0dd04d5024653d811f15ed02261e28089012226ca1e2c995011a2c621e0cacb13e6048c54543b781aa28621dacaa515ce048c4fe43b396062ce408b8ab887570ee422a42058d7208121cdc1bf014d0e5e01889e086ff02a4063437d875a10c425088fd049906061be8181031605f45b1418186fa2d640c08b7686fb05fc0c6818916b90d665b2817d16f106460c8816e867f0b24419433d838a04342aa4289820a041c4b041c593120a220dec18503122d2a00fc01f037a0712015c02b13690ce607980a5026d0cde32f8c1e865f05040aa40dd81ba03840718a2e864f0ef446e854886430ef41e8430f89d616e217bc05715250bbe5128ac50212262a162c017017d0afe25e84b909761fca15dc39916050aae5788af50672262a152c2b7057e1fb2150c10301fe28ca13cc36f0dbd09c60ae86e304f2138a11cc2c1047108f656f8b0308e62c1a11cc801057220e2112c2c705921d4210ec027004a00844d24203840620e440082b70f11080e101876d058a1f6a101c2bf05761d720d7c779058e1d5a053c2030e1e1cf410e80a70bb2)) (q (ReplayFast.packedGroup 6 0x10c41d6824d015a078447e4009805200ac0048001056210d4250843100b60b6c0cb8211049a283c041848510861f8411c894881070394041814f069203c4109808f0fee0dec19e405b805200ac21a8431090e0ba401bc7fd091500ae014843508620004168843900b6122c1a481f5107500a601482dd05be0b4c0008163012e1e2c026816b027605ec1a683490056060428483bf0656254415882d30f16025c0bd8499096a171c612803905ba0b7c06f815506ea01ec12682fb07c500ae04b813b019e0d3c1a4817b02d6171c612878b000208b42388463017e00540aa807d07be07340c08509093200ac1df81bd01260c7c05b840f04aa00dc55b416380520b4c0b18663092106065828abb024a2eaa0b1c02905a60b7c16e8163093e0c3c2484163809a171c6128001049a05561ba879d064e05541b384a9065614220aac467091a121c274845311b9048637882068237198c08440bb88ce0d240e5848a80e72ea41cc8baa8053001c01482d10cc61092014c001000e091c11f824300e60ac433182e9000202ec1b9811d0f1600e416681ed02920d3401481928227094c12a851c800f04243c58006817f10ec1ba80ab88a60fbc3e9848c80e701cc21b843313b101ce21b84330002042412180730156072c17440ab80e602ac08440b783120824630826c8157198c0e140738002042415882bd004f198c08e401f87ee0d6200bc4e70242046c4f8400180021e2c3ce800780de01b4028801101920472000c001094202dc21c829705320b4c462890f01fe240a000c01f0f6e009c05b8001184a171c23c80ed02f60c1404b849101da02fc11580170f6e0b4c14b843308860f2401e837308e6154c20f8a0d047a048c224400186e2007c01380b70f6e00f421287b706de281c08e80b705360ad416582cf05a20e6c1438349069a0624044842f00261034003813515162cd422a80008027004c00b849b00f9007e08485c7016e01cc61585c1004e007c17180a30431007e2e3812f056a0b6405b803d09fa02dc1fa840702aa133c22d84fb003e044c2ee83570a0e0e7c1c483850e4101ce08482dd016e14242e382d30372055416f81bd0f221264248826b07e6025c1a4834d02060f340cf8a7d160a130c5804007800e132c19a84ef0b8a2efc27c80731001009e0558c25004e03b40bd8305008a025c0ee4027804e02dc0558c250cc230ac0c0816309fa12a424c8389080e0e141bd418181560b6401380b707ea171c0aa83df08ce1e446128661185605bc2e0847103560a5c60e849f08a60dd40c383cf078e081c20d83050302033c27e82a50712007c254802b06460b1413f41ab804e02dc05585c118560fd42e3816f184a19843c8816305b205541ef828f08ce11c42198463008601941828343011e033c27e838907ee007c254802b04fe0e0c1624163899e13f2055c02706e102664cc8ae2804f02dc0b181b9004e30942e382df05ba0554055809907be14240de8491012e067c01580b7037211c42338349069a118c1df82070532024c24f883f039a08242a384a903560c7c4868ab6813303b405f830504560262055c1e901ce118c2b880c880e7099c3e2402782c602dc01382db021215a41158299086601ca04cc4630531009e0b182e90422085405b81b902121edc0b7836f140e0e6c0fb847d01320d3423f845106e6133400380ab0b2a009a0fbc2e70211058e05b828b051a0b3c16982d102120e6c143818906de1edc238846708760dcc22984a3098e04741a4834d091a02241ea86e3079e0874223899f03ee058a223c44b0766045c2498b04876f059424342bb96da111c55740b785760acc25b80b708f20dc2177c34903850b9e3db81c2857702dc17382bb014605ac3c582d909210b9e15d80b705be12e215dc2b301bb0bbc15d80dd146d02de17380b7159a01ba173c0b7076e03bc2df80b7095e0acc17344af859e0dc21dbc3b7016d01ce0398abe88af0b040bd4207891a081c24543d9813a05ac3c5849086570f041a084cd13aa2c1c0818a708583025c2484201984a0d9a05bc4570f3a0acc05b84b883e30b0443340b7896e1edc22b85c7184a03b40bd830500fe025c330820101da02fc00b80190f6e073447687e9007e140c1e983d902aa07c41698203174a2d4c00f8aa916fa2da405b8ba283bb03b405f801903e607740d8850307a60caa100c2cd0921034e10080d3095e2c8223cc0a302f511464ea8b3d01fe2c1a1dbc5c102110dc62288370856f0274548428f856e11e20e9c1d30ba60a3a15ec1eb0599037e11c82bd01bd0a8e0088569054508d611a83b68a3b09645b2445188a22acc5654451820204344c8439b96462b9c07f89bc858b022c06142bb88a2041456540d5974227440838b0281570e6c07f82ba804f2c8c5458acb165a036c59c8b33133e2c540558027011a05fc06a40dd820228a206ac0d501b9015e0ba817700ae0b1225cc20309f9118e2198a6a889729f407f898087230c5418d8bae856f0adc083810f14410ade4b48105130d0a962258105020e25c20b8c3d702e10a8e04d8586853f060c0c4817d167d01ce077807281bb09541c840db81b62cdc18d8b2e81b70c7c18c8b3081b3036406e80da84070a8c14f84628403038425c40df854a080c100835710960adc3cd40db9642036c06f8a3486bf0c7c1af8583071d) (ReplayFast.packedGroup 6 0x2bcc04c84c517d22b4c0e7817d006102662648155011e09041398acf15c6061462440938626262c010803301ae07241bb857f117e145c1af856d03062be41558307159e0bb42a44091805a1e74046805514ee28940688023006600b402084c91316043c57482dd05be2b8c56d81890116024404b819f15ee138c0498af3061a2b4c12b8bf7063e0d1c57a409381a2008c019831509fd024624880558f2200b60468041005a198c02a82a0805b2b1409881330992070c53b878b13160a84010810d15d200b404c80b701260d241b7811f063e024205bc18502fe2b3c0b08ad2812700cc5fb80c5117e0dbc048402d94ee00cc26480ef06de090c1b980930122053c578811515f20c6c6318acf005a1612046c08d02020a843318b2d022e03fc4be4093893e08fc05b408d820201043c884c90922025c0bd813b1522067c0678349092e072c019808d12da26e44e48023020a0c7c27582df1362062404981dd08e902360198021020e040c04684eb14ca294416f831f1496059c0c481dd818a22fa0e5ca17020625f2080c3d900a9010600080090cb601040e580fb105e1f6c0628aa7020e0414080897d142e067454241cb80122ba40e5878b131604340878ac5032e28920e5c00900020104248410b839604040858a2483af075c16382c30f11075e3ae82c91001074e04a8108835f0b0c2b341658456023a035c40b00d502be0d4836500f202bc186816482731ddc0d7876d0272167c3b541af827212942c785050cf61b6a09cc7770ef204e43b981af09f6175c282830282731dd423387770ef21d5c3a185d70a0a002c3b783c30ed1002e229800b035a102c17e887301e2050409c8561097d072e5628105146506f623587708373118c01c8400836f131426e41b385320a4c16f84628363085c0d4403980720ce2059c039016506ae01c820c835300e40fc41a3807207ca0b6c03903c504e601c81d6803b00e400e405d8072017201dc139007300ec01c40478b1a05b2022c46902c900ee0238045027500e601c803a82d3118426081690675066e23781a883332c0c5d080d502021e7459c407380e62cb208ccb2d02322bea0cbc09702f5032607386630192089c12541158ad2066408a41938f160dc2093c193163a049c55083c915be04945bf809705a605ec0cb8b7c824f039c09d819b05a62dfc56f8097024e27ea0cdcb7d15be198c0cbc1051499064e0978639025e198c1fe418781521824119854e807700ec08e418193ee095c4f340a1814209e20b1c84f0302058c2e28bbf10a21d0c3f341818e32213c0c088210b6621420c0c62f0ef6213c15780bf09621024428416d9872105a0b2c46303e9058e38c83170f65056e0c4820b04dd001600284828177001405d4159800a276a0aac0050a05053e00284d6827b00145f74137800a04f2078c0051839039600289f481bf00142db40bf800a16c205bc00509e502b600284d480cb001403240a1800a2fca04dc0050875023e00284a2810710cc21b848480ab1e2c02a406f864e0932036c2b10b7901ae229848880ab070c06587fb0199005e15a801680832a5448e403784c208d2015c46d02d900160158005000100ae015803705c201bc2508479049500de037806c805700ac01b80ed060a0104015803706de10c421a8487000a087c1a087f7048a06740354041805600dc00280ed086a0e9c21883a90106105201bc06f00560dbc01b82eb048a0104001806a808310c421a8487074e087c3f0887f111a1cc41578040806f00141d383a9082a00dc175402b813600ac07a843508620154198808f060a1222047c0050b8e059202ac06f000a0e9c1d48415011e12841d383ad00aa056a047c0050942093c000406f800a002202ac055049501b648789450202240a020c041122e0ec44a1406b80820bd41d380ac80ab010417a8431075a066447e4005800a015407a830500aa023c23c8431086a122c037827300da001424e84a1074e0ea403584dc80df023c02a819d00dd023e002805501ea1b54250800500aa01b4141804105ea10c41d6806f0496093c26c827511f901be03684350862122c02a800500820bd424e843909420e9c1d483ad02b6171c0cf843f0856025c26e82d703660a440e9406d80da01540d1800480db015416f84350862122c02a8005093a0e9c1d485c705ba10fc26e405580aa0ca40018055065200143c5827c80d709240cd843e80ab0dbc002400f83360922002c49d09be0014352809b08721284007806d04860b3c14c82b2801f026c077849d09b6003c21a843104e60a8c1ed806a801f02840078136800b01bc02a8045014a00142a1406f893a2a4426f406b886a10c4245854500d501b64308511116e041c477401580120054014c66301b9005601480090002005411184d2802b005404f8028802b00a43c5846700de02840d881c300de028402a878b059a01b400a81b7007e07d41eb848c80b700844c9402986e20026004808f033a00a40048001011e091c02d83a70752105402082f505be02b61b5854d014d023e01483a70752016c20a80090002171c02082f505ba0df2041c3050915016e0148009086a10c416f8c250b8e0eda01bc435086200dc243402b921e0a7447240098052002448783f1026a0562004c02900b60004015800880b71f043fe87aa8057198c02082f50942))) (q (q (ReplayFast.packedGroup 6 0x170c2678389097630c42ee8507073e02441c084f681230a5c21983f50b8e004461284630166023c262884108320f042e1802280f309cc0404065841e01e40cd405b891a02442454025804a016a023c2d1024d00663ec882d0e860064411882b0bae14142d34019825620a400c8065104d00660b1882d08b620ac22080190f5212b41568236803304ac41481a70e1604ac414801908161c2c0238826803304ac4148047104e114c2338019090d011e0b1882d105611c402385d70a0a01c2095c82b0e16113c41684a5097a13d2094c2270295046e3c5811a824721241108816824308ac00e406380c6118a08fc98102462642060c6fd014f1c1c38486fb026a047c25584a5014e1c1437c80c100ca1c0a08fc7070e121bec09a84bb0b320764381859f0e0a16741c086f90e0e0e1c2e28bbf18720ebc3804117818a207a037c277072a02f408b84e300de0dd208cc3a30105015602a824c822f08ec27b41158ac6031407d81350255019607c80648227198c24c410d8666029402e410b86ae0662045c08b03820812041c7f110121fe440584bb0106168440340839012202c04185b30fb9020e4048083055e029a041c10b100a1fe4404880b01f212ec01182b1014e1e8427284ad08be166440180831885042e40588090216175c2828071014d042e2c687f0801f0684007410583260472080c1a9091903fe00b811881fb004409340e781ce260205cc0e71302049407689cb05a625cc0828022810302e404b82dd05ae008c1018081092102e605c82dd05ae080c040825f092102e616e80228043008405c40f98022006400a40f780320ba2079c97b13820ddc4e140e181c2312a051c1bf02b5024e1c88bb106222ed2030c2b300c1021604980851149024e4fc808b12b9020e1a9840509190196233887280b3006415884588033085c10a8083012601640328011042e085404180a306ea138c07c840b05fe00640664065842e085404182110cc6028c271847f08f60194008811c8127028c049404181e60102077c10b01f902ce14680b281a3006c0de40c785c6004417240b98116071a035c06b024102de0c089fc8163055c20584f081470e4c1ca805c8107085c01d84110146020c16a82db052a09cc16d80608147085c1b1803a808303d4388401185be008c008809f05c2028c0bd82df0b7a008c00882d908ca101c02082c918561d941568224813f027c1538824813f1bdc15787e2813310841e840938362138a008c479002100e608982ba8023004416f82d90046027c020401185be028c17082d90072024c04c8023016e16e400880b100fa0a4c5b28ae713fa0a040ea8138816f0b6417082df0072024c04c851d154902660c887a30131024e01c82e10f222a9412c8b6503ca04a44fe403980721e4412a82e105b2094c0f284908073024c05b8231007102de170809900da0894054c2c30ea9026615c82c30271024e04980a302d5024e16c8a6714320b842534081852608ac2dc40618406008a020c9cb021e299a01cc2df004500a60b6824c8047008c05b89ff010202144e2809f16f9008e06b8ba3007201845d0831f00522aa40778a6101520344019809306ee0e145cf8023017208b40008041171a138c04c80f708e9010601c80d700c21594077804114c1026606b80ef04c205fc5cc84f7031e2da2011c0d7174600a4554809306ee2e7c0308ba1063e03bc53080d1004600cc28f8c3501322e340c3817f031206345a98b6916fa2e9409f8171069602440ef809a813300a4554803301de298401180d101ae2e8c0308ba1063e147c61a809306ee2e7c01c856505c2049c0c5817d0201024e06b8ba3007201845d0831f0aca02dc4ff8029155203bc53080a901a200cc07f80930a321484291850106fe0e3409482690f1d024e0148aa9006603bc53080d10152035c5d1803900c22e8418f80ff0aca02dc4ff80b9045a0004264838d0afe148c1bf812904c61e3a030c0b70052035c5d18aa906862e7c1bb80ef14c2031c1f480a50152034401980ff01262e74030856f0ada146c2bf80b901320e3207fc0230f02132408640c781ae2e8c18a8343173d024e1968092816f2bbc3c580b71389024e0bc809301e6017205bc0ef0206298201cc0d7174600a4554803906ee2e7c1a6802913fe2aa40918aee807300a45548039016e27fc1f4812901fd02de08a808d812e2a42020c2b7016d00e601c80d7174600a455480ef14c2034401180330f922e3406b8ba300522aa40778a6101a20e2c2bf85810a46146c1bf8263113d00e606b8ba300522aa40778a610152034418f831b06460c540468ba1173a2e945cf80dd00722e3402080c70a4a146c2a48b9907f101060148aa904ae01045b440ff85ae2e6a07bc25701fd035e0148aa901ae03d4577812301ee27fa08ac0ef0f160712086c023186a000428f88a082032e9407fc30d16d103be57780d701de025c4ff802902462aa2077c17b01af00a45548b27022e2bba05bc44d15dd00a6014866314c22bbc226809d02d5024e5c6818501262d4a04cc4c9045a0002049cb8d02fe06345b48321174902461dd815e811b0c5418d8b9f05e22e7202ac14102bd010617883450b161d1c0a2809a805b01040168091011a01541b7817b012e02942098481063e29dc06b89eb033a262c010847915b601fc01984c90126) (ReplayFast.packedGroup 6 0x6740768197086e0c1408a80230042027400b80be804308f4083842c801f003416b800f0036138a007c00f001a0b4c16583f5081a132416b802700361e4427b80cb184e10cc3a4850d004a04540218885011e0d4c182834302f612c401083c5088a041c087811902590086067828f07960a7c0158021025900ae1ef85130a2a02143c9802b0f020c5452d89c102062baa015c0f3018a028a010c0cf025e101c26783890e3e1774283839d0706008407380b906ee2632012c00d05a60fd400782d7003613dc1658c270e921e442068027024e00940ff831d0182031403a833e804b04b4011400f801a0b4c16583f5081a0f9426482d7004e08b411180c911a2003c05f80cb015a065c0ce80ed02f604342628433008603540938023076a00941f381810272047c071808a804b07fc18e80c103fa031419b8728802f0f4c1a8400d86d2000401280f9001a02042e38c25006e04c409081e9092100361b4802501f20004006802d002e03dc0388072804b0da40068025002200a4615829301de03c41bc4025801a009400b8c2501e90096006802d026a0da40008025010200dc14c8131037612444428112804b00ec039807707f5005e00182a10cc60bba006c0390056003404a8016801b013c015804103ae02bc09a803f089e0ac401a82f90b9e141c01c83a106ba0d6c1cf838100020ad429580290536014c115804b0992257c0a1800d016a198c08881250099003602f802507da0364006812b019a11da029c02b0082075c01c803f056204d401482b5053206ec00b807d00a60cbc1ff404f8056010401482b100720ad400a803b009608ac14c814f01d5012e2b4857d03a6070a01cc03905ba01060158023015e0abc01f40398096004401582b5018e0a6c158801b0002138c07e8035015e00fc1f281ff0d0617141b68bbf00720b1c61c804108061d7a01cc4e30f1a1d9c2018195009e00e2025c02b056a012c06382b1003600042718099006a02bc01f83e506da020c16382c30f19012e15a80110246143c04040418182018c041850b0846172c1818766805700ac0148c2a805706d415a804b0152115c025801b0c5e02042e382b5036a01a4080802b023602cc0538173015500ae025801b0c5e0204034810109c6019409d80df0056010206fc1b50772037a080c62f000101a6025801b06e9012e3178001036a0ad4032819b069a0d2409b807b0f160404084829906de01a4025813f12bd040607b827b020104fe08b82f2815f02bc3cf82c3103d03ee23584c50f3102be16482c70ec901fe057807f01f504f61708122827312cc0838ad515ca095c53d413388aa0ffc0604131853210cc21b81b502b1032e14c82d3052d01d637580750e59014602880cb058102a62b885b8806b089405487a6806700d40198a9a825b04b415682a90dc904b636c82af0ea501c603b807080930124038412b80660faa08cca1f13ae074450e40638232030201ec0630079048e0dc803c81ef03dc01e4101820200f2020c471008102c6058803c80b3016401e4121836600f2057c0af0079046e616803c808b011401e40f981f200f2055c0ab007902ee05d803c822f11c41d5406b80d600f200ac01500790456231803c81ff0a1401e400b801600f207dc1ab007903d6238836681e311c417b405d80ba00f2075c401007903960fd803c81af068c01e40d181e200f205bca41007902ce072803c814f233401e4043808600f204ec47108390266205803c812f11a401e409188ce00f2043c453007901fe208803c80e3123401e403f807e0302034c2290241019e16b801b09bd017607c8400807b00f4043805d00ce212c3a185d70a0a01c43894067810e12d402e806710ee223c08a815080cf12d42ac805c80b7016c175405d902e22bc01e88751092048c07d805d058e1b34298852d0852237a02ec1351119016e063802785a200441b8805b004e037202dc1e7012900ee063802905d100ae0158309098a00ec213805c809f03a412e404d88ee2a0201fc2c705861b9a01bc2e9003613da014c01105a2109408d80fe8037006c02680eb099203d409d809d012e0dbc00880b3005200fc16982cd039a00dc1168060806f0a3c06b809f024e02dc01b808b023d00fe07a813b012e03ac24840298036013407a813b012e171c612830506de0044059803f018e00a40b78175028e15aa014c7bf11da11bc1598099027a2fa41858028807f025c16688ed17d20c340db401b81ea04ec04b809d0036119c075803f0079006e02680eb01ea04ec04b809d060a004401f803d003602b4246403f81660dbc036847109220b4c048401b984a013407a813b012e0274075806500ce0c141a8803f00360dbc09683010b8e05d4059806d00fe004401e81ad0086016c246843d07ca034415f8117092a0e9402787c709a21f32027c351025a0e5c1e58011074a1244169804f10ae1c741b6885a809f0a3c1f0822f03120d5402780c304ca029a027c0690552013a08bc1d7005a0e94169872f0f7a214c192887c81a303d41828011091a0f9410d8131022e03444368789111220040eb812a822f21ec3cf8117115206bc40f41318eaa1f3c3d387bb058604ae062816881a30e0417c85cf0a0e17f2033c4c501a20594047822900ce0072059c0790099006600c82a703e102460008791010204bc1008023080e)) (q (ReplayFast.packedGroup 4 0x2eb200fc0050022005400c8273003e07bc1b780bd00fe138a00fc00500b20b3200cc663023a004600280ed060a05ec612800f0022035c028809100fe0b32008c00f184a171c07683050022065c33180050922035c00282cd012e011405b806b0f6a0532002c0050012006200dc00f00c203a406440198036003c0028023004a309407a810b00310076063808d0921006e002801380120082002c02b000a30942e3807905a6004400d8027006e1994271805104b605ec34b824c800b001c331811d0056001c331801300c209cc01d82cd048e08fc014878b06920d34002807b03da07ac024811702920bcc094801c802700ac01480070cc61324158800d002e0dbc167828d09c6034c25b811d06920d341a7809b0026022407d81170a1a05dc01780930066007c0998047140e0e6c1d9845d186a112c09a80c50b0a0e3a016c9cf037e2d5a015c02b00b600ac01682730f6e0412015c0790056003c03080310036019c27181a50a5d00c6016819701da0044007802b059a067418280790cc6006c0e68023003e110c1da84e1013e0d6c09c818101c600c408f402d81ba003c03080790496127c03380dd005701e40634027801e0aca012c00909c2008a010c0dd0cc6041200bc2cb0019003e00682d3001e0b5c01380010b8e3094111806d0196) (q (ReplayFast.packedGroup 3 0x171c068808702ad003e008800b0512006c00e400b8f3a0082001c01100c2003c06e4001800a0004001803c800300040088108800300040088437000a005400982d301f209cc02e800b006e015200ac00f00c1004e00285c7027a02c2000c011000a03e400980090002045409180eb014a09440ae83bd02a500460088663084a001400880150032007c1a4836f00c21e2c2648663012202ec1a680ff086603941b980a1093e0a5c07c82cf002e09c40178057024e0f3c0698089000a0a7c0118025026a123c1ee80e1062200b406140258112036c0ed80c280470a7c1e780d3000a008c09a8132804713b41b0831f0632) (ReplayFast.packedGroup 1 0x280030002001c006806104e603dc028806f0275001e00082d30022001a001c0090003004400582890002000c002800f05ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18100 : (runProg 6 (evenMask 217) (s18100,get4 s18100 0) p18100).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h64 h77 h78 h79 h86 h91 h96 h103 h106 h109 h122 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u101 := (R u117 (R u109 (R u103 Z1911 103) 109) 117)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u110 := (R (R u109 (R (R (R Z2346 u77 77) u101 101) u105 105) 109) u125 125)
  have u111 := (R (R u109 (R (R (R Z2347 u77 77) u101 101) u105 105) 109) u125 125)
  have u46 := (R u110 Z2348 110)
  have u112 := (R u110 (R u109 (R u106 Z2375 106) 109) 110)
  have u102 := (R u110 (R u109 (R u106 Z2379 106) 109) 110)
  have u126 := (R u110 (R u109 (R u106 Z2380 106) 109) 110)
  have u47 := (R u111 Z2401 111)
  have u107 := (R u111 (R u109 (R u103 Z2438 103) 109) 111)
  have u127 := (R u111 (R u109 (R u103 Z2441 103) 109) 111)
  have good : Claims4 f s18100 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5493 u91 91) u112 112) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1189,Z7003,Z1189,Z1189⟩,Z2693,(R Z4174 u86 86)⟩,⟨⟨(R u4 Z335 4),(R Z5840 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1450,Z7190,Z1450,Z1450⟩,Z2901,(R Z4414 u126 126)⟩,⟨⟨(R u14 Z655 14),(R Z6286 u77 77),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1765,(R (R (R Z7382 u64 64) u77 77) u128 128),Z1765,Z1765⟩,Z3319,(R (R Z5097 u86 86) u91 91)⟩,⟨⟨(R u4 Z980 4),(R (R Z6763 u64 64) u128 128),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2242,(R (R Z7666 u64 64) u128 128),Z2242,Z2242⟩,Z3726,(R Z5281 u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5523 u102 102) u107 107),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u57 Z1248 57),(R Z7057 u77 77),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u53 Z2721 53),Z4238⟩,⟨⟨(R u68 Z373 68),(R Z5864 u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1507,(R (R Z7237 u64 64) u128 128),Z1507,Z1507⟩,(R u121 Z2943 121),(R Z4662 u112 112)⟩,⟨⟨(R u15 Z713 15),Z6410,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u4 Z1837 4),Z7439,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z3420,(R (R Z5135 u86 86) u102 102)⟩,⟨⟨(R u68 Z1016 68),Z6793,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z7758 u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3789,(R Z5321 u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5578,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1322,Z7096,Z1322,Z1322⟩,(R u53 Z2755 53),(R Z4305 u126 126)⟩,⟨⟨(R u15 Z500 15),Z6006,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u15 Z1569 15),(R Z7296 u77 77),(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R u57 Z3014 57),(R Z4702 u126 126)⟩,⟨⟨(R u65 Z843 65),Z6550,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1950 u46 46),Z7491,(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3534,(R Z5183 u86 86)⟩,⟨⟨Z1090,Z6841,Z1090,Z1090⟩,(R Z2608 u122 122),Z3866,(R Z5400 u112 112)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5704 u102 102) u127 127),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1394,(R (R Z7136 u64 64) u128 128),Z1394,Z1394⟩,(R u53 Z2819 53),(R Z4356 u91 91)⟩,⟨⟨(R u4 Z564 4),Z6150,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1649 96),(R Z7343 u77 77),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z3102 u122 122),(R Z5067 u86 86)⟩,⟨⟨Z922,Z6733,Z922,Z922⟩,⟨(R Z2055 u39 39),Z7579,(R Z2055 u39 39),(R Z2055 u39 39)⟩,Z3594,(R Z5218 u91 91)⟩,⟨⟨Z1158,Z6910,Z1158,Z1158⟩,Z2663,Z3907,(R Z5427 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5497 u91 91) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1207 u32 32),(R (R Z7026 u64 64) u128 128),(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2701,(R (R Z4186 u86 86) u127 127)⟩,⟨⟨(R u4 Z345 4),(R (R Z5846 u112 112) u127 127),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1473,Z7197,Z1473,Z1473⟩,Z2908,(R Z4490 u102 102)⟩,⟨⟨(R u14 Z663 14),Z6310,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u103 Z1797 103),Z7398,(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z3341,(R (R (R Z5101 u86 86) u91 91) u127 127)⟩,⟨⟨(R u4 Z987 4),(R Z6769 u77 77),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2252,(R (R Z7687 u64 64) u128 128),Z2252,Z2252⟩,Z3732,(R (R Z5297 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5529 u102 102),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u121 Z1279 121),(R (R (R Z7067 u64 64) u77 77) u128 128),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u53 Z2729 53),(R Z4252 u127 127)⟩,⟨⟨(R u1 Z389 1),(R (R Z5868 u126 126) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u14 Z1517 14),(R (R Z7256 u64 64) u128 128),(R u14 Z1517 14),(R u14 Z1517 14)⟩,(R u57 Z2950 57),(R (R Z4666 u112 112) u126 126)⟩,⟨⟨(R u15 Z722 15),(R (R Z6446 u64 64) u128 128),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u68 Z1853 68),Z7455,(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z3452,(R (R Z5160 u86 86) u107 107)⟩,⟨⟨(R u53 Z1032 53),Z6809,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7786 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3823,(R Z5328 u102 102)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5582 u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1336 u122 122),Z7108,(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R u53 Z2759 53),(R Z4311 u127 127)⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z6046,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u15 Z1573 15),(R Z7302 u77 77),(R u15 Z1573 15),(R u15 Z1573 15)⟩,Z3052,(R Z4714 u126 126)⟩,⟨⟨Z859,(R (R Z6598 u64 64) u128 128),Z859,Z859⟩,⟨(R u111 (R u103 Z2012 103) 111),Z7502,(R u111 (R u103 Z2012 103) 111),(R u111 (R u103 Z2012 103) 111)⟩,Z3550,(R (R Z5188 u86 86) u126 126)⟩,⟨⟨Z1101,Z6851,Z1101,Z1101⟩,Z2613,Z3875,Z5404⟩⟩,⟨⟨⟨(R u14 Z248 14),(R (R Z5798 u107 107) u112 112),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1403,Z7145,Z1403,Z1403⟩,(R u117 Z2836 117),(R (R Z4362 u91 91) u126 126)⟩,⟨⟨(R u68 Z580 68),Z6194,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z7353 u77 77),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,(R u57 (R u53 Z3123 53) 57),(R Z5074 u86 86)⟩,⟨⟨Z935,Z6737,Z935,Z935⟩,⟨(R u57 Z2097 57),(R (R Z7596 u64 64) u128 128),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3620,(R Z5223 u102 102)⟩,⟨⟨Z1165,(R Z6919 u77 77),Z1165,Z1165⟩,Z2668,(R Z4126 u86 86),(R (R Z5450 u91 91) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5501 u91 91) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1217 96),Z7039,(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2709,(R Z4194 u91 91)⟩,⟨⟨(R u4 Z352 4),(R (R Z5850 u112 112) u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1495 u125 125),Z7205,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u57 Z2914 57),(R (R Z4505 u102 102) u126 126)⟩,⟨⟨(R (R u14 Z675 14) u46 46),Z6350,(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨(R u4 Z1822 4),(R (R Z7410 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z3355,(R Z5110 u86 86)⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z6778 u64 64) u77 77) u128 128),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2268 u42 42),(R (R Z7717 u64 64) u128 128),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3761,Z5304⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5554 u107 107),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1300,Z7072,Z1300,Z1300⟩,(R u117 Z2738 117),(R Z4266 u102 102)⟩,⟨⟨(R u65 Z427 65),Z5958,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1527 96),Z7266,(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2999,Z4681⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z6494,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u68 Z1862 68),Z7463,(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z3467,(R (R Z5174 u86 86) u112 112)⟩,⟨⟨(R u53 Z1043 53),Z6820,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2576,(R (R Z7811 u64 64) u128 128),Z2576,Z2576⟩,Z3829,(R Z5339 u127 127)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5679 u102 102) u107 107) u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1340 u122 122),Z7119,(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R u53 Z2763 53),(R (R Z4334 u91 91) u107 107)⟩,⟨⟨(R u4 Z548 4),Z6102,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1634 96),(R Z7322 u77 77),(R u96 Z1634 96),(R u96 Z1634 96)⟩,(R Z3074 u64 64),(R Z4728 u127 127)⟩,⟨⟨Z887,Z6666,Z887,Z887⟩,⟨(R u103 (R Z2026 u101 101) 103),Z7525,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,Z3575,(R Z5193 u91 91)⟩,⟨⟨Z1135,(R (R Z6873 u64 64) u128 128),Z1135,Z1135⟩,Z2639,Z3879,Z5412⟩⟩,⟨⟨⟨Z281,(R (R Z5809 u107 107) u126 126),Z281,Z281⟩,⟨(R Z1420 u32 32),(R (R Z7172 u64 64) u128 128),(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2859,(R (R Z4368 u91 91) u127 127)⟩,⟨⟨(R u68 Z587 68),(R Z6238 u77 77),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1689 65),(R Z7362 u77 77),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z3182 u46 46) u64 64),(R Z5084 u86 86)⟩,⟨⟨Z966,Z6746,Z966,Z966⟩,⟨(R u106 Z2177 106),(R (R Z7626 u64 64) u128 128),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3647,Z5230⟩,⟨⟨Z1176,(R (R (R Z6931 u64 64) u77 77) u128 128),Z1176,Z1176⟩,Z2673,(R (R Z4141 u86 86) u102 102),(R (R Z5475 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5505 u91 91) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1231 u86 86),(R (R Z7052 u64 64) u128 128),(R Z1231 u86 86),(R Z1231 u86 86)⟩,Z2715,(R Z4225 u112 112)⟩,⟨⟨(R u68 Z366 68),(R Z5859 u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1499 u77 77) u125 125),Z7220,(R (R Z1499 u77 77) u125 125),(R (R Z1499 u77 77) u125 125)⟩,(R u57 Z2928 57),(R (R Z4618 u107 107) u127 127)⟩,⟨⟨(R u15 Z707 15),Z6366,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1831 4),Z7428,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z3412,(R (R (R Z5129 u86 86) u102 102) u107 107)⟩,⟨⟨(R u68 Z1010 68),Z6783,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2472,Z7739,Z2472,Z2472⟩,Z3778,(R Z5308 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5571 u112 112) u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1313,Z7082,Z1313,Z1313⟩,(R u117 Z2748 117),Z4294⟩,⟨⟨(R Z464 u42 42),Z5974,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u15 Z1565 15),(R (R Z7282 u64 64) u128 128),(R u15 Z1565 15),(R u15 Z1565 15)⟩,(R u57 Z3010 57),(R Z4690 u127 127)⟩,⟨⟨(R u14 Z773 14),(R (R Z6530 u64 64) u128 128),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1937,(R (R Z7478 u64 64) u128 128),Z1937,Z1937⟩,Z3527,(R Z5178 u86 86)⟩,⟨⟨(R u117 Z1067 117),Z6830,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2598,(R (R Z7836 u64 64) u128 128),Z2598,Z2598⟩,Z3858,(R (R Z5388 u107 107) u126 126)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5697 u102 102) u127 127),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1358,Z7128,Z1358,Z1358⟩,(R u53 Z2807 53),(R Z4350 u91 91)⟩,⟨⟨(R u4 Z557 4),Z6126,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1640 96),(R Z7333 u77 77),(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z3098,(R Z5057 u86 86)⟩,⟨⟨Z914,(R (R Z6710 u64 64) u128 128),Z914,Z914⟩,⟨Z2045,Z7567,Z2045,Z2045⟩,Z3585,(R (R Z5210 u91 91) u102 102)⟩,⟨⟨Z1153,Z6888,Z1153,Z1153⟩,Z2659,Z3883,(R (R Z5419 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u103 Z317 103),(R (R Z5814 u107 107) u126 126),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u96 Z1438 96),(R Z7182 u77 77),(R u96 Z1438 96),(R u96 Z1438 96)⟩,(R Z2883 u64 64),Z4398⟩,⟨⟨Z595,(R Z6258 u77 77),Z595,Z595⟩,⟨(R Z1734 u42 42),(R Z7368 u77 77),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R (R Z3234 u47 47) u64 64),(R (R (R Z5090 u86 86) u91 91) u102 102)⟩,⟨⟨Z970,Z6752,Z970,Z970⟩,⟨(R Z2210 u47 47),(R (R Z7642 u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3677,(R Z5234 u127 127)⟩,⟨⟨Z1180,Z6972,Z1180,Z1180⟩,Z2678,(R Z4165 u86 86),(R (R Z5488 u91 91) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5494 u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1192,Z7004,Z1192,Z1192⟩,Z2694,(R Z4178 u86 86)⟩,⟨⟨(R u4 Z339 4),(R (R Z5842 u112 112) u127 127),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1469,Z7191,Z1469,Z1469⟩,Z2904,(R Z4418 u127 127)⟩,⟨⟨(R u14 Z657 14),(R (R (R Z6290 u64 64) u77 77) u128 128),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1773,(R (R (R Z7387 u64 64) u77 77) u128 128),Z1773,Z1773⟩,Z3325,(R (R Z5098 u86 86) u91 91)⟩,⟨⟨(R u4 Z982 4),(R Z6764 u77 77),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2247,(R (R Z7672 u64 64) u128 128),Z2247,Z2247⟩,Z3727,(R (R Z5283 u107 107) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5526 u102 102),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u121 Z1268 121),(R Z7058 u77 77),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u53 Z2724 53),(R Z4245 u126 126)⟩,⟨⟨(R u68 Z377 68),(R Z5865 u127 127),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u14 Z1508 14),Z7243,(R u14 Z1508 14),(R u14 Z1508 14)⟩,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R Z4663 u112 112)⟩,⟨⟨(R u15 Z716 15),Z6414,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1838 4),(R (R Z7443 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z3422,(R (R (R Z5136 u86 86) u102 102) u126 126)⟩,⟨⟨Z1018,Z6796,Z1018,Z1018⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7762 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3792,(R Z5323 u91 91)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z5579 u126 126),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1326,Z7098,Z1326,Z1326⟩,(R u53 Z2756 53),(R Z4306 u126 126)⟩,⟨⟨(R u15 Z506 15),Z6010,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u15 Z1570 15),(R Z7297 u77 77),(R u15 Z1570 15),(R u15 Z1570 15)⟩,(R u57 Z3015 57),(R Z4706 u127 127)⟩,⟨⟨(R u65 Z845 65),Z6562,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u111 (R u103 Z2008 103) 111),Z7492,(R u111 (R u103 Z2008 103) 111),(R u111 (R u103 Z2008 103) 111)⟩,Z3539,(R (R Z5185 u86 86) u126 126)⟩,⟨⟨Z1093,Z6843,Z1093,Z1093⟩,Z2609,Z3868,(R (R Z5401 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5705 u102 102) u126 126),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1396,Z7139,Z1396,Z1396⟩,(R u53 Z2821 53),(R Z4357 u91 91)⟩,⟨⟨(R u4 Z566 4),Z6162,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z7344 u77 77),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,(R (R Z3104 u122 122) u128 128),(R Z5069 u86 86)⟩,⟨⟨Z924,Z6734,Z924,Z924⟩,⟨(R u103 Z2062 103),Z7586,(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z3595,(R Z5219 u91 91)⟩,⟨⟨Z1160,Z6911,Z1160,Z1160⟩,Z2665,Z3959,(R (R Z5429 u91 91) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5498 u91 91) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1208 u32 32),(R (R Z7030 u64 64) u128 128),(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2703,(R (R Z4188 u86 86) u127 127)⟩,⟨⟨(R u4 Z346 4),(R Z5847 u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1474,(R (R Z7201 u64 64) u128 128),Z1474,Z1474⟩,(R Z2909 u128 128),(R Z4494 u102 102)⟩,⟨⟨(R u14 Z664 14),Z6314,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u103 Z1803 103),Z7399,(R u103 Z1803 103),(R u103 Z1803 103)⟩,Z3351,(R (R Z5103 u86 86) u102 102)⟩,⟨⟨(R u4 Z989 4),(R Z6770 u77 77),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2264 u42 42),Z7691,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3756,Z5299⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5530 u102 102) u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u121 Z1280 121),Z7069,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u53 Z2735 53),(R Z4253 u91 91)⟩,⟨⟨(R u1 Z398 1),(R Z5869 u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1518,Z7259,Z1518,Z1518⟩,(R u57 Z2951 57),(R (R Z4670 u112 112) u127 127)⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z6454,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u68 Z1854 68),Z7456,(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z3456,(R (R (R Z5163 u86 86) u107 107) u126 126)⟩,⟨⟨(R u53 Z1038 53),Z6810,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7790 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3826,Z5335⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5583 u127 127),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1337 u122 122),Z7109,(R Z1337 u122 122),(R Z1337 u122 122)⟩,(R u53 Z2760 53),(R Z4312 u127 127)⟩,⟨⟨(R (R (R Z544 u79 79) u91 91) u107 107),Z6062,(R (R (R Z544 u79 79) u91 91) u107 107),(R (R (R Z544 u79 79) u91 91) u107 107)⟩,⟨(R u96 Z1581 96),(R (R (R Z7306 u64 64) u77 77) u128 128),(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z3068,(R Z4718 u127 127)⟩,⟨⟨Z864,(R (R Z6626 u64 64) u128 128),Z864,Z864⟩,⟨(R u111 (R u103 Z2020 103) 111),(R (R Z7511 u64 64) u128 128),(R u111 (R u103 Z2020 103) 111),(R u111 (R u103 Z2020 103) 111)⟩,Z3566,(R (R Z5189 u86 86) u127 127)⟩,⟨⟨Z1102,(R (R Z6855 u64 64) u128 128),Z1102,Z1102⟩,Z2623,Z3876,(R Z5407 u127 127)⟩⟩,⟨⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z5799 u107 107) u112 112),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1404,Z7150,Z1404,Z1404⟩,(R u117 (R u103 Z2844 103) 117),(R (R Z4365 u91 91) u127 127)⟩,⟨⟨(R u68 Z581 68),Z6198,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z7355 u77 77),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R (R Z3179 u46 46) u64 64),(R (R Z5079 u86 86) u107 107)⟩,⟨⟨Z940,Z6738,Z940,Z940⟩,⟨(R u57 Z2099 57),Z7597,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3641,(R Z5226 u107 107)⟩,⟨⟨Z1169,(R Z6923 u77 77),Z1169,Z1169⟩,Z2669,(R (R Z4129 u86 86) u91 91),(R (R (R Z5452 u91 91) u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5502 u91 91) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1218,Z7040,Z1218,Z1218⟩,Z2710,Z4198⟩,⟨⟨(R u4 Z353 4),(R (R Z5851 u112 112) u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1496 u77 77) u125 125),(R (R Z7214 u64 64) u128 128),(R (R Z1496 u77 77) u125 125),(R (R Z1496 u77 77) u125 125)⟩,(R u57 Z2917 57),(R (R Z4506 u102 102) u126 126)⟩,⟨⟨(R (R u14 Z676 14) u46 46),Z6354,(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨(R u4 Z1825 4),Z7413,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z3357,(R Z5111 u86 86)⟩,⟨⟨(R u68 Z1004 68),Z6779,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u106 Z2282 106),(R (R Z7722 u64 64) u128 128),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3762,(R Z5305 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5567 u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1302,Z7073,Z1302,Z1302⟩,(R u117 Z2741 117),(R Z4285 u112 112)⟩,⟨⟨(R (R Z436 u77 77) u105 105),Z5962,(R (R Z436 u77 77) u105 105),(R (R Z436 u77 77) u105 105)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u126 126),(R (R Z7271 u64 64) u128 128),(R (R (R Z1551 u78 78) u86 86) u126 126),(R (R (R Z1551 u78 78) u86 86) u126 126)⟩,(R u57 Z3000 57),Z4683⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z6498,(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u68 Z1863 68),(R (R Z7467 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z3488,(R (R Z5175 u86 86) u112 112)⟩,⟨⟨(R u117 Z1062 117),Z6823,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2581,(R (R Z7822 u64 64) u128 128),Z2581,Z2581⟩,Z3830,(R (R Z5354 u102 102) u107 107)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5688 u102 102) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1346,Z7122,Z1346,Z1346⟩,(R u117 Z2780 117),(R (R Z4341 u91 91) u112 112)⟩,⟨⟨(R u4 Z551 4),(R Z6106 u77 77),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1635 96),(R Z7323 u77 77),(R u96 Z1635 96),(R u96 Z1635 96)⟩,(R Z3075 u64 64),(R (R Z4729 u126 126) u127 127)⟩,⟨⟨Z905,(R (R Z6670 u64 64) u128 128),Z905,Z905⟩,⟨Z2030,(R (R Z7530 u64 64) u128 128),Z2030,Z2030⟩,Z3577,(R Z5206 u126 126)⟩,⟨⟨Z1137,(R (R Z6877 u64 64) u128 128),Z1137,Z1137⟩,Z2647,Z3880,(R Z5413 u126 126)⟩⟩,⟨⟨⟨(R u15 Z289 15),(R Z5811 u107 107),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u96 Z1433 96),(R Z7173 u77 77),(R u96 Z1433 96),(R u96 Z1433 96)⟩,Z2878,(R Z4373 u102 102)⟩,⟨⟨(R u68 Z589 68),(R Z6242 u77 77),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1706 u101 101) u105 105),(R Z7363 u77 77),(R (R Z1706 u101 101) u105 105),(R (R Z1706 u101 101) u105 105)⟩,(R Z3183 u46 46),(R (R Z5086 u86 86) u126 126)⟩,⟨⟨(R Z967 u91 91),(R (R Z6747 u64 64) u128 128),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u110 (R u106 Z2180 106) 110),(R (R Z7632 u64 64) u128 128),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,Z3651,Z5231⟩,⟨⟨Z1177,(R (R Z6945 u64 64) u128 128),Z1177,Z1177⟩,Z2674,(R (R Z4142 u86 86) u102 102),(R (R Z5476 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5506 u91 91) u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1235,(R Z7053 u77 77),Z1235,Z1235⟩,Z2716,(R Z4226 u112 112)⟩,⟨⟨(R u68 Z367 68),(R Z5861 u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1500,(R (R Z7226 u64 64) u128 128),Z1500,Z1500⟩,(R u57 Z2929 57),(R Z4649 u112 112)⟩,⟨⟨(R u15 Z708 15),Z6370,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u4 Z1833 4),Z7432,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z3413,(R (R Z5132 u86 86) u102 102)⟩,⟨⟨(R u68 Z1012 68),Z6784,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z7740 u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3780,(R Z5309 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5572,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1315,Z7083,Z1315,Z1315⟩,(R (R u117 (R Z2752 u101 101) 117) u125 125),Z4297⟩,⟨⟨(R u106 Z476 106),Z5986,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1566,(R (R Z7286 u64 64) u128 128),Z1566,Z1566⟩,(R u57 Z3011 57),(R Z4692 u127 127)⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),Z6534,(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R Z1946 u46 46),(R (R Z7482 u64 64) u128 128),(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z3530,(R Z5180 u86 86)⟩,⟨⟨(R u117 Z1069 117),Z6834,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2599,(R (R Z7842 u64 64) u128 128),Z2599,Z2599⟩,Z3859,(R (R Z5389 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5700 u102 102) u126 126),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1363,Z7130,Z1363,Z1363⟩,(R u53 Z2808 53),(R Z4353 u91 91)⟩,⟨⟨(R u4 Z560 4),Z6130,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1643 96),(R Z7334 u77 77),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R Z3099 u122 122) u128 128),(R Z5059 u86 86)⟩,⟨⟨(R Z915 u86 86),Z6719,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2047,Z7569,Z2047,Z2047⟩,Z3586,(R (R Z5213 u91 91) u107 107)⟩,⟨⟨Z1154,Z6902,Z1154,Z1154⟩,Z2660,Z3884,(R (R Z5424 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u103 Z323 103),(R (R (R Z5816 u107 107) u126 126) u127 127),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u96 Z1439 96),(R Z7183 u77 77),(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2892,Z4402⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z6266 u77 77),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u106 Z1746 106),(R (R (R Z7369 u64 64) u77 77) u128 128),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R (R Z3235 u47 47) u64 64),(R (R (R Z5093 u86 86) u91 91) u107 107)⟩,⟨⟨(R u4 Z973 4),Z6754,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2212 u47 47),Z7643,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3691,(R (R Z5249 u102 102) u107 107)⟩,⟨⟨Z1181,(R (R Z6981 u64 64) u128 128),Z1181,Z1181⟩,Z2680,(R Z4166 u86 86),(R (R Z5490 u91 91) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5495 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1203 u32 32),(R (R Z7008 u64 64) u128 128),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2697,(R (R Z4181 u86 86) u126 126)⟩,⟨⟨(R u4 Z340 4),(R Z5843 u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1470,Z7193,Z1470,Z1470⟩,(R Z2906 u128 128),(R Z4420 u127 127)⟩,⟨⟨(R u14 Z658 14),Z6294,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1779,(R (R (R Z7391 u64 64) u77 77) u128 128),Z1779,Z1779⟩,Z3331,(R (R Z5099 u86 86) u91 91)⟩,⟨⟨(R u4 Z984 4),(R Z6767 u77 77),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2248,(R (R Z7677 u64 64) u128 128),Z2248,Z2248⟩,Z3729,(R Z5294 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5527 u102 102),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u121 Z1270 121),(R Z7059 u77 77),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u53 Z2725 53),(R Z4246 u126 126)⟩,⟨⟨(R u68 Z378 68),(R Z5866 u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1509,(R (R Z7247 u64 64) u128 128),Z1509,Z1509⟩,(R u57 Z2947 57),(R Z4664 u112 112)⟩,⟨⟨(R u15 Z717 15),Z6422,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u68 Z1848 68),Z7444,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z3424,(R (R (R Z5137 u86 86) u102 102) u127 127)⟩,⟨⟨Z1023,Z6798,Z1023,Z1023⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7768 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3799,(R (R Z5325 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5580 u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1328,Z7099,Z1328,Z1328⟩,(R u53 Z2757 53),(R Z4309 u127 127)⟩,⟨⟨(R u15 Z512 15),(R (R Z6026 u64 64) u128 128),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1571,(R Z7298 u77 77),Z1571,Z1571⟩,(R u121 Z3027 121),(R Z4708 u127 127)⟩,⟨⟨(R u65 Z849 65),(R (R Z6566 u64 64) u128 128),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z2009 103),(R (R Z7500 u64 64) u128 128),(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z3540,(R (R Z5186 u86 86) u127 127)⟩,⟨⟨Z1097,(R (R Z6847 u64 64) u128 128),Z1097,Z1097⟩,(R Z2610 u122 122),Z3873,(R (R Z5402 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5706 u102 102) u127 127),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1397,Z7140,Z1397,Z1397⟩,(R u117 Z2833 117),(R Z4359 u91 91)⟩,⟨⟨(R u68 Z574 68),(R (R Z6166 u64 64) u128 128),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z7348 u77 77),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z5071 u86 86) u126 126)⟩,⟨⟨Z928,Z6735,Z928,Z928⟩,⟨(R u103 Z2066 103),(R (R Z7587 u64 64) u128 128),(R u103 Z2066 103),(R u103 Z2066 103)⟩,Z3596,(R (R Z5220 u91 91) u126 126)⟩,⟨⟨Z1161,Z6912,Z1161,Z1161⟩,Z2666,(R Z4122 u86 86),(R (R Z5430 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5499 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1215,(R (R Z7036 u64 64) u128 128),Z1215,Z1215⟩,Z2706,Z4189⟩,⟨⟨(R u4 Z347 4),(R (R Z5848 u112 112) u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1475,Z7202,Z1475,Z1475⟩,(R Z2910 u128 128),(R Z4498 u102 102)⟩,⟨⟨(R u14 Z666 14),Z6326,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R Z1815 u107 107),Z7400,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z3352,(R (R Z5108 u86 86) u112 112)⟩,⟨⟨(R u4 Z990 4),(R Z6772 u77 77),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2266 u42 42),(R (R Z7696 u64 64) u128 128),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3758,(R Z5302 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5531 u102 102) u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1288,Z7070,Z1288,Z1288⟩,(R u53 Z2736 53),(R Z4254 u91 91)⟩,⟨⟨(R u65 Z415 65),(R Z5870 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u14 Z1519 14),Z7260,(R u14 Z1519 14),(R u14 Z1519 14)⟩,(R u57 Z2953 57),Z4674⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R (R Z6489 u64 64) u128 128),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u68 Z1857 68),(R (R Z7460 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z3462,(R (R (R Z5164 u86 86) u107 107) u127 127)⟩,⟨⟨(R u53 Z1039 53),Z6813,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7798,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3827,Z5336⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5586 u126 126) u127 127),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1338 u122 122),(R (R Z7117 u64 64) u128 128),(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R u53 Z2761 53),(R Z4314 u91 91)⟩,⟨⟨(R (R (R Z545 u79 79) u91 91) u107 107),Z6078,(R (R (R Z545 u79 79) u91 91) u107 107),(R (R (R Z545 u79 79) u91 91) u107 107)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),(R Z7310 u77 77),(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,Z3072,(R Z4720 u127 127)⟩,⟨⟨Z882,Z6646,Z882,Z882⟩,⟨(R u111 (R u103 Z2021 103) 111),Z7516,(R u111 (R u103 Z2021 103) 111),(R u111 (R u103 Z2021 103) 111)⟩,Z3568,(R (R Z5191 u86 86) u127 127)⟩,⟨⟨Z1129,(R (R Z6868 u64 64) u128 128),Z1129,Z1129⟩,Z2634,Z3877,(R Z5410 u126 126)⟩⟩,⟨⟨⟨(R (R (R Z279 u78 78) u86 86) u102 102),(R (R (R Z5801 u107 107) u112 112) u127 127),(R (R (R Z279 u78 78) u86 86) u102 102),(R (R (R Z279 u78 78) u86 86) u102 102)⟩,⟨(R Z1415 u32 32),(R (R Z7162 u64 64) u128 128),(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u117 Z2845 117),(R (R Z4366 u91 91) u127 127)⟩,⟨⟨(R u68 Z583 68),(R (R Z6230 u64 64) u128 128),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1659,(R Z7357 u77 77),Z1659,Z1659⟩,(R Z3180 u64 64),(R (R Z5081 u86 86) u112 112)⟩,⟨⟨Z950,Z6739,Z950,Z950⟩,⟨(R u110 (R u106 Z2173 106) 110),(R (R Z7604 u64 64) u128 128),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,Z3642,(R Z5228 u112 112)⟩,⟨⟨Z1172,(R Z6926 u77 77),Z1172,Z1172⟩,Z2671,(R (R Z4130 u86 86) u91 91),(R (R (R Z5453 u91 91) u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5503 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1226 96),Z7043,(R u96 Z1226 96),(R u96 Z1226 96)⟩,Z2713,(R Z4206 u102 102)⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5852 u112 112) u126 126) u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1497 u77 77) u125 125),Z7215,(R (R Z1497 u77 77) u125 125),(R (R Z1497 u77 77) u125 125)⟩,(R u57 Z2918 57),(R (R Z4594 u107 107) u112 112)⟩,⟨⟨(R (R u14 Z678 14) u46 46),Z6358,(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨(R u4 Z1827 4),(R (R Z7422 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z3359,(R (R Z5113 u86 86) u126 126)⟩,⟨⟨(R u68 Z1006 68),Z6781,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z2284 106),(R (R Z7732 u64 64) u128 128),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3763,(R Z5306 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5569 u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1305,Z7077,Z1305,Z1305⟩,(R u117 Z2742 117),Z4289⟩,⟨⟨Z440,(R Z5966 u77 77),Z440,Z440⟩,⟨Z1553,Z7272,Z1553,Z1553⟩,(R u57 Z3001 57),(R Z4685 u126 126)⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z6514,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u68 Z1864 68),(R (R Z7473 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z3489,(R (R (R Z5176 u86 86) u112 112) u126 126)⟩,⟨⟨(R u117 Z1064 117),(R (R Z6828 u64 64) u128 128),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2582,(R (R Z7826 u64 64) u128 128),Z2582,Z2582⟩,Z3837,(R Z5359 u102 102)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5689 u102 102) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1347,Z7123,Z1347,Z1347⟩,(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R Z4342 u91 91) u112 112)⟩,⟨⟨(R u4 Z554 4),Z6110,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1637 96),(R Z7327 u77 77),(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z3086,(R (R Z4730 u126 126) u127 127)⟩,⟨⟨(R Z911 u86 86),Z6682,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z2041,(R (R Z7538 u64 64) u128 128),Z2041,Z2041⟩,Z3579,(R Z5207 u127 127)⟩,⟨⟨Z1146,(R (R Z6883 u64 64) u128 128),Z1146,Z1146⟩,Z2648,Z3881,(R Z5414 u127 127)⟩⟩,⟨⟨⟨(R u15 Z295 15),(R (R Z5812 u107 107) u126 126),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1435,(R Z7178 u77 77),Z1435,Z1435⟩,(R Z2880 u64 64),(R Z4374 u102 102)⟩,⟨⟨(R u68 Z590 68),(R Z6250 u77 77),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1712,(R Z7364 u77 77),Z1712,Z1712⟩,(R (R Z3232 u47 47) u64 64),(R (R Z5087 u86 86) u127 127)⟩,⟨⟨(R Z968 u91 91),Z6749,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),Z7633,(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,Z3674,Z5232⟩,⟨⟨Z1178,Z6946,Z1178,Z1178⟩,Z2675,(R (R Z4161 u86 86) u112 112),(R (R Z5477 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5507 u91 91) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1239 57),(R Z7055 u77 77),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2717,Z4230⟩,⟨⟨(R u68 Z371 68),(R (R Z5862 u126 126) u127 127),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1505,Z7228,Z1505,Z1505⟩,(R u121 Z2936 121),(R Z4658 u112 112)⟩,⟨⟨(R u15 Z710 15),Z6394,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1834 4),(R (R Z7433 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z3415,(R (R Z5133 u86 86) u102 102)⟩,⟨⟨(R u68 Z1013 68),Z6787,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z2476 u46 46) u47 47),(R (R Z7747 u64 64) u128 128),(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,Z3784,(R Z5310 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5576 u127 127),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1317,Z7085,Z1317,Z1317⟩,Z2753,Z4298⟩,⟨⟨(R u106 Z482 106),Z5990,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u15 Z1567 15),(R (R Z7292 u64 64) u128 128),(R u15 Z1567 15),(R u15 Z1567 15)⟩,(R u57 Z3012 57),Z4697⟩,⟨⟨(R u1 Z814 1),Z6542,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1948 u46 46),(R (R Z7488 u64 64) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3531,(R (R Z5181 u86 86) u126 126)⟩,⟨⟨Z1087,(R (R Z6838 u64 64) u128 128),Z1087,Z1087⟩,⟨Z2602,(R (R Z7848 u64 64) u128 128),Z2602,Z2602⟩,Z3860,(R Z5398 u112 112)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5701 u102 102) u127 127),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1364,Z7131,Z1364,Z1364⟩,(R u53 Z2810 53),(R Z4354 u91 91)⟩,⟨⟨(R u4 Z561 4),Z6142,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1644 96),(R Z7341 u77 77),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R Z3100 u122 122) u128 128),(R (R Z5061 u86 86) u102 102)⟩,⟨⟨(R Z916 u86 86),Z6721,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z2050,Z7576,Z2050,Z2050⟩,Z3589,(R (R Z5215 u91 91) u112 112)⟩,⟨⟨Z1155,Z6903,Z1155,Z1155⟩,Z2661,Z3885,(R Z5425 u91 91)⟩⟩,⟨⟨⟨(R Z328 u79 79),(R Z5838 u112 112),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1444 u91 91),(R (R (R Z7187 u64 64) u77 77) u128 128),(R Z1444 u91 91),(R Z1444 u91 91)⟩,Z2895,Z4406⟩,⟨⟨(R u14 Z653 14),(R Z6270 u77 77),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u106 Z1752 106),(R Z7371 u77 77),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R Z3237 u47 47),(R (R (R Z5095 u86 86) u91 91) u112 112)⟩,⟨⟨(R u4 Z976 4),Z6755,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2214 u47 47),(R (R Z7651 u64 64) u128 128),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3719,(R Z5254 u102 102)⟩,⟨⟨Z1182,(R (R Z6991 u64 64) u128 128),Z1182,Z1182⟩,Z2681,(R Z4170 u86 86),(R (R Z5491 u91 91) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5496 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1205,(R (R Z7021 u64 64) u128 128),Z1205,Z1205⟩,Z2700,(R (R Z4182 u86 86) u126 126)⟩,⟨⟨(R u4 Z341 4),(R Z5844 u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1471,Z7196,Z1471,Z1471⟩,(R Z2907 u128 128),(R (R Z4485 u102 102) u112 112)⟩,⟨⟨(R u14 Z660 14),Z6302,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R Z1787 u39 39),(R (R (R Z7397 u64 64) u77 77) u128 128),(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z3337,(R (R (R Z5100 u86 86) u91 91) u126 126)⟩,⟨⟨(R u4 Z986 4),(R Z6768 u77 77),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2249,(R (R Z7681 u64 64) u128 128),Z2249,Z2249⟩,Z3730,(R Z5295 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5528 u102 102),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u121 Z1271 121),(R Z7066 u77 77),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u53 Z2728 53),(R Z4250 u127 127)⟩,⟨⟨Z387,(R Z5867 u127 127),Z387,Z387⟩,⟨(R u14 Z1510 14),Z7248,(R u14 Z1510 14),(R u14 Z1510 14)⟩,(R u57 Z2948 57),(R (R Z4665 u112 112) u126 126)⟩,⟨⟨(R u15 Z719 15),Z6442,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u68 Z1851 68),(R (R Z7452 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z3427,(R (R Z5159 u86 86) u107 107)⟩,⟨⟨(R u53 Z1027 53),(R (R Z6805 u64 64) u128 128),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7781 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3803,(R (R Z5326 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5581,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1331,Z7107,Z1331,Z1331⟩,(R u53 Z2758 53),(R Z4310 u127 127)⟩,⟨⟨Z517,Z6030,Z517,Z517⟩,⟨(R u15 Z1572 15),(R Z7301 u77 77),(R u15 Z1572 15),(R u15 Z1572 15)⟩,(R (R (R Z3050 u91 91) u107 107) u127 127),(R Z4713 u126 126)⟩,⟨⟨(R u65 Z851 65),Z6594,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z2010 103),Z7501,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z3547,(R Z5187 u86 86)⟩,⟨⟨Z1098,Z6850,Z1098,Z1098⟩,(R Z2611 u122 122),Z3874,Z5403⟩⟩,⟨⟨⟨(R (R Z225 u77 77) u101 101),(R (R (R Z5707 u102 102) u126 126) u127 127),(R (R Z225 u77 77) u101 101),(R (R Z225 u77 77) u101 101)⟩,⟨Z1398,(R (R Z7144 u64 64) u128 128),Z1398,Z1398⟩,(R u117 (R u103 Z2835 103) 117),(R (R Z4361 u91 91) u126 126)⟩,⟨⟨(R u68 Z577 68),(R Z6170 u77 77),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R (R Z7352 u64 64) u77 77) u128 128),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,(R u57 (R u53 Z3116 53) 57),(R (R Z5072 u86 86) u127 127)⟩,⟨⟨Z930,Z6736,Z930,Z930⟩,⟨(R (R Z2082 u102 102) u112 112),Z7588,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,Z3613,(R (R Z5221 u91 91) u127 127)⟩,⟨⟨Z1163,(R (R Z6916 u64 64) u128 128),Z1163,Z1163⟩,Z2667,(R Z4125 u86 86),(R (R (R Z5445 u91 91) u102 102) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5500 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 Z1216 96),Z7038,(R u96 Z1216 96),(R u96 Z1216 96)⟩,Z2707,Z4190⟩,⟨⟨(R u4 Z351 4),(R (R Z5849 u112 112) u127 127),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1484,Z7203,Z1484,Z1484⟩,(R Z2911 u128 128),(R Z4502 u102 102)⟩,⟨⟨(R u14 Z669 14),(R (R Z6346 u64 64) u128 128),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1818,Z7405,Z1818,Z1818⟩,Z3353,(R Z5109 u86 86)⟩,⟨⟨(R u68 Z999 68),(R Z6777 u77 77),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2267,(R (R Z7704 u64 64) u128 128),Z2267,Z2267⟩,Z3759,Z5303⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5552 u107 107) u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1299,Z7071,Z1299,Z1299⟩,(R u117 Z2737 117),Z4258⟩,⟨⟨(R u65 Z421 65),(R (R Z5871 u126 126) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u14 Z1520 14),(R (R Z7264 u64 64) u128 128),(R u14 Z1520 14),(R u14 Z1520 14)⟩,(R u57 Z2955 57),Z4678⟩,⟨⟨Z758,(R (R Z6490 u64 64) u128 128),Z758,Z758⟩,⟨(R u68 Z1860 68),Z7462,(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z3465,(R (R Z5173 u86 86) u112 112)⟩,⟨⟨(R u53 Z1041 53),Z6819,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2560,(R (R Z7802 u64 64) u128 128),Z2560,Z2560⟩,Z3828,(R Z5338 u126 126)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z5678 u102 102) u107 107) u126 126),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1339 u122 122),Z7118,(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R u53 Z2762 53),(R (R Z4322 u91 91) u102 102)⟩,⟨⟨Z546,Z6082,Z546,Z546⟩,⟨(R u96 Z1633 96),(R Z7311 u77 77),(R u96 Z1633 96),(R u96 Z1633 96)⟩,(R Z3073 u64 64),(R Z4722 u126 126)⟩,⟨⟨Z885,Z6654,Z885,Z885⟩,⟨(R u111 (R u103 Z2023 103) 111),Z7522,(R u111 (R u103 Z2023 103) 111),(R u111 (R u103 Z2023 103) 111)⟩,Z3570,(R (R (R Z5192 u86 86) u126 126) u127 127)⟩,⟨⟨Z1134,Z6869,Z1134,Z1134⟩,Z2635,Z3878,(R Z5411 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z280 u78 78) u86 86) u102 102),(R Z5807 u107 107),(R (R (R Z280 u78 78) u86 86) u102 102),(R (R (R Z280 u78 78) u86 86) u102 102)⟩,⟨(R Z1419 u32 32),(R (R Z7166 u64 64) u128 128),(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R u117 (R u103 Z2848 103) 117),(R (R Z4367 u91 91) u127 127)⟩,⟨⟨(R u68 Z586 68),(R Z6234 u77 77),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u1 Z1663 1),(R (R (R Z7361 u64 64) u77 77) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z3181 u46 46) u64 64),(R Z5082 u86 86)⟩,⟨⟨(R Z964 u91 91),Z6740,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u110 (R u106 Z2175 106) 110),(R (R Z7622 u64 64) u128 128),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,Z3644,Z5229⟩,⟨⟨Z1175,(R Z6927 u77 77),Z1175,Z1175⟩,Z2672,(R Z4134 u86 86),(R (R (R Z5474 u91 91) u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5504 u91 91) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1228 96),Z7044,(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2714,(R Z4218 u107 107)⟩,⟨⟨(R u68 Z365 68),(R Z5856 u127 127),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1498 u77 77) u125 125),Z7217,(R (R Z1498 u77 77) u125 125),(R (R Z1498 u77 77) u125 125)⟩,(R u57 Z2922 57),(R Z4602 u107 107)⟩,⟨⟨(R u15 Z706 15),Z6362,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1828 4),Z7423,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z3382,(R (R Z5114 u86 86) u127 127)⟩,⟨⟨(R u68 Z1008 68),Z6782,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z2293 u107 107) u112 112),Z7733,(R (R Z2293 u107 107) u112 112),(R (R Z2293 u107 107) u112 112)⟩,Z3775,Z5307⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5570 u112 112) u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1310,(R (R Z7081 u64 64) u128 128),Z1310,Z1310⟩,(R u117 Z2745 117),Z4290⟩,⟨⟨(R u14 Z452 14),Z5970,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1564,(R (R Z7277 u64 64) u128 128),Z1564,Z1564⟩,(R u57 Z3003 57),(R Z4686 u126 126)⟩,⟨⟨(R u14 Z771 14),Z6526,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1931,Z7474,Z1931,Z1931⟩,Z3498,(R (R (R Z5177 u86 86) u112 112) u127 127)⟩,⟨⟨(R u117 Z1065 117),Z6829,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2585,(R (R Z7832 u64 64) u128 128),Z2585,Z2585⟩,Z3854,(R Z5386 u107 107)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5693 u102 102),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1349,(R (R Z7127 u64 64) u128 128),Z1349,Z1349⟩,Z2806,(R Z4346 u91 91)⟩,⟨⟨(R u4 Z555 4),Z6114,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1638 96),(R (R (R Z7331 u64 64) u77 77) u128 128),(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z3087,(R (R Z4732 u126 126) u127 127)⟩,⟨⟨(R Z913 u86 86),(R (R Z6686 u64 64) u128 128),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2044,Z7552,Z2044,Z2044⟩,Z3583,(R Z5208 u91 91)⟩,⟨⟨Z1151,(R Z6885 u77 77),Z1151,Z1151⟩,Z2649,Z3882,(R (R Z5417 u126 126) u127 127)⟩⟩,⟨⟨⟨(R Z304 u39 39),(R (R Z5813 u107 107) u127 127),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1436,(R Z7179 u77 77),Z1436,Z1436⟩,(R Z2881 u64 64),(R Z4394 u112 112)⟩,⟨⟨(R u68 Z592 68),(R Z6254 u77 77),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1724,(R Z7365 u77 77),Z1724,Z1724⟩,(R Z3233 u64 64),(R (R Z5088 u86 86) u91 91)⟩,⟨⟨(R Z969 u91 91),Z6750,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2198,Z7641,Z2198,Z2198⟩,Z3675,(R Z5233 u126 126)⟩,⟨⟨Z1179,(R (R Z6970 u64 64) u128 128),Z1179,Z1179⟩,Z2677,(R (R Z4162 u86 86) u112 112),(R (R Z5478 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z5508 u91 91) u126 126) u127 127),Z35,Z35⟩,⟨(R u57 Z1242 57),(R Z7056 u77 77),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2718,Z4234⟩,⟨⟨(R u68 Z372 68),Z5863,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u14 Z1506 14),Z7236,(R u14 Z1506 14),(R u14 Z1506 14)⟩,(R u121 Z2938 121),(R Z4661 u112 112)⟩,⟨⟨(R u15 Z711 15),(R (R Z6398 u64 64) u128 128),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u4 Z1836 4),Z7435,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z3417,(R (R Z5134 u86 86) u102 102)⟩,⟨⟨(R u68 Z1015 68),(R (R Z6792 u64 64) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z7753 u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3787,(R (R Z5312 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5577,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1320,Z7089,Z1320,Z1320⟩,(R u53 Z2754 53),Z4302⟩,⟨⟨(R Z487 u78 78),Z5994,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1568,(R Z7295 u77 77),Z1568,Z1568⟩,(R u57 Z3013 57),Z4699⟩,⟨⟨(R u65 Z840 65),Z6546,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1949 u46 46),Z7490,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3533,(R (R Z5182 u86 86) u127 127)⟩,⟨⟨Z1088,Z6839,Z1088,Z1088⟩,(R Z2607 u122 122),Z3861,(R Z5399 u112 112)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5703 u102 102) u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1367,Z7132,Z1367,Z1367⟩,(R u53 Z2817 53),(R Z4355 u91 91)⟩,⟨⟨(R u4 Z563 4),Z6146,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1646 96),(R (R (R Z7342 u64 64) u77 77) u128 128),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R Z3101 u122 122) u128 128),(R (R Z5066 u86 86) u112 112)⟩,⟨⟨Z917,(R Z6732 u77 77),Z917,Z917⟩,⟨(R Z2052 u39 39),(R (R Z7577 u64 64) u128 128),(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z3591,(R Z5217 u91 91)⟩,⟨⟨Z1156,Z6904,Z1156,Z1156⟩,Z2662,Z3886,(R Z5426 u91 91)⟩⟩,⟨⟨⟨Z334,(R Z5839 u112 112),Z334,Z334⟩,⟨Z1447,Z7188,Z1447,Z1447⟩,Z2898,(R Z4413 u126 126)⟩,⟨⟨(R u14 Z654 14),(R Z6274 u77 77),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z1761 u102 102),(R Z7377 u77 77),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z3317,(R (R Z5096 u86 86) u91 91)⟩,⟨⟨(R u4 Z978 4),Z6759,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2215 u47 47),(R (R Z7659 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3725,(R (R Z5257 u102 102) u127 127)⟩,⟨⟨Z1186,(R (R Z7000 u64 64) u128 128),Z1186,Z1186⟩,Z2690,(R Z4173 u86 86),(R (R (R Z5492 u91 91) u112 112) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18100 ok18100)
