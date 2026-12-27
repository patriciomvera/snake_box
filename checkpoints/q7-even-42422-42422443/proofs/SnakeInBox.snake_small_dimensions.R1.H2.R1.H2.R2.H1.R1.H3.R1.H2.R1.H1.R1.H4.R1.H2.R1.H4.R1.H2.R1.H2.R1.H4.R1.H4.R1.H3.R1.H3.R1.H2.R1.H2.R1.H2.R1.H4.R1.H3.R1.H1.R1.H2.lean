import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s35641 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506491) (lf 118760007204924) (lf 90117)) (node (lf 56628540153895) (lf 8043699246124900122670) (lf 56628540153895) (lf 56628540153895)) (node (lf 15503794375) (lf 1144040757645852768) (lf 15503794375) (lf 15503794375)) (node (lf 909411) (lf 5903651735997144842254) (lf 909411) (lf 909411))) (node (node (lf 1646737) (lf 3375473) (lf 1646737) (lf 1646737)) (node (lf 129753781928076) (lf 9298140896832749518900) (lf 129753781928076) (lf 129753781928076)) (node (lf 8707854109071898132620) (lf 1022407285433204758) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 141303419363537) (lf 140747420958740) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10134659219) (lf 1035926879268028468) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 8412634134196832010298) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 137999849848870) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023639) (lf 1153009475872096282) (lf 2023639) (lf 2023639))) (node (node (lf 120409073868947) (lf 139647037456468) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276699) (lf 1144026463994642508) (lf 105015911276699) (lf 105015911276699)) (node (lf 59930430971941) (lf 1044959921273897028) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304291885296) (lf 140752253616160) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1204359) (lf 3211591) (lf 140750777466950) (lf 1204359)) (node (lf 8486322024707362447494) (lf 9371927869829187059758) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7047094345) (lf 1022405085738827788) (lf 7047094345) (lf 7047094345)) (node (lf 1859755) (lf 990879888481452046) (lf 1859755) (lf 1859755))) (node (node (lf 11476885643) (lf 3375485) (lf 11476885643) (lf 11476885643)) (node (lf 105015105872015) (lf 8043618185729653817398) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712209) (lf 1022407285701640218) (lf 1712209) (lf 1712209)) (node (lf 974965) (lf 8559982887014198624278) (lf 974965) (lf 974965))) (node (node (lf 12147925139) (lf 1035927978779656246) (lf 12147925139) (lf 12147925139)) (node (lf 11437233557518980268054) (lf 8486466146488078221370) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 12691792317210304249880) (lf 1022424879364341808) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17248985273) (lf 6789149504627947126816) (lf 17248985273) (lf 17248985273))) (node (node (lf 120957017735308) (lf 126452897726560) (lf 120957017735308) (lf 120957017735308)) (node (lf 140200551833775) (lf 1080983764853276756) (lf 140200551833775) (lf 140200551833775)) (node (lf 9003074083391570215076) (lf 140752723837016) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244301) (lf 855785095410679846) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1220741) (lf 3227993) (lf 140752254009424) (lf 1220741)) (node (lf 15637749927) (lf 8412535051706494795828) (lf 15637749927) (lf 15637749927)) (node (lf 14698520779) (lf 1022399588314824718) (lf 14698520779) (lf 14698520779)) (node (lf 16980484325) (lf 5903633724897170210836) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 810743599364210734) (lf 1171471) (lf 1171471)) (node (lf 132503030849705) (lf 1080963973643927606) (lf 132503030849705) (lf 132503030849705)) (node (lf 5839167571) (lf 1022418281220735008) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 792716001816215574) (lf 2023651) (lf 2023651))) (node (node (lf 2214797335) (lf 1035930177802911802) (lf 2214797335) (lf 2214797335)) (node (lf 105015642742935) (lf 9298185936127558189114) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126020317460381850) (lf 140754334187576) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1040507) (lf 7674674284960909033504) (lf 1040507) (lf 1040507))) (node (node (lf 270353) (lf 1144039658738401380) (lf 270353) (lf 270353)) (node (lf 1441184869865881632) (lf 8855419057754612645974) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 8781695141208057757862) (lf 720652910220017676) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3326231) (lf 104465416290352) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598033) (lf 3424613) (lf 598033) (lf 598033)) (node (lf 11745452195) (lf 9298077846437966217268) (lf 11745452195) (lf 11745452195)) (node (lf 114912724082885) (lf 1022408384810631188) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194287) (lf 6789140490831622602772) (lf 16175194287) (lf 16175194287))) (node (node (lf 82209907429036952849072140) (lf 1144009971790233646) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12550824099) (lf 1035927976699232310) (lf 12550824099) (lf 12550824099)) (node (lf 12544308436063486623812) (lf 1022418281489170468) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7852433461) (lf 936853186164686870) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416458905) (lf 1026932874152804428) (lf 12416458905) (lf 12416458905)) (node (lf 11511025036863824265240) (lf 8043744298613848326220) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510288977) (lf 127558583386172) (lf 6510288977) (lf 6510288977)) (node (lf 1153060609606975724) (lf 120959031050272) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 55528894275619) (lf 9297969756748374245422) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926090784102505085681668) (lf 1080983764853325914) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257893) (lf 1153029266142167052) (lf 15638257893) (lf 15638257893)) (node (lf 3440943) (lf 104465953161272) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 548871) (lf 3375425) (lf 120959432949820) (lf 548871)) (node (lf 88859811120682653817520134) (lf 981880382318870574) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023044291) (lf 9298194966416557129828) (lf 127008023044291) (lf 127008023044291)) (node (lf 614443) (lf 7305604285601620901902) (lf 614443) (lf 614443))) (node (node (lf 7379454317793767374980) (lf 3482023) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11142328842871013457958) (lf 1080962874132398132) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 14027415695) (lf 82470016352278) (lf 14027415695) (lf 14027415695)) (node (lf 141303419347153) (lf 7969876226739257507860) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10403111059) (lf 1135006071070359604) (lf 10403111059) (lf 10403111059)) (node (lf 134702322458773) (lf 9371864826031473524794) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108004270019068102) (lf 1022431475763118118) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17114783927) (lf 1153022670011826202) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805797005) (lf 1080981567373705302) (lf 10805797005) (lf 10805797005)) (node (lf 1126004372998078618) (lf 9371981929517390020684) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 107598678076773038304280612) (lf 1022435875957178438) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260675) (lf 1153018272636338212) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335435) (lf 3375437) (lf 140751985426520) (lf 1335435)) (node (lf 3288670247) (lf 1135002771931267118) (lf 3288670247) (lf 3288670247)) (node (lf 14564270279) (lf 1022418279878557708) (lf 14564270279) (lf 14564270279)) (node (lf 9224444023323630321834) (lf 747675607495917582) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1206973497100812292) (lf 3473789) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8781442908838841073806) (lf 9297996782744185028662) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843418129) (lf 124804905009178) (lf 62127843418129) (lf 62127843418129)) (node (lf 974947) (lf 6789122477532624715798) (lf 974947) (lf 974947))) (node (node (lf 5838921751) (lf 1135007170716205110) (lf 5838921751) (lf 5838921751)) (node (lf 11437512780695877238806) (lf 981886979791339578) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794139) (lf 1044959919931719728) (lf 1794139) (lf 1794139)) (node (lf 17248887001) (lf 1153012774809681952) (lf 17248887001) (lf 17248887001))) (node (node (lf 2214813711) (lf 138547391594592) (lf 2214813711) (lf 2214813711)) (node (lf 139650796044462) (lf 126450683084884) (lf 139650796044462) (lf 139650796044462)) (node (lf 57731273252903) (lf 17181925596) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162383) (lf 1044926379994873894) (lf 3162383) (lf 3162383)))) (node (node (node (lf 122887) (lf 3359067) (lf 122887) (lf 122887)) (node (lf 12416589993) (lf 837768492375031860) (lf 12416589993) (lf 12416589993)) (node (lf 1663115) (lf 1022408384407977998) (lf 1663115) (lf 1663115)) (node (lf 2072813) (lf 7969669061156398088212) (lf 2072813) (lf 2072813))) (node (node (lf 783705509597364358) (lf 837765197262700590) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1080961229026295952) (lf 8412679167994082541622) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6107586627) (lf 138001461280800) (lf 6107586627) (lf 6107586627)) (node (lf 2056403) (lf 990888685111476246) (lf 2056403) (lf 2056403))) (node (node (lf 3825410069) (lf 1135009369605242938) (lf 3825410069) (lf 3825410069)) (node (lf 7010591510958326464662) (lf 9371981919621785370682) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138553297944780) (lf 107758783856700) (lf 138553297944780) (lf 138553297944780)) (node (lf 2089211) (lf 1153022670414479392) (lf 2089211) (lf 2089211))) (node (node (lf 10805772432) (lf 1144040757645852679) (lf 10805772432) (lf 10805772432)) (node (lf 13624713411) (lf 1080981565830070358) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243941) (lf 1153011673955860492) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457315) (lf 972874282441343024) (lf 3457315) (lf 3457315)))) (node (node (node (lf 79791760605869320014184452) (lf 3408231) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 1026919677798547508) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301381) (lf 124804502355988) (lf 121510062301381) (lf 121510062301381)) (node (lf 2089199) (lf 6789194534027151147028) (lf 2089199) (lf 2089199))) (node (node (lf 14026940559) (lf 837768495663366196) (lf 14026940559) (lf 14026940559)) (node (lf 33538661834773) (lf 8855464076158700388406) (lf 33538661834773) (lf 33538661834773)) (node (lf 12544308436063486509076) (lf 1022424878559035428) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16980549861) (lf 990900779739562006) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269787) (lf 1144026464464650316) (lf 1269787) (lf 1269787)) (node (lf 12416639145) (lf 8855401037858544992332) (lf 12416639145) (lf 12416639145)) (node (lf 1585320401054597152) (lf 17181925436) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 2089087) (lf 7674728328156437577760) (lf 2089087) (lf 2089087))) (node (node (lf 88255274414891845003001860) (lf 7527109347266800336942) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 9298185953719744233562) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257865) (lf 5682272792713718054926) (lf 15638257865) (lf 15638257865)) (node (lf 3309873) (lf 140749836877880) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286739) (lf 3522881) (lf 120960238354492) (lf 286739)) (node (lf 127005875314855) (lf 1144009971320127534) (lf 127005875314855) (lf 127005875314855)) (node (lf 4899528773) (lf 9372081021903331885156) (lf 4899528773) (lf 4899528773)) (node (lf 2056429) (lf 6493974567954688507918) (lf 2056429) (lf 2056429))) (node (node (lf 2885787659) (lf 3424627) (lf 2885787659) (lf 2885787659)) (node (lf 105015240155303) (lf 9371972909123995729972) (lf 105015240155303) (lf 105015240155303)) (node (lf 13624729743) (lf 1022425977131155478) (lf 13624729743) (lf 13624729743)) (node (lf 132506789224625) (lf 1153049057888632852) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14161240211) (lf 837769595174993974) (lf 14161240211) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 1026922976333430842) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108004270018969750) (lf 140752723427366) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17249001705) (lf 140750240301082) (lf 17249001705) (lf 17249001705))) (node (node (lf 14832328845) (lf 119855693693018) (lf 14832328845) (lf 14832328845)) (node (lf 4094124085) (lf 981902372551442516) (lf 4094124085) (lf 4094124085)) (node (lf 134705812644037) (lf 1022435876628267088) (lf 134705812644037) (lf 134705812644037)) (node (lf 3383707) (lf 936838887815741476) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 3244369) (lf 1153030369411907652) (lf 1597603)) (node (lf 3825541157) (lf 9371972905825460846638) (lf 3825541157) (lf 3825541157)) (node (lf 15638012101) (lf 1022424876948422668) (lf 15638012101) (lf 15638012101)) (node (lf 7584194637) (lf 1153018271159943182) (lf 7584194637) (lf 7584194637))) (node (node (lf 9731940491) (lf 3383707) (lf 9731940491) (lf 9731940491)) (node (lf 1450033) (lf 8043699250522946633782) (lf 1450033) (lf 1450033)) (node (lf 16174948557) (lf 1022431474957811738) (lf 16174948557) (lf 16174948557)) (node (lf 679987) (lf 7305631311597431685142) (lf 679987) (lf 679987))) (node (node (lf 118209782145171) (lf 102263507550266) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091751) (lf 9298140900131284402234) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510733439179) (lf 124806918275128) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153056760913527000) (lf 7231916398394055458848) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 270351) (lf 139646433230855) (lf 270351) (lf 270351)) (node (lf 4094107681) (lf 1080989262411497556) (lf 4094107681) (lf 4094107681)) (node (lf 131407277777063) (lf 7674485122781442850828) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195157) (lf 140750240399398) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1171591) (lf 3539291) (lf 1171591) (lf 1171591)) (node (lf 1400875) (lf 8412553066105004310580) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 1022425976594284558) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523751535) (lf 720657308266528788) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288473615) (lf 963865986829303854) (lf 3288473615) (lf 3288473615)) (node (lf 3959873587) (lf 9371909859828724056118) (lf 3959873587) (lf 3959873587)) (node (lf 14430134419) (lf 1022431475360464928) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 990893083158052886) (lf 1728691) (lf 1728691))) (node (node (lf 5973155865) (lf 1144016568389681159) (lf 5973155865) (lf 5973155865)) (node (lf 9076653869361651826838) (lf 963882476215369804) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8523620439) (lf 138001997414460) (lf 8523620439) (lf 8523620439)) (node (lf 1711436586065756268) (lf 972865486348320800) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 11208532131) (lf 1144046255808168048) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 8855464093750886432854) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243881) (lf 7674638245168773726220) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260709) (lf 936853187909517360) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1384583) (lf 3211625) (lf 1384583) (lf 1384583)) (node (lf 11879620749) (lf 8043744285419708792884) (lf 11879620749) (lf 11879620749)) (node (lf 121510062301325) (lf 1022431474555158548) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856913489) (lf 828743699323617300) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11879587985) (lf 98964972666932) (lf 11879587985) (lf 11879587985)) (node (lf 31339638464533) (lf 9371981917422762115126) (lf 31339638464533) (lf 31339638464533)) (node (lf 7986683991) (lf 124809335046180) (lf 7986683991) (lf 7986683991)) (node (lf 8523800679) (lf 6493974574551758274586) (lf 8523800679) (lf 8523800679))) (node (node (lf 50031738707987) (lf 8926265428) (lf 50031738707987) (lf 50031738707987)) (node (lf 833265998702641304) (lf 8412697194487219961932) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 811075) (lf 16846127294) (lf 811075) (lf 811075)) (node (lf 1153061709118619886) (lf 1153029267484344352) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 12148056227) (lf 837765194645454894) (lf 12148056227) (lf 12148056227)) (node (lf 1630279) (lf 9298239996915272777818) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 6789077437138304417806) (lf 15638241449) (lf 15638241449)) (node (lf 3424567) (lf 7674728341350577111096) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 127558113624124) (lf 1138821)) (node (lf 127005875364007) (lf 9371909855430677545006) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436416069) (lf 1022395190134030348) (lf 5436416069) (lf 5436416069)) (node (lf 2056431) (lf 7231844330904412749838) (lf 2056431) (lf 2056431))) (node (node (lf 13624254603) (lf 3252619) (lf 13624254603) (lf 13624254603)) (node (lf 131404458762415) (lf 9372026952319524274228) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071971074081079438) (lf 1044959918186889238) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 8892402629997261095088) (lf 855768601662275606) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10182836929063844724740) (lf 963870384741597238) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772796951) (lf 1144016568389894202) (lf 31339772796951) (lf 31339772796951)) (node (lf 103971162662587912732344344) (lf 124806381404208) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16577798329) (lf 855774099891585056) (lf 16577798329) (lf 16577798329))) (node (node (lf 14832279693) (lf 1135026961187028999) (lf 14832279693) (lf 14832279693)) (node (lf 1423205656064114740) (lf 1144031961552699476) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 134705543946405) (lf 140752723771472) (lf 134705543946405) (lf 134705543946405)) (node (lf 3260681) (lf 6789194543922755797030) (lf 3260681) (lf 3260681)))) (node (node (node (lf 172037) (lf 3473749) (lf 1153049061109858372) (lf 172037)) (node (lf 7046897705) (lf 9372080992216517935150) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 124809334849548) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 120955809005582) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187981) (lf 3539327) (lf 1187981) (lf 1187981)) (node (lf 11216124826914795094032) (lf 9298077847537477845046) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132505178579145) (lf 140752723329050) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007267) (lf 8560009908611962896406) (lf 2007267) (lf 2007267))) (node (node (lf 963870386017198214) (lf 102261024309255) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 135802102669463) (lf 1080966172667281466) (lf 135802102669463) (lf 135802102669463)) (node (lf 1126020867820241098) (lf 1022435875017654328) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1153056760108089528) (lf 1153018272367902752) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 188431) (lf 1135032459349426276) (lf 188431) (lf 188431)) (node (lf 175925887434800) (lf 1135039055815114836) (lf 175925887434800) (lf 175925887434800)) (node (lf 131407143297191) (lf 6493929530858903093260) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326229) (lf 855785096081768496) (lf 3326229) (lf 3326229)))) (node (node (node (lf 204807) (lf 3490145) (lf 204807) (lf 204807)) (node (lf 1433771) (lf 918833285667848244) (lf 1433771) (lf 1433771)) (node (lf 12248998395249496195084) (lf 140752723230734) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523735087) (lf 7969714097152671875092) (lf 8523735087) (lf 8523735087))) (node (node (lf 5435957261) (lf 1035923580867362862) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 8855419040162426601526) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369429) (lf 140752723378208) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566549) (lf 972859988790181910) (lf 8389566549) (lf 8389566549))) (node (node (lf 14563877015) (lf 963882476215304199) (lf 14563877015) (lf 14563877015)) (node (lf 3825655849) (lf 1035940071327039564) (lf 3825655849) (lf 3825655849)) (node (lf 745559) (lf 124809065988156) (lf 745559) (lf 745559)) (node (lf 14020088513050675347516) (lf 882809991307231264) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12013854883) (lf 6862999539014284247086) (lf 12013854883) (lf 12013854883)) (node (lf 55531042021443) (lf 9298239994716249522262) (lf 55531042021443) (lf 55531042021443)) (node (lf 13282128667113555558440) (lf 104463000371212) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3309863) (lf 990899681972748336) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384581) (lf 3342697) (lf 1384581) (lf 1384581)) (node (lf 96768433094796) (lf 9298122882434240004148) (lf 96768433094796) (lf 96768433094796)) (node (lf 130306960629901) (lf 140752723279892) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577312605488510795824) (lf 990893083023835156) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1543675923) (lf 98965106982964) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 918836584202731578) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839052823) (lf 1022413883576811558) (lf 5839052823) (lf 5839052823)) (node (lf 7986798647) (lf 7305631313796454940698) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698111123) (lf 138547391594580) (lf 14698111123) (lf 14698111123)) (node (lf 11585104750433446281242) (lf 1026932871938179148) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1859779) (lf 1022425980218163268) (lf 1859779) (lf 1859779)) (node (lf 17249067261) (lf 1153035864554209312) (lf 17249067261) (lf 17249067261))) (node (node (lf 15369314469) (lf 9297996778346138517550) (lf 15369314469) (lf 15369314469)) (node (lf 12027736550504451858438) (lf 1135032458745249888) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 909421) (lf 7969669057857863204878) (lf 909421) (lf 909421)) (node (lf 3359035) (lf 140752253812792) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90119) (lf 3522875) (lf 14765506620) (lf 90119)) (node (lf 56628540203047) (lf 918829987938271278) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023060679) (lf 1135039055815114848) (lf 127008023060679) (lf 127008023060679)) (node (lf 909355) (lf 6493947546356924235790) (lf 909355) (lf 909355))) (node (node (lf 1384601) (lf 3408241) (lf 1384601) (lf 1384601)) (node (lf 129754184581260) (lf 9371927873127721943092) (lf 129754184581260) (lf 129754184581260)) (node (lf 8707854107422429315212) (lf 1022408384944848918) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303419363505) (lf 936853186030469140) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10403094675) (lf 1035926879402246196) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 8486421110491804434490) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 124807321796646) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023607) (lf 792718200839471130) (lf 2023607) (lf 2023607))) (node (node (lf 120409073868939) (lf 117656670437462) (lf 120409073868939) (lf 120409073868939)) (node (lf 105015911211163) (lf 9298185946023162839116) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731139018789) (lf 140752723673156) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162371) (lf 1153049058693939232) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335431) (lf 3227975) (lf 120960239255632) (lf 1335431)) (node (lf 8486322024707295297670) (lf 1026916379263762478) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047159881) (lf 1022407284762116108) (lf 7047159881) (lf 7047159881)) (node (lf 2056395) (lf 8560009904213916385294) (lf 2056395) (lf 2056395))) (node (node (lf 13624369291) (lf 3391869) (lf 13624369291) (lf 13624369291)) (node (lf 131404458746023) (lf 837769592691966006) (lf 131404458746023) (lf 131404458746023)) (node (lf 62127843418185) (lf 1022408385213284378) (lf 62127843418185) (lf 62127843418185)) (node (lf 958563) (lf 1153006177068728342) (lf 958563) (lf 958563))) (node (node (lf 12147957909) (lf 1035927978913873974) (lf 12147957909) (lf 12147957909)) (node (lf 11437512781245968695334) (lf 8855401027962940342330) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 14564384969) (lf 1022431476434206768) (lf 14564384969) (lf 14564384969)) (node (lf 16443580633) (lf 747685503100567584) (lf 16443580633) (lf 16443580633))) (node (node (lf 120956615032972) (lf 131950321729632) (lf 120956615032972) (lf 120956615032972)) (node (lf 105015844192430) (lf 1135026961187029076) (lf 105015844192430) (lf 105015844192430)) (node (lf 1892455) (lf 140754334449752) (lf 1892455) (lf 1892455)) (node (lf 3260685) (lf 8560118003799113007142) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1351813) (lf 3277145) (lf 140752254074968) (lf 1351813)) (node (lf 11879653541) (lf 8855256909476329340980) (lf 11879653541) (lf 11879653541)) (node (lf 13758980235) (lf 1022401787338113038) (lf 13758980235) (lf 13758980235)) (node (lf 15906676941) (lf 6493929535256949604372) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961448974183116652550) (lf 819750798618968110) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 132503030849681) (lf 1135007169977679926) (lf 132503030849681) (lf 132503030849681)) (node (lf 6107603027) (lf 87967574491168) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 855780696290361366) (lf 2023635) (lf 2023635))) (node (node (lf 3825410071) (lf 1035930177937129530) (lf 3825410071) (lf 3825410071)) (node (lf 135802505322663) (lf 9371972912422530613306) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832853197) (lf 12751495228) (lf 14832853197) (lf 14832853197)) (node (lf 1007707) (lf 7969822190140798730272) (lf 1007707) (lf 1007707))) (node (node (lf 794657) (lf 1135033558861054054) (lf 794657) (lf 794657)) (node (lf 4765294659) (lf 9298140915524447191126) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 855771899526119436) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162395) (lf 882802288551755824) (lf 3162395) (lf 3162395)))) (node (node (node (lf 335897) (lf 3457381) (lf 335897) (lf 335897)) (node (lf 12550791339) (lf 9371864822732938641460) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082829) (lf 1022413882368851988) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718439) (lf 7674584206371291693076) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731956877) (lf 1144009971924451374) (lf 9731956877) (lf 9731956877)) (node (lf 12550824083) (lf 1080963973644025910) (lf 12550824083) (lf 12550824083)) (node (lf 12544182333624451366932) (lf 90166597746724) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2072821) (lf 140750240268310) (lf 2072821) (lf 2072821))) (node (node (lf 14563942553) (lf 1035940073407561804) (lf 14563942553) (lf 14563942553)) (node (lf 101717107974313) (lf 963882476886474828) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510288929) (lf 138004279394364) (lf 6510288929) (lf 6510288929)) (node (lf 1153060609606975708) (lf 1044939577892864032) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 55528894308389) (lf 7527091332868290822190) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681115941660810297348) (lf 1135026961187078234) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175145191) (lf 140752253452300) (lf 16175145191) (lf 16175145191)) (node (lf 3457327) (lf 936849882932019256) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155659) (lf 3408193) (lf 140750642249788) (lf 155659)) (node (lf 88859811120685952419553286) (lf 95663954755630) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15503909063) (lf 9371981942711529554020) (lf 15503909063) (lf 15503909063)) (node (lf 109412288176133264657432618) (lf 990876589946519566) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1138699) (lf 3539313) (lf 1138699) (lf 1138699)) (node (lf 11142328842871013457934) (lf 1135006070466150452) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 16040730823) (lf 124804636573718) (lf 16040730823) (lf 16040730823)) (node (lf 141303419347121) (lf 1153029266679037972) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12013723795) (lf 1135006071204577332) (lf 12013723795) (lf 12013723795)) (node (lf 828761849185206420) (lf 963872580610719802) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 972895731106496662) (lf 1022435873809694758) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16577781975) (lf 104463939895322) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832378011) (lf 1135024762768031830) (lf 14832378011) (lf 14832378011)) (node (lf 1126004372998013082) (lf 9298239989218691383372) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 107598678076771388835266596) (lf 1044959921408114758) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3416479) (lf 7231952429390097743908) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597579) (lf 3457357) (lf 17181671614) (lf 1597579)) (node (lf 3825541159) (lf 1144009971320225838) (lf 3825541159) (lf 3825541159)) (node (lf 15638012103) (lf 76972458213388) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 792711603769704462) (lf 1941613) (lf 1941613))) (node (node (lf 9887797105876965343236) (lf 3506557) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781505959783715651726) (lf 9371783759039157452854) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396644407632368042000) (lf 124807321698330) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 974931) (lf 720658407778156566) (lf 974931) (lf 974931))) (node (node (lf 84023517546404981246148614) (lf 1144014369836744758) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015777091763) (lf 8412697184591615311930) (lf 105015777091763) (lf 105015777091763)) (node (lf 6107586587) (lf 140752723509296) (lf 6107586587) (lf 6107586587)) (node (lf 17248886969) (lf 6789194540624220913696) (lf 17248886969) (lf 17248886969))) (node (node (lf 270363) (lf 138546787385351) (lf 270363) (lf 270363)) (node (lf 139650796011694) (lf 131948912312404) (lf 139650796011694) (lf 139650796011694)) (node (lf 108203214782563847118798918) (lf 140753059471464) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211535) (lf 882809991709884454) (lf 3211535) (lf 3211535)))) (node (node (node (lf 188423) (lf 3440987) (lf 188423) (lf 188423)) (node (lf 15637815465) (lf 7896044232040197341236) (lf 15637815465) (lf 15637815465)) (node (lf 14698504387) (lf 78071969841166) (lf 14698504387) (lf 14698504387)) (node (lf 1941709) (lf 6051252713483388846100) (lf 1941709) (lf 1941709))) (node (node (lf 1187857) (lf 918829990421299246) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 8486466144289054965814) (lf 1466419) (lf 1466419)) (node (lf 6107586579) (lf 1022424878290599968) (lf 6107586579) (lf 6107586579)) (node (lf 2056371) (lf 1153018271696814102) (lf 2056371) (lf 2056371))) (node (node (lf 5972893717) (lf 1135009369739460666) (lf 5972893717) (lf 5972893717)) (node (lf 9076653869361651925158) (lf 9298239979323086733370) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510305367) (lf 124807723647036) (lf 6510305367) (lf 6510305367)) (node (lf 2056411) (lf 104464342548512) (lf 2056411) (lf 2056411))) (node (node (lf 2617548835) (lf 1144040758250029158) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 1135024762163822678) (lf 14161584323) (lf 14161584323)) (node (lf 57731273498697) (lf 855775198061051916) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178789) (lf 120958090706992) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1106053) (lf 3424615) (lf 1106053) (lf 1106053)) (node (lf 11879669925) (lf 1080962874132299828) (lf 11879669925) (lf 11879669925)) (node (lf 130306155323589) (lf 124807321649172) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718383) (lf 792714902304587796) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805715085) (lf 837768495797583924) (lf 10805715085) (lf 10805715085)) (node (lf 29140480991253) (lf 9298185933928534933558) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 1022425978070679588) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 7969930271034297679894) (lf 16980549813) (lf 16980549813))) (node (node (lf 3959644179) (lf 1144026464598868044) (lf 3959644179) (lf 3959644179)) (node (lf 12416639129) (lf 9298122895628379537484) (lf 12416639129) (lf 12416639129)) (node (lf 1859683) (lf 124807724646468) (lf 1859683) (lf 1859683)) (node (lf 1720444884832141422) (lf 7969876233336327274528) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10773348927599102173188) (lf 837765193840148526) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1026930679425286276) (lf 9371972930014716657754) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257833) (lf 5903633721598635327502) (lf 15638257833) (lf 15638257833)) (node (lf 3375413) (lf 936853188446388280) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 140751447654460) (lf 548883)) (node (lf 100617059360931) (lf 963865984212058158) (lf 100617059360931) (lf 100617059360931)) (node (lf 5436416071) (lf 9372081023002843512934) (lf 5436416071) (lf 5436416071)) (node (lf 1941707) (lf 6789122473134578204686) (lf 1941707) (lf 1941707))) (node (node (lf 1812062219) (lf 3473779) (lf 1812062219) (lf 1812062219)) (node (lf 97318524477583) (lf 9298194940028278063156) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040648847) (lf 1022431474689376278) (lf 16040648847) (lf 16040648847)) (node (lf 141303419117745) (lf 5903651740395191353366) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7748434236364146507923) (lf 837769595309211702) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098977826827436180) (lf 1035930175722389562) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1108003719927611542) (lf 140754334040102) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249001689) (lf 6125057710773940551712) (lf 17249001689) (lf 17249001689))) (node (node (lf 10805747853) (lf 119855827910746) (lf 10805747853) (lf 10805747853)) (node (lf 8389107771) (lf 117654187327572) (lf 8389107771) (lf 8389107771)) (node (lf 134705812644005) (lf 124809335406672) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178761) (lf 936853187104210980) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 990906280384790596) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 9298194936729743179822) (lf 7046766629) (lf 7046766629)) (node (lf 14564335817) (lf 1022425976460066828) (lf 14564335817) (lf 14564335817)) (node (lf 8389501029) (lf 828740400788733966) (lf 8389501029) (lf 8389501029))) (node (node (lf 1155211) (lf 3408255) (lf 1155211) (lf 1155211)) (node (lf 7583703087) (lf 918834385984782390) (lf 7583703087) (lf 7583703087)) (node (lf 14027432081) (lf 1022435873004388378) (lf 14027432081) (lf 14027432081)) (node (lf 111830139851395718072385586) (lf 7674566193072293806102) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 819738705199775878) (lf 963872583764852794) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015777091735) (lf 9371927876426256826426) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510733439131) (lf 124807321944120) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153056760913526968) (lf 7674638256163890004000) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1812127759) (lf 139647037456480) (lf 1812127759) (lf 1812127759)) (node (lf 4094042145) (lf 1144039658134208596) (lf 4094042145) (lf 4094042145)) (node (lf 135805324288199) (lf 6051198665889813790732) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227925) (lf 7674728331454972461094) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1237127) (lf 3244383) (lf 1237127) (lf 1237127)) (node (lf 3959808043) (lf 8855274923874838855732) (lf 3959808043) (lf 3959808043)) (node (lf 42336231399437) (lf 1022431474152505358) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584210991) (lf 855771900062990356) (lf 7584210991) (lf 7584210991))) (node (node (lf 5435957263) (lf 95666437881902) (lf 5435957263) (lf 5435957263)) (node (lf 12282405043) (lf 981884780768084022) (lf 12282405043) (lf 12282405043)) (node (lf 14698569923) (lf 1022435873407041568) (lf 14698569923) (lf 14698569923)) (node (lf 9224480056518695862450) (lf 104463671459862) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893333) (lf 112159112200268) (lf 10268893333) (lf 10268893333)) (node (lf 9076653868811560468630) (lf 981896874993287244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794711) (lf 114355853721660) (lf 794711) (lf 794711)) (node (lf 14020088513050675347516) (lf 120957016965152) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11476967587) (lf 1144052852743716988) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 9298185951520720978006) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454227529) (lf 1153018271025725452) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309861) (lf 972881984928546864) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646727) (lf 3228009) (lf 1646727) (lf 1646727)) (node (lf 15906250917) (lf 963869282746941492) (lf 15906250917) (lf 15906250917)) (node (lf 130306155323533) (lf 1022435872601735188) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454063665) (lf 7231952420594004721684) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027071633) (lf 98961684070407) (lf 14027071633) (lf 14027071633)) (node (lf 64325255864341) (lf 9298239977124063477814) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973401623) (lf 1044959919126413348) (lf 5973401623) (lf 5973401623)) (node (lf 8523800663) (lf 6789122479731647971354) (lf 8523800663) (lf 8523800663))) (node (node (lf 50031738707979) (lf 9060483156) (lf 50031738707979) (lf 50031738707979)) (node (lf 1531963) (lf 8486484170782192386124) (lf 1531963) (lf 1531963)) (node (lf 811043) (lf 127558584090728) (lf 811043) (lf 811043)) (node (lf 9445881521099734106302) (lf 8560181050895361425440) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 15369281699) (lf 8412553062806469427246) (lf 15369281699) (lf 15369281699)) (node (lf 12027664485213765386246) (lf 9372026973210245202010) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16175145161) (lf 675618013457858574) (lf 16175145161) (lf 16175145161)) (node (lf 3473719) (lf 990899682509619256) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 17181671484) (lf 1204357)) (node (lf 6715398561535624495238) (lf 981880382721572910) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5973286981) (lf 1022398488668962828) (lf 5973286981) (lf 5973286981)) (node (lf 1958091) (lf 7305631307199385174030) (lf 1958091) (lf 1958091))) (node (node (lf 10403045515) (lf 3449251) (lf 10403045515) (lf 10403045515)) (node (lf 131403519221903) (lf 9372080995515052818484) (lf 131403519221903) (lf 131403519221903)) (node (lf 130855844003982) (lf 140752723296278) (lf 130855844003982) (lf 130855844003982)) (node (lf 9445818464107209818288) (lf 7305604289999667413014) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10182981044251920580612) (lf 100064484393014) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772698647) (lf 8043744288718243676218) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691792317210438565912) (lf 96765278126128) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16577667257) (lf 7674584212968361459744) (lf 16577667257) (lf 16577667257))) (node (node (lf 87971266199692) (lf 1144034161046044762) (lf 87971266199692) (lf 87971266199692)) (node (lf 105015911309487) (lf 119853210615892) (lf 105015911309487) (lf 105015911309487)) (node (lf 9003074085041039229124) (lf 140754334384208) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293449) (lf 792724797909237798) (lf 3293449) (lf 3293449)))) (node (node (node (lf 303109) (lf 3490133) (lf 140752253927494) (lf 303109)) (node (lf 11342766245) (lf 7527091336166825705524) (lf 11342766245) (lf 11342766245)) (node (lf 6107537483) (lf 1044959917515800588) (lf 6107537483) (lf 6107537483)) (node (lf 16980517101) (lf 140747018305550) (lf 16980517101) (lf 16980517101))) (node (node (lf 13758505101) (lf 131950321729543) (lf 13758505101) (lf 13758505101)) (node (lf 11879702697) (lf 9371864823832450269238) (lf 11879702697) (lf 11879702697)) (node (lf 132505178579089) (lf 1022407286104293408) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007251) (lf 1153009475603660822) (lf 2007251) (lf 2007251))) (node (node (lf 963870385950048390) (lf 102263641866298) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015642841255) (lf 1135009369001033786) (lf 105015642841255) (lf 105015642841255)) (node (lf 1126020867820241050) (lf 124809335210040) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1153055660596461752) (lf 828750296393383968) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 1288047087359016974) (lf 1135032459483644004) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 175925887434784) (lf 1144046255204073556) (lf 175925887434784) (lf 175925887434784)) (node (lf 135805189808295) (lf 7305586270103599759372) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162391) (lf 7674674293757002055728) (lf 3162391) (lf 3162391)))) (node (node (node (lf 204805) (lf 3514795) (lf 204805) (lf 204805)) (node (lf 1400995) (lf 7896125296833490157620) (lf 1400995) (lf 1400995)) (node (lf 12249124497688531386380) (lf 140754333843470) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175194343) (lf 990879888884105236) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288604689) (lf 1080959577006932014) (lf 3288604689) (lf 3288604689)) (node (lf 12550856883) (lf 9298140897932261146678) (lf 12550856883) (lf 12550856883)) (node (lf 46734814781461) (lf 140754333990944) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566517) (lf 120956345876502) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805780629) (lf 963882479503720524) (lf 10805780629) (lf 10805780629)) (node (lf 3825655833) (lf 1080976068271833164) (lf 3825655833) (lf 3825655833)) (node (lf 1040475) (lf 14764761148) (lf 1040475) (lf 1040475)) (node (lf 141304224719069) (lf 891817190561988640) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12013887651) (lf 8043591159733843034158) (lf 12013887651) (lf 12013887651)) (node (lf 46734412161093) (lf 9372081014206750490710) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282160193960348811304) (lf 936825693676208140) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3326247) (lf 990906279042613296) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1646725) (lf 3359083) (lf 1646725) (lf 1646725)) (node (lf 129754184630436) (lf 9371909858729212428340) (lf 129754184630436) (lf 129754184630436)) (node (lf 8707854109071898132676) (lf 140754333892628) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488242360368) (lf 104463537242132) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1812111379) (lf 1026919680013271092) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025196665124454420) (lf 7896125300132025040954) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748167) (lf 1022418281623388198) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 7674566195271317061658) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627467) (lf 139646433132549) (lf 12550627467) (lf 12550627467)) (node (lf 11585104750433446215706) (lf 1035940071327137868) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1859747) (lf 1022431477776384068) (lf 1859747) (lf 1859747)) (node (lf 141304359002353) (lf 990910676015448096) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 15369412773) (lf 9371783754641110941742) (lf 15369412773) (lf 15369412773)) (node (lf 12027736550504384708614) (lf 1144039658134208608) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 893027) (lf 990874390923231246) (lf 893027) (lf 893027)) (node (lf 3391803) (lf 107764890763324) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155655) (lf 3244349) (lf 127556100358204) (lf 155655)) (node (lf 88858040197222780681601030) (lf 9298077843139431333934) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14430036163) (lf 1144046255204073568) (lf 14430036163) (lf 14430036163)) (node (lf 811083) (lf 6789095451536813932558) (lf 811083) (lf 811083))) (node (node (lf 1646745) (lf 3441009) (lf 1646745) (lf 1646745)) (node (lf 1433647) (lf 1026919677798645812) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 1022413882503069718) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507191877809) (lf 140750240251924) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013707411) (lf 1080962875541815348) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 8855355991966666555450) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 1022424878693253158) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783975) (lf 855780696558796826) (lf 17114783975) (lf 17114783975))) (node (node (lf 981886983751221386) (lf 1035945570965700694) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 102816351084699) (lf 9371972922318135263308) (lf 102816351084699) (lf 102816351084699)) (node (lf 59930162274341) (lf 140754334285892) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195139) (lf 855775199671664676) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597575) (lf 3293511) (lf 140751448555600) (lf 1597575)) (node (lf 1384489) (lf 1035923578652721198) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 1022408384273760268) (lf 13490512069) (lf 13490512069)) (node (lf 2056363) (lf 1153009475066789902) (lf 2056363) (lf 2056363))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7010555477762724118670) (lf 8412553067204515938358) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62128917192781) (lf 1022413882771505178) (lf 62128917192781) (lf 62128917192781)) (node (lf 958547) (lf 6125039690877872898070) (lf 958547) (lf 958547))) (node (node (lf 810731505810817156) (lf 1080963975053443126) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437512781245968695318) (lf 9298122885732774887482) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 14564384921) (lf 1022435874480783408) (lf 14564384921) (lf 14564384921)) (node (lf 16443580601) (lf 855775199403229216) (lf 16443580601) (lf 16443580601))) (node (node (lf 120957017686156) (lf 131950455947360) (lf 120957017686156) (lf 120957017686156)) (node (lf 1144019321196298414) (lf 1144034160575987796) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 65428391796839) (lf 127558584336488) (lf 65428391796839) (lf 65428391796839)) (node (lf 3293453) (lf 104464745201702) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1613957) (lf 3293529) (lf 1613957) (lf 1613957)) (node (lf 12416524453) (lf 9297978767246163886132) (lf 12416524453) (lf 12416524453)) (node (lf 1663171) (lf 1022405085873045518) (lf 1663171) (lf 1663171)) (node (lf 1941733) (lf 6789077440436839301140) (lf 1941733) (lf 1941733))) (node (node (lf 11745239183) (lf 819750798753185838) (lf 11745239183) (lf 11745239183)) (node (lf 16174686377) (lf 1144014369366638646) (lf 16174686377) (lf 16174686377)) (node (lf 5704933443) (lf 124805307662368) (lf 5704933443) (lf 5704933443)) (node (lf 2023603) (lf 7674638250666331865110) (lf 2023603) (lf 2023603))) (node (node (lf 5972893719) (lf 1080966174076698682) (lf 5972893719) (lf 5972893719)) (node (lf 135802505322647) (lf 8855473085556978401338) (lf 135802505322647) (lf 135802505322647)) (node (lf 16980353243) (lf 15235268668) (lf 16980353243) (lf 16980353243)) (node (lf 1007675) (lf 990893083829141536) (lf 1007675) (lf 1007675))) (node (node (lf 6509830169) (lf 1135033558995271782) (lf 6509830169) (lf 6509830169)) (node (lf 97322144410151951708749891) (lf 9371927891819419615318) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9076870067985174806694) (lf 7674566187574735667212) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359007) (lf 891809487940714544) (lf 3359007) (lf 3359007)))) (node (node (node (lf 598041) (lf 3506533) (lf 598041) (lf 598041)) (node (lf 11745452171) (lf 981883680853753908) (lf 11745452171) (lf 11745452171)) (node (lf 112713566560397) (lf 1022418280415428628) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958119) (lf 1153011674492731412) (lf 1958119) (lf 1958119))) (node (node (lf 10805715087) (lf 819754097153851444) (lf 10805715087) (lf 10805715087)) (node (lf 6863008549520194945170) (lf 1135007169977778230) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12544308436063486623764) (lf 124805576097828) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007269) (lf 7305793441184017317910) (lf 2007269) (lf 2007269))) (node (node (lf 14564139161) (lf 1080976069681348684) (lf 14564139161) (lf 14564139161)) (node (lf 101717107974297) (lf 8412679180088710447180) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510223393) (lf 17180680252) (lf 6510223393) (lf 6510223393)) (node (lf 1153060609606910172) (lf 140750240350240) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10773132748219717271556) (lf 819750796135940142) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 125907840311491) (lf 1144034160576036954) (lf 125907840311491) (lf 125907840311491)) (node (lf 132506789404873) (lf 5534689832924518449166) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211569) (lf 120958627577912) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286731) (lf 3440961) (lf 972886377069330492) (lf 286731)) (node (lf 100616656707747) (lf 1080959575597416494) (lf 100616656707747) (lf 100616656707747)) (node (lf 8486466154191170060422) (lf 9298240002412830916708) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958125) (lf 1153006176531857422) (lf 1958125) (lf 1958125))) (node (node (lf 1006739467) (lf 3359091) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155307) (lf 1144013269855109172) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027382927) (lf 124807321665558) (lf 14027382927) (lf 14027382927)) (node (lf 141303419314385) (lf 990906277163565076) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14161207443) (lf 1144013270325116980) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296319140) (lf 981886979388637242) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1108004270019068054) (lf 124809335062566) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16577781943) (lf 120956614311962) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094669) (lf 1144031962022789206) (lf 10403094669) (lf 10403094669)) (node (lf 1126002723126591642) (lf 9372026965513663807564) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 130307766132933) (lf 140752723689542) (lf 130307766132933) (lf 130307766132933)) (node (lf 3514795) (lf 7674674287159932289060) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3490125) (lf 140753059168360) (lf 1335443)) (node (lf 7046766631) (lf 8486529190285791756334) (lf 7046766631) (lf 7046766631)) (node (lf 14027399365) (lf 124803965485068) (lf 14027399365) (lf 14027399365)) (node (lf 7584194661) (lf 855780695753490446) (lf 7584194661) (lf 7584194661))) (node (node (lf 1207006482449645572) (lf 3539325) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 8781505959783715618958) (lf 918834385179476022) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396716473473078722576) (lf 138001461231642) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 974899) (lf 855771900197208086) (lf 974899) (lf 974899))) (node (node (lf 100615582834835) (lf 1144014369970962486) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957927) (lf 8486484160886587736122) (lf 101717107957927) (lf 101717107957927)) (node (lf 6107521051) (lf 140754334122032) (lf 6107521051) (lf 6107521051)) (node (lf 17248755897) (lf 792721499374354464) (lf 17248755897) (lf 17248755897))) (node (node (lf 2214780943) (lf 138547525812320) (lf 2214780943) (lf 2214780943)) (node (lf 1144019321196298414) (lf 138546787385428) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 108203214782563847118798886) (lf 140754334580840) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408145) (lf 936853187238428710) (lf 3408145) (lf 3408145)))) (node (node (node (lf 319495) (lf 3473755) (lf 319495) (lf 319495)) (node (lf 15637881001) (lf 8043618184630142189620) (lf 15637881001) (lf 15637881001)) (node (lf 14698504331) (lf 124807321600014) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 6493974571253223391252) (lf 1957999) (lf 1957999))) (node (node (lf 1140973581) (lf 95666437783598) (lf 1140973581) (lf 1140973581)) (node (lf 3691421747) (lf 8855401025763917086774) (lf 3691421747) (lf 3691421747)) (node (lf 14698602707) (lf 882793496149786656) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 828744798835245078) (lf 1859795) (lf 1859795))) (node (node (lf 3825475609) (lf 1144016568389681157) (lf 3825475609) (lf 3825475609)) (node (lf 9076653869361651925142) (lf 9372026955618059157562) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523620443) (lf 108858295500860) (lf 8523620443) (lf 8523620443)) (node (lf 2056379) (lf 882793492458733600) (lf 2056379) (lf 2056379))) (node (node (lf 3422871587) (lf 1135039056419192944) (lf 3422871587) (lf 3422871587)) (node (lf 13624729795) (lf 1144031961552781398) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498665) (lf 6789194529629104635916) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195173) (lf 1044931877553012784) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1187975) (lf 3457383) (lf 1187975) (lf 1187975)) (node (lf 11879669901) (lf 1135006070466052148) (lf 11879669901) (lf 11879669901)) (node (lf 114912724033677) (lf 1022424877485293588) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958063) (lf 990888684977258516) (lf 1958063) (lf 1958063))) (node (node (lf 11879456909) (lf 918833288956182580) (lf 11879456909) (lf 11879456909)) (node (lf 33538930286629) (lf 9371972910223507357750) (lf 33538930286629) (lf 33538930286629)) (node (lf 5973401683) (lf 1022431475628900388) (lf 5973401683) (lf 5973401683)) (node (lf 16443547829) (lf 140752253534230) (lf 16443547829) (lf 16443547829))) (node (node (lf 3959644171) (lf 117656670355540) (lf 3959644171) (lf 3959644171)) (node (lf 12416622761) (lf 9371909871923351961676) (lf 12416622761) (lf 12416622761)) (node (lf 827491) (lf 124808529952848) (lf 827491) (lf 827491)) (node (lf 141304358953151) (lf 990899680899006496) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 11342749859) (lf 7896044228741662457902) (lf 11342749859) (lf 11342749859)) (node (lf 1026932878448541828) (lf 9298194960918998990938) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175145189) (lf 6124994650483552600078) (lf 16175145189) (lf 16175145189)) (node (lf 3424565) (lf 1044939579503476792) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548899) (lf 3359043) (lf 120960775290940) (lf 548899)) (node (lf 127005338427555) (lf 8855401021365870575662) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286983) (lf 9372081028500401651824) (lf 5973286983) (lf 5973286983)) (node (lf 1941675) (lf 720654009731645454) (lf 1941675) (lf 1941675))) (node (node (lf 9597722763) (lf 3506547) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221927) (lf 9371981916323250487348) (lf 131403519221927) (lf 131403519221927)) (node (lf 130855844004038) (lf 1022435872735952918) (lf 130855844004038) (lf 130855844004038)) (node (lf 9445818464107210014928) (lf 6493947550754970746902) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1220629) (lf 918834388467810358) (lf 1220629) (lf 1220629)) (node (lf 1098979476296204436) (lf 1080966172667183162) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1777753) (lf 1022418282294476848) (lf 1777753) (lf 1777753)) (node (lf 17249001657) (lf 6789140497428692369440) (lf 17249001657) (lf 17249001657))) (node (node (lf 14832378005) (lf 1080983766262743130) (lf 14832378005) (lf 14832378005)) (node (lf 68723570860085) (lf 1080981565829988436) (lf 68723570860085) (lf 68723570860085)) (node (lf 128108474179749) (lf 138003474939984) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211529) (lf 140750240383012) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3375445) (lf 8560262135479863541828) (lf 1089541)) (node (lf 3825606697) (lf 9371981913024715604014) (lf 3825606697) (lf 3825606697)) (node (lf 15638077641) (lf 1022431474018287628) (lf 15638077641) (lf 15638077641)) (node (lf 7315693645) (lf 990893082621181966) (lf 7315693645) (lf 7315693645))) (node (node (lf 13758472331) (lf 3441023) (lf 13758472331) (lf 13758472331)) (node (lf 7583703081) (lf 8412634131997808754742) (lf 7583703081) (lf 7583703081)) (node (lf 16174948553) (lf 124809334964250) (lf 16174948553) (lf 16174948553)) (node (lf 2023669) (lf 7969714098252183502870) (lf 2023669) (lf 2023669))) (node (node (lf 963853893275631750) (lf 102261024309253) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135802505339063) (lf 1026922976333529146) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510733373595) (lf 1022424879901212728) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153056760913395896) (lf 7969786161343779700768) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 221207) (lf 1035953267547095140) (lf 221207) (lf 221207)) (node (lf 3825606689) (lf 1135033558256894036) (lf 3825606689) (lf 3825606689)) (node (lf 135805324288167) (lf 666609714691473420) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277077) (lf 1153029267886997542) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1368199) (lf 3318163) (lf 1368199) (lf 1368199)) (node (lf 3959775267) (lf 9297996781644673400884) (lf 3959775267) (lf 3959775267)) (node (lf 44535388872717) (lf 124809334865934) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735143) (lf 7231844334202947633172) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214731789) (lf 1026916381478387758) (lf 2214731789) (lf 2214731789)) (node (lf 12550840499) (lf 8412697182392592056374) (lf 12550840499) (lf 12550840499)) (node (lf 14698569875) (lf 124809335013408) (lf 14698569875) (lf 14698569875)) (node (lf 2007157) (lf 882787994900594710) (lf 2007157) (lf 2007157))) (node (node (lf 10805780631) (lf 963882476215304197) (lf 10805780631) (lf 10805780631)) (node (lf 1515577) (lf 112156629172300) (lf 1515577) (lf 1515577)) (node (lf 1040481) (lf 124808529051708) (lf 1040481) (lf 1040481)) (node (lf 1711436586065756220) (lf 1044923081459990560) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12013838499) (lf 1144052852273938439) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 9371972927815693402198) (lf 1613893) (lf 1613893)) (node (lf 62129454227497) (lf 828739301277106188) (lf 62129454227497) (lf 62129454227497)) (node (lf 3162407) (lf 120959031181360) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1187973) (lf 3260777) (lf 1187973) (lf 1187973)) (node (lf 15906250893) (lf 8412679166894570913844) (lf 15906250893) (lf 15906250893)) (node (lf 130306960629957) (lf 124809334915092) (lf 130306960629957) (lf 130306960629957)) (node (lf 13577312605488510992464) (lf 7674674278363839266836) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14027202705) (lf 98965106884660) (lf 14027202705) (lf 14027202705)) (node (lf 33538661720085) (lf 9372026953419035902006) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106488855) (lf 140752723410980) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 720660606801412122) (lf 8523800631) (lf 8523800631))) (node (node (lf 10404369013426299748362) (lf 125353251864660) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 32439015923739) (lf 9298140910026889052236) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876195) (lf 17181728958) (lf 1876195) (lf 1876195)) (node (lf 1153061709118619838) (lf 990906277968871456) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 125906229436579) (lf 8486340039101441851438) (lf 125906229436579) (lf 125906229436579)) (node (lf 12027736542807803314182) (lf 9372081016405773746266) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16175145129) (lf 7231799294908138962958) (lf 16175145129) (lf 16175145129)) (node (lf 3522871) (lf 990906279579484216) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 120959433949252) (lf 1335429)) (node (lf 8486285992611741450374) (lf 8855419035764380090414) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028805) (lf 1022399588180606988) (lf 7047028805) (lf 7047028805)) (node (lf 1958059) (lf 7674566188674247294990) (lf 1958059) (lf 1958059))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 7527109351664846848054) (lf 96218744414351) (lf 96218744414351)) (node (lf 130855843971214) (lf 140754333909014) (lf 130855843971214) (lf 130855843971214)) (node (lf 9445818464106941382832) (lf 7674539171474529533974) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 83418980840614172431630340) (lf 100064618610742) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424767508519) (lf 963872581281824826) (lf 65424767508519) (lf 65424767508519)) (node (lf 12691760790363645214744) (lf 138000520937520) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17248985321) (lf 8560027928508030550048) (lf 17248985321) (lf 17248985321))) (node (node (lf 990879889287708812) (lf 1144034161180262490) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 140200551866551) (lf 1026940568519524436) (lf 140200551866551) (lf 140200551866551)) (node (lf 9003074085041039229092) (lf 124809335472216) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326217) (lf 855780697364103206) (lf 3326217) (lf 3326217)))) (node (node (node (lf 565253) (lf 3178841) (lf 990910679236673616) (lf 565253)) (node (lf 11879653543) (lf 819754093865517108) (lf 11879653543) (lf 11879653543)) (node (lf 1679563) (lf 140752723214348) (lf 1679563) (lf 1679563)) (node (lf 16175177933) (lf 140750240202766) (lf 16175177933) (lf 16175177933))) (node (node (lf 13758505101) (lf 138547391594503) (lf 13758505101) (lf 13758505101)) (node (lf 11879702673) (lf 981884780365381686) (lf 11879702673) (lf 11879702673)) (node (lf 1080978823225868432) (lf 1022408385615937568) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2007219) (lf 6125057705276382412822) (lf 2007219) (lf 2007219))) (node (node (lf 1253401) (lf 1026922978548154426) (lf 1253401) (lf 1253401)) (node (lf 105015642841239) (lf 1144016568389992506) (lf 105015642841239) (lf 105015642841239)) (node (lf 1126020867820175514) (lf 1044959920468590648) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2056315) (lf 855785095008026656) (lf 2056315) (lf 2056315))) (node (node (lf 1318945) (lf 1144039658604183652) (lf 1318945) (lf 1318945)) (node (lf 175925887369248) (lf 1144052852273938516) (lf 175925887369248) (lf 175925887369248)) (node (lf 9076870068535266394310) (lf 6493974566855176880140) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211543) (lf 8560118009296671146032) (lf 3211543) (lf 3211543)))) (node (node (node (lf 204817) (lf 3375461) (lf 204817) (lf 204817)) (node (lf 1532075) (lf 8043699249423435006004) (lf 1532075) (lf 1532075)) (node (lf 12249124496039062568972) (lf 1022405086275698708) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114734831) (lf 8560009907512451268628) (lf 17114734831) (lf 17114734831))) (node (node (lf 5436088337) (lf 1135002772535476270) (lf 5436088337) (lf 5436088337)) (node (lf 12282388643) (lf 9371927874227233570870) (lf 12282388643) (lf 12282388643)) (node (lf 48933972254741) (lf 1022408385884373028) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564565) (lf 1044917583901851670) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416393365) (lf 112159112298572) (lf 12416393365) (lf 12416393365)) (node (lf 3825639465) (lf 1135019264605585484) (lf 3825639465) (lf 3825639465)) (node (lf 1040471) (lf 15235514428) (lf 1040471) (lf 1040471)) (node (lf 141304224653533) (lf 936853186835775520) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8338730055520019054755) (lf 810743596881182766) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042054213) (lf 1026940568519573594) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282160193960214593576) (lf 140746884087820) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3359023) (lf 990910677089189936) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1253521) (lf 3457387) (lf 1253521) (lf 1253521)) (node (lf 1062946280492531852) (lf 981883681256456244) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 8117504253868195217548) (lf 1022401787874983958) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312604388730732592) (lf 936830091722719252) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5570207763) (lf 1026919677798285319) (lf 5570207763) (lf 5570207763)) (node (lf 101716973740197) (lf 8043699252721969889338) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 91266109374502) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089207) (lf 990879889286758426) (lf 2089207) (lf 2089207))) (node (node (lf 14698111115) (lf 139646903238740) (lf 14698111115) (lf 14698111115)) (node (lf 94905178115550791936065562) (lf 1080976068271931468) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1876069) (lf 1022435875822960708) (lf 1876069) (lf 1876069)) (node (lf 17249067249) (lf 1153040262600785952) (lf 17249067249) (lf 17249067249))) (node (node (lf 8412526037914533249156) (lf 918829987132964910) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512067) (lf 1080990361923141728) (lf 13490512067) (lf 13490512067)) (node (lf 893003) (lf 8559964868217642598414) (lf 893003) (lf 893003)) (node (lf 3440955) (lf 108864402407484) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 286727) (lf 3350935) (lf 17181425724) (lf 286727)) (node (lf 88859811084653856798556166) (lf 9371864819434403758126) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503777987) (lf 1144052852273938528) (lf 15503777987) (lf 15503777987)) (node (lf 811051) (lf 855768601125404686) (lf 811051) (lf 811051))) (node (node (lf 1646761) (lf 3457393) (lf 1646761) (lf 1646761)) (node (lf 26941189316623) (lf 1035926877187604532) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027415751) (lf 1022418280549646358) (lf 14027415751) (lf 14027415751)) (node (lf 141303419347177) (lf 7674728321559367811092) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161191059) (lf 1080962875676033076) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 9298077849736501100602) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 1022425978204897318) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783959) (lf 1153018271965249562) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805797013) (lf 1080981567239487574) (lf 10805797013) (lf 10805797013)) (node (lf 1126004372998078634) (lf 9298194953222417596492) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 107598678076773038304280644) (lf 1022431477910601798) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227907) (lf 792723698397610020) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3342663) (lf 120960776126552) (lf 1204363)) (node (lf 2751782949) (lf 1080959575597514798) (lf 2751782949) (lf 2751782949)) (node (lf 14027399367) (lf 1022413881831981068) (lf 14027399367) (lf 14027399367)) (node (lf 1663147) (lf 6125057700878335901710) (lf 1663147) (lf 1663147))) (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651750) (lf 8855274924974350483510) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750395921) (lf 84669039607834) (lf 53331750395921) (lf 53331750395921)) (node (lf 958515) (lf 6493974572352735019030) (lf 958515) (lf 958515))) (node (node (lf 1237015) (lf 1135007170581987382) (lf 1237015) (lf 1237015)) (node (lf 11437512781245968597014) (lf 9371909862027747311674) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 119311374549144) (lf 124809335144496) (lf 119311374549144) (lf 119311374549144)) (node (lf 16443449529) (lf 8560036935707285307424) (lf 16443449529) (lf 16443449529))) (node (node (lf 2214813719) (lf 138546787385349) (lf 2214813719) (lf 2214813719)) (node (lf 139650796044470) (lf 125351037239380) (lf 139650796044470) (lf 139650796044470)) (node (lf 65427989127239) (lf 17181728988) (lf 65427989127239) (lf 65427989127239)) (node (lf 3326221) (lf 972868784883204134) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3342681) (lf 1105927) (lf 1105927)) (node (lf 15637749925) (lf 7527109350565335220276) (lf 15637749925) (lf 15637749925)) (node (lf 1794251) (lf 1022407284896333838) (lf 1794251) (lf 1794251)) (node (lf 16980484301) (lf 855766402504769556) (lf 16980484301) (lf 16980484301))) (node (node (lf 11745222795) (lf 837765197128482862) (lf 11745222795) (lf 11745222795)) (node (lf 16174686353) (lf 8043744286519220420662) (lf 16174686353) (lf 16174686353)) (node (lf 6107619411) (lf 124807321747488) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 7969786155846221561878) (lf 2056419) (lf 2056419))) (node (node (lf 2214797333) (lf 1080966174210916410) (lf 2214797333) (lf 2214797333)) (node (lf 135801968320663) (lf 9298194943326812946490) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353229) (lf 16845881404) (lf 16980353229) (lf 16980353229)) (node (lf 2072827) (lf 8560118000500578123808) (lf 2072827) (lf 2072827))) (node (node (lf 6509830161) (lf 1144040758115811430) (lf 6509830161) (lf 6509830161)) (node (lf 13356277955) (lf 1026938369496318038) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 990879888347234316) (lf 1908841) (lf 1908841)) (node (lf 3408159) (lf 936845484885508144) (lf 3408159) (lf 3408159)))) (node (node (node (lf 598057) (lf 3359079) (lf 598057) (lf 598057)) (node (lf 12550758563) (lf 98962489638964) (lf 12550758563) (lf 12550758563)) (node (lf 121509793849485) (lf 81370504724500) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 855775198597922836) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456911) (lf 819754097288069172) (lf 11879456911) (lf 11879456911)) (node (lf 1482805) (lf 1144014369366736950) (lf 1482805) (lf 1482805)) (node (lf 12544308434414017740820) (lf 124807321780260) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007221) (lf 7674728322658879438870) (lf 2007221) (lf 2007221))) (node (node (lf 7969822190145161576596) (lf 1135019265209892940) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416639157) (lf 8486466156383682871372) (lf 12416639157) (lf 12416639157)) (node (lf 53332287299617) (lf 17181728828) (lf 53332287299617) (lf 53332287299617)) (node (lf 1139548161054703836) (lf 7305793446681575456800) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10773348921001831055364) (lf 9297978763947629002798) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 918844288368394372) (lf 8486529214475047567450) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 132506789404841) (lf 5903624714399380570126) (lf 132506789404841) (lf 132506789404841)) (node (lf 3244337) (lf 1044936275599523896) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548875) (lf 3473729) (lf 972891874627551292) (lf 548875)) (node (lf 100617059377319) (lf 1135002771931168814) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 9372026978707803340900) (lf 1646665) (lf 1646665)) (node (lf 1941731) (lf 6125039686479826386958) (lf 1941731) (lf 1941731))) (node (node (lf 1812045835) (lf 3391859) (lf 1812045835) (lf 1812045835)) (node (lf 97318524510351) (lf 9298185932829023305780) (lf 97318524510351) (lf 97318524510351)) (node (lf 16040730767) (lf 1022424877619511318) (lf 16040730767) (lf 16040730767)) (node (lf 141303419314353) (lf 140752253517844) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12013756563) (lf 1144013270459334708) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296319124) (lf 102261024522298) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076770979996205891734) (lf 1044959919260631078) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577650871) (lf 140747823611930) (lf 16577650871) (lf 16577650871))) (node (node (lf 14832328853) (lf 1144031962157006934) (lf 14832328853) (lf 14832328853)) (node (lf 9224227823600260169882) (lf 9372081008709192351820) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 130307766132901) (lf 140754334302278) (lf 130307766132901) (lf 130307766132901)) (node (lf 3547567) (lf 104464610983972) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3211601) (lf 990900782826569796) (lf 1597587)) (node (lf 3288670245) (lf 9298185929530488422446) (lf 3288670245) (lf 3288670245)) (node (lf 14564270277) (lf 124807321583628) (lf 14564270277) (lf 14564270277)) (node (lf 8389533805) (lf 990888684574605326) (lf 8389533805) (lf 8389533805))) (node (node (lf 1207006482650996740) (lf 3359103) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 8781505959233624260750) (lf 7896125297933001785398) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432137) (lf 1022424877887946778) (lf 14027432137) (lf 14027432137)) (node (lf 811059) (lf 7231844335302459260950) (lf 811059) (lf 811059))) (node (node (lf 118209782161559) (lf 918836587491065914) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957911) (lf 8855419042361449857082) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765696388194831515674) (lf 101161714024504) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 15638143161) (lf 855780696961450016) (lf 15638143161) (lf 15638143161))) (node (node (lf 270359) (lf 139646903238752) (lf 270359) (lf 270359)) (node (lf 4094107697) (lf 139646433230932) (lf 4094107697) (lf 4094107697)) (node (lf 108203214782563297027211302) (lf 5903597691702104670220) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178773) (lf 120959031099430) (lf 3178773) (lf 3178773)))) (node (node (node (lf 581639) (lf 3490139) (lf 581639) (lf 581639)) (node (lf 8560118009301034123428) (lf 837768493180338228) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1679437) (lf 1022424877082640398) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 6789122476433113088020) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731791) (lf 963865986695086126) (lf 2214731791) (lf 2214731791)) (node (lf 3959857203) (lf 9298122883533751631926) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 1022425977802244128) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 7969822184643240591382) (lf 1859763) (lf 1859763))) (node (node (lf 5972959257) (lf 1144016568860000314) (lf 5972959257) (lf 5972959257)) (node (lf 9076626847213796245654) (lf 9372080998813587701818) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794715) (lf 124807857881148) (lf 794715) (lf 794715)) (node (lf 2072701) (lf 936836688792485920) (lf 2072701) (lf 2072701))) (node (node (lf 87650737709102135901454371) (lf 1144046255673950320) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14161600707) (lf 8486529212276024311894) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243913) (lf 792710504258076684) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227941) (lf 140749300006960) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1253511) (lf 3178857) (lf 1253511) (lf 1253511)) (node (lf 11476967565) (lf 1144013269855010868) (lf 11476967565) (lf 11476967565)) (node (lf 130306960662733) (lf 1022425976996937748) (lf 130306960662733) (lf 130306960662733)) (node (lf 1974385) (lf 1153018271562596372) (lf 1974385) (lf 1974385))) (node (node (lf 14026940557) (lf 918833289090400308) (lf 14026940557) (lf 14026940557)) (node (lf 33538930286613) (lf 9298194941127789690934) (lf 33538930286613) (lf 33538930286613)) (node (lf 5973401671) (lf 1022435873675477028) (lf 5973401671) (lf 5973401671)) (node (lf 2023543) (lf 6125039693076896153626) (lf 2023543) (lf 2023543))) (node (node (lf 6107389979) (lf 119855693643860) (lf 6107389979) (lf 6107389979)) (node (lf 12416622745) (lf 981896875395989580) (lf 12416622745) (lf 12416622745)) (node (lf 843875) (lf 124809066823768) (lf 843875) (lf 843875)) (node (lf 141304358887615) (lf 8560172043696106668064) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 99517145063587) (lf 8043618181331607306286) (lf 99517145063587) (lf 99517145063587)) (node (lf 1026932878649892996) (lf 9371981937213971415130) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15638241481) (lf 6493929531958414721038) (lf 15638241481) (lf 15638241481)) (node (lf 3408183) (lf 140750240546872) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 140751984590908) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 9298122879135705120814) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047028807) (lf 16845135932) (lf 7047028807) (lf 7047028807)) (node (lf 1958115) (lf 855771899660337166) (lf 1958115) (lf 1958115))) (node (node (lf 10403029131) (lf 3539315) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155279) (lf 9298239976024551850036) (lf 105015240155279) (lf 105015240155279)) (node (lf 114362766901390) (lf 124809334931478) (lf 114362766901390) (lf 114362766901390)) (node (lf 9445818464107210014896) (lf 693636810013884438) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 46732801155093) (lf 100064484294710) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 1135009369000935482) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 96763667513392) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577798361) (lf 738678303845810208) (lf 16577798361) (lf 16577798361))) (node (node (lf 14832377997) (lf 1135026961187028997) (lf 14832377997) (lf 14832377997)) (node (lf 8389107765) (lf 1135024762163740756) (lf 8389107765) (lf 8389107765)) (node (lf 130307497435301) (lf 1044959922079203408) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227913) (lf 1153029267752779812) (lf 3227913) (lf 3227913)))) (node (node (node (lf 106501) (lf 3424597) (lf 140752253911108) (lf 106501)) (node (lf 7046832169) (lf 9298239972726016966702) (lf 7046832169) (lf 7046832169)) (node (lf 15638143177) (lf 1022435872064864268) (lf 15638143177) (lf 15638143177)) (node (lf 8389501005) (lf 104463134588942) (lf 8389501005) (lf 8389501005))) (node (node (lf 13758472331) (lf 3473791) (lf 13758472331) (lf 13758472331)) (node (lf 7583703057) (lf 8486421108292781178934) (lf 7583703057) (lf 7583703057)) (node (lf 16174948497) (lf 1044959918455324698) (lf 16174948497) (lf 16174948497)) (node (lf 2056437) (lf 990879889018322966) (lf 2056437) (lf 2056437))) (node (node (lf 7896026202252887867526) (lf 102263507648570) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 1035930175722487866) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 1022431476971077688) (lf 120410684874907) (lf 120410684874907)) (node (lf 1108019664322756792) (lf 990888685782564896) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 221199) (lf 1080989263820882020) (lf 221199) (lf 221199)) (node (lf 1441184869865881632) (lf 1144040757645852756) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 128108608413863) (lf 7231790286609372577804) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293461) (lf 828759092486406192) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1630343) (lf 3408225) (lf 1630343) (lf 1630343)) (node (lf 3959775243) (lf 9371783757939645825076) (lf 3959775243) (lf 3959775243)) (node (lf 12249124497688531386436) (lf 1044959917650018318) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449927727) (lf 7674566191972782178324) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473613) (lf 1035923580733145134) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 8486484158687564480566) (lf 12148170915) (lf 12148170915)) (node (lf 981902380672499858) (lf 1044959918857977888) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389566565) (lf 891795194289553430) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416393367) (lf 963882479369502796) (lf 12416393367) (lf 12416393367)) (node (lf 3825655861) (lf 1026932871938080844) (lf 3825655861) (lf 3825655861)) (node (lf 8523571287) (lf 118753900298300) (lf 8523571287) (lf 8523571287)) (node (lf 1711436586065690684) (lf 140748226265120) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 11476983971) (lf 1144052852877934716) (lf 11476983971) (lf 11476983971)) (node (lf 55530505150531) (lf 9298194958719975735382) (lf 55530505150531) (lf 55530505150531)) (node (lf 108807456308923179341512744) (lf 7231952416195958210572) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211559) (lf 140750240481328) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1253509) (lf 3309929) (lf 1253509) (lf 1253509)) (node (lf 15906152589) (lf 8855401024664405458996) (lf 15906152589) (lf 15906152589)) (node (lf 121509793800333) (lf 1044959918052671508) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312605488510992432) (lf 7969822183543728963604) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1204243) (lf 98964972765236) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 9372080996614564446262) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7986667591) (lf 140754334023716) (lf 7986667591) (lf 7986667591)) (node (lf 7986798679) (lf 855771900465643546) (lf 7986798679) (lf 7986798679))) (node (node (lf 12550627475) (lf 131950321729620) (lf 12550627475) (lf 12550627475)) (node (lf 11585104750433446281258) (lf 9371927886321861476428) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1892579) (lf 17181925566) (lf 1892579) (lf 1892579)) (node (lf 1148555360443678910) (lf 8560226086891635212320) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12148088997) (lf 8855274920576303972398) (lf 12148088997) (lf 12148088997)) (node (lf 98531217821732469624815622) (lf 1080989262411497568) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8855486620552901755048) (lf 7305586271203111387150) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3309881) (lf 990910677626060856) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 140750643249220) (lf 1138823)) (node (lf 8486322021408760414342) (lf 9298140893534214635566) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973352521) (lf 1022401787203895308) (lf 5973352521) (lf 5973352521)) (node (lf 1859787) (lf 7969714093854136991758) (lf 1859787) (lf 1859787))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 105015105904783) (lf 837769591886659638) (lf 105015105904783) (lf 105015105904783)) (node (lf 130855441318030) (lf 1022405086678351898) (lf 130855441318030) (lf 130855441318030)) (node (lf 9445818463007429755056) (lf 990876590483390486) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10182981059645284720644) (lf 1026920779524898870) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 65424767508503) (lf 8412679170193105797178) (lf 65424767508503) (lf 65424767508503)) (node (lf 12691792317210438467608) (lf 138001461411888) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17248985305) (lf 1153011675298037792) (lf 17248985305) (lf 17248985305))) (node (node (lf 120957017735316) (lf 125353386082400) (lf 120957017735316) (lf 120957017735316)) (node (lf 140200551866543) (lf 1035947767908483156) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003056068993060733092) (lf 1044959922616074328) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195149) (lf 8560081975002093977638) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1155205) (lf 3211609) (lf 1153040265822011472) (lf 1155205)) (node (lf 12416524455) (lf 819754094670823476) (lf 12416524455) (lf 12416524455)) (node (lf 13758980291) (lf 140754333827084) (lf 13758980291) (lf 13758980291)) (node (lf 1974509) (lf 140752253468686) (lf 1974509) (lf 1974509))) (node (node (lf 1679501) (lf 139646903238663) (lf 1679501) (lf 1679501)) (node (lf 16174686383) (lf 100062001266742) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 1022413883174158368) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 990883187553255446) (lf 2056439) (lf 2056439))) (node (node (lf 1677910037) (lf 1026922978682372154) (lf 1677910037) (lf 1677910037)) (node (lf 100617327796375) (lf 8855464078357723643962) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224362949183415074970) (lf 140752723574840) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1024123) (lf 7231952427191074488352) (lf 1024123) (lf 1024123))) (node (node (lf 270361) (lf 1144039658134208519) (lf 270361) (lf 270361)) (node (lf 175925618933792) (lf 981902372954128470) (lf 175925618933792) (lf 175925618933792)) (node (lf 9076870068535266394278) (lf 6789122472035066576908) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277079) (lf 1153022671488221232) (lf 3277079) (lf 3277079)))) (node (node (node (lf 335889) (lf 3391845) (lf 335889) (lf 335889)) (node (lf 1400971) (lf 918833286473154612) (lf 1400971) (lf 1400971)) (node (lf 12249124497688531337228) (lf 1022407285298987028) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1974511) (lf 1153009475469443092) (lf 1974511) (lf 1974511))) (node (node (lf 5436219409) (lf 1135002772669693998) (lf 5436219409) (lf 5436219409)) (node (lf 12282388627) (lf 1026920777310273590) (lf 12282388627) (lf 12282388627)) (node (lf 64327403610133) (lf 1022413883442593828) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852564533) (lf 140747555176470) (lf 7852564533) (lf 7852564533))) (node (node (lf 14563877013) (lf 112159246516300) (lf 14563877013) (lf 14563877013)) (node (lf 3825639449) (lf 1144026463994544204) (lf 3825639449) (lf 3825639449)) (node (lf 1576329145255411798) (lf 127550328954940) (lf 1576329145255411798) (lf 1576329145255411798)) (node (lf 9445872513900345131228) (lf 972881983854805024) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1351717) (lf 8855247898978539700270) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 1035947767908532314) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789404901) (lf 140750240186380) (lf 132506789404901) (lf 132506789404901)) (node (lf 3408175) (lf 140752253747248) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1384593) (lf 3285391) (lf 1384593) (lf 1384593)) (node (lf 129754184630412) (lf 8855419039062914973748) (lf 129754184630412) (lf 129754184630412)) (node (lf 8707800064226900869260) (lf 1022405086409916438) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 141303419363561) (lf 120956211658772) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1812127763) (lf 1026919680147488820) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740181) (lf 918836585008037946) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 124805710315558) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023655) (lf 8560009910810986151962) (lf 2023655) (lf 2023655))) (node (node (lf 14698373275) (lf 139646433132551) (lf 14698373275) (lf 14698373275)) (node (lf 11585104749883086422042) (lf 1135019264605683788) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 59930430971973) (lf 124809335308356) (lf 59930430971973) (lf 59930430971973)) (node (lf 17249050865) (lf 1044956070567280672) (lf 17249050865) (lf 17249050865))) (node (node (lf 1368103) (lf 7896125293534955274286) (lf 1368103) (lf 1368103)) (node (lf 14430052551) (lf 1135033558256894048) (lf 14430052551) (lf 14430052551)) (node (lf 892971) (lf 1153003977508569102) (lf 892971) (lf 892971)) (node (lf 3473723) (lf 114361960628284) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p35641 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27124a1c9431a03010c0228dad19ee160c6c2494381ea1adc35f873304920ac48c680892176186436386bf0b7e015c36b86330d6e1ccc1aa873d0e9a26ec4a18393077244e43a949bb9b5a344c2d48d8e92c3465c36386bf0c321adc8c789610bda1a5c34a859b0e66167412480f5008a022485d89bb0e9a35a41cb839303f623aa4ddc6190d8e1afc2df80570e9a27144a589bb072207ec48549bb9ac634042d48d5092c3465c30c89611376466612485f50d2d465e35f86190d6e17cc34a919388661cc24ddd18f0c4a18648c9869b232e26e44dd808901de09fa8cbc74d1ad234b41c983b3127e24f466d919581e602228c9d18f0e9a464c6b48393127e24f48c05193a31e26e44dd918092c3463c35f86b70e6617d42f98d691a820ec41d78cdb1a5a1a444b05191817209fa8c7c6bf0e9a1adc8c68d69231e1cd46a081630762336a8c7c5ed06de463c5a08391151d463e1b785ed14a30e5c1c98a50a31b1afc35b873102ca1cca4b0c6230c321a6c4b080f1011242cc0288498a31715246d4518980d2079c8c3c7cd0f29461683387ee8f331e6408d887f0f69460e3cb889910614606163808892c3366c3118045007e11fc6c28c3f08aa25823e7c8990f9d45fe4de89c1011145f60748088a0af415c1dc517b82ca0222155c2bf0cc20aaa8afc74b0a7a14ec30d915ea2f3456c29f862909aa134c12f917784b600ca8bac2e305c2110a890c7490cd644828b9c803102621428b8c7490e0a198c3b951598df645628b7c0f1039145b60b2824901ea02228b5c813100545a63f9886d911221b28b3c40b0b79459645787f922c71d043b586ad06ed458684488a0a2bf1b0c3bb50eb8e8a43aa84cc74502de41641bc8609213145763678628a2b7187c366853ea2b304a419451578b9219da8aac4b10931454e2188088a0971d34825838d20a60b84171911a8f8722743e150dba1b601a2825c74d0c4e099c134904a8fef21543fb51518c7a1a528a7c87d0c15453632e8770a29718fc223912ea293198415351478e0e1dc288cc74d0da20b8417191190a811e2e3c588a2a28b1b5c84e514384c618a28a0c4430c5144fe3a68263073e19ac1c386c50eed42163259084a27b0974842c0bf04fd2126458884883071d340c1844d210a1d341348183071944ee2059046a273228c452880a90b3197c85f478d8f1a216289bc109027544d631b912a8a231c3c1a9450b8a221b0c28551338cb244c63a086f50ed544be32f8628a25b11242228032a2571d043a89129a1fa449e3a086f10caa1daa2d7c56f0b5d44962bb866508161c2c2e25123887a4422890c39f0ee5447e1d08772a23b090411d859c90f715dc2bd821c8f231e4443d860a909f1e3442747678e9a1d9a88dc44d2233112c0194443888610fc019511781460f440888032a22b43dc45a51138af215ec019482b911220aa888c4a10935443e33b910d91462294441510ba0aa2202884c64b217d441e32891058e821daa881c5750dd219042ce51018aea191485f50ff817e09f287ed0e3115d43ee1d78322a1f31f8487bc89b10d543d61298288a1e70a04878c0ed059143be305884d111221f2876c0bf050143ae1688376a1d305640994f059e5e3b0c0d38f04a1cf094c1598288a1cb2124871c8b11141438644487e2a1bf086c333821ea1bb040409250db90fe1e622d8c2df0da604341a6429580aa16c414a821ca1b3010c11d81d103f9435e1998370862b00f40a584dd023d0c2e18586bd0629435602a823d0522086a869c107020a1b4a868c2d5070d433e099870f02694336169834ca08f1c3482350cb8d8a1b4428450c98082057404445b98aee16e431450c78dce0c3a862c05504b2096c10e50c39eb6105c7b150c1847a08ec13d4f73a1823dbc20c8f769ecf3d9c7b984111edd3d9e20b841d1ecd4306210841d1ed142fe3a6825d0c513c9e0b2843721753c7621e86289e273c4c79382271e393c4e11682331e2542f61988291074542ee02a823f011142e61d1866b074d42de12c864b088218a285ac68d097942ce02b842b011142c62f081fca15f15dc3a487050da542b618286e503f942ae1b890a98dce0c4a853c187062542960c983128f9b227c3e650a184764282851c1610391428602a81d1043d427e1488055047a0882000c00f0006000403483f30f26207e44e881ea13b1e4484dc8a10eb14266358852ea12f09741408191071942563a386410dd21d82849c43501114246848875911421e443fc888d06ee181c35950918bf617fc3598377211f224444d87fca11b01f4293508b8cda127a844c8b10ff1421e3a082d10dea0dfc834876aa10b1b442a05049a0921502841c3570775420616a8312a0ff212426183df0f2220d4270507d814e077c140507b8e8e19243718760a0f315d42cd50778e1e1b4a408c6e320a11e3e3c78810a0eb10bc398507382de0dfa827c6e3209d41c63ab85ff06ed41be0fb8088a0db1d2c26684470a7141763a5905ca0d71d3412e838ca0c70de43539062a0d322cc833c8a50ff541961678376a0c70dec2ff8752a0c309741c5505f85b60eaa82ec447099a150282dc3c7084a1b941f550598e8605bc1bd50579012415645888aea0a714fc368838ca0a31514827c649209b1d1c3b3504b8a7e412626984d50065411e2bb866704321712822c7090eed) (ReplayFast.packedGroup 6 0x24f23f1c659008a1cf412982cf06ee1ffc401888910261f8c45c9127136a178c4a1886310e707fc158828890c7178c3fcc65b0d2d0d761af87f91d0e18cc2b686db0e7e010401f8035008601143378397187e3c7c7cb8e651b921d4c0a380d51152228c44488a510c6202c2c485c7083a258c15883b906ba176c4398877113221543d0879b0152000c0344e878d6e0d7c6a08703072e3a1a748c2531d171d4c87191649bb740142c18ffa8ff30d7c31986db0e7e376c2f18e8b11ae0e5c6a087f912813a2e1af86330e061b6c35b8397187e3504743d14d1d0d3a260e183ba9d0f18cc36d873f129e1fe44704ddb86be3a1c2c18963056218cc02083970db61cfc6ed8e908ff3094c1678377213a1fe2743c963056218cc0208045072e1b6c39f8e8b1bb71d4c1788d8f915a1e3c1dc4c3f8e7e44a43a948bd89ba46d243ec4fb0da50d7e1af862110d700fc021828086bf36141af484185ca1b4a3f0c6e723050ede3a2825306ed0d7e1af80450e7a26e461f85c711ba15b42f189c3076e242436f803f008635044a4874504a60b3c1c883770ff222c442e85890c6a259c1418045187e00fc021869108fe1616313828088a3080c1ab8fa086bf011439e89b90ada30fc2e385e313860d7c1dbc8dd0cae1b9c8c189270df2080c2d6886b11361f846ed435f91ba30fc2f189c30cae171c022873d137215b4484835f124e1be410185ad22d2182a1afc03f0086350414186b711ba25243a2825312120e4416783770ffe222443e87e30ff222c440480450e7a26e40f186df187e178c4e1865700f201ac00e821d108206f42e3856d007e0ac43488d8f05160edc1aa835f117a46b42c28450917b23744a4874504a624241c882cf06ee1fe4458885d008a1cf44dc86df187e171c2b688bd008200fc01a87231e7e161c7448db71d0e18d420f80cd1b4521064208d85807e010c15f825904f921064208f3f1b09376e8c388dd007e010c158828904a20a02305c2cd06ae0c8a229c61d0d351146305843908fe259c22984511bb546be87087fe9083210479fc0450e7a26e44bc83df12ce3336022803f112312c48cb48418d6e01e40358c3f0bc6007410e89c3008a1cf44dc8f3f236e210432f869a9083237415888912306210436f8908912301148d789269083171c2b68041008a1c0c8c18909235a46e472a8ccd1eb221046c782eb0656274c40686d30de2226c25f8890a35b460c3818735121215b401f804523760b2c16d89490e8a094c1c88377235a1fe28ddc077003601ac369834f09fa04d2847d08f0d653cfe61f86e70e4a242479f91b9838626a28dbcc3f007e010c3488282a35f080c7da51838082010c16991829e7f01040228e5505e23cfa8d6c8b110ba161c31a8967232f10f423f47dd91621f728c3c03f00860a0a8c1c367062136b61138d0e9b5346bc0344c3f9b3630fa6d1c069235e02ba6cdc07700ea07226c7c2f105ea0eda6c2c043008a3e5a6a0c03f008609741404d01891218a264ec65d0ee530fe4bc80450e7a26e432f86950962259c4d483df008a070c7b84963807e010c34b861d04f9258633082bf0d2d250e32d85be90830d541ce83a106ce252446e89090e8a094c1678391076e0ddc3acd08910111cf62ba86e50bda166a35bc62512861adc021803f0e7a30fc01f80450c4611fc42089668e7b1adc01f80451286178c2e389610e921cf4311874d0c661b5c64e847f0eb2210489589628eb31b5c319856d129e25a44be839307be1d6462d8586993b1adc01f80431286189461fc69104f9234644488629083366c6c28455187d1e7e3a4874d052e0ea23cbc6550b551afe44c879700d112b6256918300d11ade35b86bf232e250c2fa861911a21a6c4b08dad1a02178c3378cdb0f3e1cbc4204c7b80d2461c0f248419082350262dc8611136229a420c3b11ad11e7e6cd86b70d7e340466d80dd0e6a368c20f814f0ace12b4418882f1132227c420879f0a42147c2758c9d081a0f1c6c2803d07be137463d8da9219206640738c3f18b602340554c9d8c4618646c784f5193a055c04480e7093146760ab8088a3170a4410e4d1386d60222680cd5119ee1cd241ec83d0f7722743dd4cf782c23402447c8a5111e1aca468c9611286465c8c586bf0d6e46b439a86910bc617d42be8d2d1b46234404490c9027a0dbc0b0815706d631ec66d8c9d007203e406d804b1a26467410f90d9006233dc1f5822f1b0a106c26e87998f3201a2689c7490e9a0e946bb48d19b4634b436486bf0c4a1864029805100aa015c64e8c5b1a260aa46c7850f050e13d446851b5a366046c41f87b1913e1ec28c5c4bb231546ce20d8520a36301a405491af9ac61e528c5c74b231546b6348872f235a03cc6a091af1a5946b639786910bea350469691ad0112058c8d7c3b519b546b630c80510c4a015415480530d7e1b2c1a78d411a5a327462d8d1306360a1c46251ab980e2f8c2ab8bcaa353103424f51a78de21be457b51a5864a22d43f8c89b0fe1468e2a481a4a343226c448c8910d65467e44c88408f5322743d4519d8e92189430c874d23370e9c153518f852e12628c6c86d0ffd36b631186191375358e44f879e9aa3058c680c0f1011126ee02880570931250e4b091970d8e1afc30c86b70d2e1a54399918d049203d44a18d01011242ec02b85bf1376)) (q (ReplayFast.packedGroup 6 0x22563a6905291271d14839488d8ade4632444c7012251221e3a4911e90071d1440147978ade1e5a43fc055231521e61248cf690ef1c04832487582ae435a433c64b21d90dee3a2837a8b0f15b42c34119807204622d5c56f0b55079e01d81e683d300ec0f441e5807607921f0c03d07c10f8e01e83e2815b00dc05640a9806e02a2055c037015502be01b80ae8257012c095411d80720472061c0490185081e0268206841301341044205809a081208fc039023d07ae01d81ea84170134105411b8072046a1fac04f07e90fde02783f687e7013c1f943fb809e0fea1fcc04f07f116b62b785ac90bf229442f479b91621e6a1e2c8b10789216e45888668f8b22c43e2401790fe005a40dc87f10351f4643f87d08f4721fc3d1482390fe21d23c3c8990f0d1ece44c87b29027226441147f590261fd241dc85b107520b642d882c90c322248a741cf9112073a42ac889110d1fb644d87ec906f226c41b481d91362182403c8071039211e40388789067201c4234827900e20ca40cc807104d205642a88768fd321543f447d990aa1f623e9c8550fa51e1644f87848fab227c40c409f913a027a3e4c89d0fa91ace44b86b28f5b2254359479d91261aca3cdc88d0d650f1640a83c4839f1f240e740e18f5a0382034c79d00d11e563cd80688f271e5403447898f2601a200bc789002d1e1e3c380168f0b1e1400b51bf87be18d436e845d014e0a040ef858a86ef1d141bb437f8e8a0dfa1bcc74506f10df63a2837c8ea31cfc3a847578e7e1d5a297c7430a5d16262b685888b1715b42c54d418c7e3502874c05321d111463a48450928715dc4a14f9789623e5a6cdc63d1b3544f6325913c8d6f1d1c35b50618e9a4182155c259055545363a4914ca28f1d248a350cf80a6433a14ac23d0529437e02a90dea23b15d488e50dd8082437289bc053226d43463a690d08437015410d421d80aa087210fc055043d088e02a8222881b015c20647758e921dd23b9c7490ee51dc63a487708eef1d243bb50458e924112110c055044114f63a5853c8a771d2c29d438f8e9a0e3a2a0c74b0a8114e63a585388a7f1d2c29f47638e8e1d8a0eec57b03b90f4e2bc83d28b8b15dc2e2413580a604d209bc053026d04ee029813a8273014c09c40c980a20322092c041024904ce02981328b3b15d42ce459f8aea167a2e1c5770b8517062bb85c08b7f15dc2df45bd8aee16f20fec04303f90fa602283e887cf01141f343ed808a0fb21f5c04507d50fbe02283ee870f1d341c343898e9a0e221c5c74d07150e363a6838c8b4315d42d047658e8e1d923b0c7470ec11d7e3a3875e8047010c011473d8c721cf26c2c63f1b09456e3a5915a90f7015443d505b808a416a3c1c6330dae44aa04fc783002d0276064809d013e18a28dec06902321ec43ca51bb881a15e41e786d2a373188413482670da646de26784d1006546b631091aca36b35bc6b58c6b117b052c01e88bca35b187c0529112a3533e6c7db831b1d813fa67ab8fe9076a3f3a8c6c6550b59461e12c80e901de0aa4850827ca3071ae436087308fc715dc10c87e2a2d31b942f68730a2cf15542ad8be2a2cb1c0432f85770bc6459a8a2c57b0c4207f413e4d41858e3502794c36b1e5144a61b5812f069d166e37290750b3544860978f3ea1c71c0428686bb0e694276015844923511cee12e818904fd1ce639c86b50e75426e0ac81570e694196292850e9f2f197c7c2c43d09353cfe292850a9e530da40444e918e0617d41b48732804701c401181fc9d173bf475b81b31c41366e32f84b10d35350632f84b70d35327632f85f3096a1a52480c56f0cae1be410185ac91a71cfc74548af8dae18cc39f909a91471b5c31987538e7e1d4a3b5c5770fc5114637e8c9c86bf1bf4890406b9b0a0d7c022873d00d635043b5857708a20e8c6ba445180ee01d43f088fb0c661b5c0e484508ed701ac03b80750ed6072446987fb838633623b5c06b0c42010c01f8d4106be0e5c13e82b10db61cfc022873d008231e467a82f10772202c45288a30ff61d4c401863312790d76020804318d233941788d3080d70d7c022873d0d6e0d744808d410ed201ac00e80791d221f8410d83a50fc63ec43b588d5118e235c31986d7072630fa3b5c76b0726250410189108ed7196439f8d9b0dea080c3b589b5115e18cc8a24e918e7e23ec46088e90c661b5c32c83931d21399632f86969b9301040218e869b37247c36b8dc8920324040358079003a399410d87e3008a1cf46cd806b00f2007410d8043008a24ac47089bd138e0e944a7856d0cae1be41018fab1f0a0e4c129858321d646342d6490180ee01d40e48e650082010c4808e87118124060358079003a086c3f1804100863c7c743890104063ca40e188f69e3f010402188e51d0f1b9c8404e658fc22434381914c88a323a41c9801900ea01ac06488c10e7e007403c821d11ee070c3a98e25114622944058f29050e0ef21aec35f008a1cf4035801d00f20d7410d87e308a201dc173807906e20e5c36d8dc906ae3fa26e4c91f124218cc61f445180d601e400e835d04361f8c03b82e706e21adc6a08d9b12560e944708451138d366e37e83a31939258e12990ea8eab1cfc3aa480384a641923f1c5e30dfe250a1aecd9b0e060d7c39f80450e7a1adc1ae88d5072e45344de87e31a82) (q (ReplayFast.packedGroup 6 0xcbc36947a58fa61e92977c7a101514b967ac92e51ebd4bae2ca83eaa5d3123470b4f5b81f6046a7acc4151eb6015c20d8f59083e3d742118f630b2201842468e1725d2113c23684b31b86454c046824104963c94797828701864bbc05552e9882a3d6c20d8f59081e4baa78cc5e107d1164678c8f5f082a3d6c2118f630b22106c7ac841f1eba103c03e83c725f611a47b04591a5d23c647af841b1eb210547ad83c7083e3d742118f6300de01dc2078cc7199241c4243848b07ce0fac236846b08d2164431487010da614340ed810b02a600cc050819ca5d34bf47568f191ebe10547ad841f25d23d7297ec6c30da23c647af841b1eb210547ad84231ec6055c282810d20e216dc1a5813aa5f712f42ef83e8a5f31ec408d52f1801602aa78cc067081e05640b2815f1d5a3cf4729852525e23d74209841908423d6c7ac8f6320e2101c2db85a31e4a0c6c1f5857d0b2a3c6417881cb03d24bde10487c90f954bd63e987b6a5e3056475692e525e14bce1e390710bc20faa978d2e921854bbe6b187aaa5db1914314826f0b394bae1e383e6a5d312340dc8e168187023406152e783723ab2972c7291ec94b8e2c883eaa2c741548449162a5c31b3c360834e8d531aa435792dfa20a41a68348376a5bb090c0fe510fa21e1d4296dc2cd06ae0bda96cc70306954b5e07890a2a2a701148a944ad883e159c06e84aca5ab133428652d396420e4c5eb52d1a01e15947a852cf8bf24412847d08f10054b3632c825311a54b2e20f8d96a593362468585a91b3d4b1e3e98794a58b0ccc09c52c38f2a20542ee4fdb9e6e3f742b38fdaa58346dc28647978de2449c88a8796a57f1b14368850ca57b094c14552bb812a0322838c42520e14ae60e581e4a56f0bd46768cef197633a42b388bca56b31dc17a8cf2a567070c1df52b1808a00fc23f515d8e9a098c336915d07194a7616d929ca55f055409c52ad8cca085c2e252ab8fda0be2954c2cd24954a9e13190d0a54b0b6c1ce8388a54718d493052a1859e0e441bc529f80fa0b2294ec39b04c60e3a94dc3cf09ad4a6621d845ca52b436c94a483d907a147294bc1290df64a1a94ac8430a394a4e3718730a5231de483d52718e0649c2947c2db0736477a946c6370ead4a2e0848134a5130b6c1ce922ea50f0d5c1668324a50b0d9c93c528385b648ba44cc16f11314a06094832491330e4c44c527f85b61b4a938c6e724e149f6332870b081616f293dc395100549e616990c6a4ef1b643aa52758dd61d82443c7090cd6221a939c6e30e6949c61b38734a4df17fc3a9526d8dda07ec935c2d306ce0c32934c25904fd499e06a80aea4cb05bc1be52638cd60e7c3bb526187be162a92fc1fb0625492616a922b2491497616a91b921a1420e1cb9082a4b744b431451db8dda476a92cd1b907194876332921ca4af190c3769078a4ab025401952538b2a17da928c6ff0b89493e0a98132a49b07ec2ce524b8ade1be48d0524985aa0e22923c6db0ea949163cd88a0a2b30b448ac523f84063ec291ec62704fd48de1688378a3f3056409c51e9847e0882553caa715c6153c56c8545247d451603e84bc95830b541874aa7a46e2a9c35d8ac1159b111c29c4ac195e62b045719237154e1aec35a86d9228a15542a98af5159a111c334905d0e3e47e40e191e90a1a1d540848133114201f43e2923d0182126c921c543097949060aa8132954f2a9c91b8ae3247f154c8368acca47b1334383905d0a1a05a409381ba954f48dc3a58af315821b648a28ae30f021bf40e191e90eaa22848448553159a133482e8169031605fc6628aa70da60b2c1bc523b83f648e632285a0a46f2b642a78ae2a46b05fc82552338882485a918c66d0c5148be12e8386a45b0b54369522b871a098c1d55229887a485a913c8b30f161d42912c6330dae1d42911c6470a8e4132910c25d21a1487e0f8827aa4271bfc909521d8816125290dc3cb07cd486638286630ee1485e32580bf0901485637091a0a4271784907c5bd0b861834333911d241e086a908d0fd0ea5483e0e8859ca41b0b3c1ca920b8ea648268b08378a40f18d428b86dd098248161ef84e108ae20ac41c52038482086a900c15d06e147fe39891fd8dce0dc28fdc6d9229d45168a28ae2a3f30214380852307fe42b28fbc42908561cc28fac09d0931166e2f7859aa3e7223c45951cf8c82473a8f8c09b019147be08491ed82ae04ca8f5c24d0bed47a61cb839314862a9c8f3c17f23cb0b5483551e38c921d828f0c24906e1477e1318386a3bb0b3c1bc50978c6a425a8edc1fb061947668728752a3af0f7c81b51d5805603228e9c3df0a2e130436e84e0a3a304ac3dd8788a39f1ba483c51cd84b218a28e5c66b23931bf43b851c78cd6451a8e2c1c31f01470e2ba825923831914314518d8dc61d828c5c587230f13848bcc83b10c9453e31b8750a28b15542a98af522522b323b2c5470c8e1d92894c70720c9447e3718732a1db092c2fb50d78a1a42c60848132a15b142c28484d102654276319912aa12f0f7c2c350738dfa419224bc61b092d41c61e3840ca0cb19a43b85063813e1e226d1c0371b45414e3a59178a09309148584cf78e9a425a458c73f20e10276028809c914b0af48c3489f8aea451244ec01f2139226e3a5904891331cfc831459b8aea166a44bc2452159) (ReplayFast.packedGroup 6 0x352c67f8d5528ba51640a38583009a072c06e9188a8eb053c0a38c72a8e70ecc63154718c4221ac36686cf0aea15dc2bd86b900aa430410f90d922260c3c19b8112a8df51342bb857b1ac234646988ca918d2352c11b80db048a50d40a380fb083a0b9c08c87b521b601340258cff191651b619b821ea8d71ed408d546981c64aeaa33c0d528cb023c05454638aea15ec96e5461a8c231a41768c5ea8c30bbc1788ce4a8bf35542b38d58a8bb08cc1168cdca58f4b1c0f5545b807a00ec6745459884210746bd5457839631ea6a7c5a91a9d20163d98804a8a351443c9545581aa037461a54538d7e1e4c3d093078f624c1aa28c7b1023d513e23b83eca89b00e401e8c6ca897039ca24c2970591511e01c91bca88b185c30f8494a8870c0ca1a542f9b2e159c6cf540180ae18842bb8579084e1034999828104fe010c12280f5280250bc04454118ce65042a20d4411a5208a46875441846e08b467c543fa87a334c2b08cd0a87b15942b18d90a87731cc2b38c70a87303ec45e54379b2619cc69353ed80ea4fb2a1ac5750af64fe23f5d0890fd550ce2c18cca9037206c3df5431809e012c648542f82ae50b636086cd0a1950ae66a94299b26159c6ce54278c1214baa12c5750af6091c0fe518b8c6a0f7c8c55423894a0f7c6bd54219b0613746d0541f99961374669541d858e1a6aa0dc5750af20faa44fc07500fe03bc07a889ea83315d42bb91eb21da4fdaa0ad4151979505e40a8794a82b16a4667541381de1a6aa08c2870fd1503e6d08d990ace3362a06c469085a0fa2a05c5c91b554fce02093f2a81310b4077846d0979501e2ba857717662eec2e48bb6a80b34f41da8d28a80733842c18d34a66703bc999540182ca0224124824504f94ffe10e834ea7fb031c88951938d821ae421a9192a3ef1b0435c91f6a7f7109c24f53f9848a07f299fc22d267d4fde66c8d3f076a34aa9fac24d06e14fce081809722254fc62ba857727df021404185f6a7db01fc07880eb113d4fae374904ca7d305f40bc8032a49b1bb492653e78aae153458e53e596361544594483d86e20c5c41e812aa7c7076417253e18c8a41e29efc18b20b94f7637390dca7b70f1c1f553d9888e126a9ebd3550265141e28285070da54f5611f821ea1bb054c86e53d385c2099c1c353d18b8a480c2de53cf8c860f942d053cd8c960a029e5c0ed01ea11fa9e4c7150e421b4a825c17f0a86412a9e3c0e523e144663689118a78b189c133826911354f0e1ef9392a783110429c53bf805a07f29dec65b0bc61a529ddc63b24e91a7e381834c8d3b1a7c306869ca773055409a53b7a1ca14ba9dac40b24fa4eac28985c521d20904016821aa64708cc99153b382ae04e29d8c8a910aa19d29d7c07d026544662a0844d22314eb62668508a757102c3858508a4ff1c0c93f53a98c8a09fa93fc74d24fd4e9e8b588b922094e962238494a7471dec3b053a1846e035c05482b91ac61f929cfc2d921a60c4a9ced1050c060dda9cdc70b0b794e6616d8386a72f21843ce539591a221329c9c58708ae4e464168864a0eb0fbc2189074a71f10c41f7538d8bc21cda9c5c3d508ad4e263ac83b8a70f1d24384938585a61b4a9c1c6510c62129433a53818b8e0ac433b537f83a2086a9bec44108960fa29bdc1291d754de6362830ca6ef07ec322827a90bf217c441537582c64dce07981c8a6e34154882536f85b20484187536d850609fc0f8825f00654dae3618736a6d31c0c1b390cca6cf1b6c9b2c3950ea54d8e0af8526a49b1914926525d8e9a49729b0c6d90ea14d7e2fa806b01114d7625e80e9093d4d6e085810d0e2f1c8c38b86d2a6b30bc40f25357826e4d56086810b0da54d4e21e866d26554d4613082150cce0a9a9a7c02d005203940aa80c9042604ca9a1d3430f114c160ac9304a69b137407c811c890b183430d847e88fb49442fb4479890a184c23e446788f2119c314534b85ae0b741b8534985c2099c1c653478b52081a9a2c5a9040e0fe440c87da9e3b0fac1f386431e394d0e3e48205050a03229a0c03701b21e222c6c431091218a42c6846b07d116ce2d984ff08194cfe06a8037009603e43cc533d8606049299dc1e307c54ce637685a0893b20643e04497892e127299bc6630eed1fa63ca87e905714c8e026803b03964c8c10387c90f961e242e981e69eb33d643e543e187c2201c3d351ff886a10cc043808523fd4cd607a84bca66711c425e5331810e020c293446388c612f294fc083253d4c9e993811aa65f058c0e4532d84920b22919c54324653e163348f84a657192c8e65329810a0722993c8070f714c96844880907754c8e01d85cf0b924622990c0f105924c7e04181c8a63b0664140510f8c5e443a98dc4170d7d4c6604382c8a273420c89c93178c5e1b6c98ac3970ea54c4e16992d8a6231c3433382190b7d4c3e42a880ea5d3184c313827aa5cf1924239c6eb2099118e23184730c510d46118803b0096050c86d434986a21b141a452e5829603e427a812aa187192c2414f598f92081a2c8cf591ebe164420792e51ec6430c2108f5d0a4e4b9c974530d821e1b4a973cf591ebe140497347e78f661f9a985c1d503f90c26123802d21a60c24984c59303f94c1e08c800b01514c162808134a6074bd40f253018c864bfe372859ca5fb13ac29352fb8672)))) (q (q (ReplayFast.packedGroup 6 0x10941f354ab885e149aa54c1951f95511606c9444a94f023c05554a58e0e4cfaa51c41307e552861268088a93b5274715549f82c6527607281c8a9370cdca4cc23f06e1525e1508fc0a92b17b431c8696a9274d5409a5491867a0d1436944518efa1142a47c72f291b1ca47f4548b820204d2a44c33506561b4aa43c22b044e3edc1818f86a637013c98d548580360084044548383aa0b92a40c019003e0222182c30505fa1b4a983cd63260d4bc6025813f0f121eec97e812a90d30f241f44831911e21a42d7482f906220bc3d98d6325e20462a3fc47707cd51ce38086ff081942d621a90b4a8e3096494f546f85fa07f2a30c12505fe0c1c369545d8cca16fa7adc1471eb54bae21892ea8f3300e43cc54598072052c20f8798a8a30234a22c4550155507631f941ca87b05649455423807e03ac04453fd8912123c3145347886612f299fc6690eed4b6633692baa5930e4440150578dea0d5c82b910489270f2c1f64491a12a152214dc491092618a2147c28f053618a23d2c0ad0f4a4ae295bc0fb05e204628f9c031080e08728dac59321b1463e02684170b521e548c4c7d90411424e01881fca11b04248744f678102423268ac029019133e611381cb03d1339607a909299c300f420d90da98df430443f834d043d31866308d19076a34c2630c3b107663452521c3b11a6529066b785671ad928ee2b192c891eb026c88948ef9966159c658456b8c423d9a096c3672869047e08f86490d721d843bc877f0c4221ac82686cf0aea15e42a3854507da33e4096828128c6090c2b5818f0606048483588ef11ea46b4483c05300aa4b8247ac0e705920a5c14992d891df090c2bb90a10c2e18841d388f511de444a47ac05100da0abc16448ef8c3e188405280e7018e0b222b5c1bd0d9e15dc35c819b061e4a14395872d06de4284858856b11ea444c0bd88ee91eb05dc477c3a728ea31ac6b98c2f1ad635bc6818c8d083a137499f456b8c2e187c039805100ae01b425e8498825b15d42bc83ed19f2188443586cd0d9e1ae40c880b901660664138906b062631849a3856b222603dc089812d04921cb443a81c3236915ae2ba857907da01cc47a88ff120e23e44779333284504b695b81470aea15e41f68053222603dc08c87b50fa204b42b58cf314760ec4a2e92b919c928ee6378ce08ad71ae436783130ad615d42bb90ed0e5210d451d8a41149e2a145468a8714ce29f43a282d1224e1bd436e84c323e52906a2f83b1147f34dc2b38d38947715d42bc83ed148228f45218a3b284628fa096c053222603dc36786c10c2e187c2ba8577062e0d2c0969189075243b412590b3086a463a9a3c6cf0aea15e41f6862110d61b342bb857b00aa430410f887f22260c5c07b8113066e04b404492b723121ca421a943d23694adea2c8c68a313051c08c87b50f6e1f443fb918919ca0ec4670518998de08c41b04c6f9a7a500c11981ea98c309c4310886b0d9a1b3c2bb857b18ca09243958c6100aa087c19b8dac98cb51846708d3105ea3192630d3fd04e25184a268cf3231231dc6368c6118ca317c2c1804d0396092439681e7059251d43e587cd050a1f243c9934701ba31bca008c70a31346249998433288a0bd46548d4b256e3562a22cce9194233bc95bc56328714626a3081bd23120bd46508ce101f61cb495b4cf98c4221ac36086cd0d9e15d42bd86b904fe09ec0c880b3033251c467c9435284a07f40118737010e020c88993330a4e044c2809444a88f033c6294cf98d9e1ae4173830f06aa1cac396946f288251d49fe947319f234846578d0501b603ec0269446a7fb103c9998d9699f351d4a26947319f232cc6518ca509ba013406d945099f303ec1d98cf91a4a0134a1c81c7288d047e32486b9209a188408f819704fe047c07886490d7241349fe86cf032a51fa9fec621032e3d9e140946304fd0c5662e814b19a5047e32486b90ec21de43bf862110d641342ba85770af615e42a383ed199600f47b387a11ac6047c0c78199050209fc610824328c60c0c0908cc1198e21fc65e804d04560c543948cd7083a4ff43c9814318fe014ca2591aca7fb032c06682c9052e311218accc1007a1b042ba85770d72334c39b841b02a243b435f843501b2334208fcf670f421ecc2ba857907da188436786b918ba0c540c8828104fe518c173830f0e5a334ca0f814b023d3d9e2ba857907da332c31086cf0aee1ae49fe8c5d062a0644140827f1842518c05782e7250a0c3c66890a10e561cb4a008cbd19ae334ca0f8f67199e052c08f83c30b521ebc40f83f4862b31742ba857907da332c66286cf0d72327c0cd80fb062a32ec18982f529063304395872d19ae507ca405483998a0bd431085770af6052411881190f6a1edc3e887f728ee0d8465e83172182087a18accc504e232fc18a9435075e330218acc5d193e03ec2ba857907da332c36786b905ce0c3c395872d19ae334ca0f841d02960c5445e94070f7220cc2a8851ca7fb1884435818f0332327c140827f1842090ca31808f015e04840548cd10196033499a82c9188a01cc9fe40af88aa036405754818b0629a2a3fd0a3061d51f61778149023151ee3c783bea8f3160c672545d876233faa2cc3b118c936b608991129b2f51646c084191b2d33cea2e8dad19e551de17a92b8a31351346b08ce518d2) (ReplayFast.packedGroup 6 0xd8418b87bf23523fa444b8351107a3f142098fc68b6b10dc2dc459389ba52c423b8fc2861310542da427984f2185414142019cd608047608309005e346468e92eb0b263f0a184ce6b04023b04a6294b5291a3cb40aa830900ce03dc010801b0f32032c04484351f8e533606c94c9a092373aa62c14b02923f243978fb6a96b00b4017804f009a52d47e28f9b026210ac2db840ca97b013c3cc426f84de18a2a5ac04f009a3f1444b8f9aa91b0804a43cec125f304240d58f02a4273b0468c8d1d26b5164e26e935b1f910c261008ec1081e164c7e283091f86106c7e48159093b1404293420184023f1421583091f86127420d84191f923f1c40d883d82c603cca42449d84023f141848fc3085639ac09f804b0072019c010849d107a01f406586bf0f4206bc796942301e603946e78fc728a238aa41ec01b2166058c40dc1af1e5912761008fc506123f0c735813f0096049c03380f700363f2426e881b107a42cc0b38799093a41260cb8fca893b373c06c80cd093920f626e813f0096019c07b80cb0f31206e09f804b00ce03dc3cc801b019642cc0b08f2d01ba033c24ecfc7091a38aa100ce6b005e164c1008fc9093a531240bc0d91f8d127627a813f005a0f0c26e85b5269a0b9c0fe857d07c6127440b45b589ea1ebc24ec81f07e508062c98201005a16d40fe82d909391efe18b81270042006c01680cb011205940b191a91e5a086c06794968b6b0c5c093802d0bc2087c39791a88b2710441848fc2840339ac09f803904023f2421b872f0b26149c0b1948c8b2710dc025806701ee008400d84eb02561efc86d80cb0a4a022224ec72f218d0d0e095849d07ed0c2601792ea840300b401794c525ca1ef43d8813f10364d342be82e703f9019e1008fb704723f341188f8704563e6c112802d1a32347403383090b6a087c1a18fc080cf08047db82391f9a08c47c3822b1f360894016802f1a32347473592eb1f86164c0fe93090afa20f410f821d05be019c38b82011f6e08ac7cd94b51d82346468e86c3022216c478182a12979019e11282011f6e08ac7cd802d043e0c5c11c8fcd296a3b0403380270042006c0178fc910363f14a5f91b70e1e143240dc4dd07864b9440d83e2907b08047db82311f0e08e47e6802d044a164c2f081fc8b73058ca11459384020b6486343078a3a4be441f4201a96a3b0401785b91f8a080417382d9107a0c1c735904906264bac7e192130e5e3f22183c83d04020b642c98225005a346468e8107060e521c3698f9b267716d410f521389ea019c031934d09ba1ee4419851c907b3f3401685930b7220f4112822d1f361bfc10f42018b72164c112802d209208047e68233045a3e1c7cd81fd2426087a100d0490b723f142c994b51d82019c112802d005e346468e872f1f9213d499d857d2992087c7cd82271f0e4bac7e183c3299a39ac26e83e3102e207c3dd83f704024b92a66c71921a553262c99212a67752d47608225005a00bc68c8d1d03fa3e1c1138f9b043e168c2da90d31cd653241e1806709ea0fdc41087b10faa4cea824c5b90b2600b435a8725107b08947e6822d1f36087c86f85bc8b73089401690491f9a08cc7c385b90dca1b9c0fe45b9844a164c01690491f9a08b47cd821f0dfe086c1198f870b72346468e90d3107a07f4a5c864504b21094a56827f017a521241ece6b044a164c01690491f9a08b47cd821f0dfe086c1198f870b72346468e82e7060a044478194cd107a3f22a66d4b51d82019c03194cd010210942138fc31f8e13749a687b9106614842b394cf83923cb2a66d4b51d820894a4280c5297b06cc71550498b2652d4760806700c6089400d802d005e346468e871908561c94397889721a63f247cd8e6b044e3e1c9758fc309ba533482482e7269a1ee441994bd0a395336a5a80270042006c016802f258210322dcc5b90e563f3a44bc5b7043d16e61b78593044a006c0168d1d1f9a08cc1168f871f36225c0fe94b9043e086c32282590b7252b2a5ed4b509e63b022dcc27f08ca16e22c9c5931f0e089ca5e533b80ce018c9a684dd2675532e23b94a71b9d53267e194c788620faa2c9c7030b2553169758fc2a97f10ac20645938b263f3411694bd9f360cc47e054b9a7c207f241ec72d1f9d164e1b38d191a3a0c2473582df296a3b04112802d03fa164c2ca86d31f8613440888f03107a0584a5bc1a71e5920f6a5a8ec100ce018c11280f7005e178439785ef1f92103426e8fc509ea20f2a5ac2251a323474a5b94b91f6e0cdc19c8f9b045a089c7e694b51f0d52e6a5b94b91a323474115823104723e6c7c38fcd068e52f2a5bc225297e3edc0ab94b706e1530e010801b085a4652a60c81f07ee13ac09c54bf84623e1c11c8fcd1a323474112802d04563e6c10f85b526aa46d637391b4a97b46d49aa54bb8e4e4d52a5cc101296e042c86354b7a9763f34a5b82251a323474a5c83370e1a3e6ca5a82271f0d52e6a5b810d1a323474a5e8f9b044e52e47c354bd82ae52ec7e694b70202042c1128d191a3a16d4a5a90aaa92f525c71554bba96e043468c8d1d046608e47c38fb729731bfc18254b7844a00b4a5b8fcd045a08e47cd946d1f6d52de68c8d1d296e1b9c9aa54b78202042c35a8719061d52d6086802d26aa0c1498454b3843e3e6aa58c4dd295f0f9c7e154ad878e)) (q (ReplayFast.packedGroup 6 0x4b9476081011cd6080404380f7005e346c68b8d191a3a046c78e8fc309b60f7c44780ad107a0382986c46d1c56009c100807f01920a140338245049a3e1c7e681cb2689206e972948688db4b94760804f0612040473580390402020c03f806708da00541f9881f10361e22236d2e51d820404735820108da0fe42d48fcd048e09347c38fb705e24c0e18492e51d820404735806701ee4c0c08c446da5ca3b040848f030126013c18481011cd600e4100808700ce03dc0178821103e1e143c483c301a603347e18fc708da373a184d2e51d8204047358d191a3a052c0a48fc906123eda97cc0c9050a4d12978d4170bb14baea2e840c8223044498647f7811a1fda18fc201010e00bc26e94b1063e3f0a972c1af1e5a0804971c0831e3301fc0e447f7819a02aa18cc6430b390806100810302023c0c7608319296d16e621980888b6710a404444d9881e10842098fcd1f8a346468e8419083e3f0c7e492e30b661b4a18cd4a90403019c07b8021003639ac1008fcd0fee16e47e484230632136478c815525ca3f1c07994c301123f0c21384dd297a3f12972c3191e3205542dc8fc91cd64b9426e8fc325d6013c0248fc51c5610940729484a5d739ac18c81091e063c642dc8fc91f961fdc1008fcd0846019c26c80390f26358c0cb94651b9d4b9618c8f1902aa13641008fcd0b723f2421187f71cd6019c07b802100361e6408d804f0092000c3da8fc51c561e8c0728089084a3f0ca2294c89e333c6418c51b3811e02ac3d384df904e12aa26cc3190b723f24735802f09b213747e18fcb09be3cb406e80d51f8e373c216859289bf0554a61819709bd136626c8fc504023f342dc8fc908461fdc73580f709de0c1a418c4ef1f89206e06794ce89b316e47e48e6b005e136440bc4dd1f863f2c21294ad0b2611a426fc8171b9d13663fb8e6b01ee046c065831904023f342dc8fc908461fdc010801b0f7220cc26c8fc3084a02240aa8f2d0ac6148226cc31902123c0c26c81ab1e5913663dc88330632032c2dc8fc90fee0554a4284271f8e15848d9431984023f342dc8fc90fee39ac07b8ec106323f0c26e84f308460c1a18ccec10b723f24279831910350d4686d88430a3d0c66a6483511f8a1094760804b04023f342dc8fc908461fdc735803900ce03dc01783191f6e0584a4280cb01ca1e4c3cc8e2b1ac64baa18ccfc5084a108c01c806701ee00bc68d8d17060e137c26c94b107d615f418c8fc7063f11a47e54319809603649a087950f76205409585d90bba0c6418d831f0c9e20c21a8cec1009608047e685b91f92108c3fb8e6b00ce03dc017835125ca1ef43dd87b102363f2c0cb8dcf26823f1c216846929610d4697c83511b9d46a640c80688a3710b4236c46d07cd0d4601682011f9a0c5c97885b91f92108c3fb8e6b01ee0d448d4851b06e20b9c08c935b0f5d0d4618b820107e200b486f821f0b7a1b143618350a5f300b41008fcd062e4bc476085b91f921fdc73592f9043650240669496a813012c211803900ce1e249adc81f07f14be618b8ec1009608047e685b91f92108c3fb8e6b0072019c07b91a90a36530c1b88fc705ce03648de52f18b4616a4a5952eba9620234824c44f01551efe084819a8b731efc79685b90f7e3c6697c8f2c9b533f3c670c71f0e264d523dfc7f704023f3473580670042006c0b187bf1f8e10846708ec1009636a47e28f19284602246e780cb01ca4d0471587a9018606cc1428f031f82032c0b1803901ee05dc978831707453c662178fc3299a00e4033931b0f423f2c0cb818b1b9e3c0c04794449b53338476081630042006c214808901ca06e47154ce182c633847e28429093933860848f0304023f343df8fc702c61fdc735803900ce008400d802f107a3f0c21794230112373c065808f26361e84055844f07cd20f602781091e06108401c80672092373c04780d91b5251123fbce6b027e052c0a48ec11f9214747db47bf886620f228ecd191a3a0c2638d94ba840339ac01082010612051c0a58f2d0b6a3f2228dc15502c246a21a8c18902250c261008e6b005e0c241a88fc906c313747e18fcb086251fa1a8c02106a10c26100802106123f241a8c5b5291d0c2607b8e6b02361ee44198201005e0d847e184310612148428d8415083e13ac7e28fc7297e11b478c430986c23f0c218820106a239ac03380f7005e0c24a2c8fc708da50242f683e886130c2410043619cd603dc08d87b910661ed4100835100ce33848d983099f96071c0cb8f2c8403080438e8fce840339aca628dcf040239ac07b80210036046c18480cb00c2035406c80cd1e5a3f1c7158435107a02247e4815506c23b043dc883309ea1472184cdcf040203dc735835100ce00bc3cc840f0612113c3df841b295d1efe7358dcf04020c24227835101ee019c3cc840f005e3f24a57840f005e346468e841108323f147e385b3107a4d543dbcf2d0b7306bc760430986a203dc08d87b50f46346468e80ab001e023c0468f031c560424088810f1d820c2438b8fc8861303dc033811b28b20c247e38361891a3f12100c3511cd6019c01782011f92052c26e8fc31f9610c41f3844f08d23f1c06c841f1b450d4602594b51d8108061008f871cd6346468e835126b63b021a8c43700ce03dc0168127027e1cbc3948fb705e204643da87b70fee) (q (ReplayFast.packedGroup 6 0x51de1139476a33318fc8cc54bb828e046a9a6c14526994d661189358a5e710c497943c58ae20f120e7c573039d4c360ac930c9f8b091c7e25309848e4c22a37c24528dd52de0a9948a912f090444b547f885e51faa5ac70724c54ae611392b8a7db183c9f6489f8c1e227a2b5c60f0ad54cf60ae933ca6270d9c98952ad8e1a4ab2061c0cd01854b160ab92c4911b1bc4446487f847a21fa96cc0e325b14dfe11d937ea7b710949ed54b3885e506a99bc705266d48ee376923a8d6f184435b53a7a74e43aa9f5c70527a1028e08880a30309489e1c882b3295145d61cb82b31b1e4c5a5aad227226129d616c8a74907b110c8ba817707190a0e3158283175618b4318862f174e2d5441e8bac88cb4cac232827c907b151c9f5428385062c3c12e874d28e62eb43198637174e2d542ba883ca2ef02fc2ba844120a6120c314817902fa0f948bb54a9a7124b229adc2bf24d11bae1638f28850717e431585ff29524d6c53394b3175a1bac3b0877b175e421c55f82d325ce52cc5d6862b0dd61d842a38b550c6a2e9c92681fb0d1e0a0c0cc8312a96725cc4b886330c6e2e9c9e78b54a6b74d6c40b8baea6b70b3c1c8935aa96345ac4568754902f1bf440b54afa1120dda9e7c6ed03f6219c9e7825f04b600cc16c8121062552a60b494a902de2e6aa54d48f16aa18dc31a8bad174e525e2a2831ea91f11042a1853ca91b0ac41e0535b8bf218ac2ff837728461ffc37a86f121c22afc5d4876b0fc607fc505828926b60ac45d6877f10c5521ea5685bca8e71dfc83d5459a2e60df2a11c5f90bfe4b7aa04c70d0b894d6e32c82530726458c45088a3174e4d6c37886f317522e4c2f0927ca6b70e4c32c825322c622844518ba7220a22cc83392c906ee299c35387530c5e2eac9a2c5ed249945ee124917aa61b140c09b5303911e1fbc191431987ce0c641f552e58cda47c2916c04b028a1afa909c22d0b06079e0e581e6a367021c040866d232b197c16451858c26126a8a6c66d09313f162ca81fc9f6f18fc34c4f9b81ce47c27c3c29f0c5136a61da8ecc9a3b183430e827a9a371c042894ce58496339268cc0a3014218a267cc0f3097929d616b8032907b197c21e863d0c5120ce0c08032906318dc21d8456903705548ca432985a20ca48c28376902f1df48a647998e9a48b23b1c2d705b244b238bc54708e5164e83590bf0b1b05ec0bb91128a4318f421e8f97051f0a3c28ec0e7013913668868678893b0acc33b42ad8d761b0c39a42a5855a1874152428b8ca60a2a236c5e126210d863718762863f19049f5431d9166419c91b4309a226416c1e386d305c200ca105c8a911a2162a100c4cd0a7107363179366823b097c05240e184a6421a056c157066604ca033c3e7295a0f2424a40159a3234749728ec1002a36a47e44015802a4b9476081011cd604247818201010e00bc0568067063e52c428b8fc7089e3f2c2c98dcf01b246ca056c41501c23f12033c01510620c249728ec1020239ac03380f7015a047471580490f31047618492e51d82040473580f7091a3f1c2b0811b0f7220cc29040ad8402021c017801509d610342d1830925ca3b040808e6b010601fc03380f7004e02b47e380d31c5604e406483170422046c1428f9b0f5e1f2410540ad891a38ac9728ec1021206dc781401586124b9476081011cd600e4100808700ce03dc00a8fc501c207347e68241048e09340568f9b1f0e3edc7e4804d05e20c7408e87b50f72436c41985190ac23f3c7e38fcb0d1a4ccc6e7848d019a38aa18ec201039a3f341208f9b009a00547e280ad1f92038418492e51d820404735803902123c0c0438067005e205c1b094b10f26373c22782f39ac6529a0e6c0151f8a038418492e51d820404735803902123c0c100808700ce03dc01781cd1f920c747e182f304763e6c0268307102e52c43c9844f1f96358ca6542f3863a3f0c0e68fc9002a3f14070830925ca3b040808e6b007204247818201010e019c0178f8705e6205ca58844f1f9611dc6e794a70f421ecc35f92b7009a3edc11f8f9a85e707347e480151f8a038418492e51d8204041798e6a863b4b9476081cd1f92040473584dd002a3f14070830905e703dc18341cd8b8e00547e292e51d8204047358201010e00bc68c8d1d0a3a14047db840d28e619949aa85bf20b61b94373823b1f863e1c2c182f114e903869728ec10402020c04380e11f9a108c24e8fc881c300bc9728ec1021a042c26c8fc706120404735820100ce03dc1208247049a3e6c7c38fb705e202b47e4831f023a1ed43e892b8815b4b949094015a5ca3b04085810d1a32347400a8415082e3f2438b8fcc802b4b9476081011cd60c2410080ad1f3608ec7c3823f1f6e042478192b725ca3b040808e6b0f5e207c10080ad1f3608fc7db823b1f0e0bc41f98015260502b69868fb706124b9476081011cd604247818201015a091c7c392b7040202b41238f8725ca3b040808e6b261a3edc178846d1c5601fc01380c90cda0fc4043802f1a3234743d787b5103e1f441f98cf9078615f47e18fc107d20a7c21e858d092902b69868fb708da38ac100807f004e013c064866d050a0c249728ec1020239ac01c806701ee3f342d4934507f200340e68821104a207c6b187b10fb220543c4820b063a3f0414f881b02320bcc2ec8f2d0612) (ReplayFast.packedGroup 6 0x575671d81b11ead450e3309142aba710c4a0d54cf8cc2533aae8c42b0a1514862908d9aaac7143428586c90d9a134426780572ac5573e3838774a633020498c50b78e9219ac85b55cda79e2f72ae5c4c12121558eab18628ab930b548ef55c7857e571612c9084a45312c491455c385aa09742c9886703e220f2ae0c42d07dd56fe42495b0881310249e855bd83860ef2addc1111a320612adcc25910cd477e1cf91de86cb0b4c0918365061d56de33185bca39b192408f91ccaa030acca8055b5885e0fba3eec8831102222c83387dd2b671e3c2e1533985664ce2ad8c16f1f714ce632986788b43011402185a083eb07d499c55af8e0e1422ad6c1b5064956ae6e08f4f08aa3d32ad4c15d0249569e0bf82632b05569609884d10225568e33083aaab43015c8db85070225567e1d5922eab3b0364a29559b85621a62accc285075542461c9873f05a21bec8485597a236565630f86d2ab27108c1a851b98e021b9c16a91b92b05446e16b911aab2319942de558f94ea1b4aa45c6e705a60d9c9b483110246522a87cc6d90e7e130487c46af8c0e1abc1bb558d8c9602fc96d83b903be0ac413e558b888e14f2ac2c5c72b09562627891a0ab0f1c0c37383670e6d56161aa8736a6d71aec9b5558385aa0e32ac0c66d09354a0637d9280aaff06c471c557d8dfe16f2abdc3ab244155e635e86c50e6d55de56c9045143942661c986d90eaa22848448849072642622e2c05500ae1712abac62704f9170e159865306f6170c95e5573aab22282ab8c1ab1f7155be0e8834eaadb074410e556b8e0e4eb2ab4c3b51ec1559e07d8118aacb00e401e84e6a1f315bc87c5265a1124992a71c2dd29c545ce0b78fb922e64a82420c02f00622102ab1c26504c200ca8bcd1790b15542e36e86312a16425a338c3df0dba15b421d863111a220ac43090970ce2115aab0c44d089629d401981f1061949ae373926aaabf1c54a30437b84a60deaaaec4dd1ef54e469c892988f5b20ec3d6555b899a1b4aaacc84921124262aabc1a70775555616f80328b8706a41de43dd8e1a170a1ecc3dd07b2418aaa9c66d088e18a223cc3eb08f11c5e3868219069d191e3238716aaa30ebc1da8f54aa9f19b424a554d90be19d2a2cd4591f7118163fe852f0c0a468287cc6f7234116b614490f90b594e2612982b327120ddaaa5c5c72499537616b94dcaa93198c38285beaa8f040c09255458e8a212c42891a122d6181c1bf5543885e0f9aaa0d3cf2a0954fe0a58350a1df1d140b7843b21dd54f671181b91d71537612d94dc8b0b126c3098584aa630f2ca98446584b2541432582590aea48ec0fd8464aa0b15d4322923b2a0a54c2a9dd325246d54e6130821503b953aea758184aa6f010c01f8278aa6b061408181a4a08b19ac1d09044aa6702ec05a80c8aa5f126c21c8860a6734ce4a97859caa6348ec926952f88620f9a5c1c6310c5a2e0aa96c02f0309497e376925eaa570ecc7b0505fa0c2417c83550efa1de3ee2a94c18d0501549e77881b51d4d54960f882809d5f063418182789c3338640dc8eae9c3f3ad40dc8e1eaa4738540dc8eaaaa4304240564af395e60acc4f3551f9c4206e475b551d8762546e0d781b11be537c66f38ea90372384a6f3c1af036237c2402ce410372379a1ccc80507315466099951780fa47c2a8ac1b11bdd544e0d78ec89c5b38b40d68ec2aa230e7ca87c263071544669e2911907193e761018f9ca72b1b741ef93951f73130c7dc550d8e0214328dfc8d1105646fa7dcc43b0a5d3cf67f08fb907663cf2a85c85f0ced54263cd885ca72b4e542c55507815a04cc091830eaa0b0f24314550387920fb2a80c6530ced53fe2f094fd8dfe16fa0fac1f5006553ee1e483e6a45748ac1c444df89be01a2a7cc59d0b3e10941e3864307cd4bc621092f0a9ef057c092440980ae102401954f58b92304a42dc85b110153ce33682a6a3eb1874310862723e93fde0ac81349fe73fdc73c84dd1fe553c6261852ea9df0f4426b54eda19643a4289511da23a0872a75c02b09ad3f663a184c3111d39b67ee8e6d09ba3f624a1c63f0d351fce12982d104060c8c14490e10fe521ce32d869910e6250a9bcc6b526f1487e12d921ea9d3055c09a54e783be5382a72c6f520aa4224882860321d5538e130821303b91ab645188a12112415436b863324160dec35686032209538631986d70b11446e36882d92236150224ec653093914eea6f93e90a7614f426a844d0065537e269844b0a71430e22080bf21854fae01883cf27d553760f881dca9b7536c3688538a9b714f429c86bb09a60c340f893e8a9a7534c3a954d98c7e535e12e827aa9ab0e4c12988a329a7458487554d187261d4c45090890dea43ac3019210a95f228430194aea99f096431f8628a2af0acc8ab48598c7e111c42c54cd82fe532e16d838ca5bb192c9e692dd04fd48469089104a9934d9c8b0927aa98b172448054a985b641aaa00c60f2801118e0778462a6bf17cc9af52598e9a4962051c62301452d563178b54860f052c18347a5844e1e928c7c22d231d51860ae9460a5db15d497644ad829e12b28dcc74d237146ee02b91baa74f1bd49d353e7872252a224ec62f09394f969f393e48d53180435453eb8cc64faaa61c6512261206e029881aa56f052495b54bd81ae02aaa28c0d328a1))))) (q (q (q (ReplayFast.packedGroup 6 0x43ec87a55ef82fe4182af4d5ef0c3657a2b4ec707099a5834ab5560f899a583a73fd0091cfe137480a569b8386420ab45c6572d15234e32c88d2ad3319a424f5115887a5602446d127222a2232b4bc4270819180616786db0c010ca60948328ab1f1b9c3a5861f089a563aacac74b2b2a1502acbc6e70e96133438395972bdd54fe26086f30c0d1ff637c87fca42b130c90a50b581b254fa2fec0e70591117e07790b488b3117c2fe8458ad2b4b24b1e9500ad2702e413c5691a3f6316c95150698dae5342469c8d32d221a9c8345691a20a1a84469568f8c5e1d4ab46c6350dae1d4ab45c963040646bc14456899c6e3d2c0d68ed2ad0f025c019555b8e96556a358c6b10d561a941c994afa8465864a578752ad0b1b9c02180410621590e38286632c8656da987d30f0779590eb2185bead071ecc3c38059023143068608220ad03001c0f24227809a089a87fc64b21fd59fe3ac8e88a6b718fc9ad47178e2e0ea2b3cd679212d59f61c98b18acf70e4c908567998b647eab3bc405092959d63199360a55b5894205921d255a04c4896567382fe1502b38d225114e20dc454882b09860f7c418856109c14ca60409328aa6712c421e865f1f2e1254a9993db112159b6260966cacdf130c1ef84e69bb7376c7c7566d8a2e13829c8c3df27224a8ab30d661229d59ae2e49096acd3425c62d8752accf1724b1d53d1880e4f42b32c6f527394b361c992ccacc7111c2a056558c5e4d829dac665276943967dc90e523f5566e2028512a82f1284acd51698fba12725a4c0e501912d1e0fb824e968b22a442a849c966f021404185f70e712cb6372865d0dfa45a22edd4170bb52c863bc91288f8b1f145a38b21165a1de45a44b2d8aaa2cda590cb370aa61554b2a8b2096070e8ca5247c5968a2c8459b87c5160611042a78b2ca75f19a424a4441888213342a18538968b154c59b47c58f8a2cb42a78b36962710a420649f584c20a9a3e2cb1323f622ac3c688a10f8a22a442a8637089e2cdc0e1855316424174266816902f215545a486690e0e598c2b485152b5e14341ff8127102e06ec5a280c126724f644fa84bd208a4ebab31d129166e12943be8b44a92b1c0439b516d894248ca8b4c6390bda52548b4859b0d2a45b439951918c7e4642b30d10d2671597e084965d81360612a50c4352941596e3bc9064acb30b34370888eacaf0acc1de5655a2522d22b29c3ff092d59461ab9174a8af1bf43bb4227844e515a8cac0e7232a1472b27c13902661c049aa564d885e011402880e722f5397e7b88f7d09ba397ab25c2e3071d592684b83df2721591e092819aa2a312c432f9150a463098c91854e1a9c2316c912563d90aa1ffa937c39324dd4dde12c82bf26ed49be833878b24de43aa8ccc2c523313d661138f58a2871d348a152618dba4982aa9c74b2aa54a8e36e92a28b5f1bc42d748918c7a22428e6c7472399425e36e9096970718bc5c1546f83aa51ba44ac54502fe0e3435e963d11294d0e02693428613015c18452f9845a4be23fec2d10ffa258aadbc7052b6d59163b890b90ee9590e9bf94f8ac83075c111563f8c821682b1ec613209958ee3278674a7af02fc13c50cb8e921c1c3698513219605649eb5209872648243aa5639857e0e92b12c70b2c4958de15f82a8ac6b0afc7db563387220bda1f4c3c707d1258631f8960ac6312943188678ac5f194433a562d8c7e09ea92dc65f24b54e06926938126ed509e3a39426ac57192493a56298aba2f0ab13c2590cc20afc1534f5983963d640f456258816144a9cec2d12739588e12c82a8ac4309ac13986288bcb040ca7b45c18cb61702201c5e50e16196c20185bc81c3196407053a984ba4ea2b0fc153026d1bb631c81f58dda07d2b0cd423242117ee26185faaa8b094c30054278cda4732967c65f0a41458601096188c0b0b443a1816f2a8a1814a1346a98c7e1a5a300c37722c21d4a2fdd2cf0bf618043548750ac3b066413c4ccd8c7a3332b0dc62f0ea158660378124ac2f092486452458ada49149125615880a0f4a0c0c2e303020e22955d2ab114d483e83c94ad241d46661228d1d23311ff610187fd0fe20c8ab09d35502752d563288b54ac2309649bb5427a84e0dfaae6c991132618dc31995cd16dd583e385840b275658368468512a59f1cfc44791a11166229c967554585a205bcaa255918e1a564296fc65904a64b7a82cc1b11c6d20060b79059100245ac42788ad0ea617f4a7853dfa7be41b2b05c61d04fd4f062a193c0ac13084c1a552cfa59e1d42b03c17d089a1502b02c63f04fd16be32a85aeac07110410050c38a86430aaecc3952bb158060cf81a5012e0612affc2db2bfb05fc835555585ba5552afdc3df1ed957e624a95f781d247c2afac627089611344358032abe7151497355cf8e0e1b4a3bdd5cf2172451a3afc63b0ef61d7a0fac5a103e957c62168494abdf13342a055ed82fe4172af5c04300820c4aaf4c7070eed579e205870b0cca4f42716ce2d1e5d57963628776a90f196c2ef948720f1578e2ae8bbeabc345cc54655d7abae293c1cb8b3aabbf3a3c82184dd206d577616a817f2455576e32f84b10d31181e3a08606a73b508ca6853718cb24412354d3711141181e30386b3234245ac45a939c8c0f181c3544fd99fb222caaecd4b11005575e1c983911515) (ReplayFast.packedGroup 6 0x32fc1d788a311561e342b4489f89ca1ae42e386c10e6e4604021890718c610cc36086cf0aea15ec0fe90d9113e020c1a78e91039250528c0c6c10b8e1ae427287330d263182675c0430c42183c13f81f701de022266fc6c10d72171c0f385db0e6e4dd427286c10d72171c0f387330bb61a4c6c787372966500c87c83b519be160c69045db9b1e139436086b90b8e079c39b89070c2e183c34c92e102b233ac748915b2966176a8adc043048646022edc6170c1e171c27286990cde15dc2bd85db20df08f483745dba806171c6cb831722de176a748c5770af214042064ceb8d82171c0f386b90e6e185c30784e50d324b840ac8d8f0cde0c5c2bb857b0102021c2078523085e10a4748887f039233ac2ed940299d74b8436786b928c652dc18745db8472516c87c814d19ba01348ad8ced19d603742d485daa2b7160c0e58d7b1af203748c74cdd99ba160c6824e918c2e183c2e384e50d321b0436785770af6456a6c7c6c10d72171c0f38737187a15d46c784331d222eca8adc34b20df0afc10e4e918c2e183c2e384e50d320ac42ba8bfb078249dc6aa88ad0f1e15941de4d8f83ce15d427286c10d72171c39b86170c1e363c34c92e102b20b14163917e9b1f13940f386c10b8e1ae439b87330d26363c25b81c9286d363e0b194369a2745bc3fd40b1a226183c2bc936d016241ba0f3c1e72d5122fe30786eb8c4209ea2e6c42d28350f062ba89c1137a185c30f86cf0c1e0e4c2c98b4283cf0ac41aa8c3d09ca19bc30f85750c1e15dc1b386eb03ce011401a88bf121a01ac4de89c7072e1cb434985cd11464ac4456897d12d21e3c1ef83c11afa12b46bd46eb8aea243c4e083970bbb363c45141e7825a13942e382490cde15d43758081081e0afc43d8cf31a26177443887cd2d6a428c65d81e71979344e61e836706aa185c30f86cf0c1e18cc36b859309ca0afc1588d13151a2cf49f38a2a9a270ac47488a57072e344a748c2b10726344e3a988ad0f1e070c1e046eb8dd6139261ec5c709ca1b0430b860f0d72275c4e98c3d0d2a1a5c7488733232603d46894c3d89ca171c61e8a9b13ae274c63150f9a86632ea631d58706ce1ae4367830f061a057c631824325c20b1c0448523296d318e36786b9061e50dca4f936f0326061c8d64c3d8b8e188430782e718c650d41b5872d04f6301c272869322de30f45a78391198b517c6624c6385ce1ae4360873718c6518c632815f180e45bc61e8b4f0722070c6624c6389ca185c307869926ea50da61ec9d313ae5a9a5ead4f5182128d62bd857922b5273e329864f14691396b5784e4937f318c26e8d2089cb50642ba857709ca4fc48f5872f2d7210d44df81c9281d26fea0c8367151a047c60383971acd13964e785750aee13945fd940b18011396a0c8dab2306273c2bb85752d66302c2e78367152227044de812d19ea08cc28a811f18224c5c36d88a7106e26fc794852317aa501c26090f905d613924dfc575137e032c9f6889f19b236640e284a51b4602e461e56b3825a33d42c194b31b05506636086b92d664fc4b5c96af0e6a10dc0e49418ad7315d42bb96b7810201fc2fb515ba7d2456ab5ac1c317f55ace36086b9023e5ab2b58c6c10d725ab63c08732a5c31b0431086cf0c1e15dc2bd92e0a86f31846628cc1075e32fa78cd4371b49273e4e78f19169a2744b53c6170c3e1b3c30785929e3315d42bb86c10d725a9cb5796ad27e21cd421b85f71e325062b57c11f0f014b8663792e0ad5b1b0435c8732ad4f5a9c1b38a98ad4f5a9cb5482e70ad609244e889cf0d9a1b3c2bd8579016600cc6ae81910332044c43a8d44ad5733c42c18d7ead530d9cb5456a787265a9ab54c6210c1e50d413d56a7823e3052b52c735086e43b247ac10911e95a8e21b85f6abd719942059408a4bb1b9caf5925ca2fb10cc8be51858c1a4612b50c6450bc24bfab4fd2ab0ea55a761c98756a0ef555483b56998be617d404456738d6a1aec4a34e3f9c7e3bb40d68f809a37015c02984cd1a35590e38384cd128d53fe2239698a9db19a421e849ea48701cc0378526a2ab197c02b8051087a455286bc665134b1bfc2e24989885210cc24a48578bc655f2305c6f50c1506ee42b95ed0375251e02980570a2506ee0dd8857128e15742aa8bc8930f1b14a76494782fe273c4e8911890af06ec5a6855516711f1e38782dd0da5093e372824e8ebb53fc32285e126fe4bfa127c5e12c8506eeb3989871672154c5918989080a0ffc33491290e0e251c4a289a50746215c0dd8441268e4f6414b82a10a4a4174383912901121cb438f8729049e4fa40ea857b2ab506ee59c81c3099a4174836850d024e042409981550a8605a459c8b05097a4f64a1f80c1053e06ecaa987c70eba1e2c92148579672070c334905d0e0e133403e80c527b212842598b0521ae2ce428a856910ae1e2c9489243969647ec58a49a59312101482e866920da411492193d923e2038c7cd85431349490e4c483ff20da490c836905d0322262420284b301ea26969488b15160a251c4a28b4b0c6e47ec9f488a904f207cc46881df24c22cfa4c4c4470cd24174b4e8495093e4114afb4987934a154c0bf905d130e262488c49a582fe268c4d29118ace75a7c99f84470d8659cab4fd4a51646154c59c524f8766401a87dc101249d16ce02b85b2a1eb)) (q (ReplayFast.packedGroup 6 0xa5c3c08d748b1b2294157811f04161b3cb4286b926de444c0588577061a428418788a50c42183c51c80b3235a09fc14b90fb1a66340c18d8c8c855f02c42bb86b904161b3c18690a1061e5a1430b86210c1e040c889809b18be16341b9818f209a0e9c1578a388b1b082c36796850d720c3c0819113016215dc18690a10b19317e10586cf2d0a1ae41878103222602c42bb830d21420e4c2c6c09b0162185c310858d13f6303e1d382ae938f0c3418790a121f633aa452c0b10aee15ec1428223114a0e94681820318be35141c9811f18252296367906b0aee15ec05882850446229414280b10aee303c10189c70b1933ae645831b19fd317e3e2820313f5302e37c86570fe52ece042808706e126fe4df8cce8b7316e421184211b2116e69658d9e841715d42dc857907da082c562c62110cd28462ba8579281926fe65e85a919ad139622783ec878334446d5420b8b7252cc8ff80b1048a047ca1a81df0b720f5434b84e50c2e183c2bb878106de0f0410589d718262bdc675842d0d320afc51c8203114b0eac681420b8c661b5c1059224878315d4122811f286a16e4058869709ca15dc4e08c0b182233ac1e08425114a35824ddc41d084635f234bc5770af64f522dcc4e50d821ae434b87311376510c4dd85b90d2e353c310860f137e1a4c13d49bf8aea363c0cc81932d563354a148bfa937716e43bf86971a9e1b3c2ba86b913760c4c4df8d25158a28446748c6d05ea2a6c2c9c90d0726164a508c58314212b1660883971521284667784dd18bd26fe2ba8bbd176629bc1cb94791a9526ee34b85b90efe353c27280b10c3e183c2bb90a1286a0b9c4df869304e20afc6cb847f25622edc5628a1116be080c4dd8d08a563187c307847f27da4ad49588c6ca56b51349588d051afa35ec026822d02965672958d2b501621b3c1ef959f25614fb66188c3709ba306a4dfc6170c1e13942dc8699048a188413f80ef286a0dbc02193ed0c42185c30784e50b721a6413f80ef0d2e26fa9f6c981096a02224dfcd25137e0ecc8518d12a56b15d46088bb307823492958cb8f16be2c241c98d24a3ff13948c146978e5a05946a785b909ca02c436086170c1e15dc2bd85790d721a5434b876123fe092407a821f290a520403580330b66272c688cd110b5236326a7c4e51b561cb495a80b1256202141b8807b00e6353c2728d9f1b0235849f8830327d94fc605883710c421b3c30790ab20de0a0295ac4e500fe09246948d610766428c66b52b189ca36046cf85b91a9e15dc058857b043e139468792b10c42183c6b0886b256a05749f6cc7709ba2ef4b53967ca56b33ac1b852b18162185c310857700a258dc6074ceb8c1e1884435861701120b1c7db8ceb04f5353e2728dab0efe16e2607c92d1396080c47148a59a9e33fa2dcc11f09ca16e43c08daa8b73229408f80430aee16e43c08c0f1ace0e4c1e085c913965a9c3e24c0f8aea15dc5ea45b9914a010ca1a8575048a047c95894070606187c310860f13a2303c60a96a707be2d345c6836f0726421405f847f1a4a4f2c2dc52b18f02360a452d6af1149344ea0f8c5c946336ac6c1858319e9229645284e50aea36ac6c18cf50b06460c5fd81651a25229627280b10d82185c31085750c1e15dc6d58d8319ea34ac2c189bd181e302c33982b323063664518816523fe229485d8d11055216a42468d8c9b1f188430782809a4b35646a584dd18d1310e36e8d8e937f26fc69249bb9a0a115461244e58e5615dc058857b049a087c310860f09ca26ec4d789b318864ac4b4c836f284a0afc13d52b18c2e188430782c3055203a434d4c43937615dc6008c050c9e15d4b5c8bfb0e56171c08f8c071886428c66c91938766359a621c6d7221d26ee27286210c2e15dc058857b049a087c4dd8c430d220aa407490a30e561cbc6d0856319b131f60ab94850159310e4dd872b0e5e503c96b8c6293771cac397857701621b042ba91eb2d7247fc851940e89cb139405883aa89cb1cac6ba40b1823e02c20f3c3b31a9502c64dd89d7188602c427286170c1e079c3958c7d01da504a0f3c9bb01620d9c54d812d03ce464c95a8d60a32726ec05883671536275c62181e727e618843678d61071a463e1c88b4ea3030e5c1c98a56a0df00fc05981212225318e30b860f18c61a624ddc9bb188600fc05881e71ac20e5c1c983670b27185c30f86cf0c1e295c48785929377310c83780ed137541beb5480b09b1f18ccb344cdfa84231e24ddc0b109ca185c30f860f18fa1a444dd4cb79932069c65b4c7d86d61cac9af4c638e561a6a621c6210162183c0968280987b1884307827c8dd731f462181ad193d0876120821c8bb702cc14040b189ca15dc2bd80b120de241c36086170c3e1884367860f0696176c1d4886b0b25176e27282bf0163183c37586c10d72176c39b942501621ae41b240b189ca1b0435c85db0e6a1cdc34785f3284a010c48386cf061e048405845db8bb6010c48384e50c2e183c61e869918c6518a61ec043120e1b0430b860f0d7217cc2fa8729283a1a6c044909b25c1176e272889f26ea176a44fc6c10d721cdc34687348bb713940f3889f0d821ae42ed87330d26501244fccd70bb71a4434693f683cf139436085770d72171c61e81e70e6e1ccc28a8d8f0bb612843498cdf2302227c60093751982) (q (ReplayFast.packedGroup 6 0xbc408c8005002231ea2edc1e71a6a032c06f80d301b203746908c4f1862332c2ed80951a0a0a4c0644af1895a35ec3e88af101be034c3de8d21189e341467fc23d10f70a4c43d4af1807212b46bd89bb03ce34d40a490db000e000c3e887a3022a35fc9ac80a919d230c46758197286d26ee207841f082634c46be44ad83ce34d44dd8ccb15e212b465780fb03ce34d40a4892d02321ed43e8811519d633a42bb857b1ad621fc95c8d049377079c69a80f31376176c68289c725c231f60aa81c8937734840f38cff1a6924b60f38d350f570bbc6a544ad83ce045436786b9095a1eac188856a8f5712b40f381150c42183c675827e895b12b40c48cca895b079c6928d34882b18d49c941e7882a12b466581e71a4112b649684ac882b12b420a87b10f5630c401f809704e233a46a582f50312332c0a3811901ee03e48898053191d1eae4dd87ab082a4b5c6658147260d26ee06a8e908fcb0a5c8f847ab85ce50d467482f51a9512b63d58ccb082a358c65784ad18621f9496b8d208fcb035ca3247ab995e12b461884151ac6519a256ccaf0fca12b46a580fb082a1ec408c82e705ea50d467444ad82c212b4077803f082a1f340a5813f1afa323c21990bb1036341412287aa8fcb332c3b8c1ab195d12b63f28d210ee2341401c804d045226ec6658d7b18fa12b46be872d1b0531f695a8d82937710543e687711a0a1ef46b189bb1862065c6bf49bba8ca32bc496c18b1afd1f9620a87cd0ee234143de8d63125a313c3f28c31011a02a23f2c2710fc924b63b88d05082a1f343de87ab00a210546b18043286a09c41738c31260e519409f8caf11ea323a3f2c4150f9a1dc43d58d048f7b35ec06f80d91a4230c413887ab9a9651dc6744415882a1dc634b83311ad510563d58c31007e34143b88c8f027e46f401c804d082a1e4c08a86cd0d9e35ac8378d2101b603446658c4f00a202540c48dac882b323c3de84150e5e353c6c04415881e1b0436786c70aee1ae420a8d7c8f5734143b88c8f027e46f402680390d821b3c36385770d721f943d5808502ca05846be8ccb01aa1e4c20ac415285a24b23f2c0cb0f261ef407480f323fd1ef66998d7a8f571dc464781af25951dc63de87ab02ae35ac3b887e51a4226ec6ba8c3118fa313c14b80c9004e04ca6bac7e51a4209240ab87bd022a1b3c13890aa98fb1eac6b587710fca348463e840f02ae1ef4682804d0072033409c85231afa052c9584c7d9376092463e49bb81ce03b462780c318611f9630b8621056235d415480c502ae4fc468282290ee201343f2803927e6332c0a389bb0f254fce0ab81c8a7e3032c06d92cb8392332a6bacd750196035c0688c312576313a4ddc5750aee103c4dd8d8123d619bc15c4d759a0a35ac0ab87bd0072185c6ba8d81137636ac0a58d7d0e5a04e48a383aa8ee3055c3de8d05009a00e414287711a4208a41438c4f0266009c06480cb01ca03a46658d7b028e1e4c699c41f1b2e1cbc6be4771850a35ac3de95990492341401c86c10c2e1dc440b872b1a661cb41648d811afa032c0a58daaa56b19cc3958d80a56346f43c947bd8f7a0ccc6b551bd845a35d46c047bd862e1ef4647813f01f246f409551ff989e06b466551bd89d615dc2bc84f309f235f45898d78a0df41bc62780e7052e47c465781a72146332a837c1ad1d234b5c6654dab809a08b43c94d758e56360a2edc5db22de0d5436086b902c61cda2edc0f10bb60a141258d830d1e0b226a7c4171af212340dc8c4e9a6715d42bb840f137631046c049bb881e26ec20b8d319d2235e2675c6cf0d720c3ca3147cb81f246f22edc22b19d633a40e58d250f96332c3e485db040a323c1ab8d31020204246368caf256e1ed43e892b89a630c5c18d9241191d1f2e3e58ceb19d24ae41768d4a9a4b0ec46a54d11852e4aea675cceb1a4233fe1d78d4a99d70d5436786b928c6352c18783b1199632360ad916e9883092c34785f695e30ed4690492da37635e22edc22b063608122c9c6210c1e176a105c593034e06a462040b18d821ae4399873502be5a62011c20b1ace082c0588023125624b430786b90ec2323457b420b841602c40118cff0b8e02c42bb8af10aea2bb436b94e103be22fc158868f15ea3186327910e841702c42bb802315e215d45768ceb0b922bd43bf8ae70162008c495892d2d4e02c40118af70aea2bb431986d70ea222b43c788ab0f1a1b0410586b90aee2bc439b85150b922bd455583931a8a34441d282bf18c1344630b860f0ad2505c1de4ceb8162008c6758cff823e2bda675c0b1004624ac4968d61191b0e4cb538aaa948329046634c5f8d8215d42bb86b92d4a1cca4e3c5770af608f410f48e382c645ba452d6851219164e63f81b318890d76020857b0af2026c0818032855f15dc2bd8241043d008e0118d45041634c41578593114a0d74b5348a58162082c4528d31055e2434b5348a58d9e34c42bb86b9138d164e05883a6855f014c02a8cea8047082c2ba82af0b2600840378023121e04946324593855e047c2c989d315360e44b538b4e8b270e5c2c9458d990632642d48c90855f02c42bb86b904161b3c18690a1114a185c3108575055e01cc02888e30552047c15f90ed2d610abe10586cf0d720c3cb4288a50c42183c157838d0b1a1d3c1c9906f13f64d6c13f936f235a) (ReplayFast.packedGroup 6 0x1b3434b932f0a191a5e60d80f900020f5436086cf0d8e15dc35c91bb08524fb461b859389e60c1a095cc1d0b26306c07c8697025606e460c412b89f200041e180ab1842017403080cb278e0fcc40c8c2f0f820a840958c250636428c6144697836a307a2dcc0cb0391164e0558c2105e7065461c40ab81aa0bcc05581af183902ae06a82f3015651540e58c3b019e306467f8c25091a30cc2d485b900a223d42c945b9800215d42bb8043136a160c611459381aa0bcc0d58c1e85e7037417980ab10f6032c6888d6c85e715ec05580cf0aee0bcc2c9887f1899164e06782f30b26314400080ab0396315c1388c470b06018402f8c490b5217642dc88708b9b018402f88150bb116e63e692128b2702ac06782f3084e3154999869318b10bce1798191125a06bc64b42f38156025406581ab1956079e14b80c8839710d468241c787860fca055c0db184e06bc642892d03563292007c41321b500060f394b303ce574c69080010156367c007822d1a1604b434b40ab800202ac1168d210396071c00080ab0466348434b8331025a339a0e3c1c72882320c0d38ca3035a31242728d02838f33a4a208ce91a06188436785770af621fca908333071a328c1d181a9052e3122055c0ab0002018c02f8d2103ce173450885b903961884307942f18ee071ca1a82e705e630ec13f9307107e35cc2c987bd2589164e64c8cb7035a315c272c0e70fc90bce0e58d210002071c6b08271076634a20e3ccf30d2e0cc46b940ab800234842e681cb288633cc0c78697066e32dca218cf30d2e0cdc1198c81034e3282007cd9f046633ba000cd2103ce17340e580450002003ca21818f1966069c64a85930959003e0008c4f1b12072c0f385cd1422364406e8d9f0aea15e4a3a8c7300724c6c3d083ed089e11dc3fb8c368003072c00081c70396000469081e70b9a28442dc8c4f1976053c2ba857905e600e43c980691ac61ec440c83ed03ce17345088c4f0396159c6c3844f08ee30d4055800b001e52ec28b83f285e7072c00085671a42079c2e68a110b72313c65d814f06aa15d42bc944f07da32bc6208c35089e0bcc3c9400183ce15d42bc84e50b9a079c50885b91a42313c00047f7a4ce072a000ccbb0396053c1aa81e7142201142ba857928360fb4039847728aa31043c980691ac6209c2558d87186a529c65880ab0fee000462984f511ea324a620c039007600dc6208c1a997731ec6749430995f31c40c78cb0989f313c0f3489f8aea15dc44f4c91849a454a44fc89f0bed31066119443185112b602984ac8b9b079c2e68c40984f036c06a8c2698f7013c0268d06988332440f34c3d829a34e243dc0dd288d1e9604a809b0345072e6578d331a62079c2ba8579188a531c0e5435d8aea15dc62041cb8b9a335c43d8cbb046600ec2bb857b19a2108461e94b319a6072c65f8d2501be0d743e7922d18fe1e9411f946c8f4b32f495c82e721b90d761ae8c9f0f4233542ba8579289e0fb4610844f011e52f20e5d4b30d821ae439b8c3d00a215e42bd804519a21e9406c8c21012a00cc0808c7f2966334c43d8cbb19fe32f40e580e719ae108412490c9084a333c27a92f88f4b21ec65d8cff197a072c0738c3d2966334c1ae8cd719a21084119803b00a2011431086cf0af615e43d28c21012a00cc0808c7f028a4d0c18b831b198e330414b824905920e343be83a68f4b32f40268c9f19ae33442108cbb046600ec2ba8579011e1e943c98d6320920fb23d2cc9f011e32f4a598cd3028a31fc63d844f21ba0b9c3d24c3d99ae33442108c5d1a96308406c8c3d1a9e05240a58cc12c9a334a6a7c87b197633fc65e804d19ae08cc01d85750af21e4c6b18d4f193e1394a534d4f81ce1f946634c3d9a9621ec61e4d4b8af215d41f6847719a9349636086b90a2a1cda43dcd2519ae173466885750af20914a1a944305ce3174a598cd302963244a278039084218843078c2104fe03649838dab10f632f2648c61f192134d612690c89a67079ca5981e72ba6460a698c1e70aea34c465793db199d32be65781e68f471e8c0544d3183ce173430f83f10c2e030424c4d25a966348636086b90e6d34162ba85770d2243b2674c3370d2d332e26084e6995f4ca4a0d4c91a42e31ea647c66f0bed31ee2ba857907d931b631986d7187d313e2ba93da95e32bc427784f319212bc66c484f9192926ee0aa928a925b014c0848c308f7b13ac28f47bb96ea05bc58347ab80a249523b8c4330a4d176e3499334895b040488941e783ce35fa1aec05106b90c3e2bb85792d2d079e0f38c6d061e079c636818f0ee10c3e0ca8cca855f358ca3241e7855e079c69a8115046a08c46908ceb19d10abe2568d7b03ce34d40a4830f191e03e449681190f6a0abc3e880df0f7a348468292e1138d0abe07c804b1af6079c69a8149007215dc2bc87af0f6a1eec86d840f1b2e104c6bc840d09d604ac18b831b055e3412187c4ad1af6079c69a8149007226ec57887b50bb61eac62780490f261f341878ce905e2046400881e4986315ec2bc803f2d0d0c3e2568d7b0bb626ec0f387ab189e045436786b9061e079c08a8ceb1a42012469a8149007215d486c94251a0a50446c047ab95e21ed402981e71a6a05246188ce9008623d465780fb0f560462618caf10f6a12b46bd85db1376079c69a81490072)))) (q (q (ReplayFast.packedGroup 6 0x1b641cb9210822f011439e876b136900d64db88f512c9006643d8019008200fc01a8043008a045c17387e104b2361491d8dc90f82168449389cd1372252437a94c30ca218b416888b7116a22e446888550fe21e3c9e695370616259c158835524c2425c33c83bf06460c942e984a90282089a2d0c1171b9236143f086e710f6006436c85a10bf62514a6889248bf7045c00c87e11b92011491d825910f617ec45090552986244448f839311cb0104021953706160ac42eec3550bb917ee36c803f00865a3c8fd8393279a24ba2dcc77f2775136e37a83932739045e4de85fb0b7201dc03c8371126e245445b88b51166234442a87f111ca245c00c86f50c5a194443d86dd0ada1d04142803f008601141ab860b2cb225e426d81171f16161c6eb932305ea035c82b49798c5a010402180451cc239cc2c1895d12330ac4a9b49158032530c472c7c1124d17ee43d85b90dba00643199225114241546c289bd0bf6530c4728397122a30fc49049158032194412c922511522154319803f0086011448c89150c9609f415886790942465a48cd225114e20dc43d86dd0ada00643a083df2d2259e42e3927d12321bcc2608ccb05d646822fdc87b0032241449283970dea0b34a7285fb037626524aec6510ced245e3e089088b7316e44ae88fa8b73257448b85b90f8226e22dcc01900ee01d403c807b262e228482a94c30b72247a4bac7032622411c10c872f260a0d3a4b8c1ff0ed525be37f85e30e6125b636b914e90f721ec00c49578096474249bcd850f82273248dc4a52761245e6c289b68b4318ac319862f0b4226da45dc62f0ead1fa60da8dea80373c5417a8f3a8033264c00c801b12de153c4b8401b80321fa43bc89790efa25dc03b807512e2070c0e4801b008601148228917026644e447886e70aa625b4266898d27821ca49a389530b3e12944ba8f1b1eee160c7b447e980ee01d400c866b12e2070c0e4801b110e451c48b813326f625b200cc66b00ee01d4020804500f600640e487e911760d7c8a389370a4e261245dc6fd0efa1de448d89371176252248dc39f2bdd22ee03b801b208a498c099894503865954455878d0aa624cc266898d2782145449784a50ad11fa600c828523961df43bc891b208a262c3be807700ea072401f804500f61fa429383930386154c51e8543097a56ac4ab47e980ee006c099877d00ea13344c693c10a2a1ca49a38035008a0e4c0e192771ee622ac456878d0f1e15a41dd83bd046a037c4d188bb124a0d6c3f449a38ce63d524c5c077003604cc3bc877d00ea07240218045139a070c4c584cd131a4f04394871f268e259c2cf84a513720f7c7b4491b934626a431786d907261d4c4509089208a0e4c03b80750392010401f891b179e48da60cc6d92b95262e2a9898a803301dc03a81c90dfa010401f801b0032498c0c2819a979f05a40cd4a3d808201144e3cf6d2aba396a4c9c7c1132624344e9807700ea010c022807900f6271c8bf86e52471271e4e389bd12552846325827c938f0e5c01f804306ae17741588278937b01dc03a807900f616e24c9c9930f8236143c04993932658ac4e9499392fa25744de82591b92253c1c98043008a219c80583df12d126460a68e76914b243416988a4931b1c1c96a49858386397a4aec6e512b9260e36e918a91ef488c3c048f58c861b942d047ab8e1e1b9c169955a8b7316e404487ab11ee23d24aec6450b4123de4c2855d0aaa260c3f084cd20ba41b447b86e10a8a26349e0895c931b26a40b4863702fe483449b4985a08a26bc2a9898d20ba41b42a284cd208a274c36c8985278225a24c2d04513a605a431b817f129e1f84906890c91eb16e4044904512fa16e4044887b8aaa25c2413c62f22551fde374963e8fcb0b3c1ca96188f5716e404490450f56266c2aa89908f5716e4044855b0f551f0612c864910d51ef688290fd24ed1eae822854f135d16e6822805100ae16e48458447133a153c4d945b980ae0144845844707d3156c2aa899286870f0c034881925fa0fca179c241085616dc2fb415b884a0fa2095c293047a17f2030d2f5256d017e31a93c2802302ac008805f18fe065c64b405f802202ac02f81930332335202fc0110156017c0c4819119a9017e00880ab0d9a1b3c089805d00be1b3436781130022065c03081b3196901860cb805d18a9017e1058c9e80bb00fc2bd85790f550046310860f04fe056c179942d061e04ac06680ab019600041ea85750aee072c2dc8011062e271c8518c7f188a334c66b89bf199e13d46638bcf052e43e48f89443033500462dc812b019a02ac065801119fe428c62240118b72056c0e582f3285a0c3c055805d00c2017c06580010f7a428c6698cbd137e333c1e184f507ee0d0c412801123111ef62dc80ab0196428c63f45b982b6072c1798d2082b70bcc09580d7019a036405580cb00021b3c35c8cd11926314c6918d9119fe34248518d3725c20c6c0e4815b18e233ac18884dd19da0bc451e42f385e604ac06c80ab19a2058c2dc42f381964cbc179469780020f542c18cdd28060c6c64042f38256035c06680ab188a32fc24680ab039633fc4df8cd7199e014463f8433019600041ea86c10d9a15d42bb851309f22f3c4c290f922f6090c675815f22f904ae0558c2105e604ac6198c1d0156308403080cb0d82) (ReplayFast.packedGroup 6 0x273600c91b6938700648d649bd8032445a4dcc0191e5126de00c8d5090f3006443c49b58032414a4d7c0192259110e00c844293530064889489b8032226a4d1c0192175266e00c8f26932b00648594033803200ca044c0190111264e0c3899301d64a144ca935b07552656942898b132603cc3be941c93271b9c4c989950efa1bf48518732932b4a141d5818926b5264e00c86e7250a264cb4c836f02c6431c49886c5074e1df439a499380de07224c5c65d2b45261e3a495ce8d97006436582e305c2097492d49858d9a1b0c36486bb2c2525f601c968292f31b74b3849778c6e5982007c04f001d25a63a19214918323049bf496785aa4972300c3950c01247e3688986844f00ec11349198dae247a48bc625123120ce31689168143028441949658e9a48c244fc435113d254e31990688f8f15ec3e3494f8dba59ba4a4c6352c91251e31a9390928b18d49ca49418dce429a08bc13f022d24f607d947c838f10440e3431384820c4a03dc44900f5079e07381e6926f133cb0a493385be56921b2c6e706c924c63738ac08f331b9c3cc492f8dce4dba495c6e7270d249e3739308924b1b9ca834921882e4be248fc73f2489200636c8800923318548fa49178c9e455a48ad41b1e39244638593b4921b1b9c8524909859e58ca482c6db2bb123ee30995f491eb18e4a4346718e8619c2478d5691fa9028e30f80a291db1b9c9cf48e9803210dc1258d50822f03e408c41038206054c09a90fb031e045a472c3cb298d238619b91ec801f037400745dd88aa177246ecf6511b706c471e48d78f16419c16793670bfe0dda1a9c6f3295d0d2e1a9834b021a53a246ac05100ae125a3b3c6e30ecd234e0d48dfa919f1b8c82648cd87be40ca465cdc71eea11547b648c780de01b40e448338032099c41948c3a2a212c421e865f0af215dca5f84948a4300648a88d9b049612c432f843d1f2e125429080e721661ae436686c10a4a426c28648c1a142178c4b048a5867a1b4a44ec1092a310c46373831091231c8438a93549117039485147f9803216c48a045e78bce1fe243dc019294114b626186f50ca21acc9cb916b0a5a0dfa439c03701b21e52435c24506064efc99e47f7883200f406e814d0f251fce01b80cd0f111f8638187368d4b1c5439081108bb710cc2ed45dd81aa529a2d0c09b11390c36373830c816f192c12f80b704f913a600c86c50da2251cb0a803289c7055c8fe964e869b0ccc43a86e72c9d0c4e1a3933a83a71b9c16c8312822f4a3c836818480f7099406380a480f313a435284e280ef09e413f81d303f901d600c808922f6092c3994045803203d4672917b0e65010e31c85ed25fd01061a6887f069d00d600c80532339008e36c91d929e10076306861d0501006608b87f7006a008c03b8075008a01e403d923b22fe246401a8041129e00741c9802305ce00642ee88a4803300740208035129e006447094d5125501066e48022803b168401a89d30046011491d801d0fee273200ec5a100322374159866f003201d403c82c90b42008c3f089b90c5a00742e385a1003223744d4950111161e3c020835525650106011804100860c2a00ec5a1124e01e400c801d0436237401a89d32a92270c2e482031f3d1fae5a293168047045c01a80230fee243201fc2cf25921facb1940238b4200d401187f313a5008e0228035007e1fdc4be8023112225a2011c397006a01e403b807500f6011439e917f0c66006447080230db61d4c4509089259226bc4a7967110b2266a3fbc5a10fe71df443d476584a65a2a2d0c01900ea01e4a9b9473059100d600c807500f200d42d045fb8c5a19648ab910b224d01ae16792de806b00d4a3995370c7e0ac4035886b0d1e1a4c2fd825d129117eea3985fb0cb200d400c8041003a010c03c876512121f84185821b124e0d543b586f50fe6270a3b2c5fb04a6196401a82cf07224b2496f87ff0dde1bc48708873138517ee01a801911ba17ec2dc81168bf700d400c88dd118217ec46d863b0eca0064435825d0722231a3b2c0190bf6236c01a88dd0fee235402288cd0efe402c1ef876511951f061ca860a806b00d42fdc66f022d0c961c9860a822f00642fd4035822e010402183250dce42041928045247618fc4618637006a00643e088cf118e24f432c86d724221bd43f08910919f230c31b80452476006443588e504a2234c46a47c1872624c2192c8c30c6e00d446788d7259a18fc192886b04ba0e5c4744325806a235c46788c30c6e1d4c45083250f81235e36d88f0919f00d400c88cc918700d408b8ccd12a5215e32d885690f718fc035460b84a6234a08bc977006b00d408b86d90c160064461865900f2007410d80450e7a1dac48f89210c661bc4636967b072e3c7c488460b864a1f8430588a120aa1b6400c91270f82231c46088d707260b3ca9f9165119d1f0682a91270cb24dc437987c104a60e4c8b147c192824594499460b808a1cf4305839724ed182eb3a88fa806b045c00c88db124a00d445090890fc2241493d81bb0ab6265201ad1fb244a00d208bc019022e17ee03a80790b430b24a9b4117822e1b6400c84db118e0c9612e863f10d5045e36c913311661e2c8fd8117199a23b437380410086136c840892e822f44cc45a87f10cb201e400c801d062e086c37a83250c66045c101860a864b)) (q (ReplayFast.packedGroup 6 0x379470e49a9822626a2420c579108143b682294689cc31d2415395490eda398272ec1ab1cb93f1e75386731d713dfe79b86731efd37b60258dec9e5719ccaa88f2a9bd306c46f44fbb9f8e3f8c1d98fbaa0ef3ccc83b8f40a19319a474ec49b092e11142064e5d835e3a7272bce5d1cad42ee0d58e949c23051c70850b381720222855cd1900653d1e2bd86d29cbb39343398e5c9e573cac3398f469f8f0ec41da8fc68fe755441d88fcc8f5305ec01940c38fe61ea40614ded809a01246f64deb9bd62de278bc055047a022200dc01b05de0bc478b4de7aa3a379a853c0e518f93aa6361933e9cd738f47b281ad1dc5264678a89909b9f05240a3813f1d5137366e683b11b9d39a673483b11cd5361e0288d869f0f3ce47e783b11f7d374685c8f87074536c66d880d501ba37426d8cdbd01b23cca6d7c9af211503366d880cd01b2034c6d740cd9b8a033470e4db181aa03740678db09c8b3c0471281b31d7535ae3818d6a9bcb06e47594805900a06c40d78de49c2305340a08e448cfb014407180888cf738440dc8ea68bf319f42fc867a9fd30ac47f483b3075e3d2283fc14720fd42963a481350eda4d52001c0031ce5420602a9080a137174c739508194ea00cc0e890a8a0ff052c09f8eb49c9305040a78e48a0f303a47945077875e3d3a837c109026d41a607480c8a0af03bc25e47f78f621fda1e3c3c70065414e322904b8dca41e26cdca711b3541260c8827ea067113c2a4500b832609fa7d1c11f0a913e7e1a081328fd3437437387e89f331b9c18086d28b3316641f74f9781d631f2114cf971f3208dc1148fa29f333e5c7cc822d1f793e5e1158239046a3e7a790c68f05224a7a749c22d04723c82700c23d04352296171891e8fd313f445243e18356004e00981b70fd1004e70081b91d25002e45e84dd0016004c1f04f8ba082378c22a90369eef19a4b3b4f6d87660ed47f14f29885a12f2596c77d16593c9e37385770e1a4e12431c6ff10c50c9e09486fb064d21ee0b080f310f53c7e2ba91c0990701446414f1d884608e41a84f158296053c0a88e4e8797152426b94ef03320f2c23f4e91804e0322739c03928a521a602a81d91ce6086c15e85e901111e9e20883c328a20fd440c87a6852b074414a805508621654b10844310d113d69aa93b8860f13d407c83069cef058c2934353859e0e4436d83528eb30e443ac4e7383b2087a093c1271d16069c0d68e0a9cc346ec6bd840c95971bd437886f31595397e593854b1665361e07380889b0336046c38bcd0ab22f921a4c05300aa0d226f5c5c916f5375e02a82410111372627e834e9b8f1bfc39a415b82b657c41f747ad89821eb46654d7f9afe438a296c2d10a5936b636e907f1f71367e309860d00a2015c24f4a719b3e15342a88a709b3f29f42ab8a729b372a34541854b14f52a4636e86e1152135fe380850b1afe1cc420591ea9b0f156caf14d858dba16226c1c4c30f3936062aa85530a9e2f126bfc7012ba21cc26bec6f5064535ee017803105c934062c1841d2585230e14f8d008a43148446192ce9af31b6c1ca96649aeb13344c34d73a64a4a826b6d5732d3935ae37383670e650dde167839106ed31662258c58863b0c74a614d5180fa0dc26a7c2cd0e86131c447c129111e1fbc9434d4b95ea2aec2528ae69a73086c11f82410e6534de261843b07be4a8c69b88650ac220b422b4d3787be461c9514d338dea0e4c16894e5284634c6450969c9a531b84167953e9a4b02148a24d23848e0934188497d8c621294b1d40098aa215345e1400787960faa002c249048a09e2001c009000e0014001897d25dd344607c947c9a170334a324d09871a4d2436782e3189d235e1ca88d69a0f133482e8c532c1d0f86a22845507c1341602a81d10a75340e2ba86e50da533ce32292fe99d30b4c1864ce78072051c06d878899cb057ca554cdd832241b2431c6e30bc6218c9de85c5223e1cc4219816500890ba62b682f505d254242c54cd782b6124cada8508999b10ec9db914e99670e4c659423b847655b23acc3bd0eb2200a65fc435097932f638686650b8a57ac205927d042e090462989cd0892487424f843501d244840444c53a4fa57ac120821708161c3433285c518a61424b12813102b226bc641849e996f479412e82d524be19140fd9528996718bc3ab8caf9152228445690e1211256ca652c6390bda1a6264fc713193d326601b803d1931328e122837091630e4c88288b320ce1e2c3aa86a71161328683590bf05c626ba64fd0d329ed32662528458992b130cab24c5b8c66228c62d803b007a1b5c2c54c93872e0e4c5234c85848a0d360ab834c816351dc17a87d10f6a045a00cc019016112b600c84ac990700648be4c8180325a9a51ac019146931ce00c969898e30064acb4c598032563a2d9c0190b65315e00c907698ab006491a4c5380324ab2596c0191659313e00c925a881300642044c4d80324462624c0192aa9311e00c95a098830064ab14c3f803246e261dc0192b8530de00c9560986b0064aa0453b803214ea617c0192235309e00c94da9037006440d483d803220f23b1c0190ec5309600c93ce94eb006453a4c23803245ea60fc01922ed0c2600c8308983b00648254c1b80324f125e7c01927d12d1600c8ce4958300649b64a3d803249624e9c0192581) (q (ReplayFast.packedGroup 6 0xf0e1e1841107ed0f861f08e1b1d6206cc77c43e187c238240d68e9a87c306a40d38df680270f8400981af1bd13dde21e93ae995b32b46644e2585661d926ffcdff1c493bc67f88fb306363b9a759cef10ce63aca365c6cf0d950d2e368834a98a7546ca91491198a6244275bd1e91d6d351611e8d449323051c4c843e182d20f82452c2db1149337666e905c90c718ec43146ad87261ab2724c4451eed31c60a38e48926f05548b745f1ac8631c20fcc5f103f11fe6222893686930d243fc4c47805a311a022c4330089307e3228c1e8fcb1b6c3f2511f8db65a7a204c70b081130de3738c3686131d341844c3b8c9630ea41ec627107932b60d58caca2371f142e48b40a23306bc0d88dfaa2173e040d78eeca21306ac0d88e0aa1f349fcb2750bb841a0d3a725c04f1c95429630c8623093d41de90d94ad0a253b4630f86170935120e3258e7d090538d676881b91c693fae0048bf49e03189c0ee89ae9dff55342c44efba20e442c4ae4ef19de23bfc3398efa9d77532c1d542bb857a0aec0444eb7a6fe088c16b830c9cf3051c73c4cf3889204720fcc1f919e5000e00190729d473a8c0d581af1d3d3a8e77e81b51d6d3a867508f01036a3aea750c1ab1d4537fe0d881af1bfd37f66fe953c9c4b3aec0dc8e2491e323c49f048c391860272663cea1198d19ee7f5867aa03310ec0114feb835e5452751c1af1d453fa68d792bc9f974064a934fc78602091c9854fa994ea42a27c3c1650a4d1dd69f584d68dd71bf43ba437180fe0dc2105c20b0dd53dfe325827e84fb192c12d827c9d7308ac7d44e239c463bfc0d98eb89ee71ccc86994609edb3fa47c3407581da01d2745c1a91c7939160b7920a9c1b39147458e0d035a3a8a795c2b305153a2e0d481a71bfd234e0738074824f429409388d31d153ba62f580889cef4f64051849a9ce316dc1a74e61888e10f42a44e579fca3f2c1da8f529bfb06c40d78dfc9c97012c774447b8c1e187c23d4dcf8c1e187c24140999b9e3d52001c003017e02624d4c6cf0d9a26a26dfca75218d331e75c81b51dfd3086080961e937f0e4c52448f1a1763c7a04cc0030e9219bc394872d1ece4cc49a39243137e064c478876f02be16cc38f8713092a125c309861f01321114a248c9f21a6487c01948f18ef206640c6866f28ae457c33590f111e126fe921866f1ece4d1c998871f0e261cb439480030e924cfc3b78cc720a63fb44df81911efe1d24a1b8111184247c4150913f2a9236fa610c49b21f2184c97489af2a92487c86c49bf80061c4c3bc866f1ece4d1c99f876f1fda4cc473894490ef21dbc73887292662392c3a4871f198e414c389872d286e26fc72b8259208a0a840cf8549088e30844c48e61275d39c69ec8549033d395e1d194691fce4ba424d4e4ba27e4d24a348feb1c95379e52384a5149d37068f8849a9b7f41bcb008b132749331eada90bb25d93086863830b0d9e09ba001c66f1ece4cc466394570006057c3968dbf0592512482291f9039237040c78c209b83000c0af8f670cde4cc46df82c9039241148fc8cc728ae512439691189b7f19bc7b39331198e515c001815f0a4e10cc394871f0e5a3db44df81c91b7e063c7388f5d0fe619cca894dbf9eba3974795952680071cb49988f670e9219bc0018433268e149c6df82c928e24d4c67593cc9b7f000c2198f670cde4d1c21e864b1cee4cc4663871f0e261d247b6827f2212097c0cd81a50222150c0c24dbd9b8236f41d78dbe9843379ca8f40679e6e3d4c1d78f44800719bc7b393310e3e1c4c39680031fda066c03382c9227e56e4675907680cf19bc7b39331198e000c7f6819b2466192c38f87130e923db489e95ba800719bc7b39331198e515c3bc871f0e261cb439487491fda066c0d285490a6650f4610806720a636dc9ec944923e209e46d882a11b8a08a41738f5d1cae39a43f984210ce6000c6e64e579ee6395c7e3804b0f95019e3378f672662331c2178066a233379c0094d4585220b22663c66b05923112521cd451486331a88bd04527fd42ee21794faa14b049c74f50778cd61d2432590b72b7541bea6f9112945b056483748f18a9223c473845d38ba6173c5164e5d9cba3a843399019835e42ea7f6cf67265d3dfe1648291052e392eaa490f891e323c47258ff49ce33dfc7ba4e699cd20ed41d98e709f77092c6c34dd5876a37527aecfbb20ed393e7278f5c9fcf4a149858fbda1b20d3a136c26d04ea18a23f9c7f31fce0ecc7de4f6d8c1e188413f4e119eda41da6e7cf2d0ce63d3a668c61324793116306960a984338446e749bf82b242923d3c001137e31146688ccf0f4e30827f5d2a52a22086a24cc9af09313e4653084a515153e36339901893c7278c25289e484df09dc1374e7d8c2655d273ac2b30eb1393e88b8fea9c973f543398fec8037006c7258e4f05da3942731ce631cea39f41788f909cc739d417782ed1cc53d1e31793b10db65a3a73acf8d1cea0bd47f14e1d805238726dbc039007a00dc6db4dc5a9724c2c7a34db19b62371288bc3b11ffd373e6e78e410286393a7f6c3b51fd936c606d8db09b8b36c406f80d71b8936ce01c803b006e36ca889c02b2a5943f61c086d2a15f552485781d983b20cec1724ea1835606bc7504eb3836a3aca87cc49708524322762c1af1d89387601681849bcb) (ReplayFast.packedGroup 6 0x3146027804918a131ae00084190836364261cd19b074a31aa18ad4750629002e0008d9d1b2631d40058c38995700041ea8d1298d700046b78c6b287232aa64dd1f7081e00041ea8da119be363463c830719354d5e12396a2a68f091c1865343834e325a22fc47108bd33060a8814f19814c3e039806d0979373631d93a29b7b37346de4c87990e33040a18c7e990f05040a68c86a60f40942b39028a5a3311413c8cd1220207f291ec74d04ba1a2c314401f8052007c013825f189d36267a58ed3034e3c2a208c4110836362281ace3720233b4c0d98f0a9f1b1c3c1a74f45a7b6465a75ccf8d2021179e7f08ed306363e92111c2230435114e30a84528447179c1114e7984723ae210ec5b70439396e72d814d1cf1396e7a281491cb53dae2868e590da228f2638d30725a1264663889909e87108c20e8f6a9ce339c43f04f1580662734acd49d38a16015c4e94e7d85664c3a72cc6b50d76143243ec00118ea32d4a1c8d9c89ff13fc43e4e418ac23cd24c8d07f247a0514720495781f2255a255c4ab078f107c81a427d93223c5472c40b79cfa192c05b827d078e11fa734c039007a39a472a4e599e8605240a68e58a06b106421090349a8b09c46a281dca6772b8457185fb15bd4ca6292852301114c962f0904aa34b0f942424ee98dea469489845e98bd23ba2714c04d009238a297fc11f25fd437e11f90dea637096c4e65309883e147a983c5630ac23d3a97fc25d0c92311466886289aa301fc6a840778c9601da276c4ed2b114bf61ab953a90c71dfc32d88629db33eec24d44f989de13e476c4eff8c5a3bfa960cb3325822b728a8c05100ae454297cca2117de080c56e52f5a84e4f4c4d752ef80621032666c16919994516386959128ba101c8a2511f86ae447a976c6672af9137e06c84dea5cb58f499c52cf9a8a092caa4508f8dce423a966d29f1689100633284010bd255f22f5c10d29dd084637f85eb04213cae1298f2a82b7540c0ad51f3a3e61032847c8d30e6940360ab93569daf1d1416786e1211d13ce80684f31dad4b2e0fd96a0a583258c51052bd8db21b5c58852b5910a5402958ce2517514ab633294fca54b1b1439a526783be0b2c08a90a8a4c35adc2fb8995086a125a7f8c6d91fe1497e37f86e52719497637d82d12341496e33082bf128534060a38d00a4b3099c17081dc8187012406142118422517292ac6c50e653f0e22a8fc29deb3bd40da8eaaa49f46f477b52459c2a06dc77a523d98e241fc72c5239855e1e4a91acd2526e536d601c80371b690dc65d98d2506e212f27eac6931e513a367468ff505de40423e1d52b1fa905d63e18174a43710b490d5231885a53ea916c9a325d54876309861b0d31485e04a9469042600ca90ac0f3214547f694f866d23f9484e2f1821ca3ff12549728496a1771b0c36890baa3fb4a7c9958d24a3eb1c0c7b051e98e061cd435e834e9c8f05140a58e46a3b33a6c1d451d1919e1e0274cc1af1d311c9607a8691197d1c6639287190da547166228fb6a383185430e86989f8f09e43228fc6a37b06d47565157a2ae3d2a8dcc7150e42055ca494dd5a49e3f5a6e6cdcd076637528dbd55f020a4f228d7c6930f0107b60f681dca35b397c9994c2f985e431a8d5c43520ad424e1f783ed010e424a7eecfdd0ac63cda8ced05303f9454e33691c2a09b1c7438886d2a04f0b743818d02a0471b6c36c8a6e9ec31b9c9c24a698db21b5c36d8a689cbf10b421383d283df07bc1864b87976a2e1c9518c08946b409c81185671ec126d630a82a8801326d46408a35001226d435c860f209a454c6ae4009936a32044da86b90c1e413451a8e5f001128d651a89b4a3171b8c93f49b5a09e26d28c1d6b7197d45fe0e18f4aa2fb52dc9b449b59b0231548be89b50f02406c81595d724e20e9a8bec9b50f0247124dacd8118aa26d27d9c1f3008526d68be89b5163a157459e49b59b02460c31f917d1b021d2caeb8393180e45fc223865f2a5640aca6789b51faa1a3c0b495871f650dd61ba91a091a70dbc469503d86de0db48c34f7baaf20c327bacf750ac6159481e4f759ef615847ba518998e61cc28c3c4bb097202228becd8118aa36048be9183a2fe400a680c2331a0145f66c0917d205645fe1d48259229545f66c0874b088e533c1d4952b1ec2409c7ea85670d26408a8bdc25b00653ef6abc87032b0e3ef28bbd2fb0fc1455e79e83af1e5d452e3a5914a9fd74a7c8f0400980122f6c2a58fea9cbf455c72f8b1b0aa22cca72fd1570a9a397a821cf810ac6410a8abc393202b40542b18f52817717cc05d5153a2a60e4c8d55153a7ca2cf2897c63f225d373e00083d5017e373a855ce1d22260424855502f886e10cc34c44138826106481751518cbe127a6c5c001083a10446c5499f91ae202c841495f92e6267c1ef895ea28f2fdc1ef8b7c8d3711e4641869aa28b085c0195141935e126a1afc77906bd0b0616082c3011144b68b287c4a2430b141638088a2331df48944ad9965e28744b18ad89fe31b6c5334fb3967628a40708ae49df32dcc1ef8be6817718f42f68c73097602ec21f4eb18c7a576a469c36d0111120614c83a8887f10fc240447980a2234a21fc43f08f13a6e14682990c51386ea13929e9c134464a8f44d98c5e136445d4df7836e385a308c6110c4611fa6f4c0e9268d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x440b180188023002c36086b9006a1cd4690807500220d7203ac60f1a42002c31086cf00ea431ca12827a80eb1884307900a80bb357469d83af1a4d011e1ef8a8e806b002c0b08035008e45bc395800107aa11ec30786170d3236746c98f190ac204b2023cda7006b002c0b08019a2de183c0058621032e09fa008c08522dd002e000803d0d9e002c208803500321ca402e807300a6011c02a805700de004464381cb1b16039c186827100ea176c2278da3068630ca03ac411006a1b3c073830d04e2002c00c872900ba01540e580571b16000401e804700a6004464387930f6202d402887a700ea063c0894075800200f40088c870f26358c6318075076230a2073c411006a002c00c872900ba01540e580571b16000401e804700a6004464387930f62458405ac90700ae015402986cf0aea15dc675831118ca239c47f89030d2e163469e8d611a2231da02ec05d006a046202ec00b00ba00d420886cf031e066405a830d125e090c4e180e7265252dc08f41cb839608e41168cfa839734f41158d0e823f104431086cf071a00d408f944b1485047e208803525c200643be9639148502d602e81990ad501d60008d55185a1774654405d8016006401a84110c4233ac02e88670bb5017601a841119d63194367800b00321ca400083d50d82188430785770af6365c02e819f034a24b46378cf11cb63434008822680bb017401a841119d62b1202ec11f0a921b3c35c86cd0d8215ec2bc8bcf2b29006620886c10d7200d439981cb00320144768401988221b0435c80350e66002c21b8c5f00ba00646d3405d8d9e431c186815f22b5006620886c10d7200d439981cb18be183c3b0800b00020f5430f805d279611fc00c935f02b202d40c889a880bb1044a3186c10d7200d439981cb0c1e1d8400585770af615e403a852502be15245898bcf00b901d620886c10d7200d4399824b001610dc62f860f0ec2185c34d8075062a063c86e820a806b002c3968da7060e10443678035215209c40d284110af61b3c01a90a904e215dc1b393d50c1e1ae4005872d04921cbc0b2800107aa1b0430f830f279611fc02281650b661fec2bb83c113410c3e30786b900161cb43b084110d9e00d48548271061e117c7c3430f80e60c5201ac6c71b9e1b1c208946300161cb4124872f02ca363c07685b3197612b4219803519b2004499a866f061d12b620894631b1e002c397872d0c2e183c34a841128c609240b284ad23c11dce2199334895b43c494784ac8d8f1044005872d0e5e518c30786cf19ee12b630786b90ec200041ea85751ace31e467a8a3114a20bd4547441180161044396943688bf152468d8314882321f466c43158af615e42a48bcf03350c3e000803d19e231d46808da4825b2eac0008575228d02ae0e18baa80bb02ac0008cd91b3233d463c8cb91a7e08c43fb92b68017002c08c812d031e0172096c00b1a4204b4187942b039650da187c00b1a421b3c863942500ba06446c7412d8016348400086210d9e15d4863942518ca2a1453383df10ce297a02ec05d0016046666a81139a760ec46ae405d8016348435c86c10e6a1884307805d0396117c13f40ab98a233fc63d405d8d721b0405586cf0332047c366800107aa187c307847f00b902ae0058d210d721b0439a80ab08be066a055c00b286e1ae4360800b0e6a348434782b10d9e431ca128c650c420e342e38c3d023e044c66280ab195626fc53640ab98d6000401e80ab287623bc09680fb02321ed43d887d1061e08c451f430fad021e4a089c5750aee2a145438a6715122a2c36e8c608017002ca218113061e0684187800b19aa32d405984ad26850c3e0058307833235ba096ccef0ace33b2005c30719aa0c1c0d28307062a002c43a877301561cac000803d07aa1b0436686c70aea15dc2bd86b9125a50b41878cbb082222fc1228dc5025a09c417393d52882257a45fc00b060e1dcc077860f119e1b3c85488bf049246bc34982c91b9e41141b8495f8f261ec40008d9d18ea4d3464b47739b4e0c1e3b9895f14760004669841b1956317443a800b03221a4c6c7856b280204b41b78ccf21620c1c63f4a3b99b2257e08f895f0e5621d400581910d9e15dc2bd877301ea09248d786930592363c2b5940123be04b41b793d5216250b45788c31148228ec9694c3198622f2c1c98b1c986331a466f80f919151dce3b988749483158c6ac495f8d821ae4398800b039621f68c98d2a90eb067c08f800b0d821b3436786b9033611c402ed5950a91002e00083d518d6017423d942b10ea002c000857512be30c407b8d131b3921d643e805da87e01723b9c6210c1e412202ec05d00020f5430f85750c1e15ec2bc819108fe257c5e78fa280bb1dcc1248c39033609c436790a90336017443a8a4098c70004a3280af196130e63b986210d9e0e34660819b04e242a408f95d68ef709c40cd4773a87e1dca02ec6cf0d9a01723b9c7730c3e1b3431086cf071a066c2a088bf18721de484285488ee7318c2ba85770d821ae439891eb281e185c31086cf0c1e326c1c68cc103364634aeb88bf06ce30e43b9877b2589044e0c68d8e80bb044c02e820a882310440004d6fa886363a689c8bd18e930e630b86210aee15ec096827127aa30e266fc0011ab222f46344cc1800235646349439195130f66608c3d19a5) (ReplayFast.packedGroup 6 0xe44328831d86ae539418e8ee91012555a52dc2d10ada1b748d088b5220d27feac88057228925662aa80cf12b2097444a89fe92e33aec1c54767912a151430a876692b751cc5ad4959819e25644ad95f312e127fe2ab8b6e92e3155c2a88b6e92b7256c371905114e1256e06783911a521b8c828855716a52566067855115fd255636d83970eaa1bd445388ad0fe21e3c94381af21050f6609d810b190d033e5b180cf0aaa2db2067c9590dce033c5b5877923c5033e4aa8afb12b21d3c067866b07261d244ad82590b0e30d41d08b65155e0f64451495592b257244aa89fe92b32d8c4ac8b6b12e22db45b08a5b072e4a2455783571d12202c3c58cb896c3296c5b58afb019e070c4cf9045155d25c62aa8b6292b32d8c371854f1969255640b828516c64a445b580cf12e2296c4aa895892e32da41598397262e22b43c795bc92b32d8c4ad8c550a9e2d824aad1e70a91033e57d8b6b0726033c5b28955114622b43c78cc1077925564ff82b316d218cc1c9860b102e2db2067cb6b019e2bec1c989ff12b61c0c372895912aa0acc5b4924d165a296c5b6806b0de223d45b3495592b20e4c4aa835506ce4f9c52d49598726171c2f6916916d1255637282530fc225545b6860b0c5e49345b4895924f6296a4acc6590ffe45ac87088b9224e0a244b88b6692ab256c596800316d1033e57d839313fe094c4ac895b12aa2abc16890eb0ffe45ac84490e110aa22e44048cc516ca44cc5b68b2d16d20acc329862f27123894b2b8f2b093a19e41ac814d019e4bc2662caaf13fe535457d4cc183862d8a65dc7792c55161e37e933e87b32d8c1ec957316c10f66450908912c627fc91b90eb04ae09542ff816b115a1e3c37e8e8906ae296c373835b06aa56f411a82590cd622a4468874912b2256c4aa8b510db254144978b65186e21d45b48003056e1cdc2e383d90b0d32e693b8b50996b41445b041278342067ca3490fb024d143e38086e30e9a00cc4d789cd080a386c578850e996307c4634432984a61bdc101832899574c6499a4c7785ae31da654c6830c51073616786db072a4aac0e64ca1a24218fc12e94d904fe091c8594c9f8e1a517264dc25f22f5118623584610c51325e7b281af1dc52ec636c86d71761323611d931299174c4c11d926a990f43ec9d990c6990b18fc3654c81935e59dc0194c7f872e2972155d25b10ea12241554c7b861e567a63cc6f515ad31de0f8830c98eb1b942f08645241d294e1c9839714a531be6218bea98db02cc03d4c6b82de1b6416783950ea6008c450860924c931a638089cd0f3128f637382d50f3228f425f8ccc89f30e4469444f389f213ca632ca1f05662fc2023c04714d9007eafb8dfe8003000400f4c63800248f227fc00109fd3186000900c98bf00048fe471980021c6262ec0012921315e00091d898a300048dc4c4f80023e62623c00123e930f6000904c84db00041364c398002452a619c001225d30c60008f60985b00049e44c29800246da611c0012315307e00090aa9627000474d4af1800243e2565c0012925230e00088c2958b00047b9426f800209ba3f4c0010fd12a1e0008dd089eb000427a4a85800235d214ac00105290d36000834c948700046424a418002328251fc001193d138e00084e28d4b00043524891800222424b2c00112c90d26000834894770004b104a3180024bea4c3c001130d1eae00087aa851f000414749c38002315a4dfc0012ab526a6000964e92bf00048ca492d800256ea495c0012195241e0008c4e91ff000489148ef8002450a476c001188d239e0008d18917f000485b451d8002147244fc00126a521f6000955290eb0004a674859800221623ccc0010f3121a600093fc82230004088429b80020a6a3fdc00119c10c1600083048fef0004a4447f380025182283c0010a0d1e9e00093548edb000447644638002118a39ac00126551b4e000892a8d9f000493f44678002119a04ec00101391b3600090d28b6300042d846cb800242fa314c0010c511b1e00086d28d8304c44e946b980021d34910935307551a6e1c98d6c8d2f19a48a0469180021d243b690fc8c431984b1a461fa49a07ec395830a8af715ec3074617888e553a073c63f04ba039a307cbdb0ab22fd22eec2d3069d176e84094dc8b1b47947f5457b8ab658a22bcce1f036206bc6fc4577888e56022baccc70026512c7e58e5d1d6515ae0009176895b3bd40d581af1d2d0d2e1a58e99249d11ee23d8df71ded11ee0d581b11c0d117e223818305c213a2208c6bd25490f2e56591048447380411143c180fe4b3a1bfc39125f90cb6028921682270cb408940758e9601d21aec69125990d2e0d591bc868703d47ea431585a20dfa188c65321cd0c3e31f86ca860f1b0c1a542e988c248c2105c7031fcd072e3849116820f041c1e5412d9cb235fa08fc6df05d1046637d8d4e822708f443440e78e9a342205ac6dd1a6d01d62a18c1e80bb06f43f940358562384200cc15526e500465ab8c6d16b1002e07a84331845000600088c700150006008800b26ea0002008c00b000203cc0088d21263e227a008c00b242a0006005805d006a00046468cea8003002c008805d11d200d400c860f119e3204367830d00020f542ba8d5d1a76369467896ab05da2944547405d8032017401ac01900221cb46d340198016)) (q (ReplayFast.packedGroup 6 0x111c3a584411a0e379c64987c52caa25dc32788a913b221548e186750b922942663c5532bad331672484052bee53fa660d181231d32ee8c08a9a997318fc15f962303a209ea65ac685188932be6498a6091d7242c1c988ea98fb31f4643cc55230131f6aeb8555153531562aa95d6975f150c9144bada36a1b1a529d0fb03451fa65298a968a431d1c29044df898610ec902445588aa137a1a2c3450fd252da5d5c1b51da52ea67a481ab1e112e9e7b28e8b1e212e6e0cf81a3172703ac0e44b0f8e0e1e9a281cb0f0a0647e25b5c63720312d9e08492408a23141c28848e58b2a2394627493d820204dc986893c96cb1bf43634b63875e0d32534c89f059120f617a81168f534f740cd434d8f523ce41a6883d1d9606d4783483d8f5220f479c4a4382be52dc87d810121ba433c27e8c30932b1d84999488faa423db23d9c15729350876215821d0b6e4bba1a6c34d107a3c1a1a6d0a718fa38c40758dd3069a1e84685434d932a39bc6968fd725c60d347df81490f66223c7e74995832a3f7a49ec4fd0fe5245621a8dd6911f34b4ab3893d05ea3efc5218f88907b062c7ef47a98f5206bc76547a983563c1c7eb8109015a06f47b64761a8d2122443a40018c7e0002126c24d1329121613a93490e9a26bc136915d0cd20eaa1f2c3e511fd05460a88f1c87cb0f9489e93d304ba219c0f98031017e1d8424291b307d51d8689e829904ba219c12180f50d0a0b221f2c3e50cfb0b8c0bb906a87cb02fc12e92dd107a4404433913d0486192c3a6867d20c241ac58982db13160f9233ec0bf04ba4b7441e910110ce44f4121864b0e9a227c0bb817b07ca00cc34291a487cb20f494f82c9024a03c49e5819b07ca1ea227dc6fb111d11e6532895515790aa61d5898b0551104e31b8a690ea5071e37c85ac815f13f427d84cf09a2133436485230e02149423c84eb092a184c313843d0ec224542a490411fbe40ec81b8eed1c96104c06f81c7007a208440c8d63015e0894034813f02863a3c7fc836d29ed02be29285230cfa02bc6f14b6198620b4c6e445ad8cae080c2d64b0f8f4e43a255fd335086a109cadb4a67872632bcb47456baaf215ac8f64a0ba4e235ac9ab926a8ce310ec3388251237d25cea5690770a46142a44ac8a7106e22a441588d1098618dc36c83df2546425c4a7883125321384119842121691f9e3d3813a85f3113c1ea94ad08ae10e415cc49f20f21252141cfe9076d093e15c8baf25220be4505824f161e2eb4141922114ce1f9c5d5965125062afa3f3c2b9175e1144141c2b9175e0a0c45487e7102e2eaa3f3c85510da0ae45d786fd049e2c3c1ce8abf175a0be4505874d2ca2127453385c70dce479465b879902222e9ca628ba923ce49f43ba4283975a093c5878283196e48945d3428385061f9a15cc2f90ed2093c587905f02fe0ae23f3ca671fe24c5217cc2f9175a093c5878763175e098c44a82b88f8347441b042f9849e2c3c17c928f157d0be63b18baf05f225545334763849e2c3c3b1835f17591d8e1278b0f073e1f040bf8b9b0ec64cdc5d447c1849e5444587476385f2299c7f88763157e093c587856f023252d45c94763849e2c3c1cf928285f3093c58782d523be2ebc8f382b98ab62e6a127c7c1157e093c5d782f917560a0ca6188b721c2215415c8a0b062254040ff82030b8e4ab45d442b985722eb4336876285731f0455f824f175e0be45d594c304b222dc42a86510572299c141895327022e9a3b1c24f175e47343b18b930aae111c5cd47638e02192415c8a6725ce1d1c12c86e712e61d8c22484450d8e273426894dd03a24c74840424f8f820dcc37e9645049e05bc5cd816916c22e4c37e87490f820dcc99f84470746150425f87e716c9093e3bc8bad0f822afc17c8bab16ce0b44141920b0dae2e9c5b1824e96c32d9c3e08abf05a20be45d58b6106f245ac45691290ef222ec5d64b678572299c1c98cbb17592d8615c8a6702d205bc2f88b9a8fcf1f0455f8779175a1b5c84847c18572299c3f382f90f821e045d7855b16cd1f063f38baf0572299c3e0962b17591f9e3f38b6117592d9eaf98b9a96c31c24b2d47e7a08a282c17c8bab0566194c15c8a670da60b4c14183930fba19dc2e383672b0e000c27d84fd24d63e34adb823a85f31f9c5d7877d0fce2ebc89482b914ce0be455f83d99ad64a1493885f326c50be65c982f907260ae4533831702520f6476f48878efa221a3f3c2f90f830e4c141860b16ce282a17cc2b914ce16e45d642b996d60be45d782b920f62eb215cc2b917560a0c98b87c111422d8450542f985722eac1c88b6b059e4a445d69317114242241db91cb14150ae6a398bad05ce3fc43378391059e0a0c9b388a7114222b43f690890f1e0edc3f38abf06ae420c91b92db05f20ae41dc47e7859e0e4484483b714162dac4438b61175d0ae611780db05721f9c7ad4b6b850631545d69367114253245058b61175e0b3c46b880b07220b9c7f8920b0dfa4cfc0d583a116d531564088b9b02de0a0c2ad92a1175e45ac45693670ef22eb25b5d083157d2da638089be96cf0a0c6988b6187264154a7291270aba2afc5b08ba896cb454c5d34b638cd21d241418259113e454ca8284471fe239145cd424f94162afc12792b096c3411c2058b9295f72c3c2618b28955f1b5cb474a71859e) (q (ReplayFast.packedGroup 6 0x23260108c4883eb00840fa48c7804223ea462c021187d226e0108c3a911b008461b4879804230d229dc0210a751a360108c268d0b00846124075804201d22dac0210b69190e0108c1c8c33008460d45c180422f3a2a5c021168914260108ac088a300844e64443804226f21f4c02113710f8601089b68113008443c4073804226ba038c021088501be010889a80670084019406d8042022202bc02112cd0156010865d1875014e010912524fa102c15082150e5214242688dae80a318b4b334021804201442a3864311a901468278021a1ae00844d688d500de27149b980548043015c036802100a223e44aa891c80a301bc46a937300e2015c01083e90ed22354028805312aa383402a87810b82248a038c06f11aa4dcc036802107d21da402880531c1a01543c085c11205015e01088d500ae01c403983e90ed201bc9b9805512760d8694e905e80ab00841f4876911aa015402880531c1a0f840e187810d1a388c2d48ea51c1e06cc777407387d252a43e2407180ae01b41b98451004201c42aa88f880e31b6c167854b0de252ba02bc05700aa1994a04406d86c2231444688d500e201b484240718cbe4c3a036c61900da01c4039868514d212f2446c8c5118e00843b4805500a2303c46380211192252c4d2888c9193232437a82d111b234cc46f48d984a64b7c1c988ea9193155448e48c5918e00843b488d500aa0144128861d04b20e9447588c9122623141c990071f4a38dc8d782871f81232601086f5118e094430e825911d62694446839305a24e9c96f865511b1223601088c90f8a1e0c446954b127d23ae02b80551296237c49482d10dea44cc96f88b7116a43843f8828924a233aa144c65905120ebc6be48c787d200843b482d506c248aa2a5c55513410fa60288053118e38242a583e90041190ea39930e8a9723542a1853522a24c3a010c6431366008446a805300e6367c475899d11ee4c3c4b5868d0efe275c2a5898f0e0241dc4c0904b12f2270247bc64311aa12c4010890f2ce623da487c64311d626744d9854b131d23ae3218cec8b83015c02a868d0b81190e010877d192517760c6960489bf19a447f445191d611441c8894a88a30e5c47543618e061772012c63509bd00861b08cef11aa01bc02b8021004a014489494ff192612c42a4924309ae18ec93a87490dc6320c63e84510fee4fd21b0ccef19ea190c487836113ae2354250806d00e612f44e884690c5e26049b088a919be215492b8cf10b8e58ec4e5464386c2275c46a84a100da01cc36d8cdf19e2272c67a84bd13a211a4b0d862f0c9e22a442a86750b8e190a67ac36119be33b446a8cf50a9211a43214cf58bda337a678c05700aa33c42ef85c099e323540368073097a11a4237932499bf33b41b089d711aa12844e08633244a22a442a903312d645544e8966719bd0d86676899d13662354250805700aa009403983610a8e25ac98783e7130210ec31d9275212a270454883df240e017c7da9031131e16a489289ca99df014446a806f00a64dcc71f4ced888e26cc46a806d00e6454425e84410aa6263a675c8df138a080c4944ce1831640aa2eec05500a61772464c7c51226080c4644cdf80ae01544e5866524a117761b385dc87c3015c028805307c12c3e19993b323da2c3c1d34cd9888e14e40c5966299ab3114669ccd10935320e37e877924e531f637e877925251c8e266874b0e02340a321c643209517960d085e50349188e70c81b1035e37d22e2cf6503563c42057c66524fa449412080af2c4a056465e87230b8a320c85285028b8b125431189a8815f49f421b912504821c2c33285c518fa022439485e309fa02bc2598c8319f237fa63ec4fd1e7d02be35d80af092d23c675b85e6857341c415c46af8aca3902353d5312475030615980c08d4710f463e428b8e5223c2060c3930c5e1d14329825305161d4c35186a705060edc06087ff10aa218499c843922210a2e12986530e8a22a445090e110aa422414593390d5e0304250952e999f0acc2d695851815321e0608c8687830f041644a758dce29d43634ccd9f92158c7964cc78c96096c31441ef805229d446981ee9927014402b88d529da4c3a643c4a11f0931f6325862898ab192c314825f2635240616b94dd03e20c3475b872b24f916b637c82b3120216b487b85ff2569216ea62885b10652d2e37e927d00061cda58bd07108d23dda53cc631094a294697292c89217575c023ca510fd2292c1c8890b18aa2c5c53c8b4b008d29e62a190c3246612bca6f866900ea0faa023cc550fd2292c58b8c7d02f2070c1c8874b0aa629e4223866927be341c02394ff275e37a4ab540479526298448594ad080a326c78f8a8f008e17247b491831edd31f652583910fd241742a98a7898ab292c1c8881718f92d2e1c88f90962f0e4454b4a518fd215546608a9a94971fa4aeb8a51160e11045254a518fd2575c52a8a5118aa2d3c58b906d14952c5e0bc817d038614cc0c7818b14962c5c3708669089e111c4a5874b1a0e1f146438b4b094a193c64991c302b62d0488d83df1dfe0bd472a4c939a0e1f1432794a50e0e252c3a589f9198a0e8c1598c491a062d0488d950a990f111c3a58c3910ea331464d4a518fd24174525c55316491fa66438393072e1fa46638a4a8fd30e5c40b87e90c5e0e4c52486d90cd2) (ReplayFast.packedGroup 6 0x964431866f0f8215142328a830dc22f942a38b77094a1924443883923a62f14a13843900be256c2e3927d17dd29462a78a8c948307cc0394a3d90c619bc32482e9239e1c948d5926894131924467907b22060a0439581991cc527f636681110335204618e88110a9e4a443248a3d1701204618e88110a9e4a4459e4811863a4a442a7881092b7172402f4811abc2093a18ec81112b6156c18e49d190aa20ac318845b0cf2029c1589268855f0abc41f431d8aaa27443718a7d08ca0e446948bbf059e1b8443186510e8e509c224844513fa0c7456949fda27623ac5ef84bf0de2181a4e8c6e32446218c32889fd13a2129453e8a1b059e0e441598e7503620a0a4fec95914ba2804167839104a64e9c96f8ab10de232f45b949d190c618c42aa8a7d14a2286a4adc8110ab61554594486390c651cc371929120a230142ad8be09283114444c492584f209ec97480b90166096c4de806d121f114472f49019b021c3c4e948f58ac615846f248dfa18a08ec14048c384b60b74ab7827a91470b4c37394b715960ce4863489b92521ea2431d47310c50d8e1b181f719d122663878c30910f0f7c468882b254641f422c4863a5221f042a2854f0aaa2fca3e0c6490f81216e36681248fc718743b790d08eeb1bfc63a4325864a275c5af4325864a093a3afc17f11a90c96192855316a10c96127832513fa070ca5a8af9208a2ab49488b5d133e153c52c864188ca16e637385578be213345b4892b05ae11e620285c0864b44a40088285294a1de45ae8cb315f20e74556965114b223140bd8901136d046607488c280231904192811913fa2d7c4ad8b590cae1bc45ae910511661e2c23c8a5900222be465b922516ad11e65ae8397248d04662dc811916ba19043af411996b6046412c8c38823311e452c8557155a1b6c2dc8b51064a2d642b781188aaf155c5af8011251e2be22abc88716b511e62ab8af908f22d740088b5f0c83205c5ad447988f21b9c2dc864116b51d7e4ac8b5e8c8325645af85450ebd155ead3847988f2155cae48b5e8aaf16e45a8855708c911e657c864108f22d7a320c6e716b619046e68b5c8c832d6c23288df16ae18cc34d45b996b619042dc847922322d7a2dcc5b916ba1b9c40b8b6916be0b540088af88c8319045af911916b5190652c8b5b0eea2ab44aa86408eeb2d6c9478af900221902192c32516b5046608c8464864b0c9440b8b5e864b093c8b28551019d00463f188b3224e2d640088b5b0eea0c945ab40118fc622cc8938b591106004424e9107298627f43798aad2276033a3f1c3930f16235c4518a5916ae4d1445d8b5a87bb153423240118b8e0f745ac86f100222d6c2e4910716ae22cc372878b249a296498b8b5d20a211943efc54f049d00461ee877500221906a398b5c80230e4c00843dd87ba2d5c3208b5b10c62d74192c9530c660c943f18aac8c830f745ab85c70c5a19045ae8953064a216c55646418b8e49f44ac43dd8dfe171c3ba86e516b622645ae8641239e483ca56931107ba27f40ff83110fbe419c964924d14b122663ba8b5b0dfe18bc1928c7510b74c444fe47e38fc627f23bac6e50eea2d6437f88f48eeb1dd423291271166419c3c5947311322d723bac7751166449c5ac86ff0dca23d23bad49716ba235c9a28a5888f3156c232ca4125222e8c40b8055161a0e4c5d08cb308ca28221cfc25910f1015602a89d725222e921afc80f2565015602a839f1579015618b805516a611e416a835f2b3e47940bd8cb7244219f412e86fd0f32124c42d877527d626bc487830d12823abc0c7818d050218fc1e080f51196070c127485b88f20b541af83170cfa4884492805523ca05ec5048b9f1d6e080ca6e89b7172204a42a48ebe88f329941cf8abd07ca2e8c1af8a09072e594423c8ba1174a15243be901a873f4a24520435f873e0d7c520439f90b62e841cf928f157a2e8c1cb8a652b9232dc5d28b9d0dae2d5242dc39f28e62e8c1cb8a652b9229021cfca41251e2af41cf95c914ca0d5c7f08d51214645fc1274465849e070c3a7824f174209643a4866b0d462744456878f11522154317885b0aa641145c88abd0e0e52948e38053173e420c1de966714ca0ac42328b9c90b7129444f8b5280ab2af452083e5244232dc02a839f173a2e84504885b173e198c44d4a4193ae2e9251ec547119d27464e88ba293af155412749d1a51a2d4a057c40b015d273630e861501d202724e5c0710e69271636695a88043008453a41ef804207ba4e1c02118a91216010848487cb00841f249c1804228f24dec021193526e60108c80936f008463449b3804232824d7c0211961143e010850e935b008463d40e78042039a4d2c021185d1a5e01086968017008400549a18042423a43dc02110f5126601084988bd300842f4499d80424ca24c7c0211e2926060108f6a816f008405b496b80424bd21aec02106b9259e01096169297008481e493f80424622469c02111a500260108008927700848c349298042307a160c021058102ee01080ba9247008489042bb80420aea48ec0211e01244e0108dbe921f00847d4490780422902481c02119210c3e010830e8143008405048e9804223a2022c021008923ee0108d3491f3008463948f780423162475c0211385237e0108b2c91b3008448346ed80421bb246ac0211899)))) (q (q (ReplayFast.packedGroup 6 0x38418581fb077e077c204855b1561102636e862d0a9a530c45b88d11b0a162c2e385c924fa3be21dfc55b16e10d7e14595f301c20c2c0fd835f077e15543fa43bf90c60d7c14580e1061607c40ef892f0c924a14af983bf049e4a8c42e9055224e530c57083dd890a579a1dfc3dd094a194431886dd25460f7c05a8eff10ba219440e85c920aa20b444284592c62029c158888124d231142048c79220d0d7e14580e1061607ec0ef8931252257cc323835f110e218c14586472be64a4407089310616077c0fd835f094a18c40f8892f0a9e2fac951881d110a4ce42428a2086bf2cf45f2816f0dd10386431828b0c9249d494892852be6191c3a3835501c2077c0fd81f128de14b42fd8811185a1144059888105620d7c1278be50dd22fec3388169101e066c0de83be86bf0d7c443c54f08c90d7e252825f0a9e2fac443835e910300ac01380b30a11204643186510c920a2c93a95f30e8e1cac6168451099e1344059850905622044b1888851102207482a854d08ca4a8ca618ad49023093c40886f50de249f45704811a20e22dc46892a30feb156c5ee45fb90c60a2c324927501c214b43fa81fb28de4a14af986470e8e0c942fd8741185a12fc395881115662bfc5bc86f514b5204640886f50de249f455b48118e820c942a68ab115fa296c5b847f584ba560c3e0c17b135d17ee1458647252257cc5bb85898a9e2e02296c28b2be64a446c043cb8dba45e427040e1851642a40e982d7090a0a2c1b7864924ea1cb430f90a905ae0b4c36282cb1d0e074c1aa87672522191c431866f0756086c1e580e10a5a32ac492452d8e8e138c3e040e1a5221d9c10d828b2be6191c37388630cde0384252852d1a962c245039125199e2e22296c4a50a5a2c042fd89e88a5b12942ad8ab1140244946678b7281c34a44324828b2be6191c3738863049e16243a080e114062dbc5bc8ab315fe15b431686dd04a614b22c4d125102103862c480e1166a17ee89285fb0f8916263a08a2313c6286c2b686dd0ce21bd46c140e18cde0384892933a81c30acc32894c31dd2038445c81a728f50f2e1458e8721521d9c32486c52be61b9c431866f0e8e0f2c98c90f1011200742c443cb851642a416981d306de04dc9488e8705ae1d9c10d83ab0c9249d4395872d0da21b1423995f30c8e1b9c431866f1a3a09e413d92e90b7e029c05c89bd11a646b43e087f5094a18c4408865107960ff445b83d310560f5494c8b2915a6286c6678bde902319bc59e8d4b1456333c60047f58cde25645c48a071a96333c58447c19d063b847ff8fad01623e4a3b3c28b03ee1d9c1b6830a8ecf0a2c323864908e6021c0fb80830dce0664090828104f200144de824b26f2493439b83ef0ff2149a2c4c92d0335143e12f84490c51125e1988ce885174a4414543619a4a3dd2145c6490516233a18fd30b28de091c998957885170a2c1b0831f0322417a18fc36105160f9412e867d0ece218c33786490e8e4bfc1409319253e090c0928d8700da03c407a819b02f61b8c83d831f03e600cc24b8c2315e2567c3628d810dc6090c337850f0e5225cca5c4497879e125a18fd07b0dc60a2c33e88630cde0d843a392ff253e4c6412e86490502090c03680f11b0e077c158831f07ca1d9c86c9093261607f4917959f00621c0c61184d70f8216243fa872d1b911f06318862d0f8215345bc458992ba3bec44286a10de220742c4855b224a2f9a3fac7030b8e1cdc19987f50b8e4ab42aa8dea8feb1554127855b0c460f7c5ee47c18c6218b45b8475b8cf637c41d78c5286c30a2c33e836126921216039942686c3218c33787c105164a3c18f83e504ba19f43b386490e8e064497f828112d62c4c2aa824f0ab610e45b78ad3298622dc8df8a4117b90c7e83d88630cde0a2c3e08361063e0f9412e87670c921d1c3ad848503be4364408922f2b3e0e340b4819125fe090c15e829716260a6421c895b0fea2ddc2528be492b709741c6816914121caca7e87f500aa2a445bb8beb12b62fba504cd810cde1c044ce91250e6e273e9f7926090230c7c14583e5090a424c431866f0f821d6c33e87470d8a0b84985946f0486091c97f873701664cc42a3c7f900651216431866f05161f041b0825d0c92535c140819120c219f4242436185160d840b482db251e0c7c1f2867d0ece218c3248747119e308c67b819103be436497f82b1048607f401884d7224a273c2a387f58a9e1ba61278bfb128a2e022a3c05516ee2faca8585c917dd0c7e14583e50cfa218c33786490e8e0c7c0fc854718464a3c16d836119ee06440bd81f325fe00cc98c895f079e4cd424b45478a8e153c14583e50eea151c1278b81151a2b9c60083570d670b3437084c30e8615bc37c924b0d66212c3fa95ad1f71151e145886307ca1d9c5418b7717ca12942a38add059a0d5c374828b07ca097433e9427147a01cc0f98a088dd32b745bb86312b3e2884362933918ea22145f792f90fe21be4191454785161d9c18f864918460b6c1b08cf702f607cc2288d80863b54d40d0428ba522204418e88630cde1f042a3854516ee2ccc5418be514f2288452c8beb212a1ba4431866f0f8215145998be50a8e2ddc53c8a2104b20e4425284650e8e509c3368449088a28f450481f314ca2f1428b828b201d2996599839108a223ac1d38ffe94b3) (ReplayFast.packedGroup 6 0xb3c36f857d0876155c0e784c32532253c22a84e108ae036417a842301fa1e4c6b1946501520244a2c40fd81c2275205ac0fd12fe105402f8017016a42242c181e10b0200ec16786df0afa15b43a182f702361e6c26484cb0a56073c21d82cf072a155c1be88a904ae20ac3c3845708ba1e8406c80a8823725fc21d88490d56073c2ab852f115205c40b9882b08ae117421080d90236519217bc0fd12fe105402f8017016a10ec424858303c2160401d82cf0dbe15f42b68743098e073c3cd855709ee14bc45483c502e205cc415878708ae11743d082af81b2519208dc7a110261e1c1e285a707f103f620a805f002e56fc05ac0e116be16042844017882a046c2ff80170a262d7a00bc5511092046c12a82570c1217fc20a82cf0dbe15f405a897f12f6073c1ca85571152229c46887ed0b160bec17b83d70292005c07e80fb0a5d005e00b946a816b15b43a184c307be02d44a292a3128e1e6c1e5886509e220b441d845708aa036415793088237046c26183250c6a105430081ce8237105416786df0ada1d0c2a8811b0f35154620a857d10ba22842a892a3039e155e1ca84128aa311e41ca88ae823710542a888490dde017c2b68743087618d43c885a5023656c40e7c0e11779046e31a87430ada10ec3c8864d082a2124167805f0b8e1b7c2be8395082614bc62d88a9114e05c40b988d10fda4a8c2c582fb05ee25fc5db83d70292046c2df87af03fe073c04f455196be03845c785458c6631aa296c3df0c6a10ec36f83970ea62dac45488a711a220ac41b92a308ba20c422a81e3011e108406c91b080bf017c2c4451381c214266358b8e80bf017c3ef447981c22e3a02fc4c30876252420a86df00be425c42e88651306107c2b0883b10923ee404785091086115423c450981b21e8a23cc5590a3d115626183df129e052c270441594de10545318a8d098615f454880251306128422a85c712f22a6454d863b0cbe1dfc34a441594c629bc546857d15220f7c21d85150a2e29ec380856112f2105454d85c70dc649f43988a950efe172454c4455951a1294531440988a20c121f8c41908a90be62ad855517c1006e20483f105f2153c598801b08f206ea00dc40905f20fc42a98b250e0e472c33784a50a9e2cc4836905d099a070c3358777208a1d24227960719b205e40c78499131a25cc289898f0e5a1c7c3fc84ff1226075400d8a54893304cc8f68d251eba0a5c2bb44098ef2472a1f8c2f923961de459d42f9889e472c17c8409163a1264383866b0eee4114551893512721cfc3a480530f8a093c8fd88a9114e21b41f884bf099a4aa45948a4f112a0e7c59a43f195461f1437c88171672193c2b785090e521c7c4c3892b05960fc420291a10b562bec2e4905d166a17040ea94f88a13205c59c864f2b5e0fc4a5685ab0b8e17248298b3489331b643b144798efa472a17cd1cb0efa153c17c84a508b306ec59742f98a9e102433594570c6e1d2417c8b231636111c23c914f115220ac42a91c3163e599c3e28b0b07be59e4b4884590b8e077c0539549052209e223cc4090db22c2a17cc54f23961d3c82286fd0cd6515c31b80530f8a0be48fd87510eae1b5436d84790aae119217cc1c311561e342b4851511522154415854f0c6e0be424c8b2f12fa599c2e3905316551266227905d037626343278b67021242c48f696311a4a00d2242c4cd2c0e008223cca4b149910262a9904515461bec12791fb114e1fc494b8409149d11ce1ef8ed4881347ec453883709821b643358749073e2cd41ef96911232499c66543bf896e234a106c9a1010a24fa04dc09b13f608344f6855113e1083604d89fb041a1d2c239420d93d61c0404d89fb077e1334683905d041a1f1432a86f108121b9c4df811105ae11e448f44738ab627ba106c70118620832204d06d0a8a27e448587bc841b2764370809b13f624443e2912711661e2c10689ef20da15144fc890b0ea9026e04d83bf93de08362a789f08137026c4f6855313e1026e37e8749099a205c4fb86691a0e4cfc8948b212cc61f144fc89f1198a0e8c0e187ab13b24c5c45488ab11a21e344f5820d0a1a145438f8569022223ac3e384a101361a5a106c10918ba26f437286a313e659ac4f441ed841a07b2180c3a91ec90a2e65e8d8081c31924145847301c206641ee8121090a0a2c07081210c9211cc0cc83010a120f74019818f02461d9c431866f2632361c679430181c20a2c1df83010dce1d1c29684cf0e021b1a1dfc649051611cc070819907ba49d43a383bf0d8a1b0c616937887bb096ca9243bf8516192423980e102420664091876724ea191c1df802b07ba1874204852d0ff210141f795c10102245a204d24d03f648ec2f78279295a0d0c6c3849887bb0a2c324847301c206643a38281189e114429643bf8e8e192414580e1024201cc239818f03321d9c019850912be0472070d291051657cc0708d8086bf19949e840e18516038418581f1125e4a44942864706be0efc55d84090df20f72204c28b0c8e0d7c19295f325220efc5bb84c30e86038418581fb170a1b74431862d0ada431c16581f103be24bc942879b10ba36142e483dd87ba2e221dfc28b0c8e0d7c19280e1218e0b2c18581fb10c64a14af98651077e15b436e840915662dbc37a8fd922611026145864706be0c94af98863250a)) (q (ReplayFast.packedGroup 6 0x21cc06982071856312c14292ba829b107c0aa805b0ae215bc21884251abe353408694c110dd050e02d8c170492138a02dc05b0666350a02dc14319fa016c6ab83170ae615bc697822b04121f5c3ea814d18ce078c6a481e9883601920f1cd2f028633f411583170ae615bc10487d70f9a053463381e119c649e402d8d570fb6211c0868d5f086216547e2803107d507862b9856d05e207a20a6c05b1aae34bc18b85730ade050c67e822b04121f6c423810d1abe305c0a68d4921ba33a438188e4829b0c5c2b9856f028633f410487c9009a016c6ab8059007a106c3c48d5b032a066466180d5185504362b7856d0472108c2ec40658ae215b426e83e280b7305c0ac805b029a078467e83371a5e49e40328239046208d435d810d1abe338c68b84371bae43640e88295057a163c992911c83c30534115822d1a5e1cbc6af414d83c2053418b85730ade050c67e82090f921f5c026805b18ce00e42b8943d194e03ec3c2808f185650f46618c670072056402c8ff7005e067ca3f8d490ee2354c06e84190f11078618b85730ade050c67e82090fb620642b881e0829b0c5c2b9856f028633f410487db103215c40a681e189d614041fd8d4c829b0c5c2b9856f028633f410487d7009a016c63380390ae226ec65380fb02931e140478c2b032e356a0a1c3411a8504f611e83e081ff14046a6804f00b2018c20b91a880cb305c1158239046233f46af8ce3067e0d1c5d640638ae215bc27585011a9a105c1fb405b982e290a02cc5730ade018c02c8cc3028e05340a08c671a5e322402d8317066e437467e92f70499016e02c8cc3028232240a38c67029a34bc0a78d57027a305c49e405981fe01645b38c89027e061c633405981fe016469781490286319c87d8c8880b3329c11f8c67027e32240a58d5701f6016c02c8063027a15cc2b88281185603ac032886f0f92027c0498c4b03c2078c67e40658e5e357c03280630ade15b42ec4281994e08fc633814b1aae1cbc6af80fb00b6016403280630ae615c42b7856d011e1e1443885d8849b15cc2b6824c81ff03fc6ab814b047e319a126c2e70606093211fc1951ab503fe18b805b00b2018c2b985710ade08fc644813f18ce0a0467e82090fae061c07f4281847e32240a18d2f0662350a07fcca701fe1e140478193185509360f48ce2847f0c5c02d805900c615cc2b8856f047e312c12680f7021204046538c67012605243c28d2f0fae0cdc1048cfc849b0c5c0328063027a305c2b985710ade4ee498290cf09d613f46a68c3107ee20943ec8209049908fe0328063027a305c2b8856f01ca08fc9dc9305219e13ac27e8d4d18620fdc41287d903c6093667e83371a5e43740a48c66847f0194031813d0ae615c42b7802f02623a44080828518ce05246978337067233f410387db10320fd46a68429049a48b20f1c5730ade081c1048285062e032401390e883c3039411f8337269e266c2d992af27aa437c9cd417385263e6a08fd0b11be1046e62e83a2817b0aec12c864b1efe09ec05e81f700d9024638096ac80bf13540194017802e017c048877f0a4102462be801700be046c048854f151a301c2a28b3c823710f431e88ef2a6502d66608cba80bf02d400b80e100be0f945a6405f87ca2d3c316805f023e02d42be8017262e22a442a83e5013659443f588332672171c2508aab0f8a192c05f8f452b21017e070811f002e017c08d41718a9e2cf208dccc10235047e05a805f14ad02d605a80908237227c3c08d68816b03842a78a8d180a301c3168c6a8123073c02f8b1914de0e5431982cf0dbe391202fc3e5002f005c3ef40238c7e0a0200bc0170cfa097407080230876130c02f85c7082a15f405a82db20d605a40bd8fb9109a02448df863f13fe2f5460a40b58236017c07085c70a52047c05a927d0c1d02d600b8023082a130c0488fb902d241ac16586df07be017c05a84e1192a25e4912891909e226c444a411f882a1b7c011805f002e02d464a80e118262724296411b8986008c20a86df07be017c00b80b509ce09740708635087615b43a185c90236047c0b888d1237e4a8c31f82eb182a25a4453968c82e31b7c2be856d11521e7420982cd15ed046e02f85c9002e038401184c3082a469c37c809115ea3ee40b480e6816b097407083df0c6a10ec26185c70dbe15b43a18839106a20dc468882b237e212445392a32532183431f8fb903be029c0b4827920d641849a482cb0d8a0b6c3cd90d50b7e02d42e486f915e902d68fd8c12802f008c20a80e1002e2d3c02f894d12a214b2048c3df0dbe15f4426884b109e234441b88ab2546139c17a84128047005c02f8415161202442c1857f01c22e3c33e825d0e9a171c36f83970ea6229c3f692db15760b6c835816902f6008c21c89ff18662e242e48b8c8123005c584805f082a1b7c0488837114e02d40709315171d02d6319847881231b7c0708b8f0c6602442c5881d114e4c52048c0e1171e18cc26186df09ce138412e874d0b8e15b429482f505d61d4c45389690dde024421c8c33171a17245c486650b7a52b42a49008812303845c786330ea6228442488a70cfa14542b6874329e205a4276906b20c22db4abc80ad1301005e02f84150dbe005c2c080b5114202440709365171d024605a88a1106a20a402f80170b0610540f185810076) (q (ReplayFast.packedGroup 6 0x53414342af849a0974b028f7f029a334462293a904f21d3412384350bee0abc3c0935d08160024175946f0e320a541c642eb88220a1c1c642af886a33e2149c18f02f626dc004429196c60182126c6fd04990a065b390fb03490936622829119a209747bf96050526097413c93a9188a05347bf9289049a0a041c68291000a0abc14381a4857b03e42c942af86064802149c88b05250a5629985488523311412e8279275233440a68f7f25120934140838d052224c40f890fb050e1d3437381110f3224c489f817b030e00cc1e78e092bee4eba148cc4504ba09e49d48cd11efe58141268281071a44fc14893c7052748d424d4291988a097413c93a9029a3dfc126828104ba0e3489f9289050e069487d954700fa47c4704428782fe1522140c38105c60b54985808325c6591a126d5e5245d092e0ae9546848338fc272902a847f18f423f423dabbe3e2c192423992461aa211ac027005a1c3c360423181c22f0a115c3df07b64b1a112c6e70fee49e204ec65f0139083635e925481ef058407b42098dce08320f7c74524b907b63a5848483d3331482e41e38cc232e20f0c03103dd06f63878b6083531d3c3f441a38d92270a0acc03106bd05363a692fe829318944e6414384b607b209ec0af275504ee93e91250482102c057850b0682199424f82a104361c2c856807d1a2904de37f8e7081db03b46a2411980e613a2086c71f147d03fe79d8eab06363c8a07dc17b0065005e608801717e903de0b18b3681a3104435e86c511d21cca056cbab1e15027e099813909a2042c4c34093a9c62502032c48f0231018e3a4848f01d23ca4235811880c3018476f8063035e3d5a031d01b00c23b7c0c581b51e1d01860308f572baa06ac8038f0f09ca223a030c061032a406a030c0630032019404980611e1d024e80b8e81029613ac809841f0ac2147c41f8d632036065c1578ddc80d30ad491c406593763c3c0db90a71c75018e0308f0f036e527c71d405ba96e016c87d40618316406a02dc89921b90166148887f213e08ec016849729ed01261ae889f0e4900be3378d24801f00bc6618049001e06d46444049994e062c6ad402f801e06bc644400f80b604dc02d802f16ce329c07d800f1a9201642b792af09d6012441083c31a9a14046ab84dd264e07a2024c05b005e2d9c65380fb001e352401e85730ae21f540f48d570a0235340278148805f330c02d802f1aae42340d58ca6805f00bc02d90fb18ce003c6a480590836137403287d5100e20fc3dc85191eb613ac031402f805e158c6ab402f80b6305c03490e8801f024c6a98061001e1594661400f801e329c02d90fb18ce012468b8c17255e4904017802d004e042c04f8d5f015a03dc69789130fa23f143da80d0813f016c957806121f6319c01c80491a2e024c6a980df046e03fc2b08d5680c3016c87d80931aa6012468b856f0ada018495792410216027c41187d101ee357c11b84210ce6175a07bc027005a00bc6338c17015a34bc489823503c23f14671409f80b60184920810b004e00b401792af001e329c87d8c67182e1ed404f8d5f015a34bc4898fc501a34adc67140ad89a21c6204fc84300b6018495784eb21f6319c01c80491a2e024c6a980df00b208dc21080ff0a3e355a030c0491a2e305c66183b51a8634bc6b288910159003e02d90fb18ce00e40248d170126354c06f805916ce47bc8469137198634bc6ab84eb0ace08d420f8061108a210c3e98815001e436c0f0810d1a9a01346718d5f19fa074444b409380b6024c6ab809f19862d9c21690e921f600bc28d83e708d2068a04fc0931aae016c0de908d21d243ec017851b0335024e21680491a2e0344661809301ee055c04f40f780b643ec03690b101de066a04fc3b51a5d024e112808300fe0344661842d0092345c02d85730ae242c4099813921f6329c01380f7021613ac633813b007234bc48189a31abe33f4211804d027a339c6258093013d034621680491a2e016c02c85730ae2055440d8b6701e6089465392af248243ec275802701ee042c6338039027634bc48189a31abe33f4211804d027a312c068809320c504f62b9848d1242353209dcc67004e08942b7856d0276357c123891519c633f41788f59050a0a1c0648c4a8277319c01384eb085a305c2b8856f084604344378871103e1f341fb81e11a9a356c67188ed08d2166209bd0fb18cd01a63fd8d6480c744dc65340498092356c6b284690685018602c851e8093050c6978063009201a42758cc31aa6355c2b3841f00b643ec6ab8cc300b6016409b851f108a2054858810d0106357c6b2868f1a86512c03041379986329c0cd81a91a86312c069c09503cd01a60318cc300d2312c06981090352329a069c05b027501a60348c2b012a079c6a1406980b63084031813b014e1efa024c0631986050c6978d5302b210bc0248d5f1f7601860d88c4a8093056406e805b00b215cc2b8823908420184671824300da361c0768c4b1856012401b9341011a03fc04f80f7026d018611c805b007603fc5168c21194e319c03081e080c7050c697805b00d2355c21788e907c204f46af8e790486338c8fc803b0ade15b403180ff0b9a2092034c0f102aa050c6978d5300b215cc2b7841f029a3c5c0368cfd044a092c121804d1abe338c086803b10de211c40a80690f92) (ReplayFast.packedGroup 6 0x1a04223805b0d96242a02dc72d02021df490a80090e421c5404a874b18c21a2434084470c52024c08283a71da6038c616853300b5038e1d3874b03b60b94071810f132a3c2c0d98e36820b04043be92150e421c5404a874b18c21a2434084470c5223bc13482670756060401984d3185a0e146c44101812a1a243a58681088e18a43be87150e421cb45b493ad03b6040424686cb05ca0e9c71b810f02164042080c0e112160e1482e40e385ca0414087819a812b024c25b83e881271df407084b50f01016e070809303420f642e287810696066c3d4829d195a038452181530202433ca5b805b21ba141426784cd262649ac1b3958710ae152411d86870cfe0a92049c0e1053a0f641e88cad08f60d2ca34950f012604c44858259029a038c04a812f1b01038e070847b28d20a74049950f07a20d2c656813112160f641894095a8d2083c071806d04264b6404a8135065a01cc48789b882634b6404a946906ca228c0988899099e114419689f4885f03843c0409388f651a4a878095053a0f641e88cad069609c421783650126228a217c0e108f651a4656827129c64b641a5890b04da01cc189c1311b010a76070847b069643ec0cd83d9195a0a743c085c4853b51a41a3829d04c24d448a490a12c590a761a392d928d210bc14e87610c7e09ec34c88d90626249c3d3442fac4e51a21ecc47b06960f6487d819b25b2515a1ecc709267d0f467a581ab1e150bee38682d324f252dc38b90cc820f0d9c083927885470f4426a82fa820f49ac0f883670e060b4c37382a303324d6c0838737242652dc1a74107854606641b3926b125e0d941ec81f10e0618fc67287290ee2471434181070e96231c51d410781c2041c2a4861118610a8e1b3926b06ca07c40fb863f05a610bc7b385270b66215ca5b87030d3e0d3c020823b054640ba217c367125e0d941ec877d0e0618fc16986e70e6e00242f9868f13664ee40c9869f24d20ea2216c2dd2add050e16e814288531a0c34588e688431b9c0f684051255106e49680128833038420b8c070aa62f6a20bc0e10aaa15745e54415832a061c29f441382f641aa1fdc651222219d21fcc33302ae26a21fbc24326150e068ab8f3d07020ed47e043f5870e2bfa1f5cca904fd0f9e33486a28297051c0a58f5e87c7354485143e18a6223da1edc3ab12ca0e9a1ebcc2d218d0f4e81485631ec907be26086dd03dd0f2e553904513bd0f1616882030cae43d21e1cf53076a3f921cad4ad264901462e4909710be0142183c39102de35ca077c07d01de0e5207bc1611b8e03da10cc2d31e4e411c10c8511060d0e5694594b703390d260168027022201ba152c2a50b620d24132803285030a04529438d8e1e26fa1c3c01b01350e061aa83b122ad0df61be8e0503623bca1bec1b70356384a1bac1b5036e37ea1afd469025b3e6c0964347857e51a21a1c18b20dd0cfe337931886731eac451431b8072255a17dc44d00650b0e56f82c315d2205c2aa8aec85872b7c1618aed20e60bec3bc8aea85f70b0c576866f0dfa4cfc0e1854f15aa0bec9318aa5072622fc55a84a5251a22ac2a9878d159215a4266905d0a2a14345b3810909310bee2a78ad505862bb437e933f0ebe0e8a161c55515bd0b0633f86870c5109ae043807f1a4601b447d9346841304fc17a4059808a01644a1804500b2114c868820924e2262a104c0450d3a17cc3978931024626ca02cc2d520d60b0c135805902fe360202cd1290e02015c37382d50e9a048c104852309fe0b0442b83ab00b20d9c0de42c38cba4722135c2d521521dec16a90a905f609ac8684209a4e21c041d582c304110bee16a90c72a4213946ff42f78e9a122407488ef01390a4e246850a808b01140f0c36f024624c2022c2f706da01142fa95870e721df416a808700fe07849158931030e0a4a17bc4b7096a01b20afceab1b523b02022c2d50866011486390a902ca091425b806c808b0114380815f0ee101160af86e705ee1a4c02242f785aa41ac12e85dc85eb012c01c87ca85d73a1417a8f94855f15bc32a86f106ea2182153c79f28960a5c31f895e854b0b74b0442919c1606e474f42778c9610fa106c60d136905669e992d0829b0a9496c82a681d704b407590a3029a535c32294d9055e4d2412e838d05c604b40598033032e038416d86bd0d8a03ac106932f0e6e03ac0e4878127de44fc0ac420d85223fe20a6c14d055e479412e838d05b608f4096934905c602cc01986bd0d8a1b44106808302c64c2c39b8595088a0f4a106cb930259053615791e504ba0e3416d823d025a09dc9a482e3016600cc0cb814d0e9a0f34137898b041a1dbc8e8423d82c2328a106c25d055e0e340968411047a0832157c189025905360a6812c847b091c2da414d83124182096c75f04ba09e40a68f7f049a04b46688c451b02152411e81a10f82179211ed375293e126a096ccd1188a04b411e82af1116126a157c25d275209e411e946f071a3dfc0a6817f10d6468a11ec25d2c0a08f4126814d0f023db211ec12d049a0974b028f7f029a4ea413c878108220e340c3818b1262424c11e412d84ba3dfcb029235055e04b412e8739049a58140a68780850f1bfc850412d849a0974b0293a904f21d34a378387071a5484143812d0d4a4cf40d2412d825a0022143c25d275209e4a37838d1efe))))) (q (q (q (ReplayFast.packedGroup 6 0x1804b3c83df02da18249d0845c81c718fc9bb91bf17d5033618c85c70bda31ba052c31916660e4cae392c08143041c217401d80c20c6400e8393072e063c5998a831d0e32dc0ef8beb08ca5a4494286b916ed00761c98397166647945414015814200541b683670e961c54390872d0e5615cc3be80ed07c20d248f3811d18c20074368853306961dbc05280cd060609bc0cd40cdac3a42a2052c74b0ede512c13680a5217a537200ec7210e2a00541b3874b0e561cb42b980a10efa03b41f083490a86047463091e706de0b9c616830518521504b0382d70322008400e827928ae435427283a30576103c72f80cd01c623d42bc40e39bda36cc4c8824f0af220146fe84dd0c4652b407183511ce60bd42778dba81c7038c789411d8e962da44c684cd0ad503b61b6836f23ce14ec08e934b04b607c4a6e90a90af60684076915e8af7063485e801d28ad15ce05080150e2a1cb42b994df03da00222b9c72d002a02841b3874b0e2a1c8439583e1069215cc5b484cd0ad64b522b9d1e7085e1d2c1f08875075631842b983050a82064400e82790aa23e6c73b45738a660d2a29ec68304d90efe30e826d2381099625a83be8187030c70a411d8a764d2c0f892e921523abc29e405f8e96017c010402d805200b42ed40a1888e0054050836f172645bc0f88278814300541b780a11726222c0c5811d00dd02961d1806f04ca0292050c01506de1c543a58b9322de09e418180a1060903860708cae852b038414a409181c2024200bc0e1002d02d607080b48ae30384485456381c23982023c0e1008d15860708c648aaf03842bd455181c246ba2a4c0e117a915160708b868a7f0384aeb453781c2446a29ac0e11f2114c607087ba8a5f03845c1452d81c22bca295c0e122cd148607091a68a3f03845fc451b81c2266228cc0e1132d144e0708c108a230384577450981c22aa2280c0e115b513de0708ace89e7038450f44f181c228ca276c0e113c113a60708a1689cf038460144e181c22f8a265c0e11355132607089a6898f0384592449981c22952247c0e1166112160708bec88ff038454b447b81c2283a235c0e115c911560708a8a88a703845ff444d81c2301a225c0e113cd10fe0708af68877038459d442981c22f2a212c0e116fd107e0708a2887c7038451c43d981c22f5a1e8c0e117b50e2e0708b4e87130384609438581c22f62197c0e118190cb60708a368657038460a431981c22fd2189c0e117e10b960708a44854b038454d42a381c22a0214ec0e115250a3e070854884cf03845c5422d81c22812109c0e116e9083e0708ab883bb038453041db81c22c1a0d9c0e117d106b60708a2e833b0384547418181c22f4a0a9c0e1168105360708c0882630384561410f81c22ee2085c0e1176904160708b968203038453640e3845a08cc71381ad1d79037e06b91b0815b328ca4c81dc8143134c26a89bd0b820a8c01980b3033a222c052409585c600ca02dc46f06e1005602d801502c245bc5c98278802b038405094df0e421c543a589c5012a016c3af890b002a1cb43959015049e39fc18c8bb3084a4114ab580e10e5a0d5462884f314262f2c53991751791028604a874b0e2a1c8405680a1015a0dac02d80df032e45bc13c40df8a66133404a80ad0e421c543a589c5033643b46288012815b038439087150e961d7c48580ad099a14cc63083e3095902b639087150ebe1cb43958095002a35443a58c2d21460384056854306e22ecc6a8874b1216037c088853523de4f8c4c692eb23fd037e1e883f9095902b63a584d31081025607080150f01016e07080150f021c543a5872100b604443af80950a6630b4a4180a18fee4cfa04ac7150e961c8402d8111267a1c8402d874b0e2a1cac29d8d0503aa552461689bf0a6e025490a90a3111602048644095834a19a41374093833e05845cd405b802a016c07087810ede024cb3184d5267a066c90a888b27b1024e3a5844704dd016e07080150f021d7c485874b2bd23144056401581c2016c3458683002a1df4390872d25ae024c04a890b07a21c84396877d0d061a2c04992d70e9610a4050832f1192037c225828e81bf4b5cb4440a18e961c843968c2d071a14cc004409585b61b3c9cc838909a60282049d2d70e960cac3fb838d001214c429986290c32315a02dc0e1002a016c3be874b0e56470490e94cd1216024c04a8875075102563908715012a222c1e840958e9611ec81a84f5065e2da2049c0e1002a016c39591c1299a242c1b5809317264712049c77d0e5a024c836800881271c843a5853314621fdc7a581af1da5005602d872b002a024c0bf91c10716262c7db40938d06111c631401580b61df43a587150e421cb439580930d9a04443d380e112162ecc00a80892c72362200ac0e109aa00b44858bb30cde487400a853f012a0e947ff900520023b4c73d841f01be08dc723804b00724b0c2be93f91bb6150c1f740958e9621d2049c05b0e56188402d872b0126197c7db409381c21df41d2890b0e5a400402d8fff01262ecc6a8874b23c21a0c34589670112055c3148e7b1e963b4c46380f90ace3ecc9be88bd1ff5024e04a825b01250256070805b0e5647048f0815717660224485877d0e961c543908111012a0e946c440958c4e18545898d8881271d2c1728c2d09a626f202dc0e10d12) (ReplayFast.packedGroup 6 0x153c63f8a7f094a25dc89f89da80ab002c000854f00a902ee00091e50dce000494481e1013e572405d916f1f36382205dc0eb049a51a470440b184820d32005c75f0003000419381a9072602c49f2800b049e1b6405d8b39104e2d543e28cbd154502ee9a29165166a42743e2400ba7ca153423286d900164d148b28b2b0f061f12005c42f001649c46b582d306ce49ac65e854081630004193839302e20112005caa116aa2cba000c3270726044c59e839303520c9c00580b1022603749a28b430c661b643a586e726c2229c41b80bb019a474c5938001187241743808b6904b605e466b811881774d143a580bf2b8e150c91990c3097232d41ea93db000e1184b368c472c822c9c14080ba822702c436c800b03520e4c5d780cd0c6e44ac3e280dd90ae1bfc3a580011872101c1f540bb897212ec4a58877017601b44918b468163002c19381a907262c649a28baf257a03342ae9135225a2c2a02fc74b06ca0ce2005c3270352002c217874b055a0db401dc36709c5002e19381a908b20ab41b383a703520c9c1c98459055a0d9c3a583971dc6002c01d9029028a017c09082ff06061fcc38c8f950dfe493481687c5257a108c05893d51d6e00c4adc83ed203e160c59f82c316aa2d0a058c74b05fe1c6481683031f2a0484a6e8fb1118e089c2d48415019640847b288d301ba109c812405fa05205141b3874b0dce3a1401c811701f21ec402f82fd060a2da438c86ff205a1f1485084231f6216a46d59021019641c446990c3203e109c06688bd094e409202fce8506ce0dbc37390a91f2a1b1416b80b10e623ec49ea81132d2617a201dc36706da1b9c397871b249a2b1481686c7060a3a1416c82d71f2a045c05882330f6a3ec43e890df043607ac4e5858320ea407a005c04b03520c9c1c982ad072e133426984d5137a017c18182fb10ce3e547f695430e5e0334353803b1eca407c8168dd5028208cc2c1800b167e2c4481284a90455017e26986c30da214a48548e8503e2045c07c85c100be1ebc788808b02e90bee36181a90dce1cc41b3836f07260c9c1818867019a1a9c24992bd05f63d946ea854b260e2cf459c8b5515450bee43d819503263e2a156c6e7125e223417d8fef07620ebc7b2834d01a22da486384151fda0ab217dc3a705a61eac93592711ad60bec2a0d1db26ad11662178327902e0c9c1c984591671117654282d9123e10140f644598a9e1162193c393064e033405f864b03521a142a084a1232e4f6c7bb432788ba15040d486e707260e1c25286530566093c8fd910f114e171c3f8924d166a5a442e481df0f8a49ac93e954916962a8c58e81ff06aa0c9a22ec1a907261b6495e868508ba0e1c066454183520e4c2a080cd0d0a4af42bd457d8e92227a2bdc3930a82033431787492c3622a442a93390ae7227c04d4541835218bc1c9844f070e4ce4441878b23f6586c22ed2bd2596493435387c50b8e1b4c2d68a9e83530e4c1cb8a4f07260e5c2a781a88827066c238819e86eb05fc147429186ea0a421f7d1091dfa06dc71041ef8ada07ba1f5c25b00bd0bd61c9865905ea22c445086a10ea90f8615f866124b61c447db43bb9236453a0fcc25d0c8a07e487994d686a33d4ca34957e86973aa4b3142f584a619648b14299a3de592c8f642778cc645c439594fc84db48840028158847f3f6c736824e803f007c75041a9835229320edc5c912fa44344b6416d874e3d2a066c0cd1612155457f40e38db20c92066caff01da038c0668afc81c7205c5828447040213342a0818f0e0e038c942842081c7076c5239317115a1e3c0668afd0ae2038c57f40ed8aa6033a071c1c32d36595c54e9045013503362a78afe814b1cdc00a8730808b11940668a8306320074599839324ee22a44509089014a2b741b388d124d624bc0ef80cd15060d9418c86d9008a07ec1b181f117d618ccb48858b16ee0f5405f893b00e208fa052c319008a00745998393019a2a0c18b90eb014a4b04128860901c62dda022c319003a2ccc1c9811c803b03345418045251e28840768bf3056632dc1b1842f003a0d3498c82c921e203d413b8b7707de3e2a076c0cd1506011402cc63f05aa104c33e825d23ca48843a686e7250a1b3c9358993031a26bc02c94ef07d501160668a832af603b4330804511fe2dda022c0cd150603b4022831926ee18845f585c72cf21192076c0cd15064a9c5f9842f003a32dc0b680ed16ed05b647f8299227903b65f584650632113cb3c91d70b920fbc2008bee819b0c641cb811d17ca03342a98bc4819b0b9c06683e506320e5c030828f01da1cb42928523124603ac72b40cd863203341cb811d885e0182066c465166604741298a2106320e5c36d85ff0ea622a441582bf0c1205b40ef80cd2b8a2dda0d0c6e50bda1f82066c63f06325a440668beb0c42412c250938a82db2ccc08e825314420afc31f825104f50476599837706320e5c36d94b081db11945bb8be50e02070c32f80ed166604745418799118a1344267817b00ae1bb44c98beb092657ea08ecb77063203b4599874d23f622b43c788a9072e420c0668add05b604745f586e50c721cf4681873724360d54a468698823b18fc12e8c85087246fa076c31923f622b43c788a1211222a441586370cde0e4c06683bb077a0d5439b86e70dca2a0c5f5890523ba)) (q (ReplayFast.packedGroup 6 0x267c5444157821e00040a58b392ab22f820a7c14b1672043c60280011a660bd493b8ae3144e228482a912717fa11b49888bf70b8e1ab4621816916fa523c17c414b829e4a2457186fd021e052c5be91fb115a1e3c45088490db21d7c5f085592ae22f2484189c11511053e1b9814f03762f820a7c55b1809052e087800109be0472044c08900c1043e08783130a9e139a087c1bb029613340a7832b021e1c1c55384e7038641740b4837f084211fa087c14f065606ec1b9814b099a1d2c3d5847f0ae20b3c822832d09ce0edc0e187ff11a2417483681e902d2043c6b993c119b2063c2e082671ca2409c17892a3065d053e2aa84e682970e142a984e682831b4c299868c82070b0c55385c900021442075d0591e9503567a08f1b05da3d3a068c34126fd02a61a290fa811b152c76c4089828e02246708f6507623fbc0468191031a0344054960104e2074a046cce11eca0ec47f78089011a02a60bc8c9700be47b2046c0a919c20234068965f192d02a667088dc811b33847b28ddf01aa0ec47f7808905ce051c09083031f2a03ac20780a902fa02340b98f9b1f62040c11381411dc502a60448121028e02a47cd92a72cb902a60448ce11eca0ec47f78ddf06063e5409080d505ce023671e808d01521e843e792b91f62238473540eb82ba09247b28d8711b500b6018802c8113052c0c380d101d602220a5cf6507623fbc0a5824b0111052e9e980eb8ae23872044ce85028e052c07582ef048609cc0fe8fef029e022411e87030b35053e068814b00020e447b281c30875052e6708f650002070c22a40d1828e052c7f783b11eca0344917414b828e48840bf83731d0a0004917825d25060f9414c8ee302963e5407583991079052e8f0816104e20fdc24881a4828f051c6ea8f65214648540728cd51baa3d940cb902a828f2d8c7f7414588de0192070d137130a598a06fc6e5002d036e3af8d8081af031c2a3408f80021092045c389087e0f8c605838a80af100493e8526809f0054352965c807703841c880cc806f1c342de400d80760e04006804f0766351c6ec8061006e015c00281590e5a40040a787150e560054390900513fa08dc21180df0116023c0c28f0a80af01340258fa50f663b4a027c03b1f8200341c081c304da14fa006c00d009e3f4401d834d07021cb47e98567001a3f041a683810e2a347c37389fd06ce0004235836d002a138c7618f051c5a04a4b2e80570851013e027800d069a0e0438a842f188a1dda027c2650701003601d8381076601840278ed301ae050402583b300c2036c0068145028d00366ec8f8f045e0032027c279070200ec1d98061028a1b9c17e804f01ae051e1d983031cf6051c6ec80db0019051611b872b2009035e395872d200a108c800404f9a8e013c0268ffd1f4a141c19b81d127aa16ec630400d806e0b9c06f87951ce600343e98e7b03ca0c0c7c7403b9e5e3d941c0872b1ec608dc3968f5f002a370c06b80370b223324002827900763ab4025814501be022c0478ef70d4a052c0ac81848297164417383030412394a01dc381000a1c8400a872d0e561c54664803b070200147978f63046e370c01b859102b21ecc792804d02ae394c0cd814b2cbe037c0468e1682af055c664885a827b111c477413b80020182075c2eb00c102be09e840b224a02bc09d84d10a163e7c2b1843d24820d8202ac6fd07464cfa011c5cf0ba20fcc10285ae801700040059246803b41740b49208801722b43c7969a800303ac0118055001600041cb8a51003903ae011800b072e156c2aa8a7c81630a3c2f2402380aa008c217800102e2492402a800b1b0200040058055004610bc0b880eb03c205dc09980b10f823a1a058c28f030e3e041d980b082e307843a6870306ce4a1493592711ad6290c21b842d0a4e23140bd89b681d7000402a86b88047008c005800100b2000401180550e9a03ac131924902ee18fc15f921f11b103ae000802305aa0154acf402382e20154000825d02ea06a499790a30392055407582bf0d1e417cabc81892b3e008c0d08fbc835318fc000867d04ba05c43a681a90e5208cc31082f703c62362119c17103521c7c389872d000209740ba805500161d341cb905f02f608ccacf86c71b36267427e90bb08a108ce1878000835300041f28055001606a414780088353000402a817107ca06a411980e7057e4d6c3a6863f0cfa09740c6819111b200c47d981e307da0bdc11f8f750766271c12742338cfa09743a6905f2b3e05ec35e86d105c24afc2b588a500660f3416041a9800201540b8825d02ea19f43a6928f05b64a0c82f91f10e0218fc46c814303d601b41f4812f111239640d441eb896a594a0d4c8c31e421f820b8c001001601540b881a904ba05d41f2839703d601540058397051e410c546822b8ab629f20f5c99d1b3506a616291991ed905d6163919082e318fc97180eb057e24dc96b88e320be104439c81892b3e178c46f91e880ab205c000805502e2002cae486fd0f3209748f28cb70322063c1478f7f126223fc325931911a6186c00393ca82e30154000800b02270f9414740bb9f2e0a0202ac0bb00024a24005839707ca015453e8a5f022605c487d819f02d2439412741718002044c08bd13f1c120d7c7514113a27e037699080ea80ab02ec00083e5001600041cb80550db2) (q (ReplayFast.packedGroup 6 0x40e3378102870b14f4008437f877e0042132c265002107e633781f883d707ac008437b87c200420bac1750021016602c801086e319bc2fe4107820e004202dc66f00b50d86310801086bf3994008412b8cde04aa1a3c347002103de33780f686a319bc99642a98552004217bc2f7002108e611c8010813b027400840638cde018a048c66f012105660ac8010869319bc1e042b98cde0ae21a2c66f157d0ce63378a0a85570aac0084337a2920042197c9ad00210cb6337856081cf039c008432ba4b60042193c66f0ae90c6e6528010862719bc3b9422384460042187c96f00210c2633789ce860b19bc62f43038cde0dc217fc66f24690bee337918285f330e400842f398660042178c6a900210bbe9a2801085db3ac400842eb8cde37a2171c66f20ad0b8633796b685b319bc9f742cd8cde32fa165c8c100210b261878010858f19bc878404380860042162c66f05e50b062018010857f23e400842ad90ae004214cc96100210a069ad801084eb23640084273ac4e0042136d5c7002109ae337852c84cf21d4008426190b20042126c8170021092e3378462849319bc9ae42458cde4cd2121c66f253d09066a08010847f1cf4008423d993a0042119c76b002108be35b8010844f177c00842218cde10ba10cc5e3002108263be8010840b1a3c00842018d1200420f2c6830021078e340801083c3198400841d38cbe00420e8c65b002106ee31f8010837317d400841a98cde12f20d0c66f0591062e15f801082c71a4c0084127896e004206ec4b500210356258801081a70b1400840078cd2161c1ce80dd227e4a7c33e813309be4c84003875f01a63e6c08b80d5083d045e0008c5281ab153c27940d3a6324cd400891e50b1a41ac9a480d30596241c315827304ea066c08a8117038603544f184a5001608b208bc41f13ca000488f409585c2025206ec75f227e137c1478117049a03741a841178b0e4a240b180dd022e049ca90806682c70ecc12680dd28d23cdc0d88e2e82273d2c91a8ffe81a727742a789da800f161c142800701a641cc990929f251219f4099876f11fe0dd408b40d3800e0a1494f92890cfa04cc99086fd0e9a4794835906100261af4069885b0335001e00882b3000d03e638f8502800f0a1406e800681a33b040b181b9036a01f471591f11e05001e14280070cf651a41264007a51243ec07c800711aa044c0cf4007a51243ec83985870ede0a143a6838302f605fc89b908d21625484042808303161144282936b000e178411092590b1e165431485630311001ea908285000e11f40c480d1051e0644508418ba512161ca90908d226e05fc87d907301f21a44ad7905b022606267ee824f1cfe271c1d88ff281f341cc37e87e30eee41cc3f1875f25120a143a686e703c226a407c8189039203946f781b71d2a062c764418981f21d3437381e113520b9c33d8fcb1d4e51a4afb83831d8a36c46dc85651d920a3c2b1818f089e18a44988e4308ea1cac396907f105e12aa07cc74d0dce07844d481b9036a06bc0c4867b1f9657dc1c18f331e6e0a3c2b1818f0c5224c472684750e5a03e479886af117a3cd20c4c1e103920394701818b1c5d058e76087b70372527202cd1e700b103ce35c83e481df03cc07740f782c603da09fc13f0635060e373821882ef1d2c1a441738a6601ba0acc26103c5009636e802482971d241f3411d80022aba087c2cd09f5014e3808052816f09148ce405fab9a1382008c05f0fbe0042055c43104d6494a008c05f049e004402f85531729004602f84650296043c02f824f023a00440058a6a80231c1c02f83170156043c00084cd0e961b9c2f888f70f3224ac4c3811102d2080458a82cb246e45ac8449209115a20245d8928d077a0044158923b03f611dc23480b68297017c0a58159154e05cc4eb8bba82e7017c3d58a6b208a28340b99289162905ce482810e82b3017c232414b80be2e542a9824e81770b8c38084cd123e060c184845e80bf043c0a586d90002070c3aa88ad0f1e153c08e805f1ea605641de82b102ba3c340c480bb049a2cba05dc14b021e000402f81c31ea605740ac854f0db21d54450908901760dec50e415d836e06d471c90a71db502ee0ac814b0386043c000805f1ea604742a786d90eaa22848448285208a55dc05d9237036a3b6a0acc10f0002017c030811d0db21d5445090890376005429d958b18ee05a491b92a106f60f2a02fc11d0296153c02f828f0cd2158c0ac88ff165d0566087814b0db200043aa88ad0f1e070c08e81590a9e2f041de82b10cd22284844837302ba571456c415d8e92043c18b9577120a068c44c8a7e80bf043c0008061023a1b643aa88a1211205640dd80150a8605740bb9045142a24141bd8a7702d2269402f817282ef111c33480cf03760dcc3a4810f00022a9c0708055246e454c0da815b08e62f420aec10f0db200043aa88a12112057455382d1003905760878001208a1eac82e816925420dec4ef411d821e000408e41598aa6052a0abc00124ed053e75083331751052e087814f02ba052c59c8157144e056400086fd20ca111c00a890515120504346805f250a05ce0ca84ac82bb055c0a7814b00a905665f0814b1672055c5138253021e00044004157821e053c000814b167249dc450908902ae41145718c19246e2f240b481ab0be2) (ReplayFast.packedGroup 6 0x38a40d482451cf2032c6de80c705660ed4aa885d30185031e7e68fc9199a0542046c6fd20ca0054223866900064dacb3193c1251601f40178dc08097001c01e85710096411437e90650e921334a8681e92c0e1c7c475404b8dfa419400a9045088e19a4001936b2af2598c66c9607069e05e41d98c53019227fc040807f23e500f63d580032b0d00d622386fd20ca1c740bb8729002a411499f80070cd21d24063850f0c52096c4de853b00de134c0f4818f06860ecc0c88141023626440b3842b25e615c401e808d1cd2057c068848d1b7a012c0d782b5006a31c41f88f4c818f1bf4832871d002a41143a4864b0c8a016c17f835d005e0b3417d80e9197a2b2c3ad405b8c8a111c37e90650e3a05dc00a9045267e19a424a849b08560b14876805b04f20f2c1238cbd018e0d3c7e3820a818f1d24a5b84f5026a545c0cd40af88aa107cb4a843a815b1bf43a4824d000e02b400080af00aa419499f810903860444394871d022e111c0bb85c727be336436884d3113e454c17f82c30aee185c08e80c7085646ec454803311a2539ca9c411798e240540a292450a86314c01790b082231bf4334824d015a02bc08480010386419422381110d761c7c3729663278214e466c8f5518e23d440ad8179031e3d0c0178f4d1ca204cc26e82bd1d55044637e8669049a001c05680af00aa4cfc08480010386419400a844702ee0294001898921d213ac836905d088241dc9ef87f902fe26fc7aa8f4d1d56045c0c7819103da0764749841d091a0a5c7288db1027d04261278109049a02b4057800700aa1bf499f88bf1566419400a844700021d248a982c32cf217245708d071696552407086bb054233646294109849a02b4057800700aa22fc55991fb1152234422387490b8e425c8a982c2815f09340568007015e2a8c5699099049d02be0568001049a001c3a48109294a02bc1d1854f15ae193c44f8ab1094a076c45d82c31152454c322843913a104262a78553158d02b6126800700aa093423587490a9e1404223889f22a60424235820f094a341c056410988d6154c27b41038206033a06ec0dd1e75040e5e38c43085103760d88e3281b718743138149092902a615983e280c7018c04ac2090376097404a81750e76036c851932f040a24dc380936b0a19025610481bb012a0bdc054946925b20d1c06d80bf032206341b0837b0636335c394872b1eea062412789c7076a3fca054c281025902561048095021206ec12e874d02ea036c164827503d60564acf8143025e01b204ac25d0e9a0bcc2b18e0880cb06ec3a6809d05ee0caa02dcfbb052e090a00fc00320da007a01ec57118a5007e00180070e92529400f8e090e92001c00194a5003e1c1c751965d0e3e044200fc0a9033e0424b004009a42a001601e910b0012001401e90731d42007c02d8375074d016e938839b051e15c40304009800a00f4839843d096612bc1f4800908de0f6a004d0731bfe0a4c0044005807a41cc02d871b0e4e10cc03284b307d2234c0028433074e0eac750874d070619b408894f704960692002c16508660194259806d08e20012032c03d00b60bac6ff405b807a48546ff805b007a41cc1d3822f0756098c24482f280b7074c01e8355066a419490a801f029e37fc1cd80c7053e139417c82f11c3a1cbc480403d807a1d343a483a70442037409383e8807b025401e805b0442001c90a87210fee0054081801300ca192c0514103802a1a94a7540978cd24ba413c90ed017e4fec171405b812a016c031c0070441016e0b0803d012a00541108669242a0e8c04b8013052e018c2448a87053e040c0b18bb300b60c0c12584828207004c07488d3095e028e1478ea2812f0e8c90a87150e420054352804f2226061405180972116109c20681e311a6135c25987f30205078e1108721002a1cac26b90ae82c748549fc825b029600a470e830300260e848344161807a025438a8721002a1cac11080070cd248540b093e10cd2018c2cb841a82c31674b50859f2602184c15c403d812a1cb4285848d091600f438a8721002a08840039215002619144964103851e069201ec1610e5a142c04a93db07fe1234a8684d10e5649f42758721044248546fe85790c46108c01e810306620dacac383e91bda04941a880cb1322201411b84dd2529040e08183e682c31cb4285848b090e0ffc2468715012a1cac93e8015062e088400392150746004c6208e1d27aa083418282ba81ab1da411040ad8586144410780510261025610480dd024e02541f483a6812b0974390871503c6080409380dd04ca058c06a88690c52112422280950d8e02b40b08013052a3822056c445089202541f48209134602b422182a9071d0d461109215000e1d2438a933f06a219ec0278fca86a31d2407a83510742227c18143e7a42a001c3a494a5161e142c2468c52828b10d40a243e188660516074814503510f3e22683cd8a9e0c621e5c247191d0a2e378828b17bd0f06150834111390efe113924c876757e424f417f899a58349d6401182fe06ec008905e873b0e1c04d88bf01990e663d580a0872f096417c4215a0ba05f44c740fb8e9a1bfc373811105aa1b1c33392ed29fa0f3c10a80fa87270964a7941dd841e0d5c0ee40078cde001a089c66f022504f63379320815719bc05540af8cde02ba008c13d0021)))) (q (q (ReplayFast.packedGroup 6 0x1fc82f80950275020e2aa855d019e033403f808316f6449c45988d7010a297a041ccbd0105021604187ab0ab62dba041c0830aaa2aca041c0cd00fe038c26d405b84b206ec0c5827b03ee487c0ba899d00b6087c1d3827280b71b9c16082330432234c02d407d8ed201f4014408184420a1415983ab069a04f47b2407f8aaa109203ec555011d01ee0bd826912e101de3a4866b0e69017621a8c8e80b71cdc1438f7a8097189412f825b128100d6138830a801f45b40074021862e0022007c24d0e9612843348447275e4f6401a8705266e486468384070006003cb318acd2c0e00842728191002a497c03e831f04f1003e1268007094219a49ec80350082012c382805d0ae2111c9d786bb1a0e000c05285c72432005492f84d5097e101c3a589bd0536003c02d8055050a0e743a28077020601ec28f845508d61b7c087407b8db200c203bc4a501d9017622393af0d761c141268d07000602942db9219002a562c26a86d1080e19a49ec80070e960c344de94dd04de0a6c0b9805b00f60152025c447243214cc00a868d049a001c90c866927b21c1468385330ae2000c22393af295a101c00a804b1eea1aec05285b7266e13943688e7f296e063409b87b700ba0ed40d78ecc80bb232c07f8ab2809705f40c389130ae239fa01ac0350d76012a01ac05d094219a49ec9663006a1ad435e933f20ca139403b807d99b2598c12680070e96128461e8571013206bc03e8edd0ce61eda03ec24d226e4114046407789422b3412680070cd24f64b31819119b21ad499f84e51b62419435e8447275e52b40c78db70ed21d2c29484eb0e3e4b54a9083c104fa30f41e382290ae231c42af8853233e1afc984804d1f4d00d656684a10cd24f64b31819102f2581c03b86c5267e139401a89b903aa09e201ac05d00ee1b14250824d000e111c9d78003014a52fc01a8d7a80ef1d2c5b2405d8dfa093400384a10cd24f64373804b159a598c0c784472c0e1b4c9d794ad0e964cfc83280210ff20ff40018015014a2a1c185858f0795012e250824d088e4ebc36184cd09a6000ca5f80a48083093c252832480634244004402b8a560f3a014c22100c1004e1ef84568013093405686690012515c2e3802b006a001c33483a1005214fc0188013083e1154057865305661f7416786310bf20a0c6438424802718bc06080128063026c52787eb087500a601a802b0b8e0e8400381c300520004018809b1cfa1272018c62f0cd203042a789db0db64d9c450908906ee0944301814b07762802014c1c3006a00ac1d080290a9e0062014c035000e009e2a7848e80330cb427987590545004e4ee8a1b02de1b6c9064009815a00ac01a80130dfa41940038669004e184c32580090d7a1c8438f834f051e437400c802921da429c3d2831c8053127c24d842701de06a200cc889046a2e6cb00965f0032126a004d0450dfa4cfc003874900120ccc08d873709fa000a004c0270c8a192c37e9065267e001c334874900121cdc1a780030a4a0434ada82dd05be0a3c08c960117361e949ba8e7680130da4004803d2309009e37e9065267e001c334874900520104013804b0e6e24b41fc836906d600c4004803d1726334a025c6bd0e420d3c147892921ba067c0aa8b9a804f010401480270cd21d242878c9f0dfa4194003843d198e02fc02586bd0e421b941a7807725c6226a025c6fd267e19a43a48737125a0fe44e280b713a62c5c04940418cd21d2428790450dfa419499f80070006149438f810d125a2e6c499828f0ac6331c0d1811b131d00a682286fd20ca001c3348749027a1474014871f021a007c496828f08260102014d0450e9219a428e813d067e143c64f86fd000e012c12280f5017e0fa439b889b0051012e00390c9046a0614020c6690936158c1f7403d809e222c018c005064d00a6abc834e80271bf499f802b0662004c5a58211042e1b940fe90450cd2009c1a482c7054e03d42c240278cd209e404b92e921da126a009c6fd267e0d0419d9065005600d43a4803d0d8e1c7c286904504764cfc1a083310676001c0138029002638740e5804100fe47c43ad4029a08a19a497181cb00622d2401493730392020474e4029810a103486494ed005d004e00990ed025609e2013d33f06820cc419d86690052009c0e58041010e020c971875b0b420494876819a807b1bf499f834106620cec8229065000e19a43a486bb26d6000c08684ff007a00a422481cb093e12541d992e307c23a8a01ec4d1099e1d2437e933f06761aec27f852506820cc43348185131e2e6c85d89bd051e119c4ce94ed01ca066a015c7490dce0d9c01595871696000c0de926b208a08ea015c02b294a32f41d0803d0476125a01ec02b294a0e8436984d1099e32f4169803d0c2610f4224891d03ea091c17080c9061100f6369802b06ce1bf4169834f0a0a52941d08669093e125406d843502960922015c2d30da60d9c01a86e70cd21bf43a4904500560d3c56587a70bd601f494d84d723aa127a015d0450da619a410e803d09ae53bc015849f20d2125201ec367125d00d637e933f20ca00548228447000e19a401a803d0ae2012c86e8341067a327c04684eb099a417422093df19ba0e343919607076652b46da871f07fe09f406181e72bee02646de8c711eba01746f586731f85030e334849b01ba) (q (ReplayFast.packedGroup 6 0x4c4423092570a9100ee1b2916e8073088400c8025089a070c1f18301056604f41a6402582e2004a00dc019002608840b8801a803311340098019003657742a780448033006432183ce803311340e1808107c608841d38d77113d004e01d8009004a013c16880190c5e000400986db262e532446b835722724834a6988a70fde202c0e681bf0382069c128860304aa1fb41dc803906424a1c48482b1056a013437c81df2646081c87f8f470f9200c4251878880270004317800905a2018c01887570d36228484490eb06f2180c3048013049e3fc453e8c19003a29ca009c0010c5e1d5c456878f11561e3445488551056070c2528c991d1256f42b4867508b6115c1ad82b70b8e108c1ea806920a623f400988f280c700243a48053000218bc168806314ce482c0b7889f13b5018e36c88871fe1006601d804f004a006c00c845500a6153c151405380120c5c45f8054803300241ab8391244e15f420f81c31d120c1c00c880d0a86580c3f88357244e4a5c274404f80760094027801b009e10ec0278749113e002418b83a3294a01462a984c6809f00243a48001009e00c40288a490db25a3c456878f149e070cb2b857280a3000436d93172ca20d5c45388ad01361fb43c782592b19013e0008009089e0e1c32982b32ca2379c26c403b804a00ea023c25110f900960038025007b00040144025800e073c003803d251e0b6c03d95fd004a005c36781f903e611442ab403d87ca001c3af82a5087e0d5c0188045002e1acc3ba8388805f02fc32586e707ba27f44e540218a8640aa00fc64b017e1b9c44093d707ba1024a4a401b800a006c00f8021006212940178221038640fc17f8f7c805f0f4428b81ce804b1b9c06f4021803e00c400d84a5000a0884010874b099a009417f905d20da0f4c0c783a7044a00ea012d025074e1eac0174021800a0f3400d401f803600141e6801f27be3fb200fc01b000a007c01080250f5600ee110802f816a0182012c1cf0a46149438085150062129418c80250a2649b40e7851500620c6401285130dca0a3c15280b105c641046ca872d10b63a32010c021000a0882010c005003e073c00d85230a4a145401884a501fa018405a82e7005e1cbc469924d019602e428995b500420f7c41c8f711bc240e403c81c50baa426a017cf6d06260aec1d68e4e8043234428990970b8e49f42a4401f800a106200dc44d000b008400f846b000a10a4094801b001e000c3a48669088e038402a907328ae0054017803d09de00ea01ec669049e111c007874900624ebca568ee707be470c28f403b85fe454c12780310a3e056c1ef8623091a3b92017ceeb1d9e0bfc2bc8eb5052e0ed4763401f8036003c0028749003e111c01782ff027219a402a80310aa604148e1818102b601441ef83d90c46100406281a8803f1bf400d800f000a1d240188587074642e4832844727b2002400a80e10c2e0a84a568553020a470c0c083df1de1006e002801b09c2154c118401b800a15642a78428800b0014a5280210745001601d87070e9200c400d866b225252940299045008e013c373828f00c600f417f802f003e42b44d4848d000a38d201ec6e71fea1cac1b683f9007a39dc14840638e9200c431884a50082114c00484e1098615bc32786f921de181412886dd10f2147a027c03b208a011c894866b0062006c031804f094a14d427091730081018e38382ff005e018c856828f003d013e02394a522521c1c3a480671aa21c8485183f90146013c73b4067851e3fd2031c2ff005e0c0c246811f06f9011e8948707001e41749ef801502fe10140f685711fc6123406e403b80121c1c2758031062e0d5c01d845508761b9c023845d09c1011e1ab8455049e0b4426584c906b60d64318816f2b622134428885522d648dc44983af04a2180c9c086790cee147c25495931b5900ee1ab8317038600ec0238031094a044c1d185b90202341c12c829d00a20674322887c808f133418b87070842011a01dc357062e0d542a782a3125e00ec8ed923b295a247a01dc28f08ca070c01884a50e0e06cc02884850076335c466403b85fe0d14033403180c600c423c8749084a01f4067870700120c5c04280cd00fe08b4335803b0106077201dc031084a0214066806308f2002401d807d019e3a244059067246e05a482e8530810b018c0188479000e093201dc03100c611e403e80cf007603340038209225100ee018806308f201f40678707084a1d241b9803b00fe08b43358083873e056c3fc81ed0a9e084a03fc3730062018c23c8009062e01f40678285160501f60188553084900c6018807f00fa03340008029002101fe018806316ee00c4031858880fb01f4067803100c601fa03ec03100c601f45bb83250db200c4031906d003a41740c782d1059e2aec9428a6280ff154c5c04031800200c410480608063002418b8007019a00c41d1807d00fe05a41a58cb3140101fe00380cd00120b44317800101c6482a018c007019a00c403ed099064900c60718007019a0024168862f000249bc905880b02d231b403e807f003a598c06784bf006101fe5b7969b14b901f6000806102d200040378b6f051e070c0ae8f5280df111c00a8c7700dd018e03e80830ed201fc032806301cd01960c5874d04ce4ba4947825d02ea0aac03282cb055101fe3b4808300fa) (ReplayFast.packedGroup 6 0x8e2012c20305a219641299127274e22dc45a90e10fe20a22011c003004300840048d808043002412780210056008c00280090db214fc115855b1652255416786b115a60a2c30340238db200142ad8b2909b62b4c02f804b22560d941b1817517be0b0403640218012093c2268be52132001459e401f8006093420c40198006004e1308004801f0e9c004c0030499001e37f8d3904650016001824d000a000c164800320d6567c04a8064800b097400181750cfa06ec3a6805905b64a3c94483e520d6027404a8375000e00149978009133a06e4069835e80133fdc7044005800605d40028d80800f000c0dd825d02ea0b6c8358095047a0fa2002c739057e04bc8714003800a00040018769005100160018005000e002445a88b30fe2419c007874b002615c400f80310c960084220889f003213b44b184988043002445c878f1166419c45b90e105ca14242e18377008e112a00fc00700061da400983a7000a007c21d845514e211aa00fc0030ed2088422781c3094a3d9417f902480334a5c53884c68027003c0018007001222d43f880052bfa155422a846b252e02ec2144007800a000c3a08317000e13ac00c8013003e22dc45a88b310da215483380210546123c28d851908ca1b841c88377100647742ff860904aa095c279816b2276121415784c50f0a20843eb80232c5e528c3cb40218006006400287690ae200a200fd1270aaa32f4229401985b657f4007c52b0005001e20b8002800b001416980030ed2001c007836723b6088419c400f85a6000c3b48367125e0084938897502e20ea2003c00500061da4003822106c601840a38d770112060c0d0837101e22e9a003c005000e45f49424007800a001c1b282d306c64c4c1b3926b191631dc49791db015601cc06b805d058a4532003c0050dce000c3b483670121001637380030ed2002445b88b511a2001c2e3924d000a17240078019003e144408585450ab607bc0ef848507b21d2c3808b6901221db416b836d09c60852010c0d50005007e00180070b8e49f420b4019803e001c2e3924d0031007e00380050b92171c00191e7003e156c242401f80061da491083ab01f6479200cc53724fa014421d400f801e004e2ad8002801f003c001876901e6001c00285c90b8e002445a8501091e119424281ef24fa08c2007c0030ed203cc1d3800e800b001c2e3924d00061da4002803101e60e9c2ad81b3001f088401040058006001c2e3924d05861bd400488b320ce22d43f888b710aa438437386510ed2156c0d991e7074e054c168800f035a004c158839303fe456419180050301004eb18851e801f0b4437a83b7078a0c440a681ff2559001e0018009116e215400382b10566003c009868503f65844018827925d23474318946907f5004e0d695c500624e0c28f400f8006002445b88d110aa001c00782b3056222cc83387690c5a58bc2508013006248cc07990852b8a094404d84f302de0c52009c003001222dc42a88d12706425c127400f856204c413595c52c2200c484b82c28013530c2aa846a800f000c328876912ba17e42ff86310c5a12840188685246603cc0a982c3036605bc843400586aa0242001c01900120c5c0038003000a0e741428054800b00140018019000e003c00f824f165249dc45088ad10921e3c009803107ea55c4b2b40138032000c003801300120014007801f049e19a493b88ad0f1e1bf418b87490dce192c44f892d01360e8c78581ab2cad007e00381c3117622b43c796572b7a026c1c382b104b24214018400f800600640038027087500160018019000e000421d80270032001c00080530009000e00c800700060004002800f00260064003892f18ee002418b807100ee0152007c01306da0d5400c80070006000400286fd00120c5c32580bf0d0a0f7400783a304361bac13b8015003e0acc60584530a9e121200fc1ad09e611ec27886dd09861be4302400f8e9219ac01295c48007006400482d1062e001c3a48013000601841aa872b0e5a00541b6938909c6003c002802f101a202c3f89067250248dc0b7801e805f0ee474482b12b8a107a00fc6fd0e9208c4279801f0cd6009696b802e801f0d54004862f001e0b4491b920b21121b644048e89049d003e0b481b5036e12b44458df28007004c37380190dfa000c39b806100120c5c3a4800f013e1f9c87d90c70da2187c9d582d8801f004c37380190dfa000c39b8013125e171c00c8009000e1d2463b80250cd6096443c89cb0a5e00c4002869b117622a44508855211243ac3018675094a003c0208c4317b9009618b92030746179a001c013003201840048317000e1d24001872901f2148c29280250072001405e831707464cdc478403980260064004831700721b64127854f0c8100e600980190c5e002416894d324de482c128880b02d20ef42f882b1210a0a3c1e182ff1d71009600c800300120b440e1824f004a1b640d59208804b004c00c8009062e001c00280bd1605006601e801880372cf42a98b268033006400982210dce11342528031004a006c8b7868501ed0096110834d2b8a02a200dc221089a070c00c84a50062128400d80811eca0f8c14b91148037088422681c319b600642528031004a227c18040198026088422681c30032006c01280392b8a00ec7bc8f6519b6012414684811f06))) (q (ReplayFast.packedGroup 5 0x1ac10181c706b60d647338fad1b96172c06c8e72802b02fc059803107be009c016828f032e005401a8380805b000c05f81bb1ae240742499503271e56d4ae083d7070a0dfcabc82fd04f5009e00181210332064c01990031ae240743e183c90709008e0018011037607c416b83dd005a31dc90f890d03321cb40308a34800f000c02c804b0036001437381bb004600e4020800729ba075c01690c10246086402b830e800f000c00d804f008e01240038223004d0106001826d05320a0401885c7014e2522013d23f0075008e001801b000a08bc025803d0dce01640248023004e1b1436882d711ee099c023804f1a72001c01d82031f5e3eac2a19074804f000c02c80230dba006c02482d10e8a1b9c2b68b6900821bec3d68115218e0dbc013400585aa57f4002401b803657fc00f801b0f5615c4001801b088e1d2c133800c803700e42a780108013002400d406d8012408a02dc00900b501ae004808a80d300240504067801205b2022c0090089005e004801680cb002405a406380120cba030c0090aa1017e004852080bb002407e40598012144a02ac009164d014e0048a1880a3002453d404f80120e92026c00915a1012e00481ce8093002421f404780120f8a020c00907a100f6004838a807700241c4403980120c6201bc009054900be0048a6e8057002458c402580122e62011c3d507be430c018402180060e5a008c00300420e5c004802f005600940118003006e00e400887c48073002417a8c00806f002401780250002008c01b875f167a094c01c8bfb0dae18cc01d94d315cd00ee001802900122fec31994c9151900e6004800303a20efc03a8a8d00621b6c16786372a8900de00186590072074400081bb0ebe00ec59a83bf044e01d4527895515460e5401b403b8dae18cc90886f31a0e2c7201cc1d10002182c31b8031218601d49ed82ac805f002401580250002008c0018a2b144a00bc04d803913ba0efc0308a2312a60e644f24039801228ac6bc835313ca32f4509402f8ebe008a015c0090046000c015802f0022026a017c00900560094515878314461bc432a80030fca0bbc4ee402b80460094000802b001b0024af693df20da41741d480eb03223e6c006402b8012008c00180110012195c2b785a3004a00041d4802b179a2cf419486f715ce093c2608ed7151a3234a45402b8de24414459878b02ae093a012c023004a1d7c21d40258012113420f86590046000c129802b08d60b4489993a7004a22dc45a845321c21fc411981ff051100ae004824f06e6113400180290a7e115427c806b08521bc4683845280531eac08340278376074c120823d057e) (q (ReplayFast.packedGroup 4 0x4b241cb8052801b00440078003072e0014000800c801700140058025003200ac00a806d005e0b3c00e8012802b000c00480110052003a005c5530021002600880150012154c0124009800600440e18015000a0004003855324ee013445088ad0a9e002c844878f008a01441de91e70562002491b81bb02d2220403740158022003c00280010022070c9ef95ed00cd001e09d80070009004e008800f8a9e0112003c555002100160018005000e089c0e8801b0eba1dd40c582ec800f000c002801b0076001c1778013008d001e001801b000a010c850823f000e07840c5831b05d20cdc880800e8027018c01b801b00920d5c01e80650ff9001e12e8259008e001c01b8003007a001400d804900961b8402181df06ae00fa003c00305de001600180130036001401b803d00ca00440248357000e59fc1bb4007800a00f400b82530042011a002c00300360014003805b003d001e001800700b2012c36e801b0092001401e82d10e8a011c0278023002a00b41588e01004e08cc01d806b04061d941d88faf032a3c92016c003008e06ec02c856d0036012413c827f26fe1894119803b00be080c7ce8fa5075e4c0c7d084bf05fa30b2013c00300b2006c002804b000e013c0118015007a011c12982e70092017415881e51c02081403094fd0076) (ReplayFast.packedGroup 1 0x88555000e002400680690022154c004800b001a004c02880012bfe0152000c003000a000493b88a12112)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35641 : (runProg 6 (evenMask 217) (s35641,get4 s35641 0) p35641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z358 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h46 h47 h64 h78 h86 h94 h96 h103 h106 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u39 := (R u103 Z1977 103)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35641 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,(R (R Z7736 u31 31) u94 94),(R u1 Z4 1)⟩,⟨Z926,Z5250,Z926,Z926⟩,⟨(R u103 Z1797 103),(R Z5846 u112 112),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u53 Z2726 53),Z6917,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3826,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R u86 Z1127 86) u94 94),Z5395,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z1974,Z6178,Z1974,Z1974⟩,⟨Z2893,(R (R Z7136 u64 64) u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z415 65),Z4294,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1322,Z5526,Z1322,Z1322⟩,⟨Z2224,(R Z6412 u94 94),Z2224,Z2224⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7306 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z644,(R Z4588 u106 106),Z644,Z644⟩,⟨Z1485,(R Z5692 u112 112),Z1485,Z1485⟩,⟨Z2573,Z6622,Z2573,Z2573⟩,⟨(R (R Z3314 u96 96) u112 112),(R (R Z7485 u46 46) u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3644,(R (R Z7781 u31 31) u64 64),(R u65 Z25 65)⟩,⟨Z968,Z5291,Z968,Z968⟩,⟨(R u4 Z1837 4),Z5970,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2748 117),(R Z6942 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3873,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1172,Z5423,Z1172,Z1172⟩,⟨Z2030,Z6238,Z2030,Z2030⟩,⟨(R u57 Z2914 57),Z7186,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4350,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1362 u31 31),Z5554,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R Z2268 u60 60),Z6462,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3091 124),Z7412,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4656 u112 112),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1597,(R Z5764 u106 106),Z1597,Z1597⟩,⟨Z2611,(R Z6686 u64 64),Z2611,Z2611⟩,⟨Z3375,(R Z7579 u31 31),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3727,(R (R Z7839 u46 46) u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1006 68),Z5321,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1905 117),Z6034,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2784 117),Z7038,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z281,Z4190,Z281,Z281⟩,⟨Z1215,(R Z5469 u106 106),Z1215,Z1215⟩,⟨(R u57 Z2086 57),Z6306,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2936 121),(R Z7228 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4402,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1384,Z5575,Z1384,Z1384⟩,⟨(R Z2347 u111 111),(R Z6532 u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7438,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4692,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5792,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2662,(R Z6783 u94 94),Z2662,Z2662⟩,⟨Z3430,(R (R Z7643 u31 31) u94 94),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3778,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1062 117),Z5361,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1951,Z6118,Z1951,Z1951⟩,⟨(R u117 Z2836 117),Z7084,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z358,Z4250,Z358,Z358⟩,⟨(R u121 Z1279 121),(R Z5489 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2157 u46 46),Z6358,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2956 57),(R Z7259 u31 31),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4490,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1418 u60 60),Z5672,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u47 Z2459 47),(R Z6562 u94 94),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨(R Z3206 u94 94),(R (R Z7457 u31 31) u46 46),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z873,Z5206,Z873,Z873⟩,⟨Z1734,(R Z5819 u112 112),Z1734,Z1734⟩,⟨(R u124 Z2694 124),(R Z6862 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3539,(R (R Z7688 u31 31) u94 94),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3614,(R (R Z7744 u46 46) u94 94),(R u1 Z11 1)⟩,⟨Z941,(R Z5269 u106 106),Z941,Z941⟩,⟨Z1805,Z5855,Z1805,Z1805⟩,⟨(R u53 Z2735 53),Z6925,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3830,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1151 u31 31),(R Z5399 u112 112),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u103 Z2007 103),(R Z6193 u94 94),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2899,Z7147,Z2899,Z2899⟩⟩,⟨⟨(R u65 Z424 65),Z4306,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1334,Z5531,Z1334,Z1334⟩,⟨(R Z2236 u111 111),Z6426,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z3038 121),(R Z7352 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4608,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1496 u94 94),Z5701,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2582,Z6634,Z2582,Z2582⟩,⟨Z3323,(R Z7511 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3671,(R (R Z7790 u31 31) u64 64),(R u65 Z29 65)⟩,⟨(R u4 Z976 4),(R Z5296 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1853 68),Z5986,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2752 117),(R Z6961 u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3877,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1178,Z5429,Z1178,Z1178⟩,⟨Z2046,(R Z6254 u94 94),Z2046,Z2046⟩,⟨(R u57 Z2920 57),Z7191,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4364,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1367 u31 31),(R Z5559 u112 112),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2295,Z6486,Z2295,Z2295⟩,⟨(R u124 Z3095 124),(R Z7422 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4666 u112 112),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5769 u106 106) u112 112),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2623,(R (R Z6700 u46 46) u64 64),Z2623,Z2623⟩,⟨Z3382,(R Z7595 u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3733,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5330 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6050,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7048,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R Z328 u79 79),Z4200,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1233 u96 96),Z5475,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u57 Z2100 57),(R Z6316 u31 31),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2940 121),(R Z7234 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4414,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1388,Z5580,Z1388,Z1388⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6537 u94 94),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7443 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z4707,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u65 Z1692 65),(R Z5798 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2667,(R Z6805 u64 64),Z2667,Z2667⟩,⟨Z3483,(R Z7647 u94 94),Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3786,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),(R Z5376 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1961,(R Z6130 u94 94),Z1961,Z1961⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7107,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4258,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1294,Z5495,Z1294,Z1294⟩,⟨(R Z2162 u46 46),Z6370,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2977 121),(R Z7274 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z599,Z4510,Z599,Z599⟩,⟨(R u124 Z1429 124),Z5676,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6568 u64 64) u94 94),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3211,Z7462,Z3211,Z3211⟩⟩,⟨⟨Z888,Z5223,Z888,Z888⟩,⟨Z1761,Z5826,Z1761,Z1761⟩,⟨(R u124 Z2700 124),Z6901,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3550,(R (R Z7696 u64 64) u94 94),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,(R (R Z7755 u46 46) u94 94),(R u1 Z15 1)⟩,⟨Z952,(R Z5276 u106 106),Z952,Z952⟩,⟨(R u4 Z1822 4),Z5862,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2739 117),Z6934,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3837,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1160,Z5407,Z1160,Z1160⟩,⟨(R u103 Z2016 103),Z6206,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2904,(R Z7172 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z431 65),Z4314,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1338,(R Z5545 u106 106),Z1338,Z1338⟩,⟨(R Z2240 u111 111),(R Z6446 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u124 Z3083 124),(R (R Z7369 u31 31) u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4622 u112 112),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 Z1501 32),(R Z5753 u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2600,Z6654,Z2600,Z2600⟩,⟨Z3341,(R Z7525 u94 94),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3691,(R Z7802 u64 64),(R u65 Z33 65)⟩,⟨(R u4 Z984 4),Z5302,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1860 68),Z5998,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2756 53),(R Z6981 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u86 Z257 86),Z3881,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨Z1182,Z5446,Z1182,Z1182⟩,⟨(R u103 Z2059 103),Z6270,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u57 Z2928 57),Z7195,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z535,(R Z4382 u106 106),Z535,Z535⟩,⟨Z1372,Z5564,Z1372,Z1372⟩,⟨Z2326,(R Z6494 u94 94),Z2326,Z2326⟩,⟨(R u124 Z3099 124),Z7426,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R Z4671 u112 112),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u32 Z1618 32),(R Z5775 u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2646,Z6725,Z2646,Z2646⟩,⟨Z3413,(R (R Z7604 u31 31) u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3741,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,Z5334,Z1023,Z1023⟩,⟨Z1925,Z6074,Z1925,Z1925⟩,⟨(R u53 Z2808 53),(R Z7072 u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4220,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1248 57),Z5480,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2125 121),Z6326,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2944 121),(R Z7244 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4419,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1392,(R Z5663 u106 106),Z1392,Z1392⟩,⟨(R u47 Z2407 47),(R Z6544 u94 94),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7448 u94 94),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4720,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),Z5803,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2673,Z6823,Z2673,Z2673⟩,⟨Z3493,(R Z7654 u31 31),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3794,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1114 86),Z5382,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1965,Z6146,Z1965,Z1965⟩,⟨Z2865,(R Z7118 u94 94),Z2865,Z2865⟩⟩,⟨⟨(R u68 Z377 68),(R Z4274 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1302,Z5502,Z1302,Z1302⟩,⟨(R u47 Z2195 47),(R Z6386 u46 46),(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨(R u57 Z3010 57),Z7295,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z618,(R (R Z4562 u106 106) u112 112),Z618,Z618⟩,⟨(R Z1441 u96 96),Z5681,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6588 u31 31) u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R Z3258 u111 111),(R Z7467 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u86 Z895 86),(R Z5228 u112 112),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1765,Z5833,Z1765,Z1765⟩,⟨(R u124 Z2707 124),Z6906,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3575,Z7706,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R (R Z7764 u46 46) u94 94),(R u65 Z20 65)⟩,⟨Z961,Z5284,Z961,Z961⟩,⟨(R u4 Z1831 4),Z5954,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2743 117),Z6938,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3854,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1164,Z5414,Z1164,Z1164⟩,⟨(R u103 Z2026 103),Z6226,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2908,(R Z7179 u31 31),Z2908,Z2908⟩⟩,⟨⟨(R Z461 u14 14),Z4334,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1344,(R Z5550 u106 106),Z1344,Z1344⟩,⟨Z2264,(R Z6454 u94 94),Z2264,Z2264⟩,⟨(R u124 Z3087 124),(R Z7402 u31 31),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u78 Z696 78),Z4643,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1525 u14 14) u22 22),(R Z5760 u106 106),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2606,(R Z6670 u64 64),Z2606,Z2606⟩,⟨Z3355,Z7567,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3712,(R Z7817 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z990 4),Z5312,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1871,(R Z6014 u46 46),Z1871,Z1871⟩,⟨(R u117 Z2780 117),(R (R Z6997 u46 46) u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3886,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R Z1205 u22 22),Z5452,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2068,(R Z6290 u64 64),Z2068,Z2068⟩,⟨(R u121 Z2932 121),Z7200,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4395 u112 112),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1377,(R Z5568 u112 112),Z1377,Z1377⟩,⟨(R Z2342 u111 111),Z6514,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u124 Z3103 124),(R Z7433 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),Z4686,(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z5784 u106 106),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2658,Z6752,Z2658,Z2658⟩,⟨Z3420,(R Z7634 u31 31),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3762,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5353 u106 106),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R Z1946 u46 46),(R Z6098 u64 64),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2821 53),Z7077,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4236,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1271 121),Z5484,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2140,(R Z6346 u64 64),Z2140,Z2140⟩,⟨(R u57 Z2952 57),(R Z7252 u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4479,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1399 32),(R Z5667 u106 106),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u47 (R u15 Z2414 15) 47),(R Z6550 u94 94),(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨(R Z3183 u46 46),(R Z7453 u31 31),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u65 Z851 65),Z5194,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1720,Z5812,Z1720,Z1720⟩,⟨(R Z2690 u60 60),(R (R Z6839 u31 31) u94 94),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3505,(R Z7663 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3800,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R u86 Z1123 86) u94 94),Z5388,(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z1970,(R Z6166 u64 64),Z1970,Z1970⟩,⟨(R Z2883 u64 64),(R Z7124 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4288 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1311,(R Z5522 u106 106),Z1311,Z1311⟩,⟨(R u47 Z2207 47),Z6402,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z3014 57),Z7300,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4582 u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1470 u31 31),(R Z5687 u112 112),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6602,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R u124 Z3291 124),(R Z7478 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u86 Z903 86),Z5233,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z1790 u39 39),(R Z5841 u112 112),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u53 Z2721 53),Z6912,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3589,(R (R Z7729 u46 46) u64 64),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3596,(R (R (R Z7737 u31 31) u46 46) u94 94),(R u1 Z8 1)⟩,⟨Z935,(R Z5251 u112 112),Z935,Z935⟩,⟨Z1799,(R Z5848 u112 112),Z1799,Z1799⟩,⟨(R u53 Z2729 53),Z6920,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3827,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R u86 Z1128 86) u94 94),Z5396,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z1975,Z6182,Z1975,Z1975⟩,⟨Z2894,(R Z7139 u31 31),Z2894,Z2894⟩⟩,⟨⟨(R u65 Z418 65),Z4296,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1328,Z5527,Z1328,Z1328⟩,⟨Z2225,(R Z6414 u31 31),Z2225,Z2225⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7333 u94 94),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨Z645,(R Z4594 u112 112),Z645,Z645⟩,⟨Z1487,Z5696,Z1487,Z1487⟩,⟨Z2576,(R Z6626 u64 64),Z2576,Z2576⟩,⟨Z3317,(R Z7488 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3645,(R (R Z7783 u31 31) u46 46),(R u65 Z26 65)⟩,⟨Z969,(R Z5292 u112 112),Z969,Z969⟩,⟨(R u4 Z1838 4),Z5974,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2749 117),Z6944,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3874,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1173,(R Z5424 u112 112),Z1173,Z1173⟩,⟨Z2042,Z6242,Z2042,Z2042⟩,⟨(R u57 Z2916 57),(R Z7187 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4352,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1363 u31 31),Z5555,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u124 Z2276 124),Z6470,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3092 124),(R Z7413 u94 94),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4658 u112 112),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5766 u106 106),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2613,(R Z6688 u64 64),Z2613,Z2613⟩,⟨Z3376,Z7586,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3729,(R (R Z7845 u46 46) u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),Z5323,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1907 117),Z6038,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2785 117),Z7041,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z304 u39 39),Z4194,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1218,(R Z5471 u106 106),Z1218,Z1218⟩,⟨(R u57 Z2089 57),(R Z6309 u94 94),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2937 121),(R Z7229 u31 31),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4404,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1385,Z5576,Z1385,Z1385⟩,⟨(R u78 Z2383 78),(R (R Z6533 u31 31) u94 94),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7439,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4702,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u1 Z1663 1),Z5794,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,(R Z6784 u31 31),Z2663,Z2663⟩,⟨Z3441,(R Z7644 u94 94),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3780,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1064 117),Z5362,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1954,Z6122,Z1954,Z1954⟩,⟨(R u117 Z2843 117),Z7089,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4252,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1280 121),(R Z5490 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2158 u46 46),(R Z6361 u94 94),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7264 u31 31) u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u68 Z590 68),Z4494,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1422,(R Z5673 u112 112),Z1422,Z1422⟩,⟨(R u47 Z2461 47),(R Z6564 u94 94),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨(R Z3207 u94 94),(R Z7459 u31 31),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z879,Z5210,Z879,Z879⟩,⟨Z1736,(R Z5821 u112 112),Z1736,Z1736⟩,⟨(R u124 Z2697 124),(R (R Z6880 u46 46) u64 64),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3540,(R Z7691 u94 94),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,(R (R Z7747 u64 64) u94 94),(R u1 Z12 1)⟩,⟨Z942,(R (R Z5270 u106 106) u112 112),Z942,Z942⟩,⟨(R u103 Z1808 103),Z5856,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2736 53),(R Z6928 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z175,Z3832,Z175,Z175⟩,⟨(R Z1153 u31 31),(R Z5401 u112 112),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u103 Z2009 103),(R Z6194 u94 94),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2900,(R Z7151 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u65 Z427 65),Z4308,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1335 u94 94),(R Z5542 u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2237 u111 111),Z6430,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z3039 121),(R (R Z7353 u31 31) u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4614,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1497 u94 94),Z5703,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2585,Z6646,Z2585,Z2585⟩,⟨Z3331,Z7514,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,(R (R (R Z7793 u31 31) u46 46) u64 64),(R u65 Z30 65)⟩,⟨(R u4 Z978 4),(R Z5297 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1854 68),(R Z5989 u94 94),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2753,(R Z6972 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R Z250 u14 14),Z3878,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1179,Z5430,Z1179,Z1179⟩,⟨(R Z2052 u39 39),(R Z6258 u31 31),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2921 57),(R Z7192 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z517,Z4366,Z517,Z517⟩,⟨Z1368,Z5560,Z1368,Z1368⟩,⟨(R u47 Z2308 47),(R Z6490 u64 64),(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨(R u124 Z3096 124),Z7423,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R Z4667 u112 112),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5770 u106 106) u112 112),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2634,(R Z6710 u64 64),Z2634,Z2634⟩,⟨Z3384,(R Z7597 u31 31),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3737,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),Z5331,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1914 117),(R Z6061 u94 94),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7068,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨Z334,Z4206,Z334,Z334⟩,⟨Z1235,Z5476,Z1235,Z1235⟩,⟨(R u57 Z2102 57),Z6318,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2941 121),(R Z7237 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4416,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1389,Z5582,Z1389,Z1389⟩,⟨(R u47 Z2402 47),(R Z6538 u94 94),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7444 u31 31) u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4708,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R Z5800 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2669,(R Z6809 u31 31),Z2669,Z2669⟩,⟨Z3488,(R (R Z7648 u46 46) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3787,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u86 Z1103 86),(R Z5378 u106 106),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1962,(R Z6134 u31 31),Z1962,Z1962⟩,⟨(R u117 Z2847 117),(R Z7108 u94 94),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4260,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1296,Z5497,Z1296,Z1296⟩,⟨Z2189,Z6374,Z2189,Z2189⟩,⟨(R u121 Z2979 121),Z7278,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z611 15),Z4512,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u124 Z1430 124),Z5678,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2507,(R Z6570 u31 31),Z2507,Z2507⟩,⟨(R (R Z3233 u31 31) u64 64),Z7463,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R Z890 u22 22),(R Z5225 u106 106),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R Z1762 u106 106),Z5827,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u124 Z2701 124),Z6902,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3563,(R Z7699 u31 31),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R (R Z7758 u64 64) u94 94),(R u1 Z16 1)⟩,⟨Z954,(R Z5278 u112 112),Z954,Z954⟩,⟨(R u4 Z1825 4),Z5868,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2740 117),Z6935,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3839,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1161,Z5410,Z1161,Z1161⟩,⟨(R u103 Z2022 103),Z6210,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2905,Z7173,Z2905,Z2905⟩⟩,⟨⟨Z436,Z4316,Z436,Z436⟩,⟨(R Z1339 u94 94),(R Z5546 u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2241 u111 111),(R Z6448 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 Z3084 124),Z7398,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4624 u112 112),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1504 32),(R (R Z5754 u106 106) u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2601,(R Z6658 u46 46),Z2601,Z2601⟩,⟨Z3351,(R Z7533 u31 31),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,(R Z7804 u46 46),(R u65 Z34 65)⟩,⟨(R u4 Z986 4),Z5305,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1862 68),Z6002,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2758 53),(R Z6982 u94 94),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3882,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u32 Z1191 32),(R Z5447 u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u103 Z2060 103),Z6274,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z2929 57),Z7196,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4386,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1373,Z5565,Z1373,Z1373⟩,⟨Z2328,(R Z6498 u31 31),Z2328,Z2328⟩,⟨(R u124 Z3100 124),Z7428,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4672 u112 112),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 Z1620 32),(R Z5778 u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2647,Z6734,Z2647,Z2647⟩,⟨Z3415,Z7606,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3753,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1038 53),Z5336,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1931,Z6078,Z1931,Z1931⟩,⟨(R u53 Z2810 53),(R Z7073 u31 31),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4226 u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1265 121),(R Z5481 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2126 121),Z6330,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2945 121),(R (R Z7248 u31 31) u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4474 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1393,(R Z5664 u106 106),Z1393,Z1393⟩,⟨(R u47 (R u15 Z2408 15) 47),(R Z6545 u94 94),(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨(R Z3180 u64 64),(R (R Z7449 u46 46) u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4730,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,Z5805,Z1706,Z1706⟩,⟨Z2678,(R Z6828 u64 64),Z2678,Z2678⟩,⟨Z3495,(R Z7655 u31 31),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3795,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1115 86),(R Z5383 u112 112),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1966,Z6150,Z1966,Z1966⟩,⟨Z2878,Z7120,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z378 68),(R Z4275 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1304,Z5504,Z1304,Z1304⟩,⟨(R u47 Z2196 47),Z6394,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z3011 57),Z7296,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z619,(R (R Z4564 u106 106) u112 112),Z619,Z619⟩,⟨Z1447,Z5682,Z1447,Z1447⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6594 u31 31),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3259,Z7472,Z3259,Z3259⟩⟩,⟨⟨(R u86 Z897 86),Z5229,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R Z1787 u39 39),Z5834,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u124 Z2709 124),(R Z6907 u94 94),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3577,(R Z7708 u46 46),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R (R (R Z7765 u46 46) u64 64) u94 94),(R u65 Z21 65)⟩,⟨Z964,(R Z5285 u112 112),Z964,Z964⟩,⟨(R u4 Z1833 4),Z5958,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2744 117),Z6939,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3861,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1165,Z5417,Z1165,Z1165⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z6230 u64 64),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2909,Z7181,Z2909,Z2909⟩⟩,⟨⟨(R Z462 u14 14),(R Z4342 u112 112),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1349,Z5551,Z1349,Z1349⟩,⟨(R Z2265 u60 60),(R Z6455 u94 94),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u124 Z3088 124),Z7405,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4646,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1590,(R (R Z5761 u106 106) u112 112),Z1590,Z1590⟩,⟨Z2607,(R Z6672 u64 64),Z2607,Z2607⟩,⟨Z3357,(R Z7568 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3713,(R (R Z7829 u46 46) u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z999 68),Z5315,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1879 53),Z6022,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2781 117),(R (R Z7000 u64 64) u94 94),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3959,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u86 Z1209 86),Z5453,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2072,Z6294,Z2072,Z2072⟩,⟨(R u121 Z2933 121),(R Z7201 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4396 u112 112),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1378,(R Z5570 u112 112),Z1378,Z1378⟩,⟨(R Z2344 u111 111),(R Z6518 u46 46),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u124 Z3104 124),(R Z7434 u94 94),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R (R u15 Z726 15) u31 31),Z4688,(R (R u15 Z726 15) u31 31),(R (R u15 Z726 15) u31 31)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z5785 u106 106),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2659,Z6757,Z2659,Z2659⟩,⟨Z3422,Z7637,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3763,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5354,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z1948 u46 46),(R Z6100 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2833 117),(R Z7078 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4238,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1274 121),Z5486,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2145,(R Z6348 u64 64),Z2145,Z2145⟩,⟨(R u57 Z2953 57),(R (R Z7253 u46 46) u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4480,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1400 32),(R Z5668 u106 106),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u47 (R u15 Z2417 15) 47),(R (R Z6553 u46 46) u94 94),(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,⟨Z3196,(R Z7454 u31 31),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z854 65),Z5200,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1723,Z5816,Z1723,Z1723⟩,⟨(R Z2691 u60 60),(R Z6842 u94 94),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3506,(R Z7674 u46 46),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3801,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R u86 Z1124 86) u94 94),Z5389,(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z1971,(R Z6168 u64 64),Z1971,Z1971⟩,⟨(R Z2884 u64 64),(R (R Z7128 u31 31) u94 94),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4290,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1313,Z5523,Z1313,Z1313⟩,⟨Z2217,Z6406,Z2217,Z2217⟩,⟨(R u57 Z3015 57),Z7301,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4585 u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1471 u31 31),(R Z5688 u112 112),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6606,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3292,(R Z7479 u46 46),Z3292,Z3292⟩⟩,⟨⟨(R u86 Z908 86),Z5234,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R Z1791 u39 39),(R Z5842 u112 112),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u53 Z2722 53),(R Z6913 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3591,(R (R Z7733 u31 31) u94 94),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3601,(R (R Z7739 u31 31) u94 94),(R u1 Z9 1)⟩,⟨Z938,Z5256,Z938,Z938⟩,⟨(R u103 Z1802 103),(R Z5849 u112 112),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2731 53),Z6921,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3828,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1129,(R Z5397 u112 112),Z1129,Z1129⟩,⟨Z1976,Z6186,Z1976,Z1976⟩,⟨Z2895,(R (R Z7144 u31 31) u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z421 65),Z4298,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1329,Z5528,Z1329,Z1329⟩,⟨Z2230,Z6418,Z2230,Z2230⟩,⟨(R u121 Z3036 121),(R Z7334 u31 31),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4602,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1490,Z5697,Z1490,Z1490⟩,⟨Z2579,(R Z6628 u64 64),Z2579,Z2579⟩,⟨Z3319,(R Z7492 u31 31),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3649,(R (R Z7786 u31 31) u64 64),(R u65 Z27 65)⟩,⟨Z970,(R Z5293 u112 112),Z970,Z970⟩,⟨(R u68 Z1848 68),Z5978,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2750 117),(R Z6945 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z225,Z3875,Z225,Z225⟩,⟨Z1176,Z5425,Z1176,Z1176⟩,⟨Z2044,Z6246,Z2044,Z2044⟩,⟨(R u57 Z2917 57),Z7189,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4354,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1364 u31 31),Z5557,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u124 Z2278 124),Z6474,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3093 124),(R Z7414 u31 31),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4660 u112 112),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R Z1601 u96 96),(R Z5767 u106 106),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2618,(R Z6694 u46 46),Z2618,Z2618⟩,⟨Z3378,(R (R Z7588 u31 31) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3730,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),Z5325,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6042,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7042,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u103 Z317 103),Z4196,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u86 Z1221 86),(R Z5472 u106 106),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u57 Z2091 57),(R Z6310 u94 94),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2938 121),Z7232,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4406,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1386,Z5577,Z1386,Z1386⟩,⟨(R u78 Z2384 78),(R (R Z6534 u31 31) u94 94),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7440 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u32 Z777 32),Z4704,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1680,Z5795,Z1680,Z1680⟩,⟨Z2665,Z6787,Z2665,Z2665⟩,⟨Z3460,(R Z7645 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3782,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1065 117),(R Z5374 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1957,Z6126,Z1957,Z1957⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7094 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4254,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1282,(R Z5492 u112 112),Z1282,Z1282⟩,⟨(R Z2159 u46 46),(R Z6362 u94 94),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7265,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z592 68),Z4498,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1423,Z5674,Z1423,Z1423⟩,⟨(R u47 Z2463 47),(R (R Z6565 u64 64) u94 94),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨(R Z3208 u94 94),(R (R Z7460 u31 31) u64 64),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R Z885 u22 22),(R Z5215 u112 112),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1744,(R Z5822 u112 112),Z1744,Z1744⟩,⟨Z2698,Z6884,Z2698,Z2698⟩,⟨Z3546,(R (R Z7693 u46 46) u94 94),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3616,(R Z7749 u94 94),(R u1 Z13 1)⟩,⟨Z945,(R Z5273 u106 106),Z945,Z945⟩,⟨Z1815,Z5858,Z1815,Z1815⟩,⟨(R u117 Z2737 117),(R Z6931 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3833,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1157,(R Z5402 u112 112),Z1157,Z1157⟩,⟨(R u103 Z2010 103),(R Z6198 u31 31),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2902,(R Z7159 u46 46),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z428 65),Z4310,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1336 u94 94),(R Z5543 u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2238 u111 111),(R Z6434 u46 46),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z3040 121),(R (R Z7358 u46 46) u94 94),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4618,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1498 u94 94),Z5704,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2598,(R Z6650 u64 64),Z2598,Z2598⟩,⟨Z3337,Z7516,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3677,(R (R Z7796 u31 31) u64 64),(R u65 Z31 65)⟩,⟨(R u4 Z980 4),Z5298,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1857 68),(R Z5990 u94 94),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2754 53),(R Z6973 u31 31),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3879,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨Z1180,(R Z5444 u106 106),Z1180,Z1180⟩,⟨(R Z2055 u39 39),(R Z6260 u31 31),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u57 Z2922 57),(R Z7193 u31 31),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z522,Z4368,Z522,Z522⟩,⟨Z1369,Z5561,Z1369,Z1369⟩,⟨(R u47 Z2310 47),(R Z6492 u64 64),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨(R u124 Z3097 124),(R Z7424 u94 94),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4668 u112 112),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1605 u79 79),(R (R Z5772 u106 106) u112 112),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2635,(R Z6712 u64 64),Z2635,Z2635⟩,⟨Z3393,(R Z7599 u31 31),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3738,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),Z5332,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1917 117),(R Z6066 u31 31),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2806,Z7070,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z335 4),(R Z4214 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1239 57),Z5477,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2121 121),Z6319,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2942 121),(R Z7238 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4417,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1390,Z5583,Z1390,Z1390⟩,⟨(R u47 Z2404 47),(R Z6541 u94 94),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7445 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u1 Z825 1),Z4714,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1698 65),(R Z5801 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2670,Z6818,Z2670,Z2670⟩,⟨Z3489,(R Z7650 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3789,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1105 86),(R Z5380 u106 106),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1963,Z6138,Z1963,Z1963⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7114 u46 46),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4266,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1299,Z5498,Z1299,Z1299⟩,⟨(R u47 Z2190 47),Z6378,(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨(R u121 Z2981 121),(R (R Z7289 u46 46) u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z613 15),(R Z4554 u106 106),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u124 Z1435 124),Z5679,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6578 u31 31),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3244,(R Z7464 u46 46),Z3244,Z3244⟩⟩,⟨⟨(R u86 Z891 86),Z5226,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R Z1763 u106 106),Z5830,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u124 Z2703 124),Z6904,(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3566,(R Z7703 u31 31),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3621,(R (R Z7759 u46 46) u94 94),(R u1 Z17 1)⟩,⟨Z956,Z5281,Z956,Z956⟩,⟨(R u4 Z1827 4),Z5871,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2741 117),(R Z6936 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3840,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1162,Z5411,Z1162,Z1162⟩,⟨(R (R u103 Z2024 103) u111 111),Z6214,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2906,Z7176,Z2906,Z2906⟩⟩,⟨⟨Z440,Z4322,Z440,Z440⟩,⟨(R Z1340 u94 94),(R Z5547 u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2242,Z6450,Z2242,Z2242⟩,⟨(R u124 Z3085 124),Z7400,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u78 Z691 78),Z4634,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1507,(R Z5757 u106 106),Z1507,Z1507⟩,⟨Z2602,(R Z6660 u46 46),Z2602,Z2602⟩,⟨Z3352,(R (R Z7538 u31 31) u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3707,Z7810,Z35⟩,⟨(R u4 Z987 4),Z5306,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1863 68),Z6006,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2759 53),(R Z6988 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3883,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u32 Z1200 32),Z5448,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u103 Z2062 103),(R Z6278 u46 46),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u121 Z2930 121),Z7197,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4393 u112 112),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1374,(R Z5566 u112 112),Z1374,Z1374⟩,⟨Z2330,Z6502,Z2330,Z2330⟩,⟨(R u124 Z3101 124),Z7429,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z4674,(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u32 Z1623 32),(R Z5781 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2648,(R Z6738 u94 94),Z2648,Z2648⟩,⟨Z3417,(R Z7611 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3756,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1041 53),Z5338,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1937,(R Z6086 u46 46),Z1937,Z1937⟩,⟨(R u53 Z2817 53),Z7074,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4230,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1268 121),Z5482,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2128 121),(R Z6334 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2946,(R Z7249 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z577 68),Z4477,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1394,(R (R Z5665 u106 106) u112 112),Z1394,Z1394⟩,⟨(R u47 (R u15 Z2411 15) 47),(R Z6546 u94 94),(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7451 u94 94),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4731,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,Z5806,Z1712,Z1712⟩,⟨Z2679,(R Z6829 u94 94),Z2679,Z2679⟩,⟨Z3498,(R (R Z7656 u31 31) u46 46),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3797,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1118 86),Z5384,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1967,(R Z6154 u46 46),Z1967,Z1967⟩,⟨(R Z2880 u64 64),Z7122,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4276 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1305,Z5505,Z1305,Z1305⟩,⟨Z2198,(R Z6398 u64 64),Z2198,Z2198⟩,⟨(R u57 Z3012 57),(R Z7297 u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z624 u14 14),(R Z4566 u106 106),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1464,Z5685,Z1464,Z1464⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6598 u31 31) u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R Z3260 u111 111),(R Z7475 u46 46),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z899,Z5230,Z899,Z899⟩,⟨(R Z1788 u39 39),Z5837,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 Z2710 124),Z6909,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3579,(R Z7719 u46 46),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R (R Z7772 u31 31) u46 46),(R u65 Z22 65)⟩,⟨Z966,Z5288,Z966,Z966⟩,⟨(R u4 Z1834 4),Z5962,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2745 117),Z6940,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3866,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1167,Z5419,Z1167,Z1167⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z6232 u64 64),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2910,Z7182,Z2910,Z2910⟩⟩,⟨⟨Z464,(R Z4344 u112 112),Z464,Z464⟩,⟨Z1350,(R Z5552 u112 112),Z1350,Z1350⟩,⟨(R Z2266 u60 60),(R Z6456 u94 94),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3089 124),Z7409,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u78 Z700 78),Z4648,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1592,(R Z5762 u106 106),Z1592,Z1592⟩,⟨Z2608,(R Z6674 u46 46),Z2608,Z2608⟩,⟨Z3359,(R Z7569 u31 31),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3725,(R Z7833 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5317 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6026 u64 64),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2782 117),(R (R Z7008 u31 31) u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u86 Z270 86),Z3967,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u86 Z1211 86),(R Z5465 u106 106),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R Z2082 u112 112),Z6298,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2934 121),Z7202,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z546,Z4398,Z546,Z546⟩,⟨Z1379,(R Z5571 u112 112),Z1379,Z1379⟩,⟨(R Z2345 u111 111),Z6526,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3105,(R Z7435 u31 31),Z3105,Z3105⟩⟩,⟨⟨Z758,Z4690,Z758,Z758⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z5788 u106 106),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2660,Z6781,Z2660,Z2660⟩,⟨Z3424,Z7641,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3775,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5355,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R Z1949 u46 46),Z6110,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2834 117),Z7080,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4246,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1276 121),Z5487,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2151,Z6350,Z2151,Z2151⟩,⟨(R u57 Z2954 57),(R Z7255 u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4486 u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1405 32),(R Z5670 u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u47 (R u15 Z2420 15) 47),(R (R Z6554 u46 46) u94 94),(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,⟨Z3198,(R Z7455 u31 31),Z3198,Z3198⟩⟩,⟨⟨Z859,(R Z5201 u112 112),Z859,Z859⟩,⟨Z1726,(R Z5817 u112 112),Z1726,Z1726⟩,⟨(R Z2692 u60 60),(R (R Z6847 u64 64) u94 94),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3536,(R Z7678 u46 46),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3806,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1125 86),(R Z5390 u112 112),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1972,Z6170,Z1972,Z1972⟩,⟨(R Z2885 u64 64),(R Z7131 u94 94),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z4291,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1316,Z5524,Z1316,Z1316⟩,⟨Z2219,(R Z6409 u94 94),Z2219,Z2219⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7303 u46 46),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4586 u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1472,(R Z5689 u112 112),Z1472,Z1472⟩,⟨Z2560,Z6610,Z2560,Z2560⟩,⟨(R u124 Z3295 124),(R Z7482 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z914,(R Z5248 u106 106),Z914,Z914⟩,⟨(R u103 Z1792 103),(R Z5843 u112 112),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R u53 Z2724 53),Z6915,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3593,(R (R Z7734 u31 31) u94 94),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3613,(R (R (R Z7740 u31 31) u64 64) u94 94),(R u1 Z10 1)⟩,⟨Z940,Z5257,Z940,Z940⟩,⟨(R u103 Z1803 103),(R Z5852 u112 112),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2732 53),(R Z6923 u31 31),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3829,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1135,(R Z5398 u112 112),Z1135,Z1135⟩,⟨(R u103 Z2004 103),Z6190,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2896,Z7146,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z422 65),Z4300,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1330,Z5530,Z1330,Z1330⟩,⟨Z2235,Z6422,Z2235,Z2235⟩,⟨(R u121 Z3037 121),(R Z7342 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4606,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1495 u94 94),Z5700,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2581,Z6630,Z2581,Z2581⟩,⟨Z3321,(R Z7502 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3651,(R (R Z7787 u31 31) u46 46),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),(R Z5294 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1851 68),Z5982,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2751 117),Z6946,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z228,Z3876,Z228,Z228⟩,⟨Z1177,Z5427,Z1177,Z1177⟩,⟨Z2045,(R Z6253 u94 94),Z2045,Z2045⟩,⟨(R u57 Z2918 57),Z7190,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z493,Z4362,Z493,Z493⟩,⟨(R Z1366 u31 31),Z5558,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6478 u46 46),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u124 Z3094 124),Z7421,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4665 u112 112),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5768 u106 106) u112 112),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2621,(R (R Z6698 u46 46) u64 64),Z2621,Z2621⟩,⟨Z3380,(R Z7592 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3732,Z88,Z88⟩,⟨(R u68 Z1012 68),Z5328,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6046,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2787 117),(R Z7044 u31 31),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u103 Z323 103),Z4198,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u86 Z1224 86),Z5473,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u57 Z2095 57),(R Z6314 u31 31),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2939 121),Z7233,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4408,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1387,Z5579,Z1387,Z1387⟩,⟨(R u78 Z2394 78),(R (R Z6536 u31 31) u94 94),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7442,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u32 Z778 32),Z4706,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u65 Z1689 65),(R Z5796 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,(R Z6789 u46 46),Z2666,Z2666⟩,⟨Z3462,(R Z7646 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3784,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1067 117),(R (R Z5375 u106 106) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1959,(R Z6129 u94 94),Z1959,Z1959⟩,⟨(R u117 Z2845 117),(R Z7098 u31 31),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4256,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1288,(R Z5493 u112 112),Z1288,Z1288⟩,⟨(R Z2161 u46 46),(R Z6366 u31 31),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7266,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z595,Z4506,Z595,Z595⟩,⟨(R u124 Z1424 124),Z5675,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2472,(R (R Z6566 u64 64) u94 94),Z2472,Z2472⟩,⟨(R Z3209 u94 94),Z7461,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z887 u22 22),Z5220,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1760 u106 106),Z5823,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2699,Z6886,Z2699,Z2699⟩,⟨Z3547,(R Z7695 u94 94),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3617,(R Z7754 u94 94),(R u1 Z14 1)⟩,⟨Z948,(R Z5275 u106 106),Z948,Z948⟩,⟨Z1818,Z5859,Z1818,Z1818⟩,⟨(R u117 Z2738 117),Z6933,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3835,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1158,Z5406,Z1158,Z1158⟩,⟨(R u103 Z2013 103),Z6202,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2903,(R (R Z7169 u46 46) u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u65 Z430 65),Z4312,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1337 u94 94),(R (R Z5544 u106 106) u112 112),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2239,Z6442,Z2239,Z2239⟩,⟨(R u121 Z3041 121),(R (R Z7361 u64 64) u94 94),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4620,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1499,Z5707,Z1499,Z1499⟩,⟨Z2599,(R Z6652 u64 64),Z2599,Z2599⟩,⟨Z3339,(R (R Z7522 u31 31) u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,(R Z7799 u46 46),(R u65 Z32 65)⟩,⟨(R u4 Z982 4),Z5301,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1859 68),(R Z5994 u31 31),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2755 53),(R Z6978 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3880,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1181,Z5445,Z1181,Z1181⟩,⟨(R u103 Z2057 103),Z6262,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u57 Z2927 57),Z7194,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z529,Z4374,Z529,Z529⟩,⟨Z1370,Z5562,Z1370,Z1370⟩,⟨(R Z2320 u46 46),(R Z6493 u94 94),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u124 Z3098 124),(R Z7425 u31 31),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R Z4670 u112 112),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u32 Z1617 32),(R (R Z5773 u106 106) u112 112),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2639,Z6716,Z2639,Z2639⟩,⟨Z3412,(R (R Z7601 u31 31) u46 46),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3739,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1018,(R Z5333 u112 112),Z1018,Z1018⟩,⟨Z1924,Z6070,Z1924,Z1924⟩,⟨(R u53 Z2807 53),Z7071,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4218,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1242 57),Z5479,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),Z6322,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2943 121),Z7243,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4418,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1391,Z5586,Z1391,Z1391⟩,⟨(R u47 (R u15 Z2405 15) 47),(R Z6542 u94 94),(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,⟨Z3158,(R Z7447 u94 94),Z3158,Z3158⟩⟩,⟨⟨Z833,Z4718,Z833,Z833⟩,⟨(R u65 Z1700 65),Z5802,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2672,(R Z6819 u94 94),Z2672,Z2672⟩,⟨Z3491,(R (R Z7651 u64 64) u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3793,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1108 86),(R Z5381 u106 106),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1964,Z6142,Z1964,Z1964⟩,⟨Z2859,(R Z7117 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z373 68),Z4268,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1300,Z5501,Z1300,Z1300⟩,⟨(R u47 Z2194 47),Z6382,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z2999,Z7294,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z615 15),(R Z4558 u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u124 Z1436 124),(R Z5680 u112 112),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6582 u31 31),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3246,Z7466,Z3246,Z3246⟩⟩,⟨⟨Z892,Z5227,Z892,Z892⟩,⟨(R Z1764 u106 106),Z5831,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u124 Z2706 124),Z6905,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3574,(R (R Z7704 u31 31) u64 64),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R (R Z7762 u64 64) u94 94),(R u1 Z18 1)⟩,⟨Z958,Z5283,Z958,Z958⟩,⟨(R u4 Z1828 4),(R Z5914 u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2742 117),(R Z6937 u31 31),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3841,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1163,Z5413,Z1163,Z1163⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z6218 u46 46),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2907,(R Z7178 u94 94),Z2907,Z2907⟩⟩,⟨⟨Z456,(R Z4330 u106 106),Z456,Z456⟩,⟨Z1341,(R Z5549 u106 106),Z1341,Z1341⟩,⟨Z2243,(R Z6453 u94 94),Z2243,Z2243⟩,⟨(R u124 Z3086 124),(R Z7401 u94 94),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u78 Z693 78),Z4641,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1513 32),(R Z5759 u106 106),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2605,Z6666,Z2605,Z2605⟩,⟨Z3353,(R Z7545 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3710,(R (R Z7814 u46 46) u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z989 4),Z5308,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1864 68),Z6010,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2761 53),(R (R Z6992 u31 31) u94 94),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u86 Z264 86),Z3884,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u32 Z1202 32),Z5449,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u103 Z2066 103),Z6286,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u121 Z2931 121),(R Z7198 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z543,(R Z4394 u112 112),Z543,Z543⟩,⟨Z1375,(R Z5567 u112 112),Z1375,Z1375⟩,⟨Z2339,Z6510,Z2339,Z2339⟩,⟨(R u124 Z3102 124),(R Z7430 u46 46),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),Z4678,(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z5782 u106 106),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨Z2649,Z6740,Z2649,Z2649⟩,⟨Z3418,(R Z7633 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3759,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1043 53),Z5339,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1945 u46 46),Z6094,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2819 53),Z7076,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4234,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1270 121),Z5483,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2131 u106 106),Z6342,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2951 57),(R Z7250 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4478,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1395 32),(R Z5666 u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u47 Z2413 47),(R Z6549 u94 94),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7452 u64 64) u94 94),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4732,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1718,Z5809,Z1718,Z1718⟩,⟨Z2689,Z6831,Z2689,Z2689⟩,⟨Z3500,(R (R Z7659 u31 31) u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3799,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 Z1121 86),Z5386,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1968,Z6162,Z1968,Z1968⟩,⟨(R Z2881 u64 64),Z7123,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z387,(R Z4286 u112 112),Z387,Z387⟩,⟨Z1310,Z5508,Z1310,Z1310⟩,⟨(R u47 Z2206 47),(R Z6400 u64 64),(R u47 Z2206 47),(R u47 Z2206 47)⟩,⟨(R u57 Z3013 57),(R Z7298 u31 31),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4574 u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1469 u31 31),Z5686,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6600 u31 31) u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R Z3263 u111 111),Z7477,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u86 Z901 86),Z5231,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1789,(R Z5839 u112 112),Z1789,Z1789⟩,⟨Z2715,Z6910,Z2715,Z2715⟩,⟨Z3586,(R Z7723 u46 46),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R (R Z7775 u31 31) u64 64),(R u65 Z24 65)⟩,⟨Z967,Z5290,Z967,Z967⟩,⟨(R u4 Z1836 4),Z5966,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2747 117),Z6941,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3868,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1169,(R Z5421 u106 106),Z1169,Z1169⟩,⟨(R (R u103 Z2029 103) u111 111),Z6234,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2911,(R Z7184 u46 46),Z2911,Z2911⟩⟩,⟨⟨(R Z466 u14 14),Z4346,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1351,Z5553,Z1351,Z1351⟩,⟨(R Z2267 u60 60),(R Z6460 u31 31),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3090 124),(R Z7410 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4652 u112 112),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1594,(R Z5763 u106 106),Z1594,Z1594⟩,⟨Z2610,Z6682,Z2610,Z2610⟩,⟨Z3373,Z7576,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3726,(R Z7836 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1004 68),(R Z5320 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1903 117),(R Z6028 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z7033 u46 46) u64 64),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3971,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u86 Z1212 86),(R (R Z5466 u106 106) u112 112),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2083,Z6302,Z2083,Z2083⟩,⟨(R u121 Z2935 121),(R Z7223 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4400,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1381,Z5573,Z1381,Z1381⟩,⟨Z2346,(R Z6530 u64 64),Z2346,Z2346⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7436,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4691,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z5789 u112 112),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2661,Z6782,Z2661,Z2661⟩,⟨Z3427,(R Z7642 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3776,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5356 u112 112),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R Z1950 u46 46),Z6114,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7081 u64 64),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4248,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1277 121),(R Z5488 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2152,Z6354,Z2152,Z2152⟩,⟨(R u57 Z2955 57),(R (R Z7256 u64 64) u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4488 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1406 32),(R Z5671 u106 106),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u47 (R Z2422 u39 39) 47),(R Z6561 u94 94),(R u47 (R Z2422 u39 39) 47),(R u47 (R Z2422 u39 39) 47)⟩,⟨Z3205,(R Z7456 u31 31),Z3205,Z3205⟩⟩,⟨⟨Z864,Z5204,Z864,Z864⟩,⟨Z1729,(R Z5818 u112 112),Z1729,Z1729⟩,⟨Z2693,(R (R Z6855 u31 31) u64 64),Z2693,Z2693⟩,⟨Z3538,(R (R Z7684 u46 46) u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3823,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R u86 Z1126 86) u94 94),Z5393,(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨Z1973,Z6174,Z1973,Z1973⟩,⟨Z2890,(R (R Z7133 u46 46) u94 94),Z2890,Z2890⟩⟩,⟨⟨(R u1 Z398 1),Z4292,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1317,(R Z5525 u112 112),Z1317,Z1317⟩,⟨Z2223,(R Z6410 u94 94),Z2223,Z2223⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7305,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4587 u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1473 u31 31),(R Z5691 u112 112),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2572,(R Z6614 u46 46),Z2572,Z2572⟩,⟨(R u124 Z3301 124),(R Z7484 u46 46),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z917,Z5249,Z917,Z917⟩,⟨(R u103 Z1796 103),(R Z5845 u112 112),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u53 Z2725 53),(R Z6916 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3594,(R (R Z7735 u31 31) u94 94),Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35641 ok35641)
