import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s28505 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375461) (lf 1153024869035114522) (lf 90117)) (node (lf 8486285992611741450374) (lf 8265105202209998159902) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 963872580879171642) (lf 15638143177) (lf 15638143177)) (node (lf 128108541313192) (lf 124807723647008) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 9597722763) (lf 1008893187010068510) (lf 1153024869706203172) (lf 9597722763)) (node (lf 105015240155303) (lf 7822347324439237607470) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858316945) (lf 8265105228598277226574) (lf 114912858316945) (lf 114912858316945)) (node (lf 974965) (lf 693631310576697356) (lf 974965) (lf 974965))) (node (node (lf 117110136283283) (lf 113258623877198) (lf 140753058463838) (lf 117110136283283)) (node (lf 94905178124558541550600218) (lf 9371783757939645825076) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103971162662587912732344344) (lf 1144031961552732246) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2072827) (lf 1044913185855111182) (lf 2072827) (lf 2072827))) (node (node (lf 499733) (lf 139646903238776) (lf 499733) (lf 499733)) (node (lf 499745) (lf 112157702848566) (lf 499745) (lf 499745)) (node (lf 53332690018385) (lf 1022398488668962828) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522847) (lf 8560226080294565445652) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1204363) (lf 3441009) (lf 1044925280483049504) (lf 1204363)) (node (lf 11879653543) (lf 1026907584512950302) (lf 11879653543) (lf 11879653543)) (node (lf 5167947789) (lf 1035930176930496570) (lf 5167947789) (lf 5167947789)) (node (lf 1941707) (lf 1044959919260631078) (lf 1941707) (lf 1941707))) (node (node (lf 43433863667727) (lf 1026916381478387758) (lf 8560145030894435418160) (lf 43433863667727)) (node (lf 7583703087) (lf 963865983809404974) (lf 7583703087) (lf 7583703087)) (node (lf 14295916739) (lf 9298167932724164952142) (lf 14295916739) (lf 14295916739)) (node (lf 2023651) (lf 140746883858444) (lf 2023651) (lf 2023651))) (node (node (lf 963857191877664902) (lf 117656670388310) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4094124085) (lf 954862083089530932) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825607806998102042) (lf 1035951066443415642) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544365527102) (lf 7674728318260832927758) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 34636696870927) (lf 7822230222052832739358) (lf 34636696870927) (lf 34636696870927)) (node (lf 117111747289283) (lf 1135023662652096566) (lf 117111747289283) (lf 117111747289283)) (node (lf 811075) (lf 1130488178395004942) (lf 811075) (lf 811075)) (node (lf 3359035) (lf 792716001010778134) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3375485) (lf 936852081955274784) (lf 1105927)) (node (lf 12550758563) (lf 9297969756748374245422) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784527) (lf 954875279242330188) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389501029) (lf 1022431477910601798) (lf 8389501029) (lf 8389501029))) (node (node (lf 3288473615) (lf 102263507337270) (lf 936852082894962748) (lf 3288473615)) (node (lf 837768498751226002) (lf 1026916380069101614) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 134704470204565) (lf 963886876543598676) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566549) (lf 140746884366348) (lf 8389566549) (lf 8389566549))) (node (node (lf 3959676955) (lf 9060614234) (lf 3959676955) (lf 3959676955)) (node (lf 4228341807) (lf 98963563429940) (lf 4228341807) (lf 4228341807)) (node (lf 1024097) (lf 138546787582042) (lf 1024097) (lf 1024097)) (node (lf 17249042656) (lf 6936669407425293664276) (lf 17249042656) (lf 17249042656))) (node (node (lf 104464276177038) (lf 86868935229470) (lf 104464276177038) (lf 104464276177038)) (node (lf 98531217821735768226848774) (lf 1026943867054456886) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003056068993060733092) (lf 140752723279892) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342661) (lf 1153024868766679062) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646727) (lf 9060614149) (lf 1044943972181000224) (lf 1646727)) (node (lf 15906152589) (lf 837765194242801710) (lf 15906152589) (lf 15906152589)) (node (lf 1071971074416623758) (lf 1026932872743518284) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8523735087) (lf 639588115048153100) (lf 8523735087) (lf 8523735087))) (node (node (lf 1543675923) (lf 102263507845178) (lf 8560262135479863541828) (lf 1543675923)) (node (lf 1098981675319459988) (lf 98962086740020) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 119311441748167) (lf 1026937271326900308) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147447) (lf 8559964868217642598414) (lf 8121147447) (lf 8121147447))) (node (node (lf 4093911067) (lf 125352379449349) (lf 4093911067) (lf 4093911067)) (node (lf 105015911243935) (lf 1144013269855240244) (lf 105015911243935) (lf 105015911243935)) (node (lf 52232909938767) (lf 9371981942711529554020) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326221) (lf 7231862348601457147924) (lf 3326221) (lf 3326221))) (node (node (lf 10773348921001831055364) (lf 918821192918990878) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7047028807) (lf 918836584605384762) (lf 7047028807) (lf 7047028807)) (node (lf 66527500755045) (lf 1022431474957811738) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490135) (lf 882790193923620890) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 155659) (lf 3359079) (lf 8560181047596826542106) (lf 155659)) (node (lf 1384489) (lf 1008893184392773662) (lf 1384489) (lf 1384489)) (node (lf 6107553867) (lf 1008908577555562554) (lf 6107553867) (lf 6107553867)) (node (lf 1007725) (lf 15234482208) (lf 1007725) (lf 1007725))) (node (node (lf 10403045515) (lf 86870345056286) (lf 8560081975002093977638) (lf 10403045515)) (node (lf 131404458762415) (lf 8486430111093989425198) (lf 131404458762415) (lf 131404458762415)) (node (lf 123709085556881) (lf 963883578008715342) (lf 123709085556881) (lf 123709085556881)) (node (lf 974947) (lf 693631314737446924) (lf 974947) (lf 974947))) (node (node (lf 954862087049461892) (lf 1026933973664432206) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105016045559979) (lf 8412634130898297126964) (lf 105016045559979) (lf 105016045559979)) (node (lf 119311441764553) (lf 9371954913417183887446) (lf 119311441764553) (lf 119311441764553)) (node (lf 14020088513050675347516) (lf 8560036925811680657422) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 18144022454287) (lf 7600842271570151194654) (lf 18144022454287) (lf 18144022454287)) (node (lf 4765294659) (lf 954876376337989686) (lf 4765294659) (lf 4765294659)) (node (lf 6510288929) (lf 1022407284762116108) (lf 6510288929) (lf 6510288929)) (node (lf 3309861) (lf 140747421237268) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3391859) (lf 1044926379994693664) (lf 1597587)) (node (lf 15637815465) (lf 1134993975838375966) (lf 15637815465) (lf 15637815465)) (node (lf 130306155323533) (lf 1144016568390189114) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958091) (lf 1044959919931719728) (lf 1958091) (lf 1958091))) (node (node (lf 81605370723245044590043142) (lf 918833288956182580) (lf 1153035865627951152) (lf 81605370723245044590043142)) (node (lf 11879702697) (lf 9371909855430677545006) (lf 11879702697) (lf 11879702697)) (node (lf 963886882651390098) (lf 1035941172046774350) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2056403) (lf 7674638245168773726220) (lf 2056403) (lf 2056403))) (node (node (lf 2214797335) (lf 1026938371845161046) (lf 2214797335) (lf 2214797335)) (node (lf 68723570860085) (lf 954862085102796852) (lf 68723570860085) (lf 68723570860085)) (node (lf 794715) (lf 1144037459110920282) (lf 794715) (lf 794715)) (node (lf 141304358887615) (lf 1153035863346249742) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 52228882882575) (lf 8486313008707584557086) (lf 52228882882575) (lf 52228882882575)) (node (lf 125907840344261) (lf 1035945568885194806) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859747) (lf 1022435872199081998) (lf 1859747) (lf 1859747)) (node (lf 3506491) (lf 891795194289324054) (lf 3506491) (lf 3506491)))) (node (node (node (lf 581639) (lf 3473789) (lf 891817184522125344) (lf 581639)) (node (lf 11879669901) (lf 927837185984872494) (lf 11879669901) (lf 11879669901)) (node (lf 100949364644899552838074382) (lf 963882477960216652) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484301) (lf 140752723689542) (lf 16980484301) (lf 16980484301))) (node (node (lf 5435957261) (lf 117653515976709) (lf 140750105591868) (lf 5435957261)) (node (lf 3557072917) (lf 1035923579323858990) (lf 3557072917) (lf 3557072917)) (node (lf 9002984002601856041108) (lf 1026937269984641108) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852433461) (lf 6493920524759159963662) (lf 7852433461) (lf 7852433461))) (node (node (lf 6107389979) (lf 138547391594586) (lf 6107389979) (lf 6107389979)) (node (lf 4228309023) (lf 8412724202890844700724) (lf 4228309023) (lf 4228309023)) (node (lf 1024077) (lf 1026943867859796064) (lf 1024077) (lf 1024077)) (node (lf 3514795) (lf 8559982885914686996500) (lf 3514795) (lf 3514795))) (node (node (lf 270361) (lf 7822257243650597011486) (lf 270361) (lf 270361)) (node (lf 127007486173379) (lf 1144037459110920246) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118798918) (lf 1022431474689376278) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342663) (lf 1153025968278323222) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1646725) (lf 86870478733342) (lf 1044949469739221024) (lf 1646725)) (node (lf 1062946280492531852) (lf 837765196256067630) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 62127843434569) (lf 1035940072535146572) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911023) (lf 666609712812425228) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 963882479369502796) (lf 8560226107782356140102) (lf 12013707411)) (node (lf 34638307680279) (lf 98964100005940) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804250415255) (lf 9298194957620464107604) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798679) (lf 7010456380421731205134) (lf 7986798679) (lf 7986798679))) (node (node (lf 221205) (lf 1144039658604183652) (lf 221205) (lf 221205)) (node (lf 105015844126878) (lf 918836583665713206) (lf 105015844126878) (lf 105015844126878)) (node (lf 52232909873183) (lf 1144039658134372452) (lf 52232909873183) (lf 52232909873183)) (node (lf 3260687) (lf 7305703368091958116372) (lf 3260687) (lf 3260687))) (node (node (lf 15369281699) (lf 7896134291938117009438) (lf 15369281699) (lf 15369281699)) (node (lf 5973352521) (lf 927843783860142138) (lf 5973352521) (lf 5973352521)) (node (lf 62129454243881) (lf 124804905287706) (lf 62129454243881) (lf 62129454243881)) (node (lf 3342681) (lf 84668703834138) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 548899) (lf 3506535) (lf 1153040262198132762) (lf 548899)) (node (lf 7046766631) (lf 86869472395294) (lf 7046766631) (lf 7046766631)) (node (lf 13893198019) (lf 1135009369000984634) (lf 13893198019) (lf 13893198019)) (node (lf 909355) (lf 17181925408) (lf 909355) (lf 909355))) (node (node (lf 13624369291) (lf 1144001175697211422) (lf 8560226090190170095654) (lf 13624369291)) (node (lf 7010555477762724118670) (lf 9371873826633658515502) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1008921229322190992) (lf 1026933971449757774) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 679987) (lf 792710503452639244) (lf 679987) (lf 679987))) (node (node (lf 84023517438318590189256710) (lf 1144027563976278094) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911276699) (lf 7822347327737772490804) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622493385) (lf 9298194958719975735382) (lf 123709622493385) (lf 123709622493385)) (node (lf 9445872513900345131196) (lf 7231970431693979353102) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 34636831121431) (lf 783713204097630238) (lf 34636831121431) (lf 34636831121431)) (node (lf 14161600707) (lf 113257751363638) (lf 14161600707) (lf 14161600707)) (node (lf 140752589619408) (lf 1022425976460066828) (lf 140752589619408) (lf 140752589619408)) (node (lf 3309863) (lf 6936669408524805292054) (lf 3309863) (lf 3309863)))) (node (node (node (lf 106501) (lf 3252619) (lf 891809487940616224) (lf 106501)) (node (lf 3959775267) (lf 6862999539014284247086) (lf 3959775267) (lf 3959775267)) (node (lf 1062963875027697804) (lf 8265069198701746569292) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056395) (lf 1022425979681292348) (lf 2056395) (lf 2056395))) (node (node (lf 6420178585566483398790) (lf 1008905281503756340) (lf 7674701321951836094524) (lf 6420178585566483398790)) (node (lf 3691421747) (lf 95665028546606) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 1135020364117508174) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 7674692288364302270476) (lf 1728691) (lf 1728691))) (node (node (lf 204821) (lf 117656804851798) (lf 204821) (lf 204821)) (node (lf 1024061) (lf 8265105214304626065460) (lf 1024061) (lf 1024061)) (node (lf 8389353549) (lf 1135032458745249882) (lf 8389353549) (lf 8389353549)) (node (lf 1153061709118554302) (lf 1153049057485979662) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 87421577519247) (lf 918821190502891550) (lf 87421577519247) (lf 87421577519247)) (node (lf 8412670170696942895236) (lf 1144031961552699446) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 107598678076773038304280612) (lf 1022399588717477908) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408193) (lf 140747554947094) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1630343) (lf 3408255) (lf 140750239547424) (lf 1630343)) (node (lf 12685025445) (lf 1008901980485500974) (lf 12685025445) (lf 12685025445)) (node (lf 114912858267791) (lf 1026932871938129996) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211047) (lf 140754334384208) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956877) (lf 8926396470) (lf 140750239809598) (lf 9731956877)) (node (lf 103915996995733) (lf 1144009971320356910) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106587207) (lf 1135023662652145748) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443547861) (lf 8559955861018387841038) (lf 16443547861) (lf 16443547861))) (node (node (lf 837756402512576650) (lf 1026943869269082208) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8523341855) (lf 9371954894725486215220) (lf 8523341855) (lf 8523341855)) (node (lf 69825498701915) (lf 9298194964217533874272) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211529) (lf 846758097832902676) (lf 3211529) (lf 3211529))) (node (node (lf 2617548835) (lf 837756400163045406) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 1135033558256894006) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608413863) (lf 124804904779802) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178833) (lf 1153035863883120662) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1384601) (lf 927828393717252126) (lf 140751984590880) (lf 1384601)) (node (lf 1433647) (lf 7896125293534955274286) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 1144026463994839116) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144045712428351662) (lf 7010429357724455305228) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14161207443) (lf 1026932874287022156) (lf 140750776680518) (lf 14161207443)) (node (lf 8120623157) (lf 7600896326860307644468) (lf 8120623157) (lf 8120623157)) (node (lf 1108004270019068054) (lf 1135023662652391508) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17114783959) (lf 1153006176531857422) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214764557) (lf 126452897874022) (lf 2214764557) (lf 2214764557)) (node (lf 139650795946142) (lf 1026922976333217846) (lf 139650795946142) (lf 139650795946142)) (node (lf 69825364418591) (lf 1144040757645934694) (lf 69825364418591) (lf 69825364418591)) (node (lf 3277077) (lf 7010609506107596963860) (lf 3277077) (lf 3277077))) (node (node (lf 8412526037914533249156) (lf 9298086841542593069086) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399367) (lf 9298086856935755857978) (lf 14027399367) (lf 14027399367)) (node (lf 62129454227497) (lf 140754333941786) (lf 62129454227497) (lf 62129454227497)) (node (lf 3473755) (lf 6936768489915630878746) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597573) (lf 3457387) (lf 792723697592205344) (lf 1597573)) (node (lf 401449) (lf 8486511167091189219358) (lf 401449) (lf 401449)) (node (lf 5436448843) (lf 9298167921729048674362) (lf 5436448843) (lf 5436448843)) (node (lf 109412288176133264657432618) (lf 1044959919126413348) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13758472331) (lf 954858784151683077) (lf 8560136023695180660784) (lf 13758472331)) (node (lf 8781505959783715618958) (lf 954858786031042606) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107603027) (lf 1135020364117262414) (lf 6107603027) (lf 6107603027)) (node (lf 2007267) (lf 891789696731185164) (lf 2007267) (lf 2007267))) (node (node (lf 118208171532435) (lf 116557158760532) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227824150619963546) (lf 927840486801653812) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 977398781112287384) (lf 1135024762164019286) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 2089087) (lf 1153024868229808142) (lf 2089087) (lf 2089087))) (node (node (lf 52231030448159) (lf 810734797969588254) (lf 52231030448159) (lf 52231030448159)) (node (lf 55531042086981) (lf 1008922871206674486) (lf 55531042086981) (lf 55531042086981)) (node (lf 140752589619408) (lf 1044959917515800588) (lf 140752589619408) (lf 140752589619408)) (node (lf 3522863) (lf 7674539171474529533974) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1155205) (lf 3449251) (lf 140749299908640) (lf 1155205)) (node (lf 1532075) (lf 810743596478529582) (lf 1532075) (lf 1532075)) (node (lf 44535523139655) (lf 9298086866831360507980) (lf 44535523139655) (lf 44535523139655)) (node (lf 1941613) (lf 138001460740158) (lf 1941613) (lf 1941613))) (node (node (lf 7600842271574514024582) (lf 98964972896308) (lf 882808887366418492) (lf 7600842271574514024582)) (node (lf 12148170915) (lf 1008901981559586862) (lf 12148170915) (lf 12148170915)) (node (lf 117112149942421) (lf 8265105231896812109908) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121131109) (lf 8560145011103226118156) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268893333) (lf 123154228576346) (lf 10268893333) (lf 10268893333)) (node (lf 16980091061) (lf 9371909858729212428340) (lf 16980091061) (lf 16980091061)) (node (lf 8389402709) (lf 1135033558256894042) (lf 8389402709) (lf 8389402709)) (node (lf 17249059068) (lf 7674521155976508391444) (lf 17249059068) (lf 17249059068))) (node (node (lf 855771350710796430) (lf 86867458834462) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 47834057990211) (lf 7516930102) (lf 47834057990211) (lf 47834057990211)) (node (lf 134705543946405) (lf 1022420479438716948) (lf 134705543946405) (lf 134705543946405)) (node (lf 3178821) (lf 7010555464011580047382) (lf 3178821) (lf 3178821)))) (node (node (node (lf 79791760605869320014184452) (lf 3539327) (lf 1044942872669356064) (lf 79791760605869320014184452)) (node (lf 15906349233) (lf 95665565122606) (lf 15906349233) (lf 15906349233)) (node (lf 1071971074416656582) (lf 1135019264605634636) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8523735143) (lf 17181728862) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940557) (lf 954865384510095418) (lf 1153030369411907652) (lf 14026940557)) (node (lf 1098981675319574692) (lf 837768490630168628) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 52232641372183) (lf 9298167936022699835476) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023543) (lf 6936651389728249266190) (lf 2023543) (lf 2023543))) (node (node (lf 102264984453258) (lf 1144037459715145824) (lf 102264984453258) (lf 102264984453258)) (node (lf 34638576082975) (lf 9371972909123995729972) (lf 34638576082975) (lf 34638576082975)) (node (lf 53332690001951) (lf 1144037459111116896) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326217) (lf 936830091722489876) (lf 3326217) (lf 3326217))) (node (node (lf 12013854883) (lf 918821191442595870) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 138546787582006) (lf 1646665) (lf 1646665)) (node (lf 9076843046387410583718) (lf 1022420479841370138) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342673) (lf 1153049058022850582) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1138699) (lf 963857190736281630) (lf 1153018272636338212) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 918829989012013102) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 101553901283135817486237712) (lf 954876378217087054) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510992432) (lf 8559955859918876213260) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1220629) (lf 112159246712908) (lf 1044949469739335760) (lf 1220629)) (node (lf 991257) (lf 8412553066105004310580) (lf 991257) (lf 991257)) (node (lf 1777753) (lf 1035945568885227606) (lf 1777753) (lf 1777753)) (node (lf 1024123) (lf 882783596853854222) (lf 1024123) (lf 1024123))) (node (node (lf 270349) (lf 139647037456496) (lf 270349) (lf 270349)) (node (lf 516145) (lf 1135009369000722486) (lf 516145) (lf 516145)) (node (lf 1843297) (lf 139646433427568) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 1153024868632461332) (lf 3277079) (lf 3277079))) (node (node (lf 88859811084653856798556166) (lf 954849989938020382) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270277) (lf 8412670162993851039802) (lf 14564270277) (lf 14564270277)) (node (lf 128108608659625) (lf 124807186710560) (lf 128108608659625) (lf 128108608659625)) (node (lf 3162463) (lf 7010609509406131847194) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 155653) (lf 3391845) (lf 855768597904474138) (lf 155653)) (node (lf 1035920284480454790) (lf 8486466131094915432478) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663051) (lf 963872582355566650) (lf 1663051) (lf 1663051)) (node (lf 128108407095464) (lf 124807857881120) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 10403029131) (lf 1026907585519583262) (lf 8560181053094384680996) (lf 10403029131)) (node (lf 97318524477583) (lf 7896134300734210031662) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085573321) (lf 8412679181188222074958) (lf 123709085573321) (lf 123709085573321)) (node (lf 958563) (lf 6493947545257412608012) (lf 958563) (lf 958563))) (node (node (lf 117110136316053) (lf 113258758094926) (lf 117110136316053) (lf 117110136316053)) (node (lf 94905178115550791936065562) (lf 7822338320538517733428) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103972048137830297584074776) (lf 8412724221582542372950) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2089211) (lf 140747018076174) (lf 2089211) (lf 2089211))) (node (node (lf 499725) (lf 6641611579735509680158) (lf 499725) (lf 499725)) (node (lf 4094042145) (lf 112158239719478) (lf 4094042145) (lf 4094042145)) (node (lf 53332690018337) (lf 1022399588180606988) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178789) (lf 1153035863748902932) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335435) (lf 3457393) (lf 140748494503968) (lf 1335435)) (node (lf 15637749927) (lf 9298185920734395400222) (lf 15637749927) (lf 15637749927)) (node (lf 114912724082829) (lf 102262635364410) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941675) (lf 1022424879364341808) (lf 1941675) (lf 1941675))) (node (node (lf 81604190059559036492267526) (lf 1135002771930857477) (lf 1153025970023153712) (lf 81604190059559036492267526)) (node (lf 7583703081) (lf 8486466139891008454702) (lf 7583703081) (lf 7583703081)) (node (lf 14295916691) (lf 9371954909019137376334) (lf 14295916691) (lf 14295916691)) (node (lf 2023635) (lf 7231862344203410636812) (lf 2023635) (lf 2023635))) (node (node (lf 963857191810515078) (lf 117656804606038) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 499771) (lf 8412670159695316156468) (lf 499771) (lf 499771)) (node (lf 6510305365) (lf 123152819290202) (lf 6510305365) (lf 6510305365)) (node (lf 115457101795695841518534718) (lf 882783598598979598) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 52228882915343) (lf 7896017198347805163550) (lf 52228882915343) (lf 52228882915343)) (node (lf 125907840311491) (lf 1144030862041055286) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876195) (lf 124804099473422) (lf 1876195) (lf 1876195)) (node (lf 3391803) (lf 846759197344530454) (lf 3391803) (lf 3391803)))) (node (node (node (lf 122887) (lf 3391869) (lf 103360401735712) (lf 122887)) (node (lf 12550758539) (lf 9371756733043346669614) (lf 12550758539) (lf 12550758539)) (node (lf 52232104501263) (lf 9298113888429124780108) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980484325) (lf 1022435875957178438) (lf 16980484325) (lf 16980484325))) (node (node (lf 5435957263) (lf 112159112134710) (lf 8560226102284798001212) (lf 5435957263)) (node (lf 1482805) (lf 1026916380605972526) (lf 1482805) (lf 1482805)) (node (lf 1098997070630109380) (lf 9298122900026426048596) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8389566517) (lf 1153049057351761932) (lf 8389566517) (lf 8389566517))) (node (node (lf 6107160603) (lf 8053800965) (lf 6107160603) (lf 6107160603)) (node (lf 4228341791) (lf 98964100300852) (lf 4228341791) (lf 4228341791)) (node (lf 8389304397) (lf 139646433427546) (lf 8389304397) (lf 8389304397)) (node (lf 3162371) (lf 7010456383720266088468) (lf 3162371) (lf 3162371))) (node (node (lf 270367) (lf 86869472100382) (lf 270367) (lf 270367)) (node (lf 127007486189767) (lf 123152819290166) (lf 127007486189767) (lf 127007486189767)) (node (lf 9003074083391570215076) (lf 1022401787874983958) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162439) (lf 7674701301061115166742) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1187973) (lf 783713205641134110) (lf 140750776483872) (lf 1187973)) (node (lf 15906349197) (lf 8264979110216524578862) (lf 15906349197) (lf 15906349197)) (node (lf 1071970524325265550) (lf 1026932873280389196) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7449731119) (lf 6936615359831718608908) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812127763) (lf 102263642062906) (lf 140750642462788) (lf 1812127763)) (node (lf 4228309031) (lf 1008905279020384308) (lf 4228309031) (lf 4228309031)) (node (lf 119311441748119) (lf 9371972926716181774420) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800679) (lf 1153003977508569102) (lf 8523800679) (lf 8523800679))) (node (node (lf 270363) (lf 125353252028516) (lf 270363) (lf 270363)) (node (lf 140200551866543) (lf 1135006070466347060) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364451415) (lf 1135032458745348196) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162383) (lf 7674584206371291693076) (lf 3162383) (lf 3162383))) (node (node (lf 10773348927599102173188) (lf 918821193455861790) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 5436416069) (lf 8265060181606887161914) (lf 5436416069) (lf 5436416069)) (node (lf 57731273498665) (lf 1130517866014703642) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178841) (lf 891797393312579610) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286731) (lf 3408231) (lf 936833391197290522) (lf 286731)) (node (lf 2751782949) (lf 1026907583170691102) (lf 2751782949) (lf 2751782949)) (node (lf 13893214411) (lf 1026922976333479994) (lf 13893214411) (lf 13893214411)) (node (lf 892971) (lf 16845094944) (lf 892971) (lf 892971))) (node (node (lf 11476787339) (lf 86870479274014) (lf 7674692302657953431590) (lf 11476787339)) (node (lf 131403519221903) (lf 927837188266770478) (lf 131403519221903) (lf 131403519221903)) (node (lf 1008921229322191048) (lf 9298122896727891165262) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 974931) (lf 8559982881516640485388) (lf 974931) (lf 974931))) (node (node (lf 954862087250813060) (lf 113258758275150) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105016045559963) (lf 8486421107193269551156) (lf 105016045559963) (lf 105016045559963)) (node (lf 119311441764505) (lf 1026938370838528086) (lf 119311441764505) (lf 119311441764505)) (node (lf 141304224719037) (lf 7674638246268285353998) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 34636831121435) (lf 7822203200455068467230) (lf 34636831121435) (lf 34636831121435)) (node (lf 13356277955) (lf 963883575726948406) (lf 13356277955) (lf 13356277955)) (node (lf 6510223393) (lf 1022413881831981068) (lf 6510223393) (lf 6510223393)) (node (lf 3162407) (lf 1153049057888632852) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 3424627) (lf 140748628738080) (lf 1597603)) (node (lf 1044931881915957412) (lf 1134993975838441502) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 130305886822541) (lf 9372080998813587701818) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958059) (lf 140752723509296) (lf 1958059) (lf 1958059))) (node (node (lf 113810124972175) (lf 954862082686615557) (lf 1153040263674527792) (lf 113810124972175)) (node (lf 11879702673) (lf 1008901980485795886) (lf 11879702673) (lf 11879702673)) (node (lf 1744981) (lf 113257751642190) (lf 1744981) (lf 1744981)) (node (lf 2056371) (lf 1153018271025725452) (lf 2056371) (lf 2056371))) (node (node (lf 204823) (lf 1035945571099918422) (lf 204823) (lf 204823)) (node (lf 8389107771) (lf 9298113875234985246772) (lf 8389107771) (lf 8389107771)) (node (lf 6107603021) (lf 1035953265466703962) (lf 6107603021) (lf 6107603021)) (node (lf 1153061709118619886) (lf 972855591146553358) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 52231030431767) (lf 810734801861902366) (lf 52231030431767) (lf 52231030431767)) (node (lf 125908377247941) (lf 117655261069366) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 124804099981326) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 936831191234117654) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1171591) (lf 3539325) (lf 936853181466918944) (lf 1171591)) (node (lf 12684976293) (lf 954858784151748654) (lf 12684976293) (lf 12684976293)) (node (lf 114912858300615) (lf 963882478497087564) (lf 114912858300615) (lf 114912858300615)) (node (lf 2072813) (lf 1022435876628267088) (lf 2072813) (lf 2072813))) (node (node (lf 3288604689) (lf 117656670355510) (lf 1153049060572987452) (lf 3288604689)) (node (lf 33538661720085) (lf 1035923579860729902) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098995421161226388) (lf 1035944469373599828) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980549861) (lf 6936642382528994508814) (lf 16980549861) (lf 16980549861))) (node (node (lf 50031738740763) (lf 138547525812314) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341879) (lf 8486511179185817124916) (lf 8523341879) (lf 8523341879)) (node (lf 12839492374438240485452) (lf 1026943868396666976) (lf 12839492374438240485452) (lf 12839492374438240485452)) (node (lf 3547567) (lf 1153006176934510612) (lf 3547567) (lf 3547567))) (node (node (lf 270353) (lf 837756398149779486) (lf 270353) (lf 270353)) (node (lf 127008023044291) (lf 125352379449398) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798886) (lf 1022435872735952918) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440975) (lf 7674737329858134196246) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1253521) (lf 837756401035460638) (lf 140751447654432) (lf 1253521)) (node (lf 1062952877965000844) (lf 9297996778346138517550) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 62128917192783) (lf 112158240014412) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718415) (lf 6051198665889813790732) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161191059) (lf 963882479503720524) (lf 1153035867104346182) (lf 14161191059)) (node (lf 34638307581975) (lf 1135006070465806388) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116066455) (lf 116556286525524) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798647) (lf 7231817309306648477710) (lf 7986798647) (lf 7986798647))) (node (node (lf 4093861901) (lf 1144039658738401380) (lf 4093861901) (lf 4093861901)) (node (lf 139650796044462) (lf 954865381221548086) (lf 139650796044462) (lf 139650796044462)) (node (lf 69825364451359) (lf 9372081021903331885156) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326223) (lf 792714904586289172) (lf 3326223) (lf 3326223))) (node (node (lf 12148088997) (lf 927828390697353246) (lf 12148088997) (lf 12148088997)) (node (lf 7047094345) (lf 8265069188806141919290) (lf 7047094345) (lf 7047094345)) (node (lf 66527500754985) (lf 137999044821018) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359067) (lf 1044919782924877850) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539303) (lf 1044919782925385754) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 1134993975838195742) (lf 3288670245) (lf 3288670245)) (node (lf 13893197963) (lf 1144016568389943354) (lf 13893197963) (lf 13893197963)) (node (lf 811083) (lf 1022408385884373028) (lf 811083) (lf 811083))) (node (node (lf 7453250302387237781643) (lf 1144001175831429150) (lf 1153040263003439142) (lf 7453250302387237781643)) (node (lf 8781505959783715651750) (lf 7896161322331974303790) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1008921229322158224) (lf 1035941170838716494) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 111830139851395718072385586) (lf 846753699786391564) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 84023517546404981246148614) (lf 1144027564110495822) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015911211163) (lf 7896134304032744914996) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709622493337) (lf 117655798153302) (lf 123709622493337) (lf 123709622493337)) (node (lf 1153060609606975676) (lf 7674692289463813898254) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 52229017165847) (lf 783713204634501150) (lf 52229017165847) (lf 52229017165847)) (node (lf 14161633475) (lf 1135020364117164086) (lf 14161633475) (lf 14161633475)) (node (lf 15101264080) (lf 1022431474018287628) (lf 15101264080) (lf 15101264080)) (node (lf 3359023) (lf 7010456384819777716246) (lf 3359023) (lf 3359023)))) (node (node (node (lf 172037) (lf 3375481) (lf 936845484885409824) (lf 172037)) (node (lf 3959775243) (lf 7600869301964008489006) (lf 3959775243) (lf 3959775243)) (node (lf 1062962225558880396) (lf 8412643151291691417676) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056363) (lf 1022431477239513148) (lf 2056363) (lf 2056363))) (node (node (lf 7600770206283894702214) (lf 1008905281637974068) (lf 8560145037491505184828) (lf 7600770206283894702214)) (node (lf 3959857203) (lf 95665565417518) (lf 3959857203) (lf 3959857203)) (node (lf 5704818709) (lf 1144027563506466894) (lf 5704818709) (lf 5704818709)) (node (lf 9224480056518695862450) (lf 846753702068322316) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 270361) (lf 1135024762163740677) (lf 270361) (lf 270361)) (node (lf 12685107381) (lf 8412679166894570913844) (lf 12685107381) (lf 12685107381)) (node (lf 745549) (lf 1144039658134208602) (lf 745549) (lf 745549)) (node (lf 1148555360443678910) (lf 5682272796012252938260) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 105014032031895) (lf 927828389891850270) (lf 105014032031895) (lf 105014032031895)) (node (lf 8412670172895966150788) (lf 123151745499190) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 134705812644037) (lf 1022401787740766228) (lf 134705812644037) (lf 134705812644037)) (node (lf 3473729) (lf 7305658333195195957270) (lf 3473729) (lf 3473729)))) (node (node (node (lf 204817) (lf 3441023) (lf 891820483057057824) (lf 204817)) (node (lf 11879620749) (lf 1026916379263418414) (lf 11879620749) (lf 11879620749)) (node (lf 131405666967695) (lf 1035940071327088716) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523751535) (lf 124809066037336) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879456911) (lf 8926462006) (lf 7674737355146901635140) (lf 11879456911)) (node (lf 99517816152213) (lf 1135002771931463726) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775721031) (lf 1144030862041104468) (lf 52232775721031) (lf 52232775721031)) (node (lf 16443547829) (lf 5682272792713718054926) (lf 16443547829) (lf 16443547829))) (node (node (lf 86871821664394) (lf 1035951068523839584) (lf 86871821664394) (lf 86871821664394)) (node (lf 34638576148527) (lf 8486529193584326639668) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034719) (lf 123153356292192) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227913) (lf 855765297221861396) (lf 3227913) (lf 3227913))) (node (node (lf 11208532131) (lf 9297996769550045495326) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 8053981238) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 137999044313114) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211601) (lf 1153040261929697302) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1646745) (lf 954849991347306526) (lf 127550328913952) (lf 1646745)) (node (lf 34637904994343) (lf 918829987535618094) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192777) (lf 9372081008709192351820) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695761) (lf 7231790286609372577804) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013756563) (lf 1035940073541779532) (lf 1153049061244076102) (lf 12013756563)) (node (lf 991287) (lf 7822257255745224917044) (lf 991287) (lf 991287)) (node (lf 9076770979996205891734) (lf 1144030862041350228) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 792711602964267022) (lf 16577781975) (lf 16577781975))) (node (node (lf 4093911061) (lf 1135033558256893957) (lf 4093911061) (lf 4093911061)) (node (lf 516157) (lf 1035930175722176566) (lf 516157) (lf 516157)) (node (lf 69825364353055) (lf 1135033558257041510) (lf 69825364353055) (lf 69825364353055)) (node (lf 3293461) (lf 7674692292762348781588) (lf 3293461) (lf 3293461))) (node (node (lf 1368103) (lf 9371873817837565493278) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 7896161328929044070458) (lf 14564270279) (lf 14564270279)) (node (lf 66527500738601) (lf 124805575901216) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490139) (lf 7010555466210603302938) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 846766893925957664) (lf 1138823)) (node (lf 7046832169) (lf 9298167906335885885470) (lf 7046832169) (lf 7046832169)) (node (lf 5436448837) (lf 9371954898024021098554) (lf 5436448837) (lf 5436448837)) (node (lf 1958125) (lf 1022413883576811558) (lf 1958125) (lf 1958125))) (node (node (lf 13758505101) (lf 963865983540641797) (lf 1153024870511509552) (lf 13758505101)) (node (lf 8781505959233624260750) (lf 954858786567913518) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107619411) (lf 1144027563506221134) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 936825693675978764) (lf 2007251) (lf 2007251))) (node (node (lf 711652314142883974) (lf 116556286296069) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9224218816401005428890) (lf 927840487338524724) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1008925627905540248) (lf 1144031961552978006) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14093884496544902529118) (lf 855762000834707470) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 17044242358287) (lf 6862999530218191224862) (lf 17044242358287) (lf 17044242358287)) (node (lf 97926090784102505085681668) (lf 1035944469373550646) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859683) (lf 140752723214348) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 693636812295585814) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1220741) (lf 3473785) (lf 855787287454646304) (lf 1220741)) (node (lf 1400971) (lf 8412526041208705155118) (lf 1400971) (lf 1400971)) (node (lf 44535523139599) (lf 9371873843126332932172) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584194661) (lf 1044959920871243838) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187857) (lf 98964099989509) (lf 1153029269363392572) (lf 1187857)) (node (lf 12148170899) (lf 9298167915131978907694) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771141) (lf 8412679184486756958292) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121131093) (lf 1153029266142167052) (lf 8121131093) (lf 8121131093))) (node (node (lf 14563877015) (lf 125353251864666) (lf 14563877015) (lf 14563877015)) (node (lf 138551150198964) (lf 1008905279020679220) (lf 138551150198964) (lf 138551150198964)) (node (lf 794709) (lf 8053981274) (lf 794709) (lf 794709)) (node (lf 141304291885280) (lf 675621314274443284) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 87421510402190) (lf 1008893184392478750) (lf 87421510402190) (lf 87421510402190)) (node (lf 56630687948871) (lf 8053801014) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074085041039229124) (lf 1022425976996937748) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195205) (lf 792716004097916950) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1187975) (lf 113258757996549) (lf 140750642249760) (lf 1187975)) (node (lf 15906250893) (lf 1135002771930923054) (lf 15906250893) (lf 15906250893)) (node (lf 936862535504150670) (lf 1144026463994593356) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7449927759) (lf 17181925470) (lf 7449927759) (lf 7449927759))) (node (node (lf 14027202705) (lf 963872583764852794) (lf 936856480941473860) (lf 14027202705)) (node (lf 1098981675319574676) (lf 927840484519755828) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 103367511432038939215151174) (lf 9371954912317672259668) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523817079) (lf 7010438366023221690382) (lf 8523817079) (lf 8523817079))) (node (node (lf 837756402512576650) (lf 1035953267681312868) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216705583) (lf 1035926877858742324) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701903) (lf 9372081019704308629600) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178765) (lf 81370168950804) (lf 3178765) (lf 3178765))) (node (node (lf 8338730055520019054755) (lf 8265060166213724373022) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 139646433427510) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 1130506870898262042) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359063) (lf 792718200034033690) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1006739467) (lf 86870344810526) (lf 7305757420083579682852) (lf 1006739467)) (node (lf 91277957943849737030778894) (lf 918829989548884014) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 101553901350691461298454544) (lf 954876378753957966) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488510795824) (lf 1153002877862707212) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5704687637) (lf 1135019265209892940) (lf 140751447769168) (lf 5704687637)) (node (lf 1531963) (lf 837768494254080052) (lf 1531963) (lf 1531963)) (node (lf 66526426882133) (lf 117655261102166) (lf 66526426882133) (lf 66526426882133)) (node (lf 1040507) (lf 891790796242812942) (lf 1040507) (lf 1040507))) (node (node (lf 499745) (lf 138546787581957) (lf 499745) (lf 499745)) (node (lf 516129) (lf 954875276826345526) (lf 516129) (lf 516129)) (node (lf 6510338137) (lf 1144052852273938544) (lf 6510338137) (lf 6510338137)) (node (lf 3293463) (lf 7674701299961603538964) (lf 3293463) (lf 3293463))) (node (node (lf 88859811120682653817520134) (lf 954849990474891294) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638012101) (lf 954865383637680186) (lf 15638012101) (lf 15638012101)) (node (lf 128108541542600) (lf 138001326243872) (lf 128108541542600) (lf 128108541542600)) (node (lf 3277151) (lf 7231970438291049119770) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 548869) (lf 3424613) (lf 8560145018799807512602) (lf 548869)) (node (lf 1035923583082487942) (lf 963857189729648670) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5302231115) (lf 963872582892437562) (lf 5302231115) (lf 5302231115)) (node (lf 909421) (lf 124808529051680) (lf 909421) (lf 909421))) (node (node (lf 11476770955) (lf 1035914784774340638) (lf 140748494979108) (lf 11476770955)) (node (lf 131403519221927) (lf 927837186790375470) (lf 131403519221927) (lf 131403519221927)) (node (lf 123709085573265) (lf 8486466157483194499150) (lf 123709085573265) (lf 123709085573265)) (node (lf 958547) (lf 6936669403027247153164) (lf 958547) (lf 958547))) (node (node (lf 810731505810817156) (lf 1008919575154917454) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124557991190806554) (lf 7896125296833490157620) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103972048137830297449857048) (lf 1008923972329013334) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2056379) (lf 7305658328797149446158) (lf 2056379) (lf 2056379))) (node (node (lf 1302559) (lf 6862972508620426952734) (lf 1302559) (lf 1302559)) (node (lf 401441) (lf 1135019264605519926) (lf 401441) (lf 401441)) (node (lf 53332689952801) (lf 1022401787203895308) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195173) (lf 8560262109091584475156) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597579) (lf 3482023) (lf 936839987327189024) (lf 1597579)) (node (lf 11879653541) (lf 1035914783767707678) (lf 11879653541) (lf 11879653541)) (node (lf 112713566560397) (lf 1144016568390123578) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958115) (lf 1022425978875985968) (lf 1958115) (lf 1958115))) (node (node (lf 81605370651179753903570950) (lf 98964972421172) (lf 891809489551409200) (lf 81605370651179753903570950)) (node (lf 7583703057) (lf 963865985822670894) (lf 7583703057) (lf 7583703057)) (node (lf 14430134467) (lf 8486529207877977800782) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 7674584201973245181964) (lf 2023603) (lf 2023603))) (node (node (lf 1253401) (lf 1008923973335646294) (lf 1253401) (lf 1253401)) (node (lf 8389107771) (lf 8486457135990288580660) (lf 8389107771) (lf 8389107771)) (node (lf 6510305357) (lf 123153356161114) (lf 6510305357) (lf 6510305357)) (node (lf 141304358953199) (lf 1153030365788028942) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 52231030431771) (lf 810734800385507358) (lf 52231030431771) (lf 52231030431771)) (node (lf 125908377182403) (lf 117653784674358) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892579) (lf 137998239006734) (lf 1892579) (lf 1892579)) (node (lf 3440955) (lf 855766396733489174) (lf 3440955) (lf 3440955)))) (node (node (node (lf 188423) (lf 3416479) (lf 1044938474622779424) (lf 188423)) (node (lf 11879669925) (lf 837765192095285294) (lf 11879669925) (lf 11879669925)) (node (lf 100949364644900102929465414) (lf 963882476483821644) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676941) (lf 124807858077766) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731789) (lf 113258757996598) (lf 1153035866433257532) (lf 2214731789)) (node (lf 4094074917) (lf 9298185929530488422446) (lf 4094074917) (lf 4094074917)) (node (lf 972894631594852500) (lf 9371909876321398472788) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7852564565) (lf 5682263785514463297550) (lf 7852564565) (lf 7852564565))) (node (node (lf 3959644179) (lf 8926462042) (lf 3959644179) (lf 3959644179)) (node (lf 8523341883) (lf 1135006070466101300) (lf 8523341883) (lf 8523341883)) (node (lf 696397) (lf 1144052852273938522) (lf 696397) (lf 696397)) (node (lf 3195139) (lf 7674539170375017906196) (lf 3195139) (lf 3195139))) (node (node (lf 6509830175) (lf 1134993975837900830) (lf 6509830175) (lf 6509830175)) (node (lf 127008023060679) (lf 123153356161078) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 124804636344342) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 855766398881218582) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1253509) (lf 810734803405406238) (lf 972891874627551264) (lf 1253509)) (node (lf 846773498378748044) (lf 8412553062806469427246) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1712209) (lf 9298185946023162839116) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 7674485122781442850828) (lf 17114718439) (lf 17114718439))) (node (node (lf 10134659219) (lf 1135009369605242938) (lf 1153049061109858372) (lf 10134659219)) (node (lf 4228309015) (lf 1026919677798301748) (lf 4228309015) (lf 4228309015)) (node (lf 135804250415303) (lf 1035944470044786772) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800663) (lf 693632410088325134) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812111373) (lf 125353386246244) (lf 1812111373) (lf 1812111373)) (node (lf 140200551866527) (lf 1144013269855305780) (lf 140200551866527) (lf 140200551866527)) (node (lf 52232909938719) (lf 1144039658134306916) (lf 52232909938719) (lf 52232909938719)) (node (lf 3211535) (lf 6936768486617095995412) (lf 3211535) (lf 3211535))) (node (node (lf 11342749859) (lf 9298077834343338311710) (lf 11342749859) (lf 11342749859)) (node (lf 5973286981) (lf 918836586618650682) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642343) (lf 1022435873004388378) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227993) (lf 936833390257373210) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 548875) (lf 3424615) (lf 8560226083593100328986) (lf 548875)) (node (lf 3288670247) (lf 1035914782559649822) (lf 3288670247) (lf 3288670247)) (node (lf 13758980291) (lf 102262098313274) (lf 13758980291) (lf 13758980291)) (node (lf 909411) (lf 127558583386144) (lf 909411) (lf 909411))) (node (node (lf 13624270987) (lf 1134993976442454046) (lf 1153024869840420902) (lf 13624270987)) (node (lf 105015105904783) (lf 927837188803641390) (lf 105015105904783) (lf 105015105904783)) (node (lf 8265082710607389065360) (lf 9371909873022863589454) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974899) (lf 1153006176397639692) (lf 974899) (lf 974899))) (node (node (lf 47832447049751) (lf 113258624122958) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916399648923) (lf 918833288083767348) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709622509769) (lf 9298185951520720978006) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304224653501) (lf 792711606051405838) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 52229017165851) (lf 783713202621235230) (lf 52229017165851) (lf 52229017165851)) (node (lf 13624713411) (lf 113255738097718) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 1022420478901846028) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227943) (lf 693636808134836246) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3473779) (lf 846773490995822624) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1144001175227400222) (lf 1400875) (lf 1400875)) (node (lf 1062963875027697860) (lf 7896134317226884448332) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1859787) (lf 140754334122032) (lf 1859787) (lf 1859787))) (node (node (lf 113810124955787) (lf 954862082686615559) (lf 140749300285488) (lf 113810124955787)) (node (lf 97318457376912) (lf 1026916379263713326) (lf 97318457376912) (lf 97318457376912)) (node (lf 5973385285) (lf 1135020364117442638) (lf 5973385285) (lf 5973385285)) (node (lf 1859795) (lf 7010609501709550452748) (lf 1859795) (lf 1859795))) (node (node (lf 5972893719) (lf 117656804786262) (lf 5972893719) (lf 5972893719)) (node (lf 499765) (lf 9371900851529957670964) (lf 499765) (lf 499765)) (node (lf 8389353557) (lf 125351842578522) (lf 8389353557) (lf 8389353557)) (node (lf 9445881521099734106302) (lf 1044913185855619086) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 52231030431759) (lf 810734802398773278) (lf 52231030431759) (lf 52231030431759)) (node (lf 7822338331541218279556) (lf 117655797940278) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731139018789) (lf 137998239514638) (lf 57731139018789) (lf 57731139018789)) (node (lf 3350935) (lf 82469680578582) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1237127) (lf 3359103) (lf 104459913379872) (lf 1237127)) (node (lf 11476967565) (lf 963865983540707374) (lf 11476967565) (lf 11476967565)) (node (lf 114912858300559) (lf 9371909871923351961676) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941709) (lf 124808529166416) (lf 1941709) (lf 1941709))) (node (node (lf 5436088337) (lf 123154362794038) (lf 7674728344649111994430) (lf 5436088337)) (node (lf 93091568025196665124454420) (lf 9298194936729743179822) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098997070629994644) (lf 116555749474388) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16980549845) (lf 7674512145478718750734) (lf 16980549845) (lf 16980549845))) (node (node (lf 102815008776339) (lf 139646433181701) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228243487) (lf 1008905280631341108) (lf 4228243487) (lf 4228243487)) (node (lf 53332690034775) (lf 1035951067114553440) (lf 53332690034775) (lf 53332690034775)) (node (lf 3383707) (lf 738671705165398036) (lf 3383707) (lf 3383707))) (node (node (lf 794657) (lf 8264979101420431556638) (lf 794657) (lf 794657)) (node (lf 127008023109831) (lf 1135032458745249846) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563297027211302) (lf 124804636852246) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457359) (lf 891795195900248086) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1384593) (lf 837756401169678366) (lf 118753564753952) (lf 1384593)) (node (lf 1062952877562298508) (lf 9371783754641110941742) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 62127843434513) (lf 1135019264605814860) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114718383) (lf 6493920523659648335884) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403111059) (lf 112159112249420) (lf 972886377472131142) (lf 10403111059)) (node (lf 93696104730988573316399126) (lf 1144013269854765108) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108004270019068102) (lf 1135023662652325972) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 7986667575) (lf 693632414249074702) (lf 7986667575) (lf 7986667575))) (node (node (lf 221197) (lf 126452897808486) (lf 221197) (lf 221197)) (node (lf 139650796044446) (lf 102260621656118) (lf 139650796044446) (lf 139650796044446)) (node (lf 69825364418639) (lf 126451891175526) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178773) (lf 8560081965106489327636) (lf 3178773) (lf 3178773))) (node (node (lf 15369314469) (lf 8265069173412979130398) (lf 15369314469) (lf 15369314469)) (node (lf 7047159881) (lf 927843785336537146) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642341) (lf 1044959918455324698) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391835) (lf 140747823382554) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 140747823890458) (lf 1138821)) (node (lf 335909) (lf 1144001175227154462) (lf 335909) (lf 335909)) (node (lf 927853687049044106) (lf 8412724206189379584058) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811051) (lf 1022420480512458788) (lf 811051) (lf 811051))) (node (node (lf 9887797105876965343236) (lf 95666437537838) (lf 7674692308155511570480) (lf 9887797105876965343236)) (node (lf 8781442908838841073806) (lf 954858784554647598) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1008921229187940496) (lf 113257214591054) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023669) (lf 855760899175350284) (lf 2023669) (lf 2023669))) (node (node (lf 118207768879251) (lf 963886877416013908) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224227824150620029098) (lf 927840485325258804) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1008925627905638600) (lf 1135024762163953750) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1153060609606910140) (lf 846754801579950094) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 34636831121423) (lf 9297942726354516951070) (lf 34636831121423) (lf 34636831121423)) (node (lf 8338874188302428700867) (lf 1144027563506122806) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17181712600) (lf 1022435872064864268) (lf 17181712600) (lf 17181712600)) (node (lf 3440943) (lf 7231817313704694988822) (lf 3440943) (lf 3440943)))) (node (node (node (lf 303109) (lf 3408249) (lf 96763331870752) (lf 303109)) (node (lf 1433771) (lf 7822230230848925761582) (lf 1433771) (lf 1433771)) (node (lf 1062963875027648652) (lf 927853680941187148) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1663147) (lf 1044959920737026108) (lf 1663147) (lf 1663147))) (node (node (lf 7600842263877932630150) (lf 1026919680013271092) (lf 1153025970828460092) (lf 7600842263877932630150)) (node (lf 3959873587) (lf 1135002771931217966) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530437) (lf 9372081009808703979598) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007157) (lf 8560136003903971360780) (lf 2007157) (lf 2007157))) (node (node (lf 5972959257) (lf 1144031962022789206) (lf 5972959257) (lf 5972959257)) (node (lf 139100906021045) (lf 963869283820683316) (lf 139100906021045) (lf 139100906021045)) (node (lf 1024091) (lf 126451354222682) (lf 1024091) (lf 1024091)) (node (lf 141304359002337) (lf 675621310113693716) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 105014032031887) (lf 954849988058726430) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630279) (lf 125351037190198) (lf 1630279) (lf 1630279)) (node (lf 134705812644005) (lf 124804502126612) (lf 134705812644005) (lf 134705812644005)) (node (lf 3522881) (lf 7674593214670058078230) (lf 3522881) (lf 3522881)))) (node (node (node (lf 335889) (lf 3473791) (lf 936856480001851424) (lf 335889)) (node (lf 15906250917) (lf 1035923578652377134) (lf 15906250917) (lf 15906250917)) (node (lf 113813078204559) (lf 112157702963276) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211023) (lf 1044959922616074328) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940559) (lf 138547391594550) (lf 891820484667686980) (lf 14026940559)) (node (lf 103915996881045) (lf 1144009971320422446) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232775720983) (lf 8412724220483030745172) (lf 52232775720983) (lf 52232775720983)) (node (lf 16443416757) (lf 675618011578810382) (lf 16443416757) (lf 16443416757))) (node (node (lf 102265185853586) (lf 123154228707424) (lf 102265185853586) (lf 102265185853586)) (node (lf 34638576148511) (lf 1026919678603984948) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690001999) (lf 1135030259722092640) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260681) (lf 882786895388737556) (lf 3260681) (lf 3260681))) (node (node (lf 12013838499) (lf 7600977379558972555294) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489772093574) (lf 138546787516470) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076870068535266394310) (lf 1022407285701640218) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244369) (lf 1044917583902130198) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1646761) (lf 954849991481524254) (lf 17180639264) (lf 1646761)) (node (lf 26941189316623) (lf 8265060175009817395246) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192721) (lf 7896161339924160348238) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129454063665) (lf 7674512144379207122956) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161240211) (lf 112159112429644) (lf 972891875030270032) (lf 14161240211)) (node (lf 991285) (lf 7896044232040197341236) (lf 991285) (lf 991285)) (node (lf 1108004270018969750) (lf 1008923970718351446) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8121032793) (lf 846754799298019342) (lf 8121032793) (lf 8121032793))) (node (node (lf 270357) (lf 1135033558995271782) (lf 270357) (lf 270357)) (node (lf 4228358193) (lf 102262098051126) (lf 4228358193) (lf 4228358193)) (node (lf 105785658228184424664121374) (lf 1144040757646000230) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162391) (lf 846758100114833428) (lf 3162391) (lf 3162391))) (node (node (lf 56628540203047) (lf 954849988461625374) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012103) (lf 954865381624414266) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642313) (lf 124805710135328) (lf 66528037642313) (lf 66528037642313)) (node (lf 3539291) (lf 8560081968405024210970) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 882795691481792544) (lf 1204359)) (node (lf 860201) (lf 9371954882630858309662) (lf 860201) (lf 860201)) (node (lf 44535388872717) (lf 1026922977675739194) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941731) (lf 1022431475763118118) (lf 1941731) (lf 1941731))) (node (node (lf 918813498284261508) (lf 963865983540641799) (lf 7674701315354766327856) (lf 918813498284261508)) (node (lf 1450033) (lf 9298113871936450363438) (lf 1450033) (lf 1450033)) (node (lf 5839151171) (lf 8412724217184495861838) (lf 5839151171) (lf 5839151171)) (node (lf 2007219) (lf 76972122439692) (lf 2007219) (lf 2007219))) (node (node (lf 7895918115861830975622) (lf 116557159006292) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9224227823600260169882) (lf 9371873829932193398836) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1008925627771322520) (lf 9372081014206750490710) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 14093884496544902529086) (lf 1153025967741452302) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 34636696870935) (lf 7527082316872943042590) (lf 34636696870935) (lf 34636696870935)) (node (lf 97926681079912863791333380) (lf 116555749425206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827491) (lf 140754333827084) (lf 827491) (lf 827491)) (node (lf 3424565) (lf 8559982887014198624278) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1351813) (lf 3187075) (lf 882808885621522464) (lf 1351813)) (node (lf 11745452195) (lf 8486313017503677579310) (lf 11745452195) (lf 11745452195)) (node (lf 52232238784583) (lf 954875277229064268) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389533805) (lf 1022431477776384068) (lf 8389533805) (lf 8389533805))) (node (node (lf 1140973581) (lf 98964972961844) (lf 7674737350748855124028) (lf 1140973581)) (node (lf 12550824099) (lf 9371954891426951331886) (lf 12550824099) (lf 12550824099)) (node (lf 119311307415701) (lf 8486466160781729382484) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121131061) (lf 1153035863212032012) (lf 8121131061) (lf 8121131061))) (node (node (lf 14563877013) (lf 126450683035653) (lf 14563877013) (lf 14563877013)) (node (lf 1564735) (lf 1026919677798596660) (lf 1564735) (lf 1564735)) (node (lf 8389402701) (lf 138546787516506) (lf 8389402701) (lf 8389402701)) (node (lf 141304291885280) (lf 693635708623208468) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 104464276209814) (lf 1026907583170396190) (lf 104464276209814) (lf 104464276209814)) (node (lf 98530627489893313900199942) (lf 138546787336246) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041039229092) (lf 1022435872601735188) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227973) (lf 1153018271696814102) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1253511) (lf 125353386082309) (lf 936857579513495584) (lf 1253511)) (node (lf 12684927117) (lf 7822257252446690033710) (lf 12684927117) (lf 12684927117)) (node (lf 8781587041621250719886) (lf 9298167931624653324364) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7449927727) (lf 140753059471464) (lf 7449927727) (lf 7449927727))) (node (node (lf 936845489248256140) (lf 102263507599418) (lf 8560226106682844512324) (lf 936845489248256140)) (node (lf 1098977826827436180) (lf 954862082686631988) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103367511432038939215151126) (lf 8486529211176512684116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147495) (lf 7231799294908138962958) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214813717) (lf 125353251962980) (lf 2214813717) (lf 2214813717)) (node (lf 69823216705567) (lf 1035926878395613236) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332689936415) (lf 1035953266674679908) (lf 53332689936415) (lf 53332689936415)) (node (lf 3195149) (lf 1044916484389994516) (lf 3195149) (lf 3195149))) (node (node (lf 1351717) (lf 8412634118803669221406) (lf 1351717) (lf 1351717)) (node (lf 5436416071) (lf 1144052852273938486) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 1130507970409906202) (lf 1908841) (lf 1908841)) (node (lf 3424599) (lf 846761396367786010) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1812045835) (lf 86870479028254) (lf 7674692301558441803812) (lf 1812045835)) (node (lf 105015240155307) (lf 9298077843139431333934) (lf 105015240155307) (lf 105015240155307)) (node (lf 101553901350691461164236816) (lf 9371900865823608832078) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488242360368) (lf 675616912067182604) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 83418980840614172431630340) (lf 963883578881130574) (lf 1153049061915164752) (lf 83418980840614172431630340)) (node (lf 94905178124558541550665770) (lf 837768494790950964) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526963769431) (lf 117655797973078) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007707) (lf 936826793187606542) (lf 1007707) (lf 1007707))) (node (node (lf 4093812749) (lf 138547391594616) (lf 4093812749) (lf 4093812749)) (node (lf 4228259873) (lf 112156226453558) (lf 4228259873) (lf 4228259873)) (node (lf 6510338129) (lf 1144052852273938552) (lf 6510338129) (lf 6510338129)) (node (lf 3408159) (lf 8560145015501272629268) (lf 3408159) (lf 3408159))) (node (node (lf 127005338427555) (lf 9298113863140357341214) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564335817) (lf 9298113878533520130106) (lf 14564335817) (lf 14564335817)) (node (lf 128108541542568) (lf 124807320944672) (lf 128108541542568) (lf 128108541542568)) (node (lf 3318163) (lf 7674692296060883664922) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90119) (lf 3457381) (lf 891797394923503642) (lf 90119)) (node (lf 1035923583015338118) (lf 9371909846634584522782) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107537483) (lf 9298122885732774887482) (lf 6107537483) (lf 6107537483)) (node (lf 893027) (lf 124809065988128) (lf 893027) (lf 893027))) (node (node (lf 13624254603) (lf 86870479208478) (lf 1153049058962374692) (lf 13624254603)) (node (lf 105015240155279) (lf 8265069182209072152622) (lf 105015240155279) (lf 105015240155279)) (node (lf 123709085556937) (lf 963883577471844430) (lf 123709085556937) (lf 123709085556937)) (node (lf 958515) (lf 7674539165976971395084) (lf 958515) (lf 958515))) (node (node (lf 954846693886673028) (lf 1008919575289135182) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105016045559987) (lf 918833286070501428) (lf 105016045559987) (lf 105016045559987)) (node (lf 123709622509781) (lf 9298167937122211463254) (lf 123709622509781) (lf 123709622509781)) (node (lf 2072701) (lf 747675609777618958) (lf 2072701) (lf 2072701))) (node (node (lf 18144022454295) (lf 7527055295275178770462) (lf 18144022454295) (lf 18144022454295)) (node (lf 1441185969645944864) (lf 1144026463994478646) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 6510288977) (lf 124803965255692) (lf 6510288977) (lf 6510288977)) (node (lf 3227941) (lf 1153040261795479572) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335443) (lf 3359091) (lf 91265773649952) (lf 1335443)) (node (lf 15637749925) (lf 9298194927933650157598) (lf 15637749925) (lf 15637749925)) (node (lf 114912724033677) (lf 1135009369001230394) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056431) (lf 1022431476434206768) (lf 2056431) (lf 2056431))) (node (node (lf 81605370723237347941498886) (lf 837768495663366196) (lf 1153030368069730352) (lf 81605370723237347941498886)) (node (lf 11216124826914795094032) (lf 9298122879135705120814) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134419) (lf 9298185947122674466894) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 7010555458514021908492) (lf 2056419) (lf 2056419))) (node (node (lf 1677910037) (lf 1026938371710943318) (lf 1677910037) (lf 1677910037)) (node (lf 4094124085) (lf 954862084565925940) (lf 4094124085) (lf 4094124085)) (node (lf 8389402715) (lf 1135030259721961562) (lf 8389402715) (lf 8389402715)) (node (lf 141304358953151) (lf 8560226076996030562318) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 34636696838159) (lf 8264952079822667284510) (lf 34636696838159) (lf 34636696838159)) (node (lf 117111747322053) (lf 1008923970718318646) (lf 117111747322053) (lf 117111747322053)) (node (lf 1859779) (lf 1022413881966198798) (lf 1859779) (lf 1859779)) (node (lf 3473723) (lf 882787994900365334) (lf 3473723) (lf 3473723)))) (node (node (node (lf 319495) (lf 3441021) (lf 140750105313312) (lf 319495)) (node (lf 12685025451) (lf 918829986595913774) (lf 12685025451) (lf 12685025451)) (node (lf 100949364644900102929465358) (lf 8486466156383682871372) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941733) (lf 1044959921408114758) (lf 1941733) (lf 1941733))) (node (node (lf 3288473613) (lf 116557158711350) (lf 1153040264479834172) (lf 3288473613)) (node (lf 4094074901) (lf 9371972905825460846638) (lf 4094074901) (lf 4094074901)) (node (lf 1098997070630109332) (lf 1008922871206723668) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7852564533) (lf 666610812324053006) (lf 7852564533) (lf 7852564533))) (node (node (lf 3959644171) (lf 8053800967) (lf 3959644171) (lf 3959644171)) (node (lf 4228309039) (lf 1144013269855060020) (lf 4228309039) (lf 4228309039)) (node (lf 1024085) (lf 8486529217773582450784) (lf 1024085) (lf 1024085)) (node (lf 3416479) (lf 693635712783958036) (lf 3416479) (lf 3416479))) (node (node (lf 6509830175) (lf 1144001175226859550) (lf 6509830175) (lf 6509830175)) (node (lf 118211393151171) (lf 1135030259721961526) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731273252903) (lf 1022425977131155478) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260743) (lf 8560145016600784257046) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1384581) (lf 86870344515614) (lf 114355518177312) (lf 1384581)) (node (lf 1062952877965000868) (lf 837765195719196718) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 62127843434573) (lf 1035940071998275660) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911055) (lf 5682263784414951669772) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 927853682484691020) (lf 936857580453101638) (lf 10403094675)) (node (lf 3691307031) (lf 98963563135028) (lf 3691307031) (lf 3691307031)) (node (lf 119311441649815) (lf 1035944470581657684) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800631) (lf 6493947546356924235790) (lf 8523800631) (lf 8523800631))) (node (node (lf 4093861909) (lf 1135032459349426276) (lf 4093861909) (lf 4093861909)) (node (lf 140200551768223) (lf 9372080995515052818484) (lf 140200551768223) (lf 140200551768223)) (node (lf 69825364451407) (lf 1135032458745413732) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244303) (lf 7010555462912068419604) (lf 3244303) (lf 3244303))) (node (node (lf 12148056227) (lf 9371864810638310735902) (lf 12148056227) (lf 12148056227)) (node (lf 7047028805) (lf 9371864826031473524794) (lf 7047028805) (lf 7047028805)) (node (lf 62129454243913) (lf 1130522264061280282) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277145) (lf 972862187813208090) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 286739) (lf 3457383) (lf 1153035864151556122) (lf 286739)) (node (lf 335911) (lf 86868935524382) (lf 335911) (lf 335911)) (node (lf 13758980235) (lf 102262635184186) (lf 13758980235) (lf 13758980235)) (node (lf 909387) (lf 17181728800) (lf 909387) (lf 909387))) (node (node (lf 11476885643) (lf 1134993976576671774) (lf 7674701309857208188966) (lf 11476885643)) (node (lf 131404458745999) (lf 9298086850338686091310) (lf 131404458745999) (lf 131404458745999)) (node (lf 941365585509941392) (lf 1008919572671840334) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 811059) (lf 738667307118886924) (lf 811059) (lf 811059))) (node (node (lf 84022336846697872777953286) (lf 113258758340686) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916399583387) (lf 9371864822732938641460) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709622509721) (lf 1035945570093285462) (lf 123709622509721) (lf 123709622509721)) (node (lf 1153060609606975724) (lf 1153018271159943182) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 18144022421519) (lf 8264925058224903012382) (lf 18144022421519) (lf 18144022421519)) (node (lf 13624729795) (lf 1008919572671742006) (lf 13624729795) (lf 13624729795)) (node (lf 141302345441489) (lf 1022424876948422668) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260711) (lf 6493947550754970746902) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3539315) (lf 855780690384781344) (lf 1089541)) (node (lf 3959808043) (lf 810743594062610478) (lf 3959808043) (lf 3959808043)) (node (lf 936861435992506508) (lf 927853679464792140) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1859755) (lf 1022424880169648188) (lf 1859755) (lf 1859755))) (node (node (lf 113811198828687) (lf 98965106933812) (lf 1153049059767681072) (lf 113811198828687)) (node (lf 1466419) (lf 1035923578652672046) (lf 1466419) (lf 1466419)) (node (lf 5973385237) (lf 1144027563506401358) (lf 5973385237) (lf 5973385237)) (node (lf 1859763) (lf 7305757406889440149516) (lf 1859763) (lf 1859763))) (node (node (lf 2214797333) (lf 117656670634070) (lf 2214797333) (lf 2214797333)) (node (lf 8389107765) (lf 963869282344288308) (lf 8389107765) (lf 8389107765)) (node (lf 745557) (lf 125352379449434) (lf 745557) (lf 745557)) (node (lf 1153061709118619838) (lf 140747018584078) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 86441664369572614550798358) (lf 9371756724247253647390) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8412634141899923931268) (lf 1135024762163740726) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280644) (lf 1044959917650018318) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375425) (lf 1044917583901622294) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1368199) (lf 3383707) (lf 1044939574134423584) (lf 1368199)) (node (lf 12684976269) (lf 95663551856686) (lf 12684976269) (lf 12684976269)) (node (lf 131405666967751) (lf 1008918473160212556) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 1044959922079203408) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 125353251864630) (lf 7969930293024530235454) (lf 5436219409)) (node (lf 103915996995749) (lf 1135002771931398190) (lf 103915996995749) (lf 103915996995749)) (node (lf 1761367) (lf 116556286345300) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 666610816484802574) (lf 16980549813) (lf 16980549813))) (node (node (lf 102815008776331) (lf 139647037456474) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341871) (lf 9298167918430513791028) (lf 8523341871) (lf 8523341871)) (node (lf 53332690034767) (lf 1035951067651424352) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178761) (lf 792714901499150356) (lf 3178761) (lf 3178761))) (node (node (lf 6509830161) (lf 837756399626174494) (lf 6509830161) (lf 6509830161)) (node (lf 7896134315035445444742) (lf 126451891093558) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407277777063) (lf 1044959918186889238) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490127) (lf 936831192174034966) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1646737) (lf 927828393583034398) (lf 1044953867785797664) (lf 1646737)) (node (lf 1062952877964951692) (lf 7600977388355065577518) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 62127843418185) (lf 1135019264605880396) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040714415) (lf 6936642381429482881036) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013723795) (lf 1026932874152804428) (lf 1153040265150922822) (lf 12013723795)) (node (lf 450613) (lf 7527109350565335220276) (lf 450613) (lf 450613)) (node (lf 972895731106496662) (lf 1144030862041284692) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17114783975) (lf 8559982882616152113166) (lf 17114783975) (lf 17114783975))) (node (node (lf 499739) (lf 126451891093509) (lf 499739) (lf 499739)) (node (lf 1144019321196232862) (lf 1008908577555300406) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 52232641437727) (lf 1135033558256975974) (lf 52232641437727) (lf 52232641437727)) (node (lf 3195157) (lf 1153018271562596372) (lf 3195157) (lf 3195157))) (node (node (lf 15369412773) (lf 927828392710619166) (lf 15369412773) (lf 15369412773)) (node (lf 13490512069) (lf 927843785873408058) (lf 13490512069) (lf 13490512069)) (node (lf 62129454227529) (lf 140752723329050) (lf 62129454227529) (lf 62129454227529)) (node (lf 3440987) (lf 8560036932408750424090) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 1153049058291286042) (lf 1204357)) (node (lf 7046766629) (lf 8412724190796216795166) (lf 7046766629) (lf 7046766629)) (node (lf 1679437) (lf 1008908579166224442) (lf 1679437) (lf 1679437)) (node (lf 614443) (lf 1022431475628900388) (lf 614443) (lf 614443))) (node (node (lf 9731940491) (lf 837765197128482862) (lf 846773493277622320) (lf 9731940491)) (node (lf 8781505959783715651726) (lf 8265096203806836424750) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839167571) (lf 113257751461966) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 882782497342226444) (lf 2056437) (lf 2056437))) (node (node (lf 118208171548823) (lf 963886877550231636) (lf 118208171548823) (lf 118208171548823)) (node (lf 9224227824150620029082) (lf 8412643138097551884340) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008925627905638552) (lf 1144031961552912470) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1139548161054703804) (lf 8560136005003482988558) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 52229017165839) (lf 9371729702649489375262) (lf 52229017165839) (lf 52229017165839)) (node (lf 1613893) (lf 116554273030198) (lf 1613893) (lf 1613893)) (node (lf 17181712592) (lf 137998105296908) (lf 17181712592) (lf 17181712592)) (node (lf 3457327) (lf 7305604289999667413014) (lf 3457327) (lf 3457327)))) (node (node (node (lf 565253) (lf 3424633) (lf 1044931877552914464) (lf 565253)) (node (lf 1400995) (lf 7896017207143898185774) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 927853681478058060) (lf 1695823) (lf 1695823)) (node (lf 9224444023323630321834) (lf 140754334220348) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7600842271574581174406) (lf 1035926877187244037) (lf 7674728343549600366652) (lf 7600842271574581174406)) (node (lf 12550840499) (lf 1144009971320176686) (lf 12550840499) (lf 12550840499)) (node (lf 119311307530389) (lf 963886874530332756) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389599349) (lf 1153024868095590412) (lf 8389599349) (lf 8389599349))) (node (node (lf 729113) (lf 1144031962157006934) (lf 729113) (lf 729113)) (node (lf 16980091067) (lf 963869284357554228) (lf 16980091067) (lf 16980091067)) (node (lf 6510256205) (lf 126451891093594) (lf 6510256205) (lf 6510256205)) (node (lf 141304291885280) (lf 6936651393026784149524) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 105014031999119) (lf 963857187447685150) (lf 105014031999119) (lf 105014031999119)) (node (lf 56630151028807) (lf 126450683035702) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108474179749) (lf 1022413882368851988) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 8560036930209727168534) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598033) (lf 3506559) (lf 107758448312352) (lf 598033)) (node (lf 12685025421) (lf 95665028251694) (lf 12685025421) (lf 12685025421)) (node (lf 131405532684431) (lf 112158239834188) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584210991) (lf 127558583386206) (lf 7584210991) (lf 7584210991))) (node (node (lf 11879456909) (lf 139646903238710) (lf 8560181070686570725444) (lf 11879456909)) (node (lf 846776247694688404) (lf 9372080992216517935150) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 48934106488855) (lf 8486511196778003169364) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041811574325428) (lf 6493929531958414721038) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 102265185853578) (lf 123154228772960) (lf 102265185853578) (lf 102265185853578)) (node (lf 69823216705591) (lf 1026919679140855860) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701911) (lf 1135030259722158176) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293449) (lf 891794094777696276) (lf 3293449) (lf 3293449))) (node (node (lf 11476983971) (lf 7896125284738862252062) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 139646433361974) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394278) (lf 1022413882771505178) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260753) (lf 140747555454998) (lf 3260753) (lf 3260753)))) (node (node (node (lf 7379454317793767374980) (lf 963857190602063902) (lf 140753058463776) (lf 7379454317793767374980)) (node (lf 91277957943850287122169894) (lf 8412634127599762243630) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553310987325458780586000) (lf 8412670173988967317582) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312605488510992464) (lf 666609716973174796) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7748434236364146507923) (lf 112159112495180) (lf 1153040265822011472) (lf 7748434236364146507923)) (node (lf 991273) (lf 837768492777685044) (lf 991273) (lf 991273)) (node (lf 1108003719927611542) (lf 1026938369496268886) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13872496543863466164312) (lf 855761998686978062) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4093911053) (lf 138547391594608) (lf 4093911053) (lf 4093911053)) (node (lf 4228358177) (lf 102262634922038) (lf 4228358177) (lf 4228358177)) (node (lf 105785658228184424395685918) (lf 138546787582064) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3227927) (lf 8560136008302017871892) (lf 3227927) (lf 3227927))) (node (node (lf 88858040197222780681601030) (lf 8265096195010743402526) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399365) (lf 8265096210403906191418) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642281) (lf 124806381305888) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178845) (lf 1153018271965249562) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 936838887815544864) (lf 1335431)) (node (lf 11342766245) (lf 8486529181489698734110) (lf 11342766245) (lf 11342766245)) (node (lf 5436448781) (lf 9371972912422530613306) (lf 5436448781) (lf 5436448781)) (node (lf 2056429) (lf 1022435873809694758) (lf 2056429) (lf 2056429))) (node (node (lf 1171471) (lf 95666437832750) (lf 855780692532379696) (lf 1171471)) (node (lf 3288719377) (lf 9371900848231422787630) (lf 3288719377) (lf 3288719377)) (node (lf 14430150867) (lf 8486511193479468286030) (lf 14430150867) (lf 14430150867)) (node (lf 2056439) (lf 1044912086343483404) (lf 2056439) (lf 2056439))) (node (node (lf 963853893275631750) (lf 1144030862645379156) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548349) (lf 7896161325630509187124) (lf 1548349) (lf 1548349)) (node (lf 6376087579) (lf 1026943867054456922) (lf 6376087579) (lf 6376087579)) (node (lf 14093884496544902398014) (lf 7305793436785970806798) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 52228882915351) (lf 7600869293167915466782) (lf 52228882915351) (lf 52228882915351)) (node (lf 97926681115943860034904068) (lf 116556286296118) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 843875) (lf 1022399588314824718) (lf 843875) (lf 843875)) (node (lf 3473719) (lf 1153006177068728342) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1613957) (lf 3219847) (lf 891816085010481184) (lf 1613957)) (node (lf 12550791339) (lf 810743598491795502) (lf 12550791339) (lf 12550791339)) (node (lf 44535523106831) (lf 8265096220299510841420) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194637) (lf 1044959921273897028) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214731791) (lf 1135006071070359604) (lf 1153030368875036732) (lf 2214731791)) (node (lf 12550824083) (lf 8486529190285791756334) (lf 12550824083) (lf 12550824083)) (node (lf 134704738771093) (lf 963886876006727764) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389566565) (lf 1153040261258608652) (lf 8389566565) (lf 8389566565))) (node (node (lf 1269787) (lf 8926396506) (lf 1269787) (lf 1269787)) (node (lf 4228341815) (lf 1035926877187555380) (lf 4228341815) (lf 4228341815)) (node (lf 794701) (lf 139646433362010) (lf 794701) (lf 794701)) (node (lf 17249059040) (lf 6493947549655459119124) (lf 17249059040) (lf 17249059040))) (node (node (lf 104464276209806) (lf 1035914782559354910) (lf 104464276209806) (lf 104464276209806)) (node (lf 98531217785703672605851654) (lf 139646433181750) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8707908163813707907236) (lf 1044959918052671508) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3293509) (lf 846759199626461206) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1384583) (lf 126452897726469) (lf 108857959956512) (lf 1384583)) (node (lf 15906349221) (lf 7896044228741662457902) (lf 15906349221) (lf 15906349221)) (node (lf 1071971074416656526) (lf 8486529206778466173004) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8523735119) (lf 140754334580840) (lf 8523735119) (lf 8523735119))) (node (node (lf 1204243) (lf 102262634921989) (lf 1153035866970128452) (lf 1204243)) (node (lf 9002857884217955877012) (lf 963869282075590708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038389123694614) (lf 1026937270790029396) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147479) (lf 675618015739559950) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214813709) (lf 125353386180708) (lf 2214813709) (lf 2214813709)) (node (lf 34638307647519) (lf 98964100481076) (lf 34638307647519) (lf 34638307647519)) (node (lf 69825498701855) (lf 9298194966416557129828) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244301) (lf 140747420729364) (lf 3244301) (lf 3244301))) (node (node (lf 10773132748219717271556) (lf 8486421095098641645598) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5973286983) (lf 7600977394952135344186) (lf 5973286983) (lf 5973286983)) (node (lf 62129454243941) (lf 1022425977399590938) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473751) (lf 855768595756744730) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1812062219) (lf 1008893186875850782) (lf 8560136017098110894116) (lf 1812062219)) (node (lf 97318524510351) (lf 9371864819434403758126) (lf 97318524510351) (lf 97318524510351)) (node (lf 123709085573325) (lf 963883575995449422) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312604388730732592) (lf 6936651388628737638412) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 117108257235091) (lf 963883579015348302) (lf 1153049062452035672) (lf 117108257235091)) (node (lf 94905178124558541550665754) (lf 9297996781644673400884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526963769429) (lf 1135024762163773526) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007675) (lf 78071634067470) (lf 1007675) (lf 1007675))) (node (node (lf 172045) (lf 139646433427461) (lf 172045) (lf 172045)) (node (lf 499761) (lf 1008918473160097846) (lf 499761) (lf 499761)) (node (lf 6510338081) (lf 1022395190134030348) (lf 6510338081) (lf 6510338081)) (node (lf 3490079) (lf 8560181044298291658772) (lf 3490079) (lf 3490079))) (node (node (lf 783718705347707014) (lf 963857187716382750) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638077641) (lf 9371900854828492554298) (lf 15638077641) (lf 15638077641)) (node (lf 1049465172316979368) (lf 138001460477984) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3514795) (lf 846761398649716762) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p28505 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x172a223c6fb0cbe111c39191030f9d48de06a844d246548d6225838f07a148ce04680b2a4630144277522f870a41d28f5c025082647aa909d213188614bc62c4e7782ea05e473b522d80be007c0f8522b9d2a05fc7a94fa79dca39840b28ec69df33be47d3819b1fc148a600d801d02a5484e2a2853319a1286e0e181cd14351eae3d587b72425489e8838800a44b167c32e86eb03ea172a3d0c6f90f41488e35f86410e131be4384522182ca374290fc22f22c544461179110a43b091c31b515b9ebe3a840b28fec8f431c248ad87a08f9b20943e6521b8ac61c6a90cd2171d2605947ee521782ba05c474244e189c21aca90ac2c10d65484e42c91a0a42309e4907c7970f4d44be8978692a41b082c710520b8c5609a2904d12b0f5d481e0e69074900f209440352058e061c14143836ea40719642e4475390621d4c02c496b88f625ac02c478580b21e140ef5201900a20e442351ff850208028fec4e703811dd641e8774905321144148692a3f7135c47f476f907e1dba61fc527187d47e66638543189d30fe298852d187d47de0708110a3eb47d42a6854f0aa232328fad1f51946158468451f58ac6159c64051f3991e15b467a51f1a3e247cc62e852b19b147ce2918525188547c66938c590a6e33428f7c13b023547ae1e98462a3d347a48f58ad6905720e441586928ec720f43b151e3a3de478c67f51ef8ac615b464c51ed901e1e9a8f5c35317b91d7641f875ca3d30d5c1ad8a5aa3cf0cbc1928af88f0b1e143a851e58a0a1d5602c87550fcd25ae4b587528fcb1f944b5c8310fa925a6025829a8f0f20c43c3415792d225ac03b415582ae00840aa51e38ace322a266c30123ba1482262c4c50d3613328f0c3910716130a8efc0730925466e381866d233547763d587b70fe91cb638186ef0cca1cb2176c6ed05d94576380915ca24f0d1489382fea3b714a45a647dd90721f728ecc7ff0f9d421687185ad2109475e06d8076909b1edc3d5480f904a203a3d0c84d0f421c7637d871d0d1a0bf28ead12b1081458e37f833f22c5474e1a19108a3a31c14388869d0629459e2cf9166a39f1b8c32c871a85db043417651cd877617228e5c5df0cf1472659491c78a5e2d0a7a1c1751e854716205842ca3870fec03b51c18eaa01628dfc2270c01137624d84dca35f141c8d751bd8e0a0d8c39848198ca61c6a30cc8190c31210e378872a8e8f1d1c42151bb88ce19ea8dcc163070d46de11f8636a36b1c1411f83630cda1ccc352831ca36702bc22f51b1875610b28d7c49f09e146b6382823f06c619b418a86a50e654666382853516c60cdc325910523311fae42787ea8e431bec39051ab8cbe1c828d4c6e70e3d469e07681228a2f1b3426345158a2a01cc28b51a58942128c016517f8e0a0d943994793a2b61e4a27ac4f5161a19248bf44f58a662d0a277c4f50d4613ba8d1c413082200b28d0c6fb0dc6196438e45cd8b3e17328cfc5a50cce0f3437985daa33b102c8ba519b86c61cb240ac223043e16f23f9c5a50b5208023a6c74d102a18623a4c7490fe546662978b28a32f14cc5865195908a1fb238bc6470e0a0cdc3658716a327103c206802c892312443f651918052054a8c7c6b3072702441c980f50059463619b864b04cd462e14082aca3131b3428384c6a30f169c2d4802ca30b1b942b6871aa307192438a518188ca117a8bfd17316c545f64218845103d45ee883881ca2eb19348a143c38c4216948ba85bd07861a542ea51798ca645de37d871ca2eb188420584110b7a16fc36883aca2e714d45a151718b461b2c32185bca2df0764103516d815e08fc1b08296a2d7168c32391428f33456c426474b8e961e623cac795101b20e44065169845e09da40bc8170c31459e1dd85cca2cb035c1565123a2461c8a8b1c2b505f9458611782b506091c6e37d871aa2bf119433b515d8d9a1c3a8adc84f10811e5e4128796a2b307fc33482028eab206c3aa45cf87160f42142c04f0b9e0a1410042e1807a087c0e981f085af0b5c34e82e0a2af013c110828103fd03ae07580e90d65455615b8314a2a70fc4227848ea2a31a9435884eca29f086410e90368ba716942e98636a29b01441c7840b079d451e8a3905907c641a2829d05307ba0f6c82a5053a0ba0f8c829514b9c060f747025149a29241841ed9058a2930f841f39052a28f0fac1f39054a28b0fbc1f8842ca2871c1411c8636a283199c89fc40b0c6d44f60738104a2770da4336836ca27341dc33a906aa26f169438186ef0d651e1641f8784800f087c02781d3040500060068007000244d602c83bd0e9e1f0e41e87c28f47121c03b477d8f4621143be513387fe01da898c8410e9a1e8441382fd0c2a1a4a303c6070c161a4c17e912f905620e43d2512d8cde118a895c84f0f4144a637d82b50dce0c1488a871c89231d1c428448b891601bc24851278d1a1c72892c6fb06b619841178721224744541805121837a0a1c0dd45bb8b4616ea88fc77710621d9a88ec859070e1ed63a587b4a237052c18241af821a06ba88cc1ef222f168c1d585c2a21b0bfc343910ca22b2144889c8450f45444615982fca21f1c0438b510d8602182c384510b87f618023e8c763107a1f4240bc845102d442637e814b0601441e427884ca20b1b3438b51038e92215a2fec38f07ad17ee2fd80750bf9) (ReplayFast.packedGroup 6 0x4b6610b91c0a5af0acc19082fea5ab01ac15652d3847e0c72968c2af063548e691c83148e23192c19b8710a59f03b408e52cd82aa3fb241cc32510714b2e11784cca5931b5435952c783ba16c2962c6670de60f342ea52c38802180a960c61706094afe3678710a57b1b7441552bb846a0a5a95cc2350c6d4ade33683630e654ad618686b2a56741441858feca4a71b4c9294b818e5e1cc43528b80a50311fc205866725014ac6040802ca55f04e408d52ad83de16f2953c24306314a2e2ee85d6a2331b4488c52878ea61d9a901c63504d544a615a82fea24f04ec0904b818c560c524e0c9c124064a9c5c091290e6a449a894c9c117022f0c2a98bb8970327049458bd706a22ee494392a717a61b6c38f8851222614cc5c08649220a0c7c9218b7505ea44a2945d2a724061cd4945518f8e521c9c8c79142a50f4a1c5dc52ab898e1314954c6d1075d4a9e5ea92a58a6a2ee2951c6170a414a8624f84c6a53f01ac24a529d82820bfa94dc2b705b54a661858154a4ff15cc93f529784be18da94ac1ef2527191c2e1529180d61472947c23906294a3615b86b2a5172f0c2948bb8a513022c05c528384724552901cbb924064a0a943c52f17394a0e9418bb8a50b079c13352838a6a2f548f5853317014a061e68458a4ff0d448d5527d8dde1994395527b80460b0293cc4f90ded1e663cc8708a4ef0e2c1e752758e12475417f52738cca1bbc1f984010ba949c633286ef0bb61754937c2230c05480e901853517a9480e2979202a4db127c261526b844607fa934c39b0f5a0162933c8370dee49963ed8832875319141d485baa4c708fc14d5261811202c292fc4850b314976204849b101620448ca91d90fc21484224819b09bd08f614b8299047a080a92dc23f0629496604480b8a4af03ac082522fa45e42b292ac47f0b2d494e0f782d8a4a30eac261401380261d92927c7750e89493636885baa49711fc8d8c40b0c8a46c2924c0890165491e23f840b08b149163368842a48319b439852178c8a1b441d585baa24f449c5eb52038d9a2e728ffc0d5016d47de3358842a3d7192438751cd8c9210c28d4c6cb0c861c3a8b0cf0303223b8a894c33515cd449e2b58bb8a23703b408d511184521802886c66b0e551f2e3e587dd09b5424e06980b688b718a422d496ba126171c877484f87160f4a422c04912d520fe37f9126899b1bfc266483d80964902304c01b23d5181e304860690731be488648378dd247321e1c667078520c637f911a905f0d5c89446598b3e1962416c173242d209e37f9110904b01148fb48238b3e480a40dc04f23fd20261a9916090071bec8d443018dfe0c022d7c59d0b5d17262cf85c883c300d40f041df806a077a1cec03707390e6e01b839a812b00c404a4113808a044a088c0450221043e022810e81fb00cc07e40a38086028a053c043014d029602180a48153010c05441f9808e07e20fdc04703f507de02381f6873f00dc1cf41e3806a078a1dfc049077d0ef602483bc878301241e0471f8df61c7a2e5c59f0b951ffe42288028eaf213c3ab47db909e20223ebc84f0fb51e3e40d878e8ed3206c3b447c790361f5a3dec81b0f8d1ede41887bc8f1b20c43c6477790621dda3c0c7b70f011f863ff87e08eff1ffc3bf4619904a1862402c82510451ff641c88368f3b20e43ce47c1907220123d6c7ad0f811fa63d687e88fb31eb43ec47c98f5a1f223cdc7fd0f351e463fe87908f131ff43c44013907e004a3ddc83f0f751d0e41e87428ff320f43fc478b907a1e2a349c82f0d251d6641686928eaf209c34940598eb201623a8c75700b11d3e3a880588e8b1d3c02c40138e8a004a891c35b0cc21bec0a4822f2245490e2b5835d02960bfc34886fb0602185c34686110e461fb642888450fda14828d5c6fb23550bf637f82fc860b1bfc18242ff8dfe0bfa181c6ff06051c8e37d87228a431bf429045b18b3a16c291ac051246948ce0259232a3df01348f751bd8cda46f2421c703108545be027916e850b08841425159809e4562882c701220920562d188148b9f01442e7518d847246328b6c66f22d9469e02691a6a3071c048c151858cbe46128aac70522a944f601d913c83ff013c0ff4201809e0802101c04f0405081e027820687a701441e943d780a20f5a1e8c05107a10f3e02883ce87ab01441ea45fd80a217f2397c7030e5d1cc638187308e571c0c39547338e061cca102c04f04090c76382831c8e271c04389409d807202720edc5a903b50e562d38394821300ec08441078076041a082c03b020902d602580b48173012c05c45db8b4a176a08ec04d0239047e026811e824701340914121809a048205bc04b016d02c602580b08167012c059411b809a046a085c03b021516f62d185bc8b83168c2e045d98b4a17622ebc5a50bad17562d285d483e300f40f843af807e0eba1d6c03f07590ece01f83b2876300fc1d843158e0a0c5218bc705062d0c66382831886371c1418d45bf8b4616fa2e1c5a30b851c5638087148e231c04388470f8e021c3a91bc04b246d48b601e922c8fe7013c3f947438e86004a4b5c3dd12d54906058923f8116023431b523d87a6169c1c886b2a47739f479a81651f1948e6317824304821acc252c4a5094e00b2049c62f0c5a024c8c35103a08e0e1484d47cf8052008420a46598cb2)) (q (ReplayFast.packedGroup 6 0x1c6a41bc59f106d4dd6335917ea6e71d048fb5371804e07fa9b7d03306f2412a933c6550b3e1794933536d9092201433b536b879a1bcc276521b8dca486a9b4c64704d54d9e2f686f6a28316948a0536582963e7a9b1c84d10b245da88bc6d1222d20d641a86f6a4cb1bdc93285c8a6c345dc30882fca6bf143c2cc535d87f60eba9adc29d0cf14d6639a915ca1df194c36d85ed21de45da8e2c47f238944663269118a6af1a9416c5347a5aa21529a2c2d509894d0e0e18351223a45da40fc63d0a6a0cc438486b715651ffe3ff881ea5bf127c28d45af8bda16ba41ac7ff10694b1e40392c6a5ab201433c43298d860ca438452ad8756132a89ac647255943fe1ab8a4aa1df45ec33b4115804e008408a92eca1570b240ef50a987a60f3c8a692dea14f047c078c0f101de1aca7e9c08101a2027498380b11e1f102c337934c940719a414944358eb61d12217c4350c4210ba4b5c2bd04820c6a3cdc7890f7d07e62e381f88f0f191c2de475f87620eb4322913e8eb71dd43c5810f03ee061413880b08b03188c31a843088c3009c011815888b70e241cd42a788b611820e7c6650e6501f63a8879b054d01e6903875b24fa15e403c807d0afe073c83591390b0241c423ac4750c01073e3ad857f1c1e01f493e87030af2073c33693530f0e41c43af806d00d60354300812112d51d7e2bc875e8f0f383c28d806b0ebf124c24a840b2699073e3ad8079054215fc03e927d0af2073c28d8071027608143008fb1205641dc1738a590bca29520e7c57b20e101f603c807d070a41ac89c8581080241c203ec3d900f20a9415183fd07e20fdc03e838520e2418c82d81cf026e01241c480372269073e83884d320c501f603c82a10eb615542ae854f149a4d4c4ff40798eb601e42aa846b0aba01f43af9353136e0bcc502407d80f210dc3ad927d0af20f5403e849301b6035485384431e1d01f603c846b0f0d01e63ad857900f2105c23881cf0ebe01f483590a90b0643dc3ae851a80fb15e43b2807c8ebf01bc03a82ad207242a42c183fd2155073e03c84710eb64d4c501807302421d7c1fe83ff07e2073c9a290aa839f19b4398935324fa4d6414081cf0b0625ae78190771f621bd40d484d51409073e83890ff1fa643bc0e3896b039d1d7e83581c70b061d7c87b4a0380f211c420b875b0af201f43b287878afe41aa3b2c0db092901f62bc90392152160c24a9309215501e63ad80790afe01f23afd35300e6048433683fd07e642a48758fd126b2136423089e883f70364249407d8af240e406b807d20d6160483881fb055a01d423ac0710a3507ee707927d0e0619b49a993590e623c0c140827d205607ec28d813b1f62096c0d482e70c6e26c420589b283f701cc20083f3024241dc8318fb10b8e06a40e7c4d9140501f606b8e0f24fa1c0c03e8f03039e19b49a98731050209f48159339092a01cc1ff83f107fa048483b906320e23ec42e384d30352280a0e7c0d70e060ab49a1824900ea19ac99c849480fb1c0c9ac934304b6092403e40798eb649f42bc80790176073c23a90391d4241ac05e8f0326b20ab49a1807500e208a411084510a3641dc815906326ae41c203cc75b268e01e42bf8ea103f63c0a3aec07125a9003e087800f03ed07ee03d81fb014a1d943ae809483f706140d181a91fda469c7d840798e0615e49ac80791d42366c1c085851d6e3af412c8247268601f6226866b0c6d01e60699359055a088411282290412073483b9023205607ec3af809500f201f405a80b11fda19ac0da873083f71e1c3c681d103f54d6633682870e614d5e26986f50b8e343a9aac6950d46131a9a9c66d06ce1cc29a8c61b0c5210c29a6c64d2571293652682f315491d6e3ad934aa61719d4880475ba69a0a94150924523ee15e42458417039a41d49a8849301aa03647818ea100f602543ad8763014615749855351a0ea0ffc1fe907720e21bd4559854f15194d3e03a806d09254d3692291f70af24d2c9a181cd20714d2e0e690750afa41aa9a4c0ed23dd07ee0f081df0bbe0bbc0fd53478afe40e29a2c58320714d0e06d8493268301d4156432f8c7a1b0c19787088f6720143d9533f8c4218d4133533d8c964cee367910ea673108c2148636a66f10a42475335842a00d4022812b23814cce25a84bb0d654cc622880b4a65f01b4300532d81e6020c995c30d02b14ca62db83b0a64f03cc359532583aa07c2991c2d302094c8610f81fea63f16dc301531d897a041a98dc4e7023d4c660738106a62f1da43fd531581060272989c1fb26231e2c3c1530f8c8e18dc12685bca61b0f34300530b80f6029a984c06b0a354c1e04080d101651c76883912b0e391ec63d887af2226441c38e53058dfe1a2430c87a710aa1c72344c6890d1e4c0e8bb9301a22a0bf297fd1a325bd4bf60c7812925e6038c3b387770221470e01f91c2a5f70dac057836ca247158c89144a989521aca97cc6c50d8e1ae459446e18dc21b7c5d75201a40216ba97bc68d05f94bd606080bf20654bce03f80a4a5e303340618ef29ec300cc01b80351ec14bbe1f48e4e9c3f390c70f85c71ca94bb625284f0a5d708bc13c484f87de213a974c7fd10a54b8e0e881de8e2308e49718710a5cf04f408552e584720c62971c69d06354b8615f831aa5bf199c31b52dd8106054a96dc19b1ded) (ReplayFast.packedGroup 6 0x213c1e793eb8cce175a9f4c0f502b14f9e04280870c6d4ca61fd9328a7cb10fc05253e383364bca9f0c1b524c14c76073931c812b01ec20e8094a7bf1b3438953dd82764b3a9edc49f09ed4f6622684530c6d4f5e1fe858f09291f161ed8389077a0e6c3dd87c4a7ab19ac39953c3854e102c22c93510cde4f0a99ec3210682209a909c36703fd47e635b8708a3e30ce499e4c3f987e47c48fc85390a7a30f261fcc3f23e1115e90985470a6a152461e428b88aa115c31b427f84fe0a2c31b51df80d6477a98fc3fb263d077e0e8878903bd4b6601a812d008a0fb496c53d3804a02d29e8c06b00de1462002c7bd238200141de513381b644ca416c82d1cce058473753bfa77e05dc0b08d84a79f099c13680d701394f3626b8dcea79739542c18e56a79302248c352fd817e4bf271ace3502c237b29e3c04b00b60a6c156520d8cea381266ec5e519b938fe09380e1021d2d2e2d28e3f16960e646358c698bbe31a271fc5ed0bc2319c1cc8ce49c7b168c2d28b5316ae17945aa4e199c7a38fc1f18e4e9c27384c9068e1885970b2c9714dbd826a04bc6de53c581a24f0e04080b0a77f37640af8d8ca72f00f401c826ca1df18bc35785a30b521a641358267107e0b6c0f84b5d827203940834b0b96162d722cdc64b0b361a648874e13842e08447094e3d87d60f9c71e478583a21e1265dccbb198138a600d805b0139388604080b49c37386c714820d1c41386e10d82111c3536ee3bc81109b6336ec26b8db09c7705a46e84dbf82c637a26c1c63b21dd2d2e2d185a519d622ce67085df19cd211607381088b37166c42283851b02095c0ba8db68b3721145a5859b0672168c2d28e0f1b6a05fc6c3825d04ae354c6fb88b316ba2d5c585c5df16bd22ce2d185a50dea381c2c78e050cea2d542f08b5a908b2d2c2cd8579066e0ce432588451c1e22cc6c186f51c0e163c97384bd1615360e6e885a30b4a4e940a48c21183a177c61148b39162371409580450076087489e80e71bbe017409e8109230e361c70384ab011200c41f686f50a0a368c3f380bd2381211619c8b4b0b3615e432581331b7e058c4228385039622cc6e68179116622c46ca8d831b0a362c1f680e704a204246c484ab266a37be3f385049167095c6ef8dd6908b04cc10e88b30dea097412b8ddf1bca21149734ddfa27a017441f484581f215e431685a50b4e163c09e85110a0e44f49df8e3b07a637546f48de10176377c01a843d0cea21126dfc3390d32192c8f5915d02160424035802101ce02746f7815f1b352d2e9d98339169336fc01d91f2916304e49cb459b9162166c9d98e0c96130bcc571459b9612166c19c85a30b4a2d2c2f08b4896970bd45a553c18d323536325870e9163166c4588d4d067222ce6e681790dea3652458d3b31612166c19c82f5116622c460b4d4da7662c242cd833904ae4f026a4cd491a9a351a6a4c5e10bca35229e0c5a51ca64f042f08d4d8bda35329e0c5a316930bd45a453bf897a04149d8c42d197b008404e4b098b4616942fd93b1197a166c19c81cd1c1a373412e8df30a7e14a417a85a31612109c70085ad16794ef62d68e009b7f38340ba8dbea76f01240228dc6997b166c9d98cbd276d4eee2598dbca77305d46de53b7839a381a65ec6f5276d32ee2d185a5197a178465d53b78b1238329dac6a10d5a13c29d8c1cd27614ece2d185a50bf54ec6702857d1c112c2e702862d085a380420d82f51613168c2d28b0b0bc22c229d7c2f516114eb62c585891c954eae2d185a9044e07c29d4c2ef16ed4e9e1738dc4a74b2d0c1778bba907f00ec41f459b8b360ce49d2803d007622f40e68d52a74b168c9d28529274e34ec2ef8d2ea74f169469b53a58b4a168c2fd91f28f5b01643d6839ea6b70fdc06c8427092947d6428911305fd47ce706816302ea305c6f68dbf00ba44f26c0c17502f236026a5c3451a95394e1c28e289c7736dc89e8dd69b9b37346c3816302ea36149bf8d809b9b05e40b6817f1ba24dfc6da4c1782c6305a3c5c78b0e89356638c91f523e5354e6f982c91b69353e7228e5309ae37326a5c34b16dd34160a18c08982f37b40ba81791b7e366441fc0e70106461a2cdc59b1aa51d660a492d68b3734942d285a30bf6353c6a585df066e305c19c8b4d063e05246f681550b3634142d28d4f0b46352c2ef85fb1bda194435086ad0eb2203441f8e3b036613dc1da85c90dd62f1241fc33f17891d662d28d4f0ca21a8431287a510a620fc6ac459b85661bfc2d18d4b0d8e16946a786a10c4a166c24d86e90eb220ac2b187a51ab3356496b833d0e651d662d28d4f0dd2126c2ef86510c761bf434c859d0c9620ac3ac8821100e16c40ee935b066e305c0a493a4a6b718bc325935b04cd4e963f787a50a42185c181831f221d4e8e06d8492a7431b2c887539f8ca61b6c8bb51358da644d23aac7550a014e7630d8623052d4e6e0ec82c0a733191c2dd531b82764c6a9cbc0e502094e56251811ea7270e2c1d8539187e614629c7c0e5271b04e408f538b8d9a47aa2ecc221045217629c4c6c30d7e28ea9c3c1f105c2089c2eb4241857a090418a526b8bb649ac2ea53858b86089c2dd538388e211ac53753818c9a09b29bfc13d227916be35c85aea6fb126c290537b8dce45da99dc33526754de619a92bea593127c96453778f32))) (q (q (ReplayFast.packedGroup 6 0xbcc5c254f388be100c30c54f187f2164a632c63f0c763192535c47f081610c24e9ca6b13a60d044ca4a6b86860d3453554e1868e0e1aa65d4e1299553be76381a91e6953b677a8fa30352410aa75c3831db153a60c08df8871b0e3420a54e794520a844ca4f1587023b6678a8fbf032e3b6278ac193031e3c52a72cf351eb606a476354e39d3a39840d48e7ca9c31cd429794d8a9bf28aca6ec2f31389536e11c82b706660c6a941c333250553666a094d785e62ef2a6ac4090a4146ee32a91baa9a7179433c54d188fe117aa67c6a50e65358e6bb8d630bc235baa66c5ed1ae510ae212842b0c6d4b4e1b192d2a9971ce4a64d1f12955531e19b82390c960c6c34e910ea98b4f9c04e54c3a79e020c13654c18c7617b42d787ff0cf152fe20591b2a97b186c314842ca9770fe41d854b58c924712a13d42706353cfe79f8175296952e632b8678a32300948c8548986c25222a5bc0590fb211daa5acf3f02d23f6aa59c2f51a8548ae915817502f239c279fcf3f02c63d3aa58c52f1a0152aea558b6505de2f6aa50d4a117b20bbc5b154af88ca10ba3edc7db103935862f28d60a95b02440418430a9570bd41798aeca953013402581c0a807500c2dd83f52949529e6a18cb30ac2346a8a8d15123de13da4b4c04f12d152969c286010b75528e5a282ef1779528617982f515d5527e2978bbca93b2054a4dc5bd2216170a933c64704a216f42e183fb22211aee35d9266a93302bc0df5497901e1732a4ac6db0dca33028d9c66f2365524e1a5937aa92308fc1b0831ca58f17b435c863b268e4e7c14e8855258e099aa47c3f50c0552363cb879ea6af1a549ab5285846e4a12a45d48b068a0cfc5d1548b97fe0d2c5b55489847e4552a43c2a1268d02e605582a68117496405c808b06355216072811ca90717b495754818dce441c89591770c22458a957c657255d51fe3268432a8fb00f401d82d6a8f7079c0ed47a389121e8aa3cc37f268d51dea36896aa68f194c31d939f0bda4d1aa3ac325045e488c8ea9162a8e70c94384884122560d1437391630c221e62a31c8410c22518a345c56b02961c8438f86110c1e1a2c266547187ea0f3a8e5c2a1239551be32e85df255d51b6011802702a551ae33082a1223a1c82a32c023046e4f3a8e8c64b04724742a2bd2e9273d1e663cc9176a88f177c9124cdd8bda33729b1c32326c54bfe2d292fea4731c1491c542d8c7a5192a0ec229288d077e10a81dea7df0fbca0e53c787b64fba98bc05f278d43be30e90ee800b0124002530f8b464c3a986c3f5261949762b4925ca47b014491e52af8c7a50b288fc19b223d01fe03f9316a1db1b6c876411580ca0452344c0e5255d11d620084748c1b1834344526b8cca49aa9bdc65326f551560969456a823030ca0853e581864f929f6c3ef27d9025606180948597082c16541f9842207e2855c21521554cde06c9336a83304eca0c545187ea5142a26c227289950a619a9428a63b04f498e531f844e4c7a971c20b25c516be31d85ae906f196c41b4711866e1c4297ac0c325e94bc606792f08cb31b8c32c4825824e2092411c6e31045206e110881a90131bfc404539381a2515294ac3ef272538860688e20839f1bbc0e746d38da64a52a34c649220949de1f79276a46b0fc491a45cf87de173aa33c66f015e0a6a935c6ef24d550ee15d943aa8cb1e649bd5463a2560bf295fc339257d518666c8cc697330bcc5cc5363868a05249b18300a8bf08d4149545d8c0a182c981545b88021472a0cc4e9023d1e6e1d694190761170636885c0873f0f9c2d6809d082e0e7c3cd81e0a8b30ff428c44c18c92443a25cc4b909821acaa2bc4d701c6044aa2ac081260e19bc0585453808a04b43a941e1842216b40e881e0814f003405354518ba20f42a27c62108bd51362db81f0a8971f4423b54498c5618d423154478eca445c3015445a4e217eaa21c61b0c56099aa20c13d0a3944ce1149132a87f02440478636a87b024420a540d81b25032a1dc2b9005950e61148602a86f036c247532183a64c82a1ac0d509194a36382928ca8670ae415d91a2a863034c41e542fa2fa19eaa16c2a10cf14f8e2d385a50d5a1a84276930987e20f42646cc8d140e27cc2b08a14991b4c2464685691a014c262b785651935447e9f180e3223d0a66037930885230a643158290a857195c13c53a18c864e82a14d1550d9e509e311910ea84b21448899128a847193421654218b4e168c1d84cd98a5233629bbccc70a8e349a933c6e909f6499a876c6b726ed20be117882e9e573cac87a843f21d9336629a852f19b1507e8e087e70a05507693b838b0ebd4c9e07a9326a83717ec88bc645222d506632285bca82f07440fb5415a6720272a09c03707c64702a04c01d002e04f41fe80769fe350240738ff102c640b2a08c07f27c9503e06c8021281b109c04e426f87fe191c301426584ca188c137540b849a18da88fd11f021d50267b281752059501e1fd83b0a80b4e640f8540387160fbc1d65317818611042be851f014a4c5c2ba54018de24f529ffc62108c501ee03d80bd01494ff6076811ea7f70204068809c9127039408f48919126224403b53f98cd61cc2160c017003a01da0eac1d505814fde00a801b00ed4fd60758106a7e70f7421e8476a7e30e341d753ef80920e2493453ed8716) (ReplayFast.packedGroup 6 0x84615086570df218ec2ce8325068208bc91188491082212c3cb88050c3244ac3da916925d6550ca5c9523070e0844061843b0bde4bcc0999286905f1b9c41755ffa9961d028eac3252a4647548fc55fd87ea089c30155fba6c24454a9155f986ca1cbaafac63b0bda57d2afbc6550cae2a42afac6792982208425687fd26cd57ce66f8ceb0bc23392459ccdd116531de63c8c7b0bda31daaf8c849100a4abaaf7d17d2445579eaf395ed8d9e1b54af5ccf12bd30bcc5d055e78daa579629a95e3999e0bcc5cb4d678bca177c6b355e18cd61162aefc3f307a5577615091baabb71b441d5842f270a1e8aaeccf2f031e3f5aaebc64b26b120662ab86e5103151ae1a7946a98430a841c34b7396e60bcc610478da5d2486a3c2c7cd08911dde1058784801f1ddc3c6800eabab0cdcadc55d389ca0a9aae8d4cb23d5573ea65954ea68b445c1d59344ab9b03e426555cba3e22d1a639c53318e5571e19295c6880f101c30c55c98936181aae3d1130e8e458c30587088d170d7434555878b46561aa43c34f290d01fe0d1807e822b017408a54738dca51caae2c6f10e5d4ae638092b898cb18f463251d1866e474221ac0470869463e382918e9acb17846b251edaade034c0e04e779cee3d6c0bf8e9c8933487c8f684988c2b186c421448d87fa12322eac6ef0ba90c0e3f787f51056213430a8302ab8714bc67f55418e5644ec3974b558bca17845aa46438c865502948c06f25215706057912cab7f03c408d4a27944e179451455bd845e0bf28ddc63f237556ee95f8b46ab3f1bccacf55b98c964412894c323225156de11b81feab6b0e2c1d752c1a226465496055b38da24e62ad8c4710c7e19ea93cc6d1242e0eac2ee927909850e9e236844482071b5426184c7074e040aad7c4c7099614441d752c1a5821482a26c1d3289956b63148432a6cf1ae49b34c3388d611c461955998e025662ad5c3f90995040e0818076ab470e5c26552bf8c964afa921c66f2b451a2e92191150d15183e42688590f521d2424d85630e46183c29055a989e21bcc2e755a78a0e1652ad2c5e5106d4dae24f936aa253052489455a3815e0a529b5c50726d5568627f954eab3f0f3427b559d8cbe159c39154738cbe15b4391482f856a0d5ca3941619ef23d7c0b081771e964c5473d42558b2a51642cb4245848a095431b46458cc220ba1d1c64523260e8c016536984724da21d1c3a30859566ea2e8798ab3319bc95c5597828249d2acac1491411564e011926a86ab15941aa47ff8bda1ffaa16c6532859564608b851caa07186c9a8843307ee124aa4bc51d09e544be07881228fbf525c3ef48098bca20248f692248e9b08bc3a64293800e0a4a41ac5ed106a16ba418c33522aa188c9bc4613aa16489224cc1f50b950d561aa82b50dfe12640a595030a42185c309912f1061540e1aa82b50296540aac7c6db10315636248921aab1750fc0ac5589a22a4e7aac3c5a50bf63972981c35b0cc208bc9814801a25620023a6c663080a1d32a99c4092a65561605781c0ab0718ac13555819c4206faabfc5631401351e2f68d46aafb1d04396557b8c761862abcd0c70dea432aabbc6f10d650b3e16786b2aaeb1d0439753058cbe10149825485827252129b0c34f26c155cea67831caa3b4e7c913951c852302bc14855718ae233d2ab5c33106463062306c6fb0c1951cea2e9472aabf1bfc889955ea6c319848bb46938ca618f43cc460d8c1a1a4c415884d10a64d82306c6150c19298e1a78a62994755ac65185730ad6323a651cd290ad2328aab7c1c1037a022405a556d9e32065c823556b943a28242b389ecaad30fe428e55659c4206ea55ec341157946de381866d236d4d060379340aa9f5594297954eaacf192495f55658a5e151c8f88d26aac708e418e556199b22822aafc68f10515576378917eaab70d0c180555982823f72aabc36727a9555639387292a2f50fca8b5553a3e21d02aa8c17d1d01553e17a8b3aaa9b0cdc947554b87a213baa8ad45b080254522eac6650ba94ae6325859b257152e615094b8aa931bc4a9e55478d96551632185c2aa870a8432b867aaa8300fc01e85c2aa7f1bc42764b0985ea2c22a9ec66d06ce1cca56cc2f505e62b6281ece932082107481e52bd8b3e196c2048618a263167c95e4607864a1be419f82b50dda181c8988708aa7744ac347553988fe164aa9bc1412a411a3e30a868f05f91f4e3dd87d2aa6b070c0d754bf88fe52faa99c6630c3154c602780510bb554be31a82688f1f07dc3c78778aa5b0a8432b952325d606241c354d38ca2534a2e6c3b50b99172e32885e50dba172aa95c6470b7d532e2a394caaa4f05241919526aa1f167ca8755298292350a90ac02900564852a93d52117b954960a49523868208bc1805521867e44a2a8fc617060154761cc85aeaa37020c0ac551986fe0e148225517a64e0562a8ac0710c05544e23386768fff16bc3ff8676aa230d9c0e7550f8dd220aa3cac2770f2a172a945c797100a09dc33c81f3251554361798bd4aa17177489a547b857251eaa84c33f0682296aa83c6650dde175aa82c66b29a1540e37f87ef0fea20ac4268615060949761dd925d106d54060e18fdea9ff41cc78081a91f5d51ee11b947aa9fb188431a826ca9a3102ca6854fb85e62702a7cc409099953de0e785faa9eb)) (q (ReplayFast.packedGroup 6 0x30b423283f7075e327c53585cf27c6381c701844309a6320c6428c870c7619443ff8c88993f58f42d28d590b9e327c2218e029ab30fdca1084ab0b46169c1d7963d0086027c01f86a10c4a18b4356862f0c3a1694231848100a2213c26784f1027222c403b82091c0e361c2bd8031017a060c6fc82d5026e1d541f68e0d226609a264fd3e32cce320635085a50b5232046ac8c9f191e15946b089ed2a7a2a1c1038b8f03ea37d2b33c57b1c0d30b63168d8f2c7a027c312861d0b4a117c21885cf25b230b4b32857b0afa392ab32cc310a66323a616c6ad0d4216946c785cf09da30b296cc44108863902616c5a71b1e168c1d98c2d185e15242cd8c98985b18742998535185a30e42b193591ac1380629a8c2e9b1f363c70052b18d421ab4717c04d00a213ca711c04b2561363e0bd81791c5e363c12b83851c4537be96c8deeacc704f41fe851a9a93168c2d28d4898bb14d4294853318b9316629f854118b1598667a854119fd593e025964eab3f16942d3959eab431404ad085029aaf16a42d380391aad1fce11082830fe5597e14393e0acbb083c17381f6acb70d2c522511da23a4682b2cc5e10bbe200ab29d6531b3f061c0c48d9e9ac3166c39c8d60a2fb19e48be9470acaf14d45df4d618b4616942fd8d60acab16942d482210405594e6e2819b1b4559461b0833aac9f00ec2d485a70112039c016564d86160cea9d3c5a50b52088c1014e5da74e37d26b8d64f1c813596b268e029ac339746b085a30b4a200c6b28d70a5df4bbc1f683eb1c954bbe9778e54ac9f393c2e38e1cac9b37d42e38e0c97472e8c1798cf2ac9715e439f5649a77a3832b23c14d029e461ab22c2290f41590e3a39222ac83109c1d7563f8b4a169c27383d2ac7b12f4b1d53bda77a37ca1fac5a50b4e0fd26b0c5a51ac158ee1fc94209ca7394c7064d619ac217b42ef8d749ac3168c2d28d611ad14836706920d1bed4f2607693c8ac734a44b1bc3fd092558d6b1a8b4ca313127c8c45635aa9e336ab19d6311fda05b4750563182c605e4746562bac563d7c0bc8e7aac5705d4b15562f8a82336429d8cd0ac5b553c5a6562b82fe3a82a27c61b289d43de2c5858921ed58a634a869b1a254ffe30d93feabdb11fc15350eb9e52110c875548da1f643c421f8f2ea8cb19ac2058462a5ab4e2c28e516980ba018428d51538bbe2dca8a8c6650dde54c26bcc3f307fa11626bbcd7706e635dc31e8653273e21541bf92d49aef18f4af691f88f670a843d995429adb0fcc98d84e700520f3a69dc64703d25192689c04d00a213da675c6a522a132ae19d826c98d719348e24c23ab320daa1c1c38306fa42d2409c3f122a6123c22586368e97198c19f81f522ce202c40991130e96487c1bf916897a7192c887427b85da523413d48039a7614a44014b5f86461a2a053c0590ea61f243b380a7077d09de32e82769007200c5a646818cc21a02307c6e50c1d200e6758c231a7605245af83450a6a35dc5e987a9109a1d2442c951f1a2614cc63591a1100635b42b3928119552f4e1a292d72c552d7e6bc8d3b17a658a463585351aee1cd4ab38b5eac5314cc69d4b5f85de2d7a675d6291aee34ecaea852f19d558ae8f88b5ea58305c47564f1b83123c6a401c80317a50c162b1849b0c1e4b0418288510c221c8ab14c5351a75535624d94d4ab3f0fc41e9557b8e4e4c9a8b3c6e922cd183624b86e50c191eae1a281490f564b5a9cdc5a50de60f34333959f0d66176c078939aaa3f0d142b186e509360c8c0a485210c1e547aa9dc59d2af54c0637f870910922104a9d95328f4316942d185fe8d031e84340868726011a068bb86810f414dee1ab937aa8e318f438452f78e92215c3fa884d068a4bda1a9c5db0bae0e3ca38427786a6487c0fa920f04ed0b6e36782daac4f0e9426552e18e7e4e2a8b3c65b22cd3496084884525c12f1632587158e7e1c525a6cd25169a0bbc5e2525386660adc9294d57810600b2692cd2523e2355a692c5351a49566e1a29463a8ba566ca318708ac4b06f404481c0ac471b3c01e803b05b91ece3d98386abcf532c93e46cf8d9e579ab10c74124f9148e2918a12ac3f0bcc5d7561d85e62e92989c1d126264b8a3bbc0470eed586e3a08078ac33167413c881d1da1565e3488520a4cb1b7c1dd865b24c9544e19595969da31954a89474d82e63b421fac3f507a109e637f874c8423195c108804304f1585e31a842cac2b1a6c34a850f022e13c25eec2f317b9326e2ae8c9aac27532c39556118cce0f34acf81b108c5515e36d9456a2bf457c8d955f585e62e32a2bd45726cd49962f0926486eb190436d86530bda57b491195f506ea51e2af6c6531092210440291070cf20de49cf55138bda544a937d26f0bb51b3e2a386ce8dab419c2c790748d9f1b5417986cf293e57b2b07c6db064a488c4209107068a1c7ab06c6530cc22a62b05c53513e94ba636d958f25d24d9ab04c9fd0a4e27d2b02c155262a08e413552f78e421c7c30892f6ac030a7414b5533845e54ca36ad6050daa151cb0043558dda0d52b03c69b0d2a13da8d5c56723551f7e3ef84de8d1b0cac0a087990d1a49d2512c5df14495816b0286cf1a81581636786d50a5e14d467856038ca61c82b00c535199d1e4e3a0919a84f308bc19282a124461e4c13c52878bbe20da92ec6e924b9) (ReplayFast.packedGroup 6 0x368c6fb8e031c120ecc3f984d9084235942198c468bc703240e58e048a0b381435086ad1b460fb427b44f38c5a187421944358396361a1f6c45107b316942d3930887670ffcb22421787120ef2089c78f021d010610b81130766363c020963d070a36da1d9cd8f008258f40898d8104ae085c0bd8db8842f05d408941039c36094c709405981a6597a020c113039a044c0bc86ad0d32363c02c83f72842131c25580410226365409a81631b0a593c6bf8043017e040cb2283851b15040e6ca85a30b4a36641f686f5043a47944b7965912c10166020811300b205e46ca4059822601640668d8f0b46169c30e80410c5a10c41d783ef07f60f6403983b3095617fc081817902c605ec6c88d851b1a012489e82d5042d040e08980591b1e168c2d3861d008218b421883af07de0fec1ec807500e601841d984ab0bfe00fc60b821d099e10d42d185a9020600c458581f105aa0e046c6443591264eda081c135019a4eb48e087e70a0a37f4b27810302f23642081c61d0c5a10c49d684d30c5a189422e85931b563204b3240598082044c0bc8d928083044c6c78c9f008203340658e2704ae05ec71940419b1e1ab434c8041098e508403085a3252a4ecc64f8113007e305c02c816302ea36ca02cd3b91b7a1ab434c84c725de4eb435085a30b4a320c27993b70b36016465d85471a1a344449985e30bc2507a02cd3b902ea36c2020c1032766363c64f81130c4a18b421a964f2632320c41f84ab00a24ac4714845d082e01046d784af1a9e23fa020c0511906335c97793ad10b6218402087d90fd211f47258e411b92135c28040418082168c2f985e10bd6217402c45f38082168c2d2895b10be17cc02c48618b4616942f685e512b5216e0288c8319ae4bbc9d6885b0fb21fa42828e4b1b52390c21f847690b718b4312805108ba013c0208c8319ae4bbc2d28dd71c36016442d886110be30b46b84dd79906335c12982571c2601640bd80351c2937560b18dd4886b044c0b181132766363c64f8ded1bc210d40bd88031bb219d412b8dd69bab05ec6ec41039b1e327c9d992ef02264eb401f86ad0b4616a42d3869900e601c402e806b024a50841d781030956131c4588ddf03e2044c6c7803f23e637f40b18de51baa37bc6e14dfd82c610d26e5c3e908ee1f942804da780be1e8210bcb0b1b3236546c481350b12085c3aa4cd7826a04a46e54cd589ae1d52616c6751b4e10fc7124b5b870238c2585c035006236223b9ccd70bc23352257ce55279a391a21acde50dea37b2175c5a51c7a2c2cb2c85ed16b5077e2a395c28227044c6c786ad0b46169c34c8da305d6501c21a81df185a131a0efcd8f0226368c21a82eb07f61e846da81310b4e168ca0384ab07f60ebc025803f0c5a18742d48223044e37d46f98d530862020401680df01fa077c3b944358b46169c17583fb075e501c025803f0c5a18742d4963d1c0e12bc702843107d20344040802d01be039407f81011b8a470c9d5812d0412088c1148df31bea37dc01a82e703a2033c21a42eb9c8a0baa257cc9f1c02361a175c2eb2c7a381c7028e0d0b0e1bd42c98b4c85d7383470283eb1b6a12bc6c380c91c7604c48a58df30fe637d40e88e0d042e00d401f92210fe637d4069804b0b52169c04493c9005a371406f843505d6597c6fe4e3b895e452c66ec62f0c3a09a2257cdb5009600fc257812719ba3712257ce05095e033c3b7c76f1bed33769e48e3a859737f46f987f31bea074406f808101a236d46e282eb04ae1d6c6fc878305951dbe6da825729d112be9fd8e0d229637cc10b80351c0a0fac96c91c10fce1d4c3ea874f0ede012c2d385a9007e020401680df1b6a105c257963b0956354c07e44af9b6a0fac35685a30b4a1a6470384c70b0e12bc23e8cdd0a094b6635685a30d3201240228e031b8a0fbc94a963f098d452e316861d1c8a452c6da85ff0862060412e8df8a2973834722963d1c0e1bd48a5825304a2361c0c18df8a29748344014e45985a0fdca108c9f1b0e1ab434c84c71c03593c0b68dd0985b58f46168db49b8f11442e74b0b8b4a2c2c71e4d499a922d326a7ce4f087e391a3b5c4370ab6328a2ffc6ad0b46169c34c83b30bfe0eba089cd8f022637447008c9f1c0a371c20b8d4f1c061dac7044d4f813e189431685a51a9d371e64f8e05013e189431685a30b4e0ebc1f7845d1c06166c6e34e019ba205b46c34dc7887e30e26acc5292cc1353e22f85ce993332646478535194132662a08529193130e66a78e011871353e299854919311dae0d180c328221dac3ec857d27e5327e2d185a707ee5902640ce4d087e39123ffcd4f0ffe134c26a8dc68fff390c26c8dca82271ffc04f8d8f0c4a18b47048db5185a117c70280c3088216942e78e031b6a30b47028e0902fe06042be8d871bf2095c6408c831b8a1364a7885a50b9e452c7018db50d5a1a64a1084ab098e141c0894c83809a320a640c6a10d5a320448384f7190703b46ab4c2d8b46169c1fb83af084e30b22ffc3f9098d11e62fd920c8227168c07081270b4e0ebc20b8c8908f21dc43bc80fd05e2044a23cce050b4616943e3800508f208242ff920c985b05fc6c347ff9c12039c6c786a10c4a18b435687ff107e020c02892291a2650340ac845925b245fc47f89030ac635823ffcd8f2c7a168c30e85a50b4e)))) (q (q (q (ReplayFast.packedGroup 6 0x180c1aa908522010d5638c878f0f710ba635c859d002a1b6c29b84f90a0e0ba4419936711e90ba647480150df6441c3eb88ed0fd2126c26e871f0eae0ba446142f186aa13fc17882f3118513fe1aa84ff0b5614f42ae84ff0b560bc400a871900c6019c0348603092a1cfc01c803f1d86439420e90fc8cb30adcb11453d89fe0d5400a85250a6e13e429e87bf25d2255229ec06500d213fc1aa85250a6e146c27c86b9002a1b6c2d580670a7a1bdc41d8833101e441c32c89530c064b1232cc015239e468441186590ad60cf41da81f3096221fa29ec5dd0bc24b144a94537807600fc262435585e22d3447b83550a7a25f227fc53709fe254229bc53709ff1b4427f453785e223bc29e896706ab1b3427f42f1802a1c641aa873b06aa14dc46b82f10a6e00f488b87f312a217b44aa47f385e214dc01e91170a4e157649f85ed127514de1aa853685e30d541788537969a25f4293894485e300f40338069222e180c843803b1f160bc416488b90d9e13fa178c3550a6e13fc36782f08a6f35dc00a44ff80ca00ec01f806909fd0d56032803b007200fc03486cd27161314265842f093e163c28d401586aa00543f944ff898a4b7c26544c989fe10ca00bc3492a69005600a8537002e1324aab88890a6e005c2649557002a236a264c065007600fc03486950991005e29b801500ca005c47e888911a2046c433886b118e21ec88691af0e6a21dc44686b72b9114de00a88cb11fa21bc468878310ee21ec2048561093614dc29087f5109a157247ec8c72a79232e00a88cb1112236e17988669197019401d803f00d2552428d84c489931a8c378851b099122f60d1819b1f59229677f819f1da91b1645288bd05de234a00ac66d00ca00ec01f8069098a231c39588cb11b6061400b88c70cda1cac01d803f098a234401c80150a0e1cd42c7842f02b61b1419d8323114a00e401f88f7038640f2452c2f305ea229246dc03b007e1b3cb1188d98d62132a468c8c7256d232e28d849f09961b343a048c7807600fc439c6950d46132a362c01700ca061408e803b0072236c36288c090b73f7c96d8fa48d8b070c086923a8abb21ac43383232a4114de0a4814310d513fe205849286ab0d543f944fb9cde3d440af8f40896302bca24946686ab216c1aa8017002a05621aac85b09620d5446c88c700ca005c9229353023e2454439810d26ca24621aac4fb11c2234c9229353125e22241aa897d0a5a25121aac64312c62514362835489f7019403492450a320bcc01d8039119613ec8088f8702ca3afa258c85b10ba13fc47088d32996255c25889570cda1d0429b88f708164ae2258c90d00ca018c03485790a3a124c401846b067e12c41b38889038e157483344b1807600fc86690cf09623dea27fc4ff10bf0bcc46844ff90ba573c42e806700d214e427f86030b56217a27fc85d0a72019403485790a3a13fc01d803f10be17b47c284b321c1235e17988d490bf0bcc467864311a9216e42d885d918e0bcc48e485b8fe60d8c92091ad066e57fa3bdc3370ef50bc646a88bf05e225f23f9c98105e6235a3f4c8e90ac623b23dfc7bf1272156c48047d987a213da3dfc5510ace24120abc1570ada24223dcc9210ada24023c7c78f0ac61584488478f926a159c47e4783807600fc28384c48c871b2c321477b846a192c9cb429b809e012c31a862905351dbe3b7856b0ae6240a3b7c8710ace21f23add4510502174401582008be703542f946f587de56d22ffc14d057e52422f9c3f108a2123a2f5c0d507e211449e983d08bc7456495d81fe8b230d441a18a6c886b443493e83d487674b9c36793f4873b1c04382833a859712dc25f86b2853f0b247bb41e389f211942c840e381c6436c21f90d481c7110c22090d280a7072c0298dc480af58bc66c937680ab0c540ac4053886a072c02083970c5a18740298e050186368c21693fa80a7072c16584350bc637dc14f81cb086a17ac1658dd101c60ecc35686af01ee02ec01085e31bee03046d185f31be6078c9d38df503a201041f68e030712027420b805300ae015472e965d0eb61e443c187b90ef64b8c1cd9455058612ac9738e0683c7072c02083972c9201040e584350e0e1ab435780f70bc637dc0608da307da380c1c480210176027420b8057072e168c30e85a50d320e743df87890a8e150429a8cc91a3e34ac26191c528124c1c71081bd03c6087c6b241e383960154317861d1be6099c0f182c32ca1178e6e882570bc50ece0e58dd1086a01041cb85a30a0a368cb2980c11bee094c1d996492caa06ec72e89bc859710d40e58041072e168c2d282cb1c0a17fc6ab8505009e01446d180c11bee094c1d996491aca256a2ffc1cb086a039c2ff8da301821dba2ffc04103960b2c70280e71b6a12cc1cb86990d5a132c2f586a107da380c70484f709b214d465b42cb886a072c02980550176030c0678da31bee1414b2782532cbe0b2a2f5c4350bd6166c0e58041072e1ab435786990bfe039c6da84cb096606046fc825d05ba354c59545ff839616946ab850500c2013c02889751b46359406096451bed17ae0e58dd1086a01041cb859b0bfe17ac9d996488bff072c2f9c25d0bc517ae2d18d310a3e38222f1c16f1bf1141601c85a90b4e388a21ac435018e02f406481cb00820e5c316861d0b4a14142f1959f1b8a) (ReplayFast.packedGroup 6 0xd148bb911525ad07fe11a95b682270b6415c81fe801f4f9ca0a400b98ba313c20b854912110026106800f0ece028c004800b022524861b28b80923b0c8c90f491b844a0b6248cc3f108a250d217fc69105fd2456a5a92950f7924361a0890c922308bc1928657054218f494587a7109256f43439470921b0c9498044078dfa101a46fc16302de40fa45dc40d072922de06c848e8f570fdc247478b8f1614d44a1478b8f1625ec45b891b1286192caea91f126b2237c45d87ab12fd22de29789428f171e2c4b9890d23e222da486c2f512dd1e2e29a893c842700d4023878b04251f2e37483bb0cb61584204849b0f961112484cc5d1152349a00ac0152c8d241e00a95da874700541d147a3802a1e8a482c0152865240e00a943a9203005489948fd802a305a47dc01525fd23de00a92ec91eb005491c44a5802a1292477c015231d024e00a8092872700541c948ed802a468a474c0152325239600a91a4878700541e148e1802a461a016c015005901de00a807691bb1c140aa412d825a335246dc26b047608e40a848d78d5a568c02048d58e0655da469c29927ad23462ce86c7056220a2467c6ad0d461aa434d912e840319b43328200919b00541fe91d6919745840d381951f611f46220857d035211dc3e8807a84230d0410843b3827a0eca182c6e50609231e3588cea8eef00d43bb48c38c763b42460c6b924c922fe38c96129173553c5cc48b58dfa54ca444c63b11111bee35486fa880b119c20248a98a5231623b5c7190ed50d4e31483528417082c98948a78e32579a450c65b24b9085e1ed82168c870adc321403f87e600fa44fc6532bed225e367929a912b1b3c94642d98d9e0b6216fc6cf05bd1b5e36786d686b30d64a96488d8c52540a444c65123951d7ea10875e874f19541d348358d7220d2440c34b290121fe1ff941c90f700dc9e34877809e4c5a437cb4b0081049e19f9128801b06a409380e109b200346dd486b90d6414483a81ad1e0521ae43590d1032a3cba435c199032e3c72433c37b208d0b3632386d10756445c0ee81e9059a573442fc0150756128c8d29193013210ca41dc6e52b351dbe0258051054e1dba413d58f244e16ba3f4c05d00a2013403086950d361b34a4b44d789ae3caa3b7c7e90ede209c4408907104620ec028804d031e21767e6843f1f9d20ee027804b009a3c1c76f82e71199209e3b78529120621f40e3882380a2012c8338eff087e417a3f9c58720cd1fa64ac8529129d1f5e852838520bd1ef623f9247054e4e4c9a8476984be092c14542dd8d9e0b721dec4370ed6328c2a78a14859704f416583b2814b00bc6a0853318dd00be2a4802e801b1da43de80a5001a0ef2109c21304e6505a3dfc031017a1d123dcc4bd027a55a23c7c09d04b64f9a037c06f265d1e36057866f06c2498a3c1c6b70d82333a3bdc9f50a8e284a3abc56d0ae627fa38fc3e307d6435a37dc13d096e0eca202c4050caa1112362c0890c111a067bc81711d6d1966012802902b1190e367833305b117061c2837920a116ae06a93308abb02240ac441d825a0442034c47108ce2faa01fc4e7263600a41e9403985ca38fa017c53518ad006601b841d07c649a200ac015003200bc01f88a0805f00e400a8019112e225415a855d005e0c9432086bf00d249d201fc6c5007e1b4a2aec039002a006444b833f1129006600c803911c20bcc4604019805e1b1401f832506821b4c2ae9623055e56f4426884b244600622aec03f0d8a1b4c4b1802f28ea234a01cc6590d8900be01c802e80cf57c419740639e9e0b2480c403d85ea200a01cc55d002a018c01c803d00ce0ab4132455d86721b1229ec61b0e1d14de31d961884ef08bc13b44ff9e9e13760bf8e9086eb07d48b340e381c63c84791843d1e3d0d56325915c85e30d6c41342e98c760d3c33091cb22f6468214fc32702af0acc98140698292227a032c2c5053d00ee1ad822f0d01006617988ce802b005442f8156802b08d400a801902ae1adc36d8039007a00fc329863d007609a49cb829d063e51c43cc8849100a19e42ee85ed0b7e0d2c467403b8076005400c81570c9a191c1ba803b0032150c4774019803201a4174806506aa0bd43218015007200f445a88a9046a1934134877b11720a7417888a686ab0ba419c947c85d3019400a8039007a00fc4be88fb046a4e04326826912ee0a7417488bf0da60ccc4b388e505e30d149a342e985de23520abc01900d32474297894480cb151401dc01910b900be46b897c803300ec0178019002a1c64033806902ae0ba439c860305e214c403242f1807200fc87284211d850ba601e803f05d1055e01e803f02ae0ba6368929282af00ec01780150aba24fc6bb894880cb259c2f68976807700ec01f84c509f2190c017801500ca24ec49f95d528ae0d1446e40658a660062017c0190a66251200cc2f1002a00ec01c803d007e019c034801911ee445c1aa896280330bc400a803d007e0ba400c88ef0c86170447d85dd11ea1adc32986db007600fc262878309f223a437b878d11d90066255871900ca018c01d8039005e006401e803f00ce01a488b84c5085e1e0c232858f08fe180c4ae8927079e055c76086d522023e2487190f1025e03142fb93c685d30bc400a803b007200f401f806700d216ac1748355898a10bc3c1858f08fe)) (q (ReplayFast.packedGroup 6 0x4cd480e498980da01bc30186ef0cca176c3688390930f0a844c48467130d39861c8929328893976775818f1f2939461c289fe9c97260c17a89929c8b19d4a8c4e43832e3b4a4ebc99f08ce275a720cfdb1de601fc81a4e3f8c0217ec11395449c7b40cc1bf90409baf19ac22f8d47854e10441e949efa016064c7cc49df808a375a4ebc9e313be277446089d6933f27bc17a899e9107221443c888b10e22304441485b8196351a11ec1cf0cda08f213ac85b04ea3b940d38f8c9bef37dc7ac4cd599aa351a71dcb4d14021b7c5a68835142d38c60c381910326400a6d9c3811ec9363e6d98d8f032e3eea713c37b1ecd389616483dd0eed388e7ac81691fc9386e1cb804104ba098c12785bd27e218da70ac7030e4e0c1c3594cd5819e3352703c22919913806a00851a9bfb27742388a169bef3d3c33a8f5c9beb0e041c290949be754641c090989bdf17546f2c38f079d1eb675890b7018a10842d6c0350b5a0f9c3d64ddf85520d9c14d80769bb31bd41c590a89baf01240238fb29b93085410e9020986701146194dc5809e088403b4dbd85923a3a6ddc465228e0fac1ee93ed20c136e616382c9203536de81c81871f7936ce6c78ed69197232c78e9051031e3f22619c0431da905ae0b585f798662d322f8c5f70be217a46ae497d809625f25a5c275169606540c88ed29b631afcae440398eea00e26d5cdab018a03347544dab9d22032481940bd9b5636c405e49d588e211ac4ea4db18192030c73040bd9d3602f477e4dab818a033405f8e649b530dec84e4d998e721c9c0de419b9fda3c0c0cd8fb09b2b3d647638f5b00fe3cf253ac8bd14e936467d581a920cd363e0c781931e19362e1bd90a09b0b3ca40c78fd09b030d9c0e049ff917a27fa6a3d2f525e23c2a619c5e51a8d05ae0b585ed186530de46a8c369aff06ec65d81be9aef3dac76484431ed135c67798fa1035240d26abcf6706f63d3a33fd0371eda05747fa467d8802146a302c67f0c0a19f24e9cf6702ea40ba1a3c9d31aa622841a3834116ed22865468aa51566264c4508aca9aa718f435b917c8993132424a4d118c3e18c42184d09a4461afc90049358d9e24d489b86009a0b3d6479c818f1d9933ae14e837f22053366807906b030e3f421fdc6a507f654c4481838b074a49ba53acec51e7a063c7994963a706258c53a4cd783ce239266ac0c11df93326300915100ed32ee381811f0e4e03c264fc1791ce9326e0ba8f80872349dc1e783910995320ea9e80b4825b011409647bf8086320c3b387630ea61efc01b8e7299074bcc03d8e6699033f640c78f3098bb065c0c78fd498b3065c0c78f3a92cf06cc8f7473b81b212522c2c73b0b0915364b3854c989f0fcc273813b0a351cee38085790e061cea623c703186f1c0439d45538aa6326a5dfcbbf185b0bcc6a14c1babea325a2c2ce511c22161472d4c1783661a22169c6cf05a61aca5ccc20f043a08648444b8185021d72416d2a7005905de27d8177105905ae401847108d630da0b3c16702d639a227dd21909f52d460a0814318012d2e7c98fdf031e3ba213ac2750342062c0ce8ed484eb216c0c481871db5002613a80089663057c0ae8e7a917b229445e8187031a3b7a006c44300192c2e0e189ec957b398474e8e991cd239f474084430262447a452cabd117a229255ecee51f1a06a47f449a7838607344d34ab99572107c20d8eba9573437c2108ebc95135234220843d1e49298e10a821920f100661c48018943b0e840164a15813601da050c1f50ade0eec0504a0983063a823f5c1691ebd1f260a587eb22564a8c884479f91d245d23c2c33723051d862d186470c6d0b3e36782ce8cc719a495c45b7969a14a450842ed93860bbc8f889ac84f7039c96e40a18142198c176827b0f3e185c3c2445d8c5a189422e43bf848e09641454001887e00049f2409587b60e2421f8095077e1f243b043ff81b60ffc247428583a60a1402783fb0b6e091447493f090770acc19086c31075281e97b951e917b062445e49ff9dce3f6c0c78f8e860b052418249f583b2080a4c0cefd204a09d4819497f8dce1b8c3728ba892fb034c03b4973a64e25ca4a7c94f2b2a27324a7c1411a09157e2af894f143a34242b28d2892ef013c11180768ed715e43b54975a64e1acc4b9d27b02b125c632b86550ca22a2218ac315057e054a4b7c485090601da4b4c6210c36012c028846292cf259c2a88557165d259e59d8563166115365a88b470a9a2ce24a7c94f2ae228224a7c56b2afd24ee49d8e95207605f47a9493b929e05cc49d49639572119c543406980d22f8c2358bde92c33fdc8078675202d2576057939c8abf25742af85590aa634024aec95d142a1534503495d8aae15444ff495b8c46186c4b44959806e00d40188ea292af255c55e8c1a92af298c1ad835714a11dae3b585510abe27aa4aad3f7058205624a9cf9b031e3bb2146c28d246e18da4a8c6cf056e0cd4a13494fa5823dc2180c22f06b60c024a4c2b306420bf24a2c5e500cd24fe2e7953e927b1acc261839700811f06a12937a89a31b7c40687fd2262172426886f68d7305cc7504317857e053418b45b181ce054a0eec6b90f8216c40ee82d892773d4c0bb8e708c1b1b24159860c927301cc94f4935844e0b72499d53112e124be2ab85631a4d249ead584c69213) (ReplayFast.packedGroup 6 0x191c9498a3300be09a41d29333228608ec481833a8453341428885130e06381c1288259048e50e4114911113120aac31b86d1222e4a4c3ad959307190d1e1a3825f1ce53c460e185f49d1f19d47454e738b1e35766ae8def870a3cfa6aece231dfa19d479f4347861e1ca412f8d050a22144c38184f904a2096412386371aba37bc1a34d5d9a0a1b3c89a82dd19760aec15c88d927e223a4025805b03763a3c5aaca7502ea22921a3c511061e1c9c12f8d050b1e144c38184f906760d94183808d02424ccc21795b31ce63c340ba8a74861f097c28881cf07aa0c3ca228eb10c02444436886472526017c1a38269074a0cec11d876d92060b72187c30f04a2163c26e430f84be0c3c1a3833b05ba1a94399861b24150d1e11c95730c3609a2187c30f0976073c12f85110b1e144c18f829d24ce1db4a6d82dd0d4a0aec08f8733037a19b40468ed11e160d1c6ae476d839e0c3c25d9267048e097c288858f0a2613e419d9563057e55cc08f9351037a023473982751e190c3e12f858f11b221cc399862b063a0cec16e825109b9097e288858f061e097c32382590c9a1db4b26830b05ba19641d788d88edb073c2fd84dc861f341428885130eda23644398f05039e2d54758830e9e0b1c0cb26872906160b74167943f27d12d563b695b310e6163c46c85110a2613e40e7873307aa19b426e825105ba2d549ee808d085e3c140e18f0d8bea275c64d4f059e0a3c2c2a48d6696ab28f48f6493584e62c6a3b6cd050a22144c38184b524ee1db498f944516aa0c3cb268729126a50fc1fd890300be442a187c1cf00de4444134808f046a0c3c05a81551e0f4ff40e0476d897612d468287030eda1ca43938e152a2d1db693b85d509763414288858f0a261c0c3b6833304720c3499987250c6e4ff426e926727e2105c6ef808d1e0d3c2e74f817f1eb93c1e78281c30bea0dec6ae4f059e0a538c0bf94e49e0b02f44cf85f51dd611a474f8faf20e61f447804ddf838247b40698dde89bb389c6fb936f1dfa19d426e476d89560cec16193fd0cb205540e09625030a52a42ae890301be0b74128876d13a53bf66fb817f1d3d1db671380399daa37dc9b780fd0ff600e43b64ee79dce0de41c2904c9dcf427c1bd90349c4f05d471344a1a87a0e342504b558da2589a520c6d12c4e00b2518c6d10f0d0a5633682948c0f0a845208a31145e28dc9c48606948f291c2388a5096a70984a054a338c4254ba250c4a10995171e25a8ea9075d09ce5aa85ed16a501967f8867500c9029e02490b12186422c86090bd1ee63c4c139813107c2171c22180330182029a450c67f0542228417a8a32872b00b447283949daf3b5c9b74ca58bee17b42f2846b19493aeea0286d103e126060248df720d2260482e8efd1dd63354812803302620f842e380a69b731c648398feb00fe3c02162cdb91e9a0b147a842c7858e3dcc164907c947b04ec9fe4a3b9dce3aea519c8a1147628cc51e88c1146d30466088f589c4f0e147134eeba0ce3bf4221905c858f0b1c1628f62962f17dc2358b170bda2c6a773cd6723ce0c948a94ebb96ae359a032c06520fd2d5e51f8b5710922104402912b2a462dcca378af896af488c8fc8b569acf359ca668d5e947f28ec2f68a3e98230b2480f44158c6e10ac20a4bf18d8651c23e5cb73180e2fc43e58c108093012402380431e093ac620091be9d433a844f78eba9ce7163c27c8eb0806300cc01b80311ce53b6e36894a503d2132c8a888e49b5717dc0e385f4818f36ac06345ef8bce17bc87483db21b93b5e1bd838121613b56098812b1e693b4e769905320ba415474d8fab0712108410c812b24d106460c8818b030e3ee20c8cff303223e3a4edc9d513b53b4e02480451f953b460dd82750be93b3662e8f2d0332064c7e34eb19d623a42046c0d312fa0aa405880b7004a0234764c3d32bc136262d68d8888f3169423c4e979fc205b474b4ebf9fca05b474d4ebb8376375c2fa83d51e4e43e48748443133d3ac60dd8dd7114a275a6d5c0cb1b55082e173820a818f36ac06780c71d353a562f885e70ea539ae0198035006239aa700d02f206a06ac7d04d918bbe17b45e74d8f8b1615fc87c49ff93fe061c0c68fd493ff3e740c9901293df22f44ff8e950cea27ba6b8c2a707e6375a239c4730bea41a24e9ca2513a50d1e4b88346944b28946ae867502ea3dea6aec1751ef9289682786752095287e6c78d708e3f2c245a641a79e02069c7d745f5944a28842f28a1e834f069c82745ef87ba1c7a2f3c5ef0bea179c6ae45278a4e285a682c69911ad0b8e1718fc305ce423a171c2e505c63ed2293ca230a4e282a13acb4b04e928962f68a2491b31a7446c49cd9a0a05d46c88efc931f0ff406c8e01092514de5a689db139a263c4f68537142d37f6311961691c317ec6e4447380d2258c4ea8dfd169a276c29b89ec88df11cc23789da81ef03dc4704ea98b4e4852751cc5d1e2d3a864eb88bd13fe19d474acc5d1ddd3a4645286d51fca147c4d282f514213a3e02f91511106332490b4e7b9ff63c4403f90b8990703440408c83260d27be4f78187031a3f3a732c0d101024c1c05a836728bd15d68a385750ff73e8433a8fae8aeb01140958e650ff615d401b8e75883652da738c0d101024c1c05a8d992a7915d682b8fe10a3e15d2732c12b2826))) (q (q (ReplayFast.packedGroup 6 0x1ca439393e70c6e320c04e8425222e132c05d80e90a6e09cc939839124e109ce39a82992c6e1c6427c8475023a27bc6d58472823b22942fa807e81d304ec65d40b38e6a0a64b1b8719039e03a408e8475037a45c49838ed10cfe28941be807f9fd641a4780807f20e5001e03191f10b361b3438180b30e4e001c047c13d24ad001e0598729011e018c39a82992c6e192c2cd86cd0e3209cc06385fd0a6e1ddc11a92b904d248cc14a800724e60e446f788a50b6e0bcc2e9477780c6166c32587350532023c05986cd0bfa14dcaea83688ba736540bf8abc8a6f1ca438181bb06ce48fc05a427381661c9c394808f00c61cd414c96370c96166c366870309f2094412382730a0a18dc1b38281050e0aa41a9949b08ea0a4c6d589ff08e7363c1768a01161628644608a16852722942fa81508167023c0318735053258dc8f8859b2baa1b3438181cf08ea0a4c25e813d020a22c407595b3085e00840de87250f9e02cc95c82751da214dc6c784728527018c39a81cf08ea023c14c96372baa1b342e985fd037a274c3bb824b052602dc13a82ed0ff6179450c852914191fee33f837d02a11dde0de81cf0c961cd48b88a3304d20c3c11a928904ea37bc23945fd8276146c9ca89268ba7018c39a81cf08ea023c14c96370d9a13e49338273037a141433692b90e6648cc43982751da20e5c0a88d8f1c7514163ae93410a3509ce09d851b07f24d0409088732a79023e03191f101924dfc04740c98c96166caea86cd0e065552047c0630e6a28f414c96372baa13e40e78475019209cc1258293011d0e962f289be8527073c336829284e7192c1348235011d03260e7864b23e2166caea86cd04a2499c0aa81cf0e065894ab781c127d254f4154828304fe249c26586d912fa17f41cb8125019208a46c78b4d106a32746818d1f0ac239da114c1cd0bed03261148e9f1eba41a4830902120520324712422984523044171827315d108a62fb8b17194a11ac0c8c2ef1721018e0318740823b0a6409d851b131e0fe44398c830e6606fc31493b1023903a63818083262a05540ac80e701da3414ab7866d2a7a10ac439408faade0552031c4f90a26163c2888063097e12dc25e808f04ae098c12e929301d204041688333226e17ec0c882290a0a11e408f81bb13de17d47294229a26e1c0c3598727283239c476885d3045108ae1c285fb1b1508a62fd904f06f240da0c8c1012a3503a6082913d067622c401480e91ce2558c1e7913703763854a22862d08f210b4750408f80c612f425b84bf0a22163c114810105a20b54369913707aa023c1158cdd226e17ec25587030d661c9ca0c8d99074a16a42fa83850321174e2fd8ed10b530e146c543a5818e17ec470936f1d2e1fec20d812b10f63f8c0b68e988457018c114808f097e12dc1689137097a1b4c2fd858f0a220f542f782d502020b0c28984ab09f20e942d486250d421ccc08f881b00a6384c3bb804b1142174c2fd88fd276e014c11548a19aca59246af85351a551dde04981bb012a220c6cf8dc3032637a21d2d1370bf61c0c3598727283236640468ed102a20dec75c816d2009054674f816d1fd5023e28884bf096e0b4489b83d505aa0ccc080870302a205540ac808f01124e3413481c10c3a1c9c3594151897e12dc1689137097a1b4c2fd858f0bde0b5419981010586144428984ab04b2091c0a885a90c4a1a84b278733017a05644b3881b00364edc7098095074a174e70b8e1d02661dda1d2c5fb11fa08ae0e4804102f2106c6c44095808235946d18e051c0602546c341518e061acc3928727283218dca1f8ddf02a108a625b84bf0a26041489e833b01d2558c6e68e14840f36bc72b8ded00fe393a05dc08327d1018e114825d04c6095c68285110a261c0c38c806301761b3c16e83911cc21a9415d94451906047c88b83a51c52240c9f380830cda1ca46bf82751c4e163c7398e228177018c114825d049e098c12b8d050a221c0c19d80bb0dde19940e78637060e0d4c99982231cc21b4430140bb9a0a144c38c85fb00de1b4488b949d013a4c549fd8295004235fc08f8f1280c708a412e824f04c6095c68285110b1e144c38184f90262018c367913505ba1a9415c88d905764cb46418347023e35fc33687291da209d4103867f110608ac51280770136261c1be936e80c714441148263049e04c41ea825d04ae34142c785130e0613e419d80bb096a12ec2de8e15068e1c94336933319060c348b782bf037e08ac08f80631696220c50a8f0c80c737dc9b780630cea10c60b48fea868f093c2158e1a82631c0ca8385d51bca174a05dc22910e6320c19d92b704ba56cc46c826304ae14442c7851309f20f5405d956306ca048409889ef0bea2282098c0631c4619d46dc40bb8a220f544398c8311b234142c784ab1e0a020c3998629085a027405d8e2711c237dc9b7813100c619d482c9061083621ea031d031206e40d47798063088624d2187c64d0861097e0ba81791cf108a668285110e060c3c3948727068e08a43ad825f0d9e0e4493881ef0c8e1b4c16e826904760fea12fc25f061e1ca4393834704523414288858f0a261c0c19d836504720d8c1838121266610bc78b8227264226246644f178e061c6451987610c0601b405b8f139bde3a462c78e91114a39ce4c38e408eb717ec75886010da2) (ReplayFast.packedGroup 6 0x38a0ffc8df201104c612480d7227a039c0419315062a51ec16388e902a605641b2887680031444a1c8735002204f4003800101a625f415480b50112025e0428d670662025600c806582f2058c74240199d2605b47ee400186fa1444a1c858f002212dc09e8893097a001c00c813d0a2237144ef858f0e6a12f4a1c84ab017a17bc0428d670662019402481c303923604156822500010066449871900da0aac00c81bb023a0126788808480331cd42558703227a039c02487290e4e025c0aa8895040a18b49db80951e2a006204bc04909561c0c0c28365040a277c0ac8091003317bc00c8085810a05e40bd8eb4810b3a7c0c19044803302f46b385f1066201940e48001048a01045ad8e3300323632000c5f112b23a5400087ad20f900063b381791d5e398c73f8eb309b20002032c0bd1d263bd481e90411f461f44821404983824a0c0aa4011800e004402493a10e81012600882992c6e001c042804924e649c428d839124ee0f3c03886cf004a00ac1c781f1058e0992024c08500220a64b1b800708ea012409d81311142025c38c80648093001c0988011010a0a64b1b800711420a6404b84751a0a1c640248065837604744f785f50861012614c806504c2012204bc097262904c609888a0812f51a43a040858022001c450825b009344143a04011800e1c0c289851100921b44323839105ae004437791510cca17542fc85db19920214135826504760f52042c6471a0a4f9c04d8d3b11c21f3c0ff87608023144402486d10c8e001ca5283ab00224fec450401180921b442888647294a0eac16b8007130e00440378eb1013a0214133401180921b442888647294a0eac4c38e291a0a144c0088d7f224e001c69d82d70b1e1c0c38c91350b7a09340f68077012e0e343b0866d0e52080474882750b520b8c79f42d78a22012436883910c8e144c00382d70dde454433281cf0baa17e42ed807701ae241c69d915685af1b4432391110b7a094c45040a78c8e03a40e791110b7a0894090897d037d012600885110b1e001c4c38049014e49c493b83cf004a0e3c163806d0c060572163d4230139057679f84310cea0e1471e40a78092004439a858f000e029a098cd050e064fec6418e210e4a21cc212934c80cb1c0c99f811f00ca00840778727013a4ccca1140a78bf63cfc21886751ace0cc43a78f7302ba3ff2024c98704921444a1c825b0262094c00887350b1e144c68280070e3203cc6b385f1009239c40dd8f1102390126198863d06fa035c6e2825b04920a7425587030e32013403b82a91c4225c402480a727ce18dc032809d084a0cf407484170d6a51c4424884b100a1ed433d8387019a39ec0e485ad10f641ea053c729037e449a032c1bf0241004628885131a0a001c381898701060b7c00886d10722019437791510baa17e4993807711c2026c69d40658c8e1b4404185110b1e341438194a5075638a498a93fb1a762384036806f264e1c9c2f180f3004605ec5cc8ff10cea029a011c0f31bee06043a740118a26001c4c3831527fa0b7c041813f0e6a14442c78d050e06004404d80230c6a4cfc212887319060b0402f81eb043e07944748295264e1ad41a985fb00ca03ce4df817b02ea3dda032cd67131e0cc41c2874e8047163c3819175269a508c0aa8159097655ecab74011800e144c4c3831505be020c2888703262a4fec011806d0c0603cc00881cf24e2541c46083ce8023144428993fd0e6a163c2bc84f906fa008c2558065002103ce0418d05049a09840f886370d9e1282008c2d700da180c4df80f31936275c0e083650cb20ebc2f7801081e731743a68ea280230b944df8c9b242601245cc801108ce30e2032c06d0c06319409f8d6706621d3c0e185f51b0207041b2865902b20ebc079806505b63aea032c2d714760194163474fa05a19d48204315810618ac392872919064ff40e0831502a90b7e4c38083027e1cd4288858f0a2615e4682800709561c0c14e80d704a6092412d8dc51c0e4c540988417222e0df44c493fd0856277c46c887305be076c64182c100be082415488e50d661ad417285ef131e26fc008c011019a02fc79340119ec21d4c3a8874f19361f543c487bb08ee038c1cd887b0022420c8558f7e937f41140c08f5c931f1ccc19e8d670c7a0cc4a388841109644ac3da83871e2a17d48bf8b5705ea4b5c9d4498981ae4c54041858f0a261c0c31487250cda1ca4a1184bb264e054c08f956e930f001c45049678c42480a160c077058248a48bf8158804700ac011802728da0ebc0ac887322fd24d630d958291c3239452048c1a4264642450c8c1114206040c18e68918305ec0ba81791cdd2286749817f1ea1206e1b281c08ff7359c05285490eef17b42f28c5e8cff166c3a04431886205d40b18f48886310c46fb45fda4e604c2172c1331da9084e5cc8cd5209e408481b90290426413c1728fae8ba71c0c09d90a682cb097c7ae8e9f02ca3faa239c1cd00c63d621ead31f1db50e9632381ff04d10b8e33a82e3074a270a1bec3f307a909ce12592968177031c769903281674ccc21740639fca059474d40078e06018c366859b23e21cd4003825704ba02cc25e813d020a22c4949851b227a009c075807524e61c943938203037a399413940b3800e0974127825700c61cd414c864b0b36575436687030166)) (q (ReplayFast.packedGroup 6 0x14446eb83c9039e1bbc68287350e06097405d85d10c060a5436885c301d203f205dc58f0a22375c0e786ef0cd6117c39a83c327e2236416e833b024a1cd42c7964d06764adc0dd8f3f086219d44e680e30a92539a018c0c9000200c4053c64d14d500c601888a080f7213c439406388aa01ec4b340318062012c68280c90a22163c289800100c64ff408f8029094602ec34a86ef224e56bc1e980ab014e578403b81ed146502ee9ea81b7224d018e00080c90a22163c03186950e4e1bbc439884f2bc24fc49338a331d621372031c0311a0a032439a85110b1e144c000866b0e06018c05d81652bc209cc1df83c905820cec1d2935d11b20b721d2c7610da608ec1fd933285831c0c3358d0504e639ac9ea8511086e0ccc9ba92b706160c1c8b593330c060b9410480c71cee3cfc160817505da064c0c68f3285db0a8472542c18af248ec74b8ebf008a0f8c73a41658c42104c22a92710bf225f41ea8a32817744443ad4063819200040188d050e6a1c0c03185d507920efc3b480bb06761b3c89a95af0d620b7205dc58f27aa0c2c6ae4063819200049ea80311a0a1cd4288858f0e0602ecaf083bf109e2364ad9923d0d9e593419d93751e7e0594788867500c502ee018804b01921cd4288858f0a26000422a80bb146602349ba85e3067502ee2098d050e6a144438185f127e202ec19d8cd7059d02ee2c7825127aa12ac18580ba8063000406485110b1e144c3358dd7054e117c37791510c42104c018896729fa089405e807727d60aac99040318192163c28880011bae073c3778d050e6a144c01880e90d9e0cec092d375224d00c6335845f0826188415383c9039e1bbc6828703006202f451994391c0e1b4415585c301fb12d49998e1501f902f698f8edb2bf900c6335845f082618840e791510dde341438193eb00621b3c1998905226e080447281bb03fa0da2018c6ef27d6073c335845f017a341421b84ab0e06593419d92b7060e4c8499983c303760594018817514ea0b02087c9bd05e62882071c9e30bda2772018c8a500610326000866b0192038c09e96630a360fcc6bc82a708164fea071c703000219ac14c80c91a0a16b2064c0010cd6032409e851b1af218b431a86212cc649cc03a84bd0cfa56cc44984bf0e06554c89e808f020a1c9c01381bd2ae6501465580e31b5627fc6c782ed05e626ea071c1510bea17dc071904d1fbe15645a840e386920d0c6c88b70801722a400540c9800219ac3818d0505320324205864d1e1e35e421986370a3612ec1d583a1047608dc038805d024a04ec301802d26e2541c4279465107a06140719507109e277c33587032aa609cc1238b99021e1c9c17bce2724560de427f410f9cd6037c38193271e7e05942fb85e7054a0a840e68745147e48ec3ba82ef021d032607188d30002032434a86a30e4e1bbc439892708ea213caf093f124ce1372105cdf71dfa13fc33a81ff82fe3a6a064d55311a63414000843727aa1d0436680c901d216f4200867d08ea01c42e28603075e082c2828b8104e20d9c14381ff02ea269c53a82f505d907fe05e8e6b247622940ff82ed08de0bda105c3a51466566479f8473070a48ec0ff82a105e6291a0ffc1ff204a30441054473969a11cc150847114f516f600093d50e8203244698d5d0a0a0a0414393eb1ae1018e0318df681fb19ac381833b12060da402580510b7901eeaf082a729fa08944be403182ca372401882e518663e9c91d8e9707ce1efc8e0875301c21dc43b380fd00f636f205dc0311e7e059433a8385017518be72888a48be3341489a95b303d2238419d82bf2665178e48282dc8b7b118c0dd8621040116b63a084d98d9a192c88793e7049e44fc04e44a1a77e0f3e6fc816f1ba10bde1728c331f4e02a43b382f70ea50ebe366864b221e166c3358703263e09cc2098eda8723102ca3f438fa2aa07c21c6c32306621f2a18acdf51c790986132826101d5044e1108dc50556044a171c22113e90b7e89e956306750806993830b2b1507fe7b1901f02e23a92071d5b90e81004636885a3097a03ac2e140079ace15042fb40018e06004425f84bd0002168c32395b3270a170c20086010dde03aa000c007002212fc5e987410002001c00884bf17a604f444984bd0e061c642c7851103fe1694377927101d60f3c132933f004a320c16380e31afe01b404d8603040227bc6f982c185820b5e515853514210b062f68a0b13ba14c4511420180fe38f433a8e4083ff001c00884bf17a612dc09e88930bf607fc1008e71012d098630e862f04d503ae09e80eb26460b2a100d13d0112593c098823922aa1c9c44a41ff8bf614442c78001002204f444980070e32038c0dd811d13de17d46f940e3a27a039c0718083039208e48aa81d986ca054a0e4c0830263039c0ac40e384ca24d406e81eb00ee4fdc16092290e4e52a2000c007002212fc5e98741002212dc25f8511287200040e791372a0e07648ab40018e6a14442c78011027a224c25e80070002035c6e281311ce21c642c78011027a224c2889439000e12f400080d71b8a04c40dd811d04b6094c1be870309f23c444ff8e35110607fc07193e70e520e041bd90b281c7144409e80770412163c25e84bf09561c0c04e82c7082e18a420680e30e4e03ac1658105057200b2071c73326ae267c0e581c910f6) (ReplayFast.packedGroup 6 0x8e01c80e1000204cc03a851500b200ac394808d0e4e1cd40a880230dae009a046d165235a0d9c0aa40278c9a1c0c8779327004e4cfc0464023800204cc32685150b1e03ac02c802b0e52038438185a30046094c124842b2a5503ae2ea85fd24ee37f2011c0010266145438180e100b200ac39481ef0d6a01d40a8803921de163c39a864d0e32008c8a194cb03da0474079402381324cfc0f483a3062a03cc011867501c605cc7f8402b8002145409980e100ea054401c81cf0e061c6401591650cda081a015c1cf0b1e1c0c38c90ef00561a5439281ef01d203aa015c0990e061ccc31586292886508c01585b903d24c9c1d1405980021454099873500ea038404d864d00721c640ae840102ce1e8428c86ef039e04ec641853729960164b0589fc82bb000428a807501c200e438c82130e4e320c0ae916506ce05dc893805882bb000428a858f00720572109c0010a2a163c070813300721c6410986290e4a508c64183f9037e146409d827502ed084e0e787030e32081e399869503de03a407941efa732109498740f78d5e1ab407b40278c9a2d4c013928511d100aea1183f9076200ac1c78658804f07c4992802b004e12a20f6ccc117f633c466795c9173d04762f282f31735044e1778b9e81d73b5c2d48e45206d038601c80010226163c099842f07f2146409e88a0818f27544ed846713d9002617380088073000438c80390b4e169430e85a30c5a1a84b1d95df02ce031c070858f085a57849e880e9262a320c10340e18cfe00e2063c0390b4a168c0008719018e054407480c991fa3832063c0390b360004b1d862d0c3a10cc61f40398002044c39a80c703a6032413180e1039e28f40b3803881c31ca4393964d0d9e03aa01cc113039e031c00093d103a6032498a8417049e097412b80750b1e15e4381871905ca00e47e99505047a0df41028e2701c21a543928787085603a42f7821281c3277c5cc82e51bee260466a80331b761d4c10987d50cea11dc81a843d206100e60898001018e074c0e793d101924c54127825d04ae163c3818719030a0474215952b01d216a46fb90591f5e408482784b301c20b2401c41d3827a4c62064c00102260544063858f026619341878a6b085e0fe40e981250192059c37781cf05020d4a064c1130002163c0638151026610bc1fc81d304a20c3c20683b126a21cd489a80c90f0d074e217830f081a0ec432685810e0609a498f85b903d223a4993872709b905dea6589fb05e626d20b2c1931e5901d603a816482a3018402e8518823b19b4394866b2add0326b2686950e65031e000811327a21cd42c78703018e095c1278263023a10040b385190dde454433281cf027a04ec0bb91410192320c29b8333236a074c728871902a1074e38c8e23114a0bb47204177823a00040b380c70e06098c33293e727a2027208ec0c704ae044c39a858f00021c0c38c813302ee074c1d98b5d0e4e1bbc6cc80e91fa608ac08e41d382261cd4063813302ee098c12782570002163c381871903a61ca42158c6b03d9074e2c780010e32073c0e941ed8bfa074e074843082ef098c127825d0e0644d43c385bf06761a7421587292ac5031e08987350b1e000406381330dae191c36786950b0210bc2dc8269024a4adc19d40c782261cd42c78001018e1a9439386ef02ce04cc2c0830f085e0c7420683f90f360ec40f7833a82cf1004300816580e21462074d4cb1165031e089858f00021c0c1d981330c9a16049a8830f14d610bc399840d07f203a41d8851900e201ac29b9233018e18049948353170209a2063c7350b1e000438c85fd226a499c19d80c7256e0546a658097131504ce00081130e6a115a092d3410eba1462089c0010a2903ae38182010e65032612782630c6e4f9c12e840d07661db419d40c793de229205ec2592439025e1508f3e811b450ca8b406382ee13ec0b395511e79016678a88a4809304cc43d40318c3618ac31282cf04d1000638180010cd603242c78511006212fc25b84bd009231ac71493fb1bae117c2d286ef226e24140474049806212f425f80c90a22144c38180bd00921694377826101d6023c94981132872541a024c0bd000200c425e80c9097e1cd4288858f0e06375c07e80490e4e098402c85fb012d012601880010192163c2888513017a375c03195e107a600a408284bf097a03f42fd88930e6a4a0c32c81bd011a02140248d6706621d3a05ec0c90a2600c425b8893097a12fc00087350a22163c2bc866b0e0602f46eb80fd024a02ec352872705be031c080833304b20234ac58d98817702ec16541258b4e18b476440c78cd610dc38c87330d4a0b7c19982d5146657841e98659024a17ec8a780c6824b06f4788822a818f031c2fd936f02a215d433a8e0081fb191ca5240bd8e061694377913701770b4404740318002032439a858f0cd61c0c68280310176492c04c950508161934923809b233a3c3ca11804b0c6e12d425d884f0716073c127824d049244dc9f089030179038e1c28db2817b3cfc05e8385058902f615086071472126c51b40bb8062000406485110b1e19ac71493fb1bae0a9c22f86ef07921884209809d01ae02ec99f80bd27d6074c47688e501c64e1c36795ae81c7341438186d1264e057205dc031000203242c7866b27f6117c209809d01ae01b431a8621054e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12fc38784bd0676040416a86d304d228cc2fd823b046e10cc0ac839500c2016c2478075859205b44b0400d8002003409d927d023e04bc886866b081601d46bc92470a3504be14a8001001a04bc0b983be825f49048938a3d2b01047e14a812f01ae047c006412f801a449c006813b000205dca2c8295025e109c439872f1a0a174c36783fd0a3611fc9c5846524fa13e41b28539071a440a097c00d02760a54000817707fa516445b910d2832503c439411f827632f408f407b88024442006c295025e035c006800124fa05ac0b2807b22190596000927d02d6059c1158295025e003418e81c5084e059493e838f1e2206a20e2c22b000249f40b58167001a04bc18e81650b2e145490b85f7038a06a20b5c295025e035c00680010e060e7c000927d063a05aa115c295025e035c006800124fa08ac886807b052a04bc06b8703000208ac1cfd10d0d4219ac3c7422b852a04bc006800124fa08ac0b383e10b2e109c12b838f073d0f86000822b052a04bc12b927d02ce003428a9217073f17d4079422b80020034097831d052a49f40b5c5f10b2e145423a8253146205aa10dc19703263b8a097c295000205dc097910d073e04bc000910d0d4219ac0bb83fd052a0a64006927d0e0608167e9822a825f05dc1fe8001052a0a64102800d24fa0df4983848f143e105c0b3842702ca06a4435821b019604bc94c94eb035101ee03d839f884e11fc439851480f7165c03d93c2840b0a54000927d053205dc1fe820506fa113c21a8451109e1824439809d2a0a1452102c001052a0a64006927d0e0605dc1fe8205221a19ac3508fd328ca08ae304809c840b05dc1fe8001052a0a64006848f084e0efc0aa8785057a0c2c3978873024905de000927d0b2e11d4160412f94ea22f4452822b025e05dc259887a824b1dec297853513f9020654490eb291901d642788732721003614a800124fa13e49a9867d02ce03dc03a8505024a095caeb859708ca11fc213837d1c420e340064075800201d418b407b80f61452006d0cb1e32411c7bc8fc1219242fc1f080bf001901d614a867d01024cb4041800101ee49f40b393530c524e2c28a807527a2165c102825d084e0e7c7af83851edd18a619d825d05b903de9a983650c52206a040c67d00024d4c14a87030376012c710808101ee0d7e335840b07c50af615e835f1ebd0af60ba82bc873f05d41cf84b320b519f614a93fb00020a5414c931503750a6614c80d90b2d18a69fc8e208c0f189499983a484bf097c78545fd891e165a0b2c16529fd06a67d8907503523c0a2fcc5490a662ef22f8c3fd286d0c7618e9241212517be43585f48bcf141492082870bc756cc0b545d58b2e1444a1b45d18d2a35322dfc28d107916f694c83be8b734a6418b45b58d02411a2d9d1491f5e41847ae800d1e010ebe8ad8b31075e3d2a2d6c0d5091d14e629c86cd067516062cb800a8aeb165c14c45399a9a0cea27fd05309fd14de31e942f28e1148e0da925889ff40d48188ef31e9e00347d043e187ce0f8486c44fb9f3e064c80a44dda41e4baa251c3110e0625ca160c21302ea0b020b5c4b509ba17d40b584a289bb320406390fc896b41dc0b5906a86f70b240bc821286bf05ec7bc42bd8302411a0eac37b214500c6315861b04d200c40ea4171829e0af4016406992c601a41508ea7205e05c46ab406980d20d044b140a186be0282254c59b264d128e6c2906a873f41dc811905b073e40aa239d00d1dde10fc804446fa42e17d4218d01702c641da0b3c40102ce1804113941a8787060410381691fb90efe1e183bf02c63d2a1fdc09901ee0f8e326824f0c6d0f561bd903887a7598c25e842e879305d40b181791ccd0f0e0ba83bf8fd63fb21d8c64d04d50ebe0b88e8c825742bc87e90f321ca3f6409580cf10f50ea67ec8fbd0cea3f421d2c61b2b590e8e42d8cd4871f094ca9540eb81d61524075853314250c761439092862f33ac8818381207101960328a09208d09361098961030e336412686751fb10b7e3fd82de85db17d416f42e782c605e474542dfa02e3b0c0af9076859f12fc05d42c99d563b0c33a8ebc85830b047b742c592c2058c10942c19f1619d47c14295800258aa130c09d04c64f9a115cef91cba06240c38edc833708ac711418f83360984778818f1f3d0a061fe849484e70a84a1542618312061c771424d9b6e3fda115c17502c63d12109d139207102ce68280b2840f05d40bd81631e8107be44a808e83db14e429141d98cd606d41b2845f082605620d3c40b2399059662e81651dc105de80381931f2d0026095800882e706cc9ee415dac760232099d36f070a36a208eceb128350066032801902de060c740406582f60192075c9e50a6a2762074c1590379038627f817902ea39b204bcecd034d023630e862d085901fe1bc902c80b33cfc33a8430807323a450e83948057235c059402384820c5c41640018e32000407081330a2a163c39a8023027a4c649738b5d0a321b3c20083f924e60ea463580e91ce201fc0dd89ff02ed008e000851501c204cc04d87030e32008c33594d1248e31ac427963b27de073c787824927c2532c04b802795360bcc5254023800214542c7807502661934070809900720164011840102ce4b0c3d086ef0cca073c04680270b6616d499f9422804f1c0c99381d92a2d) (ReplayFast.packedGroup 6 0x16c42f184bf093e179c07381c106160564209800b059312fc98e82c9074a139423145e7809a13a400a82c9001516c62f180f50a1644f416a931d006216c424585808bc700c4b1545d5a352174ea8a82c081eb074c01892910ba64c54131824f00ae1c048d484890b361c3ca8a811901ea1a5416096392672113c27b45d38062074cb1543f391722d321eac5c107aa428a018c031036a06c404483f30a121cfc38186f127aa54f40e7873319064f6c25480b50c4a0f440378659061a0b2c04b44a981aa58da1f9c031011206d439f86f127aa54f494880b483b31c0419b84a880d30a9c2e984e080b314a429f853b187900c6018813d2aa644f2018c03103b234140b391fd054e16e40ec8d0502ce174424f84cb00b24cb461b933280b3076424f8d0502ce1744264803101ba1cfca9e8733111a01a402c41d983b2092e378873e83b3092c2dc8031188e0fcc2e9932703b21cfa2e9c62d0c4a117a1f9c24b188e06cc185873f0e821ca438686590402169435684f707e60f42254c4a902b1092e12585d189d20702125c24b0b731c2c3a0424b80620704026811701da138c00a945b02b2020c04b4031849634140b3803128021cfa0b3c73f0e821c0c37887290e161c34100403189160ff40fd824b038213a401886970d3a181c39981668063070427480ed0496127c1fe81fb1a0a132439f87030e6600c446a44c98e0a4ad2125c3fd049658e200ac7050029092e28e92910e7e1d0403889390de21c2c3869465078e4c3412585050991092e33587030ebe092c3cd4015861a005435945b18c9a28cc21945ad955614bc54b4575881652f422c45058b3613ee38093270913020c19b815888eb0fec097446fa0ea05e4760443581060f86199815887a738ac716839f01750dee68283e30d2e0dea1e4c2d50176187c3198268873f1a8434f83e2872b102ca11438fa1f64c2c856438d8d561abc05d437b9a0a4d6c26586a907c50c76868837921590bb636892ac85bf410c0c08f5a8593039c25e84f302b202ec048861f08650aae10c821520310aa630185fb00da088c50180b485330dfc82141738eee05ca14ad307278a4fec20595988527529c14985670ac63222149cc970ada33f20ffc70d0e024fec212811d049e198c8a08e20838b07fc12f81c51fa508ae0b1817904563a1a13dc5410a522ad212fc25f02c605e4744425f9fd205b474e4255a71e06ea126c2ab055201da115ce8f1d05082e105816f02f63fa2105d04302c63ffa103c20b0786081c0b78f3c84170f0c1038f50840b08147f481691eb508160b181751e8d07fe6df8e08838b382c0b18dea831f023405d861f0c6210b20bfc17b02c6376a0bbc0e726fe0adc0ac41678e161cda015cd0504ae4c9ca56932b005504be1e4812f1d0205fc79e412f82da05a4734405980b207fc7ac40e18a5214fc5be409781c2097c33a820b00b305d464f400d80b2066a000c001001a04f404b812e81ef03dc7f68fb1033e41d20b2c0d524c103de27d8187031a3f5a04bc001012e03dc095c5d12219047e2fd817681ef047c04b800d00024434350866b24fa1c0c07b840102ce01bc0b282052c6503de08f8097001a000488686a10cd649f438180f707fa598c23f8485040a04ac0b2c6c50b6104ae25e8164823f000404b800d097a443434a927d023e000404b93f906ca003425e866b271e49f407b83fd2cc611fc09581b527f6575c0b2417398d2318a0b2d5b305bd04ae3048131037503de04b800d0002443434a866b027a165c28d8d790c42102c3878580812f000400680970a2a04f412a4097801a0594000938f012e03dc095827b24fa01ec90b9307031d04ae0b28001001a4e3c04b80f7260e12f493e807b0be217542f140f781ee07240954165801a12f4000927d012e01ec09e8893038a17541d2872b0e62059418e92170b2e05dc89e929924524d5c11287a282cb12f42ea83a50e561a94288813d0b2e036c6e29353055a193402f822502ca05cc07381ba838b003425e800124fa025c03d966307a6179c9a98504812f0004006813d012e04be12a851482574d4cab240978256025c006827b025e025c006800124fa059c0959307290a07120c7c431031e17d20e2c18f08dd04be000800d012e0a6409e809d0042041495f858107fa22da095c097001a00049a98e21271e06ec40d81c8823f100407e85fa816f298c0954097801a047c25e800124fa025c0b383a5085e0f4c2798489290a02dc073922902aa51b43cf40b7a42e49f43818177016e48dc9a64097801a047ca4284bf000249f40e2809723524f7c387861b0e624a64115812f02ed08ae12682ec838b100423a806f0bf9025e00080970c360034398811f290a12fc25e927d0b020ff409781c50b7205da0e2d27d01f9025e006811f097e12f4000927d02d649341bd812f24fa52140bb80e7012e4a6446d40978bde025c0754177ac620a4a08fc11f0c9a000493e811f02ee003409e913d097a07141fe848f00de192c93e86d30ff641dc0bc8ec2838b000493e859708ea0dea0bbc11f0c9a0034000938f037604bc2cb800b24fa46a42fd8074823f00040bb8365023e0c5a0bbc00d097a00049c79353038255bc0b2857482e710cc31a81db11d105ae20094a50bf5047e006800124fa0df408f416581aa04bc05a840f086504be1fe85ac823f)) (q (ReplayFast.packedGroup 6 0x4ec01880930022002c09d84e90e021b34adf409780de04ec018809309d2138c0068011012e047407a80c7022d03d68d880f4822f04ec08f86cf112a550408b95be823f22c41df411d801a004416280c781da4b7204bc13b09d210bc68884bb2b7d024e006801128b6084c1c7857f03860f22018c06f189e00c400683fd02761474049800a8063105c006806f189e04ec1fe851d0956004402684cf012e03649ad81fb00ee10dc01880c7023a089c88b40c7886e105c25584cf242e4b14788815c812f00340378011269258ca049d38b0d9a122c063828080df047c005811f012e01bc008800d0e0246a404985090d9a12f4167870f0de21394379861b0c42116471f838f096a0ea40c983bc823f025c0378011001a047c0b584bd097e10bc0c7869f09ca3f4c0408575193105ae02b811fa716559c9734097812e002c037800d23520d542e94097812e127c176800d00de047c16080f5a58603d42fd411f812e127c176800d002201bc08f815506160b0496194f700da492418e886b0779047e00683be812f0034037805723524e2c2e9406f80220034037800b012e004408f815506664dfa08fc09707fa04f428e84bf097a0044006806f023e1204b19842902d616ec9628007086105ae0b58977233d066e97e8f30823f0ff400681fb2c65025e04b800d002201bc00583fd077e2374b15935b084607ec1f18873089e4f6a08ec5fb25864d3c07ac223233d025e008800d00ae01be1fe870100de025c09e851d27160b3c366848b05021394063c70f01aa4ffa04bc3bf23a20552037d1a90e020ff42de813d0a3a4e2c167873b05021bcc06a9299023d003633f80110e7e1bc41e1849f001a16e407a400d8e7e004403783c3012e1c0c37882cf0a160804006812f29ee3f4c3688274812f1c0c37882cf0a16059c2dc8741025e56fc14a8b5480df004410080970e7e0f0c24f86f10e0616e43a080bb01ea132c097819b052a047406382a70cd601bc26c411d8e060474212866507c50f0e39f809708020044a2d951500e201741e1860087932d34aa789f68787199438186f107664a442dc87410e1a0f24097946d287e0f0a1e4d4c507c6097421285c2812f1cfc3788703012e127c00882010b7202ec07a800c812f080439f87030de20ecc2dc8741012e13ec00642018402127c00883d284eb56fc13a420187920044b1c83fd0a3a04ec948873f0b721d0438186f1280219ac38682010b7e18ba1e4c01107c20f221dec3bd19461dac4f943e1893e0f4e39f85b90e061bc446a80bb01ea23649ad812e879358e41fe851d127204ec09e805d002203f438086490e161cfc205866b0de2500410084748787129407a43a59db253b21cfc0f9078505c60a68170844308848c5438d827e22f21afc6fd25790d763208d08869b159c3ab43478de222fa16ec6a30df50aa618888ee851747ac247422b86ba1a320ffce111be2063472d41ed83da06340cc8ddc83db38e40c58dea81fb03f4ab041179c22396c2bf8ca281fb07b4b0440f58992055205bcca30ed6154a03ac34d0b2100c683187c520b5004608b80f5097e12f40088509095601d4018822b05161bcc27284e9049607fc9fd825d04c603f420b816b000e02da145c11701ea12fc25e8075031e002c38093c10175092e27481ba845712fc284849f0e76108c0fd822b08a611441cf83d309ee06dc2e0422b897e06ec27484e711620e341bd84630c4a4b220ffd38b27f5057687987c521c9045e02b809301eb01d401883be80eb1d0400880310e021c2c03a80f50e7e1bc408b859b0175045e39f86f10a12127c385870d0e02132c6828117190607fc3358346822f341439f86f1093e132c0df82a90e520d949f39553049e3aa420a40f5812601d438080110e7e1bc407a93fb190605741af40f5806201d40dd811728b6003203ac01100620ff40fd873b05160ff4ac88011012600c403a81ba81270ce4973407587fa07ec229804b0e76108c38083fa80230b74005803101ea024c1d28011097a12fc2848701278202ec3798e3f00e900463a0870d0e0212f425f85090496004405d85a508f238fc11543a585ba30fc04983a501ea00c409e945b00e90e9607a813d28b6024c018824b074a1c041d943a58456483216ec09301ea04f421783f9097a1472049c0f500620b74140848b00b603540dd84e901ca139c0498b5d097e02ec1bdc6270c62118a16ec0f505ba12f41bd839109510dee16e803101ea12f427984bf037613a41e488b085bb03d41fe944085530a9c27381ba85170a2c228873f0de24f540db93da851706ec27394650e7d03d60978031806203d40da81b101120dec996828b027a039c89e92830ab90a2e9fd824f04c6097416e839d051614246829117055245049ec85fb05810aa625482a905810a2e1d280570e1e166c34a869b051613da1d2c4a90baa015a1bdc0f50112178c09e83e081eb03d401883a506f61b34131870e86f70e9407a850b06f6039c21a913c86f716c41d280f50a1200c41bd873b0b0101be1e6806e86f700c407a849f05da102cb0885fb0582127c176840b2c2217ec9ad837b10e6113c9ed81b3000e16a483b45b1874a020c07a850b0b620f8607383e1227916c607a8509074a07ec01885b109ce179e0408c988b634cb40e0830b0c510e9607a83a50d9a00c46a643a581ea) (ReplayFast.packedGroup 6 0x4b8416741ff83fe05ac284838d067251a21c6cb4d05e62ecc299838c8a132d3417985088a170acc35e83028a132ecc5d38d4b15c613ee0a4860f0eb107762f681dc86071bfc18144d999ea3484ad28c8e89a30524a6a44cda22a049a18cc6a106311326543921f171d12ee2688846896b0a84254c5e51aa507fe0ff8b4c86030d6cac4830081a7034c00084a5969a0bcc5e144918e824fe2246cd270ac23282245c4311aa9034e28a80d302d505f60be86b889030d0426642998d920a6223cc2af005507be38281ee88eb0cec103446f96760bbc5d94435866e4b92200c0af080110c629a8d22885f14d459d4425866e2f4a20ac34523ea1c82200c66f049a4aea1fdccf50a6a341a1c7c38f1d6d0e0643390b484ef0e0413b43f9a002058c82343f79e0e06fa060c4912a3d0026060800887cf1894acf846287c3255c85a43839fba067c7d1419d833a0e0c826438187020e1484b43db89aa134c7d441ab85023f7c0d58f8c87a73e841bc8fa48487090c7a943cd85ea0bbc4e143198d321abc356893c84873b1c0d08f3c833b0e0c0ce4195898a0fdc955403992d60c641218038831706540c58f1a832b400c0ca8eec87070f347188f9b03323e4a140c19f034a3e9203fc28100fe40ea1bbc38321360ddc85143cd8316061c7e243c998b23b3a1e1d38f040d0ea665c8cdb0ac6331a109d04302f23aca0b5cb4d02d614d4109438f82f2411a1c6c2f316fd06767f4819d1f590dfe0bd8a0886f7036498a437397620bcc68d4355a9ea31ba18ecc2715a619145ec4307a21e015a167cc090a662f8a164c6532b1a1482160d36114c10a6615983212abd0a5659782f519f90a1e360947084ef0a6481a427584ee09d211bc23700590a061b9837f205d09f687b90710b0e41aa13ac2750fe641b213bc57b0afe15f483242758b12162c87a425986621cf46838d5b125e05ec83a42518fda5672125c7490a41091e29a8c088453058c800422381aa123210dc5290a825362109c2f31765080640182f317ad07fe1798bc880d3574c03441fb8082108420d8d9283db4ebc63141a980820f9c1ed8e4683370bcc17a8ada831f2f746be416b85e62f1a0b3c04b00a20a9a06dc3652b8902f61a2834f1309024e0e0830b037501ee1a58b6c80570d04ade400d856a0acc5704007800e00342cd86250e82210a006c5a30b4a1cfcac382291c1d001e015800d000e024c38080bd01b61bc416786cd093e235446c850906720cdc1288a310b8d00ae06d800d00f6073c006825701261c0405e80db0de20b3c366802b02ce04ba015c6150e1d001e0498701017a036c37882cf0d9a003400386490056095c09740db812602f4069c6cd0e7e353205ec0930e02003405e825904ae0ce419b92e701a61bc4922866d0b72545c09740d38e7e58aa05dc6692a2d02d612b962a81670f1c01640938126001c00682570016102c187409380ae142c284800d012602cc02580da8167024c00687410166095c05a95c510d60ef423740b5861644ec421836c816700343a082572c65024e00680570a16142404980070016034c0258257061e093420780b48127001c02b8741001a063c12b80b302d61b3cb158093269612f405d8ab909ca0204618416b8a1644f4b1540b384ae127c05986cf02d617440e084c902320564207830e82d7095c9a8850b0a120c2c12c830f0c62562c00e816a8167142c1ce833b227a593418685d10165063e0dd824b037e013400580570e82142c2848007001a05ac3828307059e095c059416b84ae09349a8884306d503f62eb87d881b7093484940bd8eba4d0428e406f888210f477d4007801a0ff49d187650816001c32480bd280201bc39f83fd25a902f638081a904fa0a2431b406fab321d72003c16b001a0ff49d1800728021cf403787650816036c18f80fd08a2114cb03819b00f609648a180bd24ce055472f81ff0be903f61fe93a328021cf43b2840b08ca0a74465818f01fa01ec90b85ef0a4e41dc30295ef143503f61fe93a328021cf446580fc83371bcc8cf85d905060ab20c7c3cd0cce118a0b5c00d07fa4e8c003806f0eca102c0e0845108a602bc3ae81fb0a39001e00683fd0eca4e8c2058007031e1cf2003c00d07fa4e8c06d8221233e01bc21b8765099e07b40b5805700f6485c94c80071fb241dc0cd901683db00341fe93a300de1d94205805703da114422981fba7b61a7c05e41ed801a102c0dd825706160b24b15416b850e48142298259286101be00683fd0eca4e8c27184e90276139c037870103da1acc07888c709c61c0427486b30816139c0b58649048e0ce419b93d912e606fa0f6c6cd0a3905ae0b581a9866e063c1b5406f801a0ff49d181a928021cf409d804d119a13a427385d912021d9412b806f2c55075635b8b428353139c00683fd0eca4e8c205816b031e0dc400683fd27461d9420584e702d6063c12b84e9036e118c1bd836b060e181c02b418f8e0647dc39480bc82d70a1c896406f89d22d7425f80bb242e01ba0aec1a31ded047e1c281d4823b0e3445289530326390a08bc1171c16374c0d18da4822f045c6f581971b41045e0c4818d1b5903d65138a2a812f07b47058dd3034a37fa008c2a104ed0036008800d1c1e561c6a4857f1cb1024e6ce81791c2100c601881a880df001c72f403184365762008c06f012e))) (q (q (ReplayFast.packedGroup 6 0x9ce117834104e50ede1958803076e151c19f8a9b045e195c1509211243d157622b85098a120e56335870308fe54149238167015a0e541cb83a1109e010437781cf036a164c99984bd120611d2284c02f0a9214d41798b7c842331c42998d4280f714d45b6403b8076157401d804701a601ec2a38ba280f7061403d94bf0a9214d462d407b80f614d455b407b895614d44a682108077011c069803b0a1201eca5f85350923152462a407b80f615f21dac0ed02b101ee372832b00f61a1c9818535156101ee195882f254900ee02380d300f600ec1da854717e50ed637283b50a1645e442a8851100a1d1c248833128e1124636086c309222bcc52e950b255d142e1a7965a807701ec01d8575076b52fc22b407b8a1615ec03d88510e8e0cc41da407b8dca194c8bc921b00f5142e195803b0dca14d41a286930a1620ec0ea403b865600ec42088810a6a2e9201dc63d065600ec40f85350a9252fc62245818db61b9460244b18a6a151c5fa42c185824d8452f43b5a44614d42a48c0b24962f82160c6e524360b020f9c6510bca172c2e481f3076a12c22bac32b0c7a00ec40f8841220e194c372834522ed10060578401046a120ca3382a703e61732108c53519a634fc10885491a66492c62d44df95662eec3a58d3689b30c8c20ad2f72b2e105225ad1f91685125ea928ad4885f2c1c4578b43222e49e40f4849686bf1b94617912314dd0ca652d82f315a5011e19480470a4e0d7c6568d151a7a13543fa884d024e2f521d3c3232a490d7e1af8367039e10bc0c284d9096a0e9cad2880b232a1354a6b43a79a720e9c5e844d999620bcc5c944b592f635041198d7286bf0d7c217d61f1a310d7e0c2842f06be2ad454788a304662b321afc34106bd10be0e7833d06be296c55a8a8f074f1364093435f864608bc1af82f3177a08345c9435f99623504106c49b029210ba09bc49b029215849654047865208342bd857d0c7a0cac09b8367039e15d48fc88491082203c89583a70caa0d7c2e582f3008e12d21afccf9024e2ea209bc32b09be25c41af85750b02226c44e81371545160631e91f91092201435b834105424c04a698cf88aeb14d467e44df8cca1bbc2458535154112d64648136874f0bcc5c5435f92e2322454184b51909083610683578a6a0c0e60782f316d90836069832906560d5c9a9927d08da200c10686df0d6e4a941af82b506060e9a1abc357099b200c29a846985e62ee2224c74b17710d5e195800106ae1adca388849101e11241b381cf099a56941798468899b14d4afa444986561adca38884122562124402863d0892137c26695252b92292226fc32b0d6e51c442587b51092203c31e85352b4a2abc1a082a123724752266ca8519261794a5c44498cca1bbc17985350916293a1abc719030a13341b3953d039e1a54351878b0892137c29a8d3706ae57fc6978ccf24a20292266c185099a1e2c26f85351a6e2acc3a5844889bf14d464b44cd8cca1bbc29a848b156511b6000859488d314d45db444997762e441198bce887314d455943b78a8e2e7a1d3c74b15610d7e29a8d34841b14d464a41f7973a2a643a58ce4826f167c37c863d0d6e179436e94711aa62124423880f100a1ff42e585c90cee1bdc10683b708da10e409b87510c321e44117823105e607da119c3bb0cb61ba42cf849b0ac2102426a87f10fde1f3440787dd089211141d3883709b6137c33984690bd2514c45a835f0ece08cc05143578d7e4a1cae3880a86530ca41ab8d010a6a34721abc57519fe478c645865f180e2ebc1ab86e7099a1c8a2bec53519f515ee29a8c008aeb14d42a9d61d19f90ca61948553196a30ac6a284d50fea2134a934279a2560d0434782788abb14d460945538a6a2efa28eccb305e62e52194c3290a3a149e61382f316f1147619191e325ee547ca6c43298652142431e86530a2a21443a383310a6a47e46074515a43646145f445098a6a3032194c329068a0cac37285350f061a4c284432986520d1419586e50a6a142c4018c950ada583c696854922323152285c63d0ca61e6435f86b71a5e4464052432986561b941948535068a003457086c328c514262a38ccc89b3477426ac56109a1132631f9304893b126c0a485610a161342194c6ed05e60ad4195888106ae14d4a2e884106522d0a181c49b0292158418144978c9a217a181c30309a1124636086bf17f1122e1a0891088df0bcc5d3442f8ac253e21fdc82129710e361798b4c81a7034c167cb4d23e22c220ffc4c917d5034e24580d303fe0d941c69283059d0e361fd8b4d01a607fc1b28491071a4a0c217438d871a0cba1fdc0d303fe0d94abe41ff81a60fec60c8bc72ad611bc55d83670922349c0a481ff0fea2134093446f969a355424c96211aa10fee06983fb06ce55ac2458491169a55f4237448d8b421274415446f8c7a1adc384838d9092203c1c643fbaad6091c2458b4d0d6e18f4384884122560fea1c6c53509b107fe1c681fe87f714d4555921f17650e362468d0684b314d455541ff9a0e349ca6a8ca08187030ca2592f281a7034c0ff83371789034e0ff80d3071a4a0ca6d833303661cf41fd82590753431c7e084d521910e362378535059f2f1c1778b4e83ff07fc167962d17ed0b3e0ff963503fe58b465c8cc707520c8c5034299892e0a620ffc1ff02d6) (ReplayFast.packedGroup 6 0x20144618c0b27420ce40fbcb6d05de2bda0ebcb6905de2bba0a3c2f316d1049e5f78be90a662f7ca3482f506722bc2009c03b01a6004c39a93532bae049c0a381d70a5e1cd493e8ab119f6112469a41d7a4fa07dc65f4147824e31e42978c1a824f1cd493e9353030a049c0a3852f03ae0bcc26f8cfc83af2eec5db86bb1749051e0a392bf0292075c106823110122a4c44c823284631e2c1198cc0841b2c9417a8ce683af2b740bec2f5173d051e54a8cb7172e1d2c66541278e6a49f49a992bf0646049c1798a8d002232a2093cadb05ea2e42009c03b002647c40938147296233120a3c27902f9049e0938231028e14bc14a41478cbe051a093c127031e14bc0a2418f96222c84023c65f008d05165a182f315c1049e09381450a5e063c372834503ae51ca0c7c2f5192d051615982731999049e0a283730646049a0becb2d19e6334c63e8327031d0516329817d028a011c14a4147808e32da0a2c20d0a5e05140a38b42841b15b43728653053213543a4885704190a6666782f5164105f6118832302f908c663a852f18fd08361a2872283af0a644284147864e0d1430640138076004c10091f110061b6c0a3865f068a45dc428919505ea2d0426a8b34828f32546438b19068a13ea009c03b002647c4adc831f06e6049e28e8bbf024e0bcc36f849d15d9049e26a87f5109a049c5ed4013807647c40094047829210242b384d8802700ec0698047030a194cadc831f0026051c0eb831d2c39075e67e829302920b9a0a3cc7f19122c4c0a48094802756e418f817d0ada4614428919509a2004c0a2c2f301470bd457040138ada4614428919509a2444c42a880510a61b94adc831f0ca612ac13886ff1686251c4a1834505662424a2e8949028e051430b82310026315c0518d2f242e445c1d585dd04ba52bc33b40a39286251c5a187070d8e12343a187f70a95004e8c28855100a1f342b686e508ce10148dd844707720a9400980a282fb194c0be95f50183030490d417d8526281c64b41318a66312a074c6db0dce2eb2023c131008e03a40eb817d0a5e2ac20beca81152a2a4c26a874910ae43fca3940e9808e04c40be8cef01d20834ab382798a5e0956a598b46841b03a4677832304aa14aca5995ba82fb011c0988661045e200c36d829f02fa14bc106417da6c63332074d4cb19dd011e098889f008e03a40be81d7956e14bc54f417d8646075a074c0e906460bc418082790682574417a86cf02f90c0611786ff18fa331420484d50fe21fd4a9d884d19c64e8418f952485e3334c6a195d105ea1b3c5a340e986460d6c11787b101d20c040b18c20826f325ca8e8c90826304c4191880305e232bc5688d171a7e102409b42f186461b6c1788a8b1562197c18ec4090ace052420a42f1845e198414f9363041b47c45a04137868204da098c04728d20c7c098820d15222aa456a8ab70dbe12748f88a42841b51a418f827905ea0d048f8817d845e05f45a3820d167109e611782931966346c6a195290682126ca7c4131a8d20c7c09881d783ae47c413c42e78812105213cc345273e21448ca82f5146e547c51c4131a8d20c7c20b889f045e0d6c38e883301d21b6c180829f2606052434386db23e210bca438b3c81d347c409840478646011c10880e914fe14cc55b40e9a3e203a212ac22f1876316c6268149093610242b08480831f1b7c24e4047913e063c0eb91f10db6011c12a814904c30bd451c4255921214cc51c4047808e29c20ebc293151a2a9455992f709a1063e1ad822f23e204c436d8301053e052458a84c9160d04c61ad82932c064494428814922264cf45a140e9826218fc0be846701d105f617a8b1c82630bd458740e984f22074aa140958db62422023c35f230a21448ca911309aa29cc1788b06807700ec293803b008e034c0c78719012a4d4ca5f80e9299633442998c4281d34d4c1b381cf297e02bc07484850906163c0be40e9aa7a1a8c34a8367039e02bc1538d71109e130a04ac0d3031e00ec04a832304aa0d541db949e812b00ec02380d3031e0e5424c80010b2a063c01d804701a60e54a8484990002075c1918261090a120c0be80ad27f603a409881b5012903a69fd8451015a1c0c000831908ca0cec0748727036a06dc12f812f05a212e418e85fb060a319417387b320de0f6c55340e9a4564e3c08080e882fb19ac304809d02fa19649f4815901ce0652130c18f0076011c25880d2826340ec756893b02be04c47fc41d7872a19ac24c86ef0e0612c4242848304c21144226926b0bb649c40eb876084c316941308509078606ea284c37b11421694073958b06f6118428486470d9e04149c3875d04c9098619d86cf0a1209840be450988ca0c8c09f95170c721424a9087a7100a550c53e8533156914262fc8b8489630e5424c80010b25126669e853318d90ede1798ad3100600446b9435599e22a745d08ce9093233b212ac8a72bd505f612a812e82c305840be85b4831f034c023803b031d0c76369833a807f4fec98a803e860b359c6b1403f807e0a9a05cc0ab017200fe01f81ba831f063ca5f94d90a660d52139c3450609063e0c794d9065208bc0a48661063a1b849b1403b81a6011c01d82730aba0e5425842738aba541404f847f297e142419583b70d6e0bcc952809f0e320004a3888490f2e09cc52595ff0b31)) (q (ReplayFast.packedGroup 6 0x192c09380e926c2214412a8563093614cc13b81ed01ae167497c931525a220a212ac255166a0bbc5d54255869e095496382f51665095659b82ef17590836adc864b04da09ac112820d0559049ea65812684a30cdca5a84c1298e213c34e95ed036a55320f2c64b04720cdc2cd87050cce18dc0f285ff06c20a6c12088fa83cb192c11c83370e0a45042cd86670c6e104c9e793210cce169432591430826104419b94c717a64e840a68695245a00b49f585db03ca523a11fc03b00ce0d9494181e3a94214d40a2406781a600ec03381dd03c61ce49419253067a0d842cb846508fe08fc0748251159e2b4c6c18ac484a34d8442a880509323194aa1423f98e63512118c59f0cba101a0f1c1dd0e72034c033803b0666536c2cb847f06f60cc41c741dda94252ac069803b00ce14d40ee414585d205120eec33103ba078c5a040e98dca03a20f1c63d046221443a384b483bb0cc436181dd01d20b043498cfa83bb00f437286c3066218f4329832f0d26212419e880503c608fc2ff916d0f1a19bc14e88770cf611948d988ed03fa0772118d49315c1078e1a7834b149d07764bf86530c7a52fc05782311092203c402867b08ca351c039840103c504fea658a9e80cf00ec09f83652506019a0eac37d23c20f5a033d4a1027e00ec1b29283007604fc03391ad06ca14d42a9831f039e075412886f9162a325c6498b8d0d860cbc32885e5056212ea033c0d3007604fc29a855306ca4a0c1b281cf03ba019c490831f03aa09469d286b728e2212440795a503c70ba459f406786ca073c38c833103c6019c0eac03d1681019e31e806710921c2419781d480cf203c40282512b4a2abc59f94cb00ce520c66585dd242e34aa128cb43156634dca6580671112333c2ee92171a5d078e1b281cf04622124407880503c62ee455883751a69078e0f182512b4a57745574251abba2aca0f1cc572b4a314a0eec1cf162a2a1464b8c93128a325209fc03b027e095414a413f84f2078c39c803b052a094468e8cb50ac210246bd849b056e0ccc92994db1ad604fc31d85211afa07743f74251a3c6094468a8aa7069e0ccc92990c91a1a51e468c425189361b9414f84092506536c19e813f04a10a7e5478cad069e0ccc92990c9194e51e46584295a94209e629a81e38e7200ec0f194a304aa528c6a291e31a8a2ad41a78d3d0666494c8648d3128f235020fbc43b2a85078e0f181f684ab0d8494141f7985a595a0f1c03b0e72078c0fb833125060ccc929833d21920b9c2b688512c8633da0fbc3312506494c19e836103ed078e12a8739053e0a5419e833105ce21443a3922304f2214c3ce81e3165e248c5d28cf70d86151c15882cd196d078e19882e710a21d1c2b682ed03c62d02176c33105da0b9e32f918505ce45da14ac295053e0cc42b682f115c20d2c86842f1a30a0bb6428874717e20bbc5dc42e985ea4e9214fc331162a31fc64a86e50d860a7a173c6e717490b061a58ba483ef31fc5428c910cc2190435f81f6853f1a4c1a58b8c84f3152462b82f5160d08c6248832f0a922c1a108d4cb18f907de372879883c7194c31e832f21da2d0a060d3fb262a01ac1fb403b81a600ec06081d70e6a4afc56c8b7705de2bf20ebc0c1002600ec069864b04224afc8ae81f703ae14bc5ff41d783ae078a108c3030422075ea5f91f10a66075a108c1e31852309453694cb0cae0a845ff8231296a492c1cb94c1183d078e10891f10a5e078a108d1f10422200c17a8afa842356e48f885810c96166c380865305822154403853303ae102ca5a8a6b24960e5c1f1866716e608442d7827385ea2be2108ca6905d230720f1cbfb05ea2bca095d585076a5262060c0d3002600ec0608735025503fe2998c4c818303041b9803b01fe14bc06080d3002600ec07f81e323e20844a5f94b5072e0bd45b08b2d1486492c32b82a129822d62108c2f30a662e1a0f1c0ff0646192c24d8d610dfe1c0467995b923e22d941598211297e102c535924b092e0f8c6b487a50cce1b1ca878d74818300ec07f852f01a600ec00980c101fe05240988273297e47c413c960d03c509e68f8864b14d6102ca5f859b0db603fc0a487012b720c8c1f195fb0c9e242451b427381fe04c417980ff23e22eac36d81490ca624242998b048183034c01d80c1002504c61918563140d030607f864b0b36052438088030ca647c4098840b14d603046608b372b7224241f186e30cce343a098c13102921b942998909161908ce2348802841b12149e8859282c3211498a816083d34f4492f41e3963e525448440a3814633f2093ccf305ea2cb207fd1f1274a028e17991f10145004e01d80d3002603fc39a935324fa2dcc09381e917da300c5338b750cb60eec20485610dd2126c0fa9167102247643f0844503c6136a0f4cc0d024f000439a859481ff004c07f81270a5e2fec0a3c2f316d5049e009830281ff004c07f880305e62dd207fc03b0026049c106814728d208cc01d9469002603fc60282f506722bd207fc0130ace00ec37e80d3093603fca34833915b103fe2c086550e36214447194690c920ce457e8273183a445c1d5825d03d2241c21988e910be03fc176427391a22dda119cc2905ea0ce458042318a662f9a0a3c533028e2f92106c1270caa304c6008c0f0a2a21541068be128d20ce417a8af6841b) (ReplayFast.packedGroup 6 0xe743868337006a0dac144824d003a562a01ac03f11421ce419b94a92456093408a403380b2164c004850725ce39dc287850d052a00cc09788a1061606d406e89550e1a00fc0a2836b295608d42b3826900fa087c921403380b2164c283800925ce0bda00ac4e509c1002602c85930a0e4b9c01f8009002a095c10340158b26143428780d71b8a141c12b93150492096c129873917a64e8434a869b0d3a58a4a1c81db002a015447481b328464a54b0340158a1a141c0148119297600ca004c00900b2164c28392e71bde00540da81b300120a5402c803f00d24e845e9960700fe01642c98507252a4b9c01a83a305ca133c0c282e12bfa2e64079826d008a0c5407183eb249e2092034c015036a01642c9850725ce020c00482950e021c2c996806903b213940ba807d070a35da00ac0590b26141c9738e2700130a5401f8015001201642c9850725ce081403781bb298e051497d80b980fa159ca55406f823206dc98d82a700de01f6128819b0321002600a8295007e00240d9805917a6581c34d86950c9601f403fd18d267e510c95c836a80fb4e8402c85930a0e4a5428682e12bfa00cc0a285330a5e05f45814033a96a52f4216840d01f9002600a81b50366020c19e82950e0201642c9850f0a1a141c9738579007e0614385870d06164cb4034825d03b200cc37984e506d60aac138800900da4c5420b807d1dd63044128407d85ca30cc1d1807d00de1f5c21f8efe80fb52dc1ee8f5701720942004c2ab05ca00cc230865918660e8c2c989552936180c101809b297600242d9905309fe01bc03e821118ee05cc2978136802b0a5402c85930a0e4b9c01f8015040a531c0a2851f0a5e522c7ef401580fe0a54385808300b252a42c9850725ce15e400a81d9066e122427280df026606140e093fb082e00fc02c84cf0222033c81781450a5e522a088c2e507a63b9c08887790f8e4fcc0f29030802b0464a0c84e3002a546a14ac03f0e7100d60bd81751e6d00ce01980351e9901be0378eea80133eb481a902700123bfa149d1af021109b6019803701c63d52093c08304d9045639f8115024d09de1f484770fca0b9a110c2530442076a136c46111ee04640ac40bb8b4a02ea106c03f0e7d06562cd8276822b0d1428540b981f605f2055c32d0419023e02c849f0de21c0c10388b1037613c464184bf0942023a01fc0ab032a1cd413681950e6a016408a86f10e06127c366803f116213c42cd808e807f016438186f126ea127c366939b0cd6145c6828927099625d416f812f049e4d6c21580b9007d02ae05582c8815b14bc0a240ab832a1cd402c86f1022a4dd4a008703093e1b3468980ab036625d42788d05107e3732055c6cd00b2127c3788703052622c49ed84f10376023c3dc80ab015a115422882c71b990a4e24f8517040e001c01e419580b21bc408a93750cd6500419d8741032a042410381b529a2115a0cac059022a1bc49ba833b28020a7c45881b3040d04fe2f285ed157d045608a813f032a1cd41364195827e045438c82cc827f045402c86f10e06127c0ca86cd027e22c49ed84f1011e0bac1fa8b48827f0654366873500b2127c08a86f10e0604fc1b284c7124e132c14982de827f065436680590de2127c399813f0c4a0ac20cac059093e1bc414f88b10e82141ca9f82950b2613140e783cb032a06cc213812e822b04541644055a21e228434e808300a9045608a80590de21c0c24f86cd053222c4278937f011e06ec6418dcc853304543668059093e1cd43788d0511aa0a6425182b18de2344c38187330c3625d400a910e85330a64102413f80b21bc409f41158e320ac402c82c1022a06cc0e788b10e82141c14a4115858222c408a836508e9045602c86f1037e320c097410982160424973811485cf0fa42814293800e0a4a171c24108c109b6136871e85bf1b34a3493a10b8d0b36aff8b2b0a6a2c82164c1450a5e05f2160c0590de21c6414f82b180ae532c0be429fa35e1d0214cc14505ea0bbc5a6854f17210a5624f893f09890a4e573827985e6200a13bc2390c9624d44b3863684a3066c58d413f837e320c09f41dd8e6a078a02cc05903c60774069803b0e6a0d94afc87310d2a14f20bec2ef02f90776294814481830a84a70405980b207740608250841b0c8c1988afe818301640ee82ef0a8214a45de405980b203040eb41ed96520bcc56e40e198ae04c45f2405980b209dc106405981c207b407080590a522d0202cc57901c2153402c8529103221544028653039a28e4a3582a1063e56c4583946904d901660708059039a14a41b08ae1069615e42a6904c81c30bbc070827780b219242bc83370e290166b25827904ee016213cd38b0a5214ec14c42778a724f7a136c5290a762c8211fc0d3007608fc1b2873527f109562bc8d5884a315042948b44841b14fc2948c5a83db14a459741e98756445c12e839082c3126c16440c3887e030a060c0c102c107961bc904882c30cdc11c94ab2b7234940b082df02f605d47ba41618526066c2b38144818308fc8f880d3047e00ec06083370e221e149ef81e902c104fe0de88b1025d03a6097830b2455030619b81e501820d848b6878d05c6496a060c1e504a20cdcadc82390c960514106871701d204fc0f6833d018210d20f6c53314f629dc9638a7881d31bf411c83372b72)))) (q (q (q (ReplayFast.packedGroup 6 0x57fc678408d833206aa029c053011a06940cc81ad1dc90236029818b1fd2068477f405380a602340ae8fde811b06340cb8ee880a7062c82640498ac6058201bc58f006d010e0c6828080831ba43ef403787fa0a2a01ac037006a05f201bc041072e010c27980b5107e04cc020839700924ecc70680b5008613cc12e93bd006e023401a9663000e014c2d185291a5902d60208049276638346828db50966053a029c0492766383401a8d488093010c0208397009200d42798053107e35242bf8dbe80a700d430e86991a0a0c1c0208397008600d468285a50092168c08a857f09e61a8434c80570a0a36fa021c035008501269d988fc8087166c0054037806a1a9c2d185a50632010c08a853b0d4e0c640a78042806b01041cb86a10d5a00d4027805101fa032401b858f1a2605442558053082e13cc70781030091014e06480350c4a016c028862d0096118c030848e806f15e4353831901fa0144027804d00820e5c3508625016a05bc2798103006e053c43084ad1c3e24ca01bc1a900a6010401b8e551b9e04b472340c9806a01041cb808d0192049c71481fa824f168c2d288f911e6178447840c98096014422e8041072e023407e8e4f1b5e106c6a788e6816b1a9c18c8136806b166c01a40438b4a168c2fd80c8806b00d4021858f1c1e00d40218041072e18b430e85a50b4e049c8e280b5024e105c2c781390956144c3d18209009104e635080410d5a05ac2598dc1027a51645ae84f6824f163c31683fd008204e428381270842366c45b93fb07cd049e0a695868093072c02080491c91010e01a85a50b4e010caef8507024d010e9d98041072e02340218e0d1c0a106c0a6c5a50b4605cc630965918cd010e9d98041072e023401a85790d5a168c2d38699024e141cad784ab0396010402181fb083620fc0b18de0808718b4312845900820e5c70c808d0b4616940218e4f1c9a05cc6248c350ac23152021c0410b46169402181731c8e395c1c493f30fa60e6a09cc17f2b0d010e02085a30b4a106c0218c6118ce1f54b2c87b708b6391a093c041072e049a021c41b08f900d635383190af2010435086ad0b4616942fd814d02e200d4acf83d907da133c278847f027205fc4b78e0d1caa08240e583e5095a04d40214035829a1a8435684ed0b4a168c2fd86a706322d743ff81df198600d4064417f8b461694182814f10de150c2968c5082e301041cb808d02e105362d285a30bf61a9c18c814d029e03220b8c6a70632115a09bc04d00a203f49588137095e168c0b8816e82fb03f4028804f009a1a8435685a30b4a344c8b487ff12622494494892b0bc24f2c6b2417190c221bc4b2416fa56203f4028804d0b461694496895f12da5964257416bab0e053e2d185a51166168c2d295f28087010401b8e551b5e010c3aa412d895a04b20a6c041095a4eea09bc0410b4623ac48b8399125104ce6ea83ce8257155c2ad88fe824f023422b411980c2016c24a4115969a553c3b94111803a0174083410982fe374c0b78dfa81fb01846d340f38d120eba071c93504ca259c8b581f081bf0f344cc82f3135903761bf838e819f05244e8408f811e274205dc007000102d68a283d0811f052450840878a52150450940238046053c0164059897e07ba02ac64914d5002600480590c96457402a4059810e002402c80b5011e0166043800900b202e4ad380ba811f002415e408781ba021cb26800907a9021e02c8009011e037419d83bf010e4dfc2ca408791620a4c35294911162021c06781ba811f023c00480df01b9023e004805901c647dc06d80570676023a071c00929561c7c0a28551245d037eb2683d481bb002418b40bb908a22c489080879162042c04392e702124d7c05d84ee81af3dbc0ba9038819f141c8d784ef0b3202ee37985ea81730514294871e801f036400740b3843605aa048c17111e9021e4588845037501fe6948345181101be0b380b3054d01a634a869b09e101560a2852f007f05f40f64009841a015400480590b1e00fc00c820711620a4c9da81bd037613bc34f86f327f648d42f5828f269900fe004858f00b2015401f806911620a4c9da81bd037613bc34f86f301aa0fc422887391b8e48d42f5848f0e1a10cc14783e280d300242c78055007e04bc10280d9052a01a49fd847f01720512034c205025e06fc0a294ab0ace01f4a9c809d010e531c6114055807e1cfc004803f00b2163c03780551162211489e84ef093e585439c84c32742130437a405580de00242c7805911420154a8d801d00d1015602c80090b1e01bc450837b08fe4f8c211803f22ea01540d983610ce21bcc278869b09820a5202ac00900de228411c814d06f610a401f80550e7101be004858f00b200fc1ce806f1162211489e80e705264ed4277849f00e6585437991e10e72130c6e383d10e1a024c227958a80df00242c78059007e01bcb2681b3061613bc03f844b184501fe02c80090b1e01bc18581b309de0fc432c964d0e1a1c2c1ce803f07a21bcc05d836a80df00242c78059007e52a4037833b231201a49158e77022a0514a55856700fa04ac048959880d319641bd951b024e11fc243806880df00fc186954d0e7101a637981192a9500d62a3853511663332019ca5b0a6a293a004c20d007e01642c9850725ce14342878009114204bc6e680330e72) (ReplayFast.packedGroup 6 0x162c5a68593000255242838a9a813f18f419287090d0e1a0c8fc80e10cd600ac381809f045a1d8420580a4813f1bfc17e87a72256201430c87af0cf6100c20c838708ca162c8d98b4d1536025453d402b864a18f437f8657045e0d0413087090d061a1c098802b013e1e9c40286192a86100c8c04261845e195c37f884910821e5c402912b2856550c347809f08ca53ca118d16314a906ae12f81ab047d030648e9209018106ae38c866b108606ac9b9834704c254e4118849f2a7e1bd426186cf294109862838231abd202d20d5c66b108606ac3a04167809601440b39465023106ae118866b10861c6407882f3016903c6323866b10861bc43818507093e0a7c368924b1c5e54fc07883c70b2606740d542318cd6210c38c82310e8257fc13042318496552452d822f0cd6210c5de8741068e2e8492583a7170a1e9c31f823084c32f449b58ba082bb19340ae413fa6d604fa12fc5792c3508ae37582a1244a08ac406860b07f50946a2387db1111092e12583570496149a0f9c1f3101a2084057825129a608b4b0042518b3e19442f281f31016203440b88210806457a125c66b06ca4fe4aae81e50e8109168b98b63029613d438786cd2391052e5a1814b23322bf20d5c4850355052e5a1919722e62d8c5a191c7165251a418f814b16ca1cd48ed414b82962d0a07fc40901fd052e3458009135903fe192814b01fe0d0c420883928e21ea4342824a848313bc034849f2b5249b211dc6f127aa2414acc8368844b07340a841158646070c0a095370efa04520c3cfbf030e410a0c4c11d0d1206220e4c17d023905ae19a94770c964a0ca6d922902d505e611284e9224d05461c689ba81af035c81c411f85a2054206bc0d702c63fdc0bd909b02f23aac08f830b039108de42e8ede816f02dc1de422b8cba07d43ca422581e247ba10dd1f708d9084e8ef812084230c94a3888491082212c3cb912b0f6a0d62105c04d2461075e0788122834f127c36681c082e70c8c94e41318682137401540ffa256052c1a182ff0f91038619282868187194425440a38d6e1b6c349408986ca4a0a024c49b0aca1f2201ac6cd1a9a029c0248735006a350c17a95ca806b01242898507011200d42b880a28113012450891f105ea2692024c7350a0e15e404481d7042603fc07081a7042207140248a2d23e2030a024c5070a22163c39a808903ae084c2bc80ff01c219240d38211040a12f4216914d0806071420b80491006030c0988951139d038627c821b0ac6081410584bd02e6254416a85332a8e278407092e913b905ceaea8533133a0bd407040c38a0e1cd404481d7042615e407f858f0e02144428984170c92069c1088205097a04146fe842d005205cc20180c305ea26ba061c04905ea26aa024c58f0af201240b186d51dfe417c82980c28427029c109421b8a66279a0ebc7350d9a141c2bc821b17a6084c004833503ad086e04487350a0e15e407f8507140a0bd48f889a281ff00244a881d681131cd42898507030a00d4096856b0aca069c07f4035830a1c04044817d006a084eaea8154806b061401a82048113061412f8e77043605548c8922928da4b3c0808335005a084c0448183830605eca71421b84be44f473b41a78e02141c23f81a702fa04e204ac09524a904fe11f8066812b02542839538812b04fc04a924b0e7252d41cb8225045657545308a5f0ac6086a115d5d514d90896aea8a66843729944138a6883cb15e411f413faa0a11fc2bc840b061e08fc9e24139a49611fc20587bd08be513c8a286270c560794a5e4099827e596456485ed1595025604a8099014f47c400440998646026404a847f014d026604a82fb249615e404c8a5b14ae294c635839700760d742ef81388133026410d8acf15ae47a40a487c0843714d404cc47f012a059c17d924b0af2102c55a8aad0d7e31ac187809907420024195803b0d9e240c24f81c1149e20bc55b413f958604fc56040a78af2164c283823e812b029c9e2950504360bec9258c6b072e02544cb8ad7156e2b1c56891f115aa290c03a85af10021d6204ac095043f2ad48f88261156502560a48b5f1322265432991f1132602544c1421b8a6a11fc205821b2a0a4f14187421b956e26349258aad0d7e190455886530455067611d8236831306247ad8ec703463cf20c4c19d1d9e06247a3419d832e0634762408da4b221aa021c19d011a010a096cc8d025a0846646834d0ac615ac4f4420d866a2482101c1c306465562036c06d044a5812067c143019d07ee24f953e825b0d340964035a90a0472007c035001d005601a801480b300d402c41ef806a0b4a0f6c03507c5079601a8dd883bf00d43cf41db806a0a320ecc0350509072e01a8244838300d446a41bd806a0b720d7c035059506b601a83b2835700d440941a9806a46da0d2c0351e1d068601a8894833700d49f34199806a4f620c8c03504fd062e01a932682ff00d496440f1806a03c20bec0351fa505ce01a90a882e300d49a6416f806a4ce20b5c0350551058601a883c82bb00d431b4151806a1aca0a7c2791381053654682f3149104e694094bf14a904de17989c68267543440140418d220102011c241004504b663f857113d5049e1e494e4822b0d240d74103abfe33b207ed5ff173d03261c1818d03263e42021c19d008606ac7188f92816b)) (q (ReplayFast.packedGroup 6 0x4c4e1801f138a1b3401b873502a2012c4db81a705ea26640b5823a8097007c4e289b90cd61c0c36f84fd0a4a26c4205864928d207a44de8835072e07b42194037803e27144dc938b1362149410d8150803f14d44dc401d86460bcc06081cd1699006e04480088027018402e80f3006e00740498013009e1cd428d82750461004e079801d0026012c0288037054e24dc00d812b003a03cc118804b00a200dc153826111fd006e079801d10f20024367804b00a200dc15380930e0204fa009c0930e02012c0288037054e0074079805b0036017c009887112260024367811101e6012c0288037054e0074095801f003a03cc118804b00a200dc153806e803f00748b44013806e01440258081020e0024049804b00a200dc153801d0232007c2bc801302ba0cd4adc401f820e04644bc801d01e608c400f804c823300740798119029208c429489408293002436780930e02012c0288037054e007409fc05b0036017c08841198096014401b856d00121b3c0498701054e007402d801b00be0134088c57900260cd42609489013a0ab40ca404d803a03cc02e80610462146c0264107806e1dbc01b85930126007402e8061006a1462049c01d01e6046404980670495024e079824b003a04640258051006e0a9c0048013047e4a0a037c1cd04bd013601b80510096013423581ab046d007e2bc804b00a200dc153801d01e604ac49b855512250076079801f003a04fc43e852f10e9013e028803700960a9c040890f05e6231200fc04b003a01340dd813f0222017402d805f00c22554004804b009a024c44b401d806e03cc02e805b00a2007400d804b009a017c030801f22a2332402781590376221c445888510fa21b42f2814908e6056a027c05d00b6017c030801f19924544267804b009a06a440d803701e6013c00e801b009601344438151111622140a9886310d217940fa909120523edc7848fef08d64bf200fc73f006e014400e801b003e012c083806f0416001c040890a823315040f94107820e00dc028804b054e00dc028804b0bcd041e3f48712806f08f401b81190c92059c08387e901e652a41058887000e443a01bc167047a079401b4167847a017400e816723e204120b3c0f300ba017c02d806102ce06e4448887910fa158c00d801d02a608120dcc107041a017402d804b009a017c030895503710836083823d041a00240b3873f106108360048579285200ea0b3c23d049e00240b385790e6a083401d424f81e6222c179886882cf016c0308167092508f6127823c84db4db48fc424f820e52a211ec0f30495041e02e805b00a2017c030824f020e124c08c840b047a57040b3895506160ab4136873d062d09b602d805f020e0184249824f047a01744aa896902ce002439f9378847b48a41274107849e48a42bc824f00ba016c02f806100121b3c4aa823d0616041c24784c100ce04fc0f281110579041e00d805b00a2012caf6809d12d20024367857900ba007488788a100ce04fc083424f849e03cc136824b8496223a136c04b009a06ea127d1f10e0209b402e801d020a0024103864b025e093c89d800e84db0cf4025804d0376119407994db10ca531c079832d110e017402d805f00c2223c197863d0d862124402954310c606a4448942d10d103ce0c2804b009a03ca134c1af05b509860e6882284bf0144026905f1f5a41b441191fa825704ac118424b8a6a21f211fc365002508f602e805b003a006c025804d00be01840a9881b12a908c6069815083e714a44a541e58b1e082a01bc59500b600d40f2870f12d200da0d4c3630351079602e806103c906a614d895b03510796b14851882b701340258051054e21c408e801d00360bec0ad41ab89ae439a0aed4cb123d04fe283820a81e748a408e40f181e603da070d3552542131427686d10de9029eab690c8814b0cc41918c26813f0bcc04cc2ef04890256053802680570c945ce8ce5153251d490f8cdf0f4e0bbc4078613164d009e0138133099a009e12f80a50cd6092c0d5802b01fa0294013866b049606ac015809f064a18f404a823f0a0e127c9b5953f0b261bd4232926d0d6a51c44248841100a44ac04c86770c22194411840a5a6a60d9c07040278cd6092c0d5802b013e1c64013935306ce552405295ff05e633846608db1199d009e335824b0356009c015c2a1005502be205815c813f027c15080f1053a02bc013c719004e01e48fb823e804f57fc01340af8cd64d4c1b39557015e25740e78741052e1a54a829403289103c604f829d0da203c41b380af12ba08f440a829081e3027c15080f10e8201e407ec38d14a103c62bc80f1047d027e04f833d27f203863a0940103c9029638c93f92bfe4f5436c81ab0c7a092c37f866b01fa03840f98a4a813f19ac12581ab00561c6404f84ab2bfe01e49a9821b0b59027e12581ab013e21048958849100a19ac015863d014a534c17980e10da2098452a927d0e8215e409f4261aaae55240578d810d4600049c784c681c3292ca888b9a814b19ac01583250c7a029433c867b0bba038489a803e81c3485c0708a5917065524238823e81c30bbc89a9172814b1844328916314b254445e7409f8cd600ac192863d23f203843848687013e184432882fd0f4e44ac40287af070e098430285dd04d2485c052426995365444673426188ca) (ReplayFast.packedGroup 6 0x16002810b00720af4a42859501a500e60028a3d07f10016864904701c2431c2c1807f07e6001408084c4800b432482380e1218e160c03f84cf0072001420b8061018a4312030c135019a372caa78276800b001485f838b07de411c07090c7026a43242c1807f099e00e437a83ad0da212ac05090c5019a0fa46e595a10fc601849fd841f1d6d028600290bf07de0e2c1d686f50da2411c07090c7026a01fc48c80610fc6028406e406180fe432482380e1218e160c05381511e3202fc00290bf09d6133c01c87630ff24bcc0548577200209c438c81b300c20f82002d04701c2431c09a90c90b0601fc267803907be56843f187c3042e42ec07290c5000a031621380dc800b039486284cf01c2431c1ef8039208e04d403f90c90b0656843f187c3042e42ec3f38029000a032c06280bf21363adc0688f1881cb133c01c80e1218e0f7c823813500fe43242c195a10fc61f0c1e085c5042e42ec3f387c7019a041c23d82090bd2442c86540e1a08e43242bf807f01c20fe40d9838081c3411c8648151031a4d24800407f8b2a04ec283904701760af2032c4431e3100e615e843721920394344810b16ba019407080d309ce03cc85f8f19087a06dc0d890c5216a571480082230a3e00e403f40e196ba0194283938e80cb22c434490c900ca43142208f19036e0e02032c595271e042c5ae849f1c6e019485f84eb03de2d34abc887f062d01968238689219238dc2218f19036e06c403280e106ed042e823857f2191040645886cf24d903ce8648437088635b485f4029842a00a484040d181a238dc129824904b642040cc8e2107fe09c414190cb0f5617cc84690bb217e07440f0931103f103869fd864d084609240cc81911c4102868639047099e0af42c4816316ba4004255926d01061404a0683e9218900a671b820f04320874846909b2196076401480a08177058c98c90008143513499481d90576040416d409b8de246ba02fc49f01c10076167801d0de255d200ec01d07e6127c02f82710de20da40d0871e80bf026c02f84308137017c1678d5480bf026c02f82cf1575017e04d805f01e61bc48cd82cf0e81026e02f86f10e0e09643c9824680bf017c00e82fb02a2055404d80a1067a0cac31e8707028214d45d982b524ea1afc3608d1f28c2446400540a182820d0ca80409b85f600740aa870702a20cec101405f803a05440a082fb003a0b3c3a08a1b2599007600e8b4d2a920bcc528401d894a002400e955324fa036cae28b7316de0cf411582510bba44d460a401d81360c8c05087a7100a08bc37f865700120fcc00e8095171e57745d98b7f0812017ca9d8bc08143487c1d38bb28137026c00e8bc68137009c11786ff0cae18f4195809b0f4e2134402884b28e21a0c3438c990c320a840fb813081370cac17d80092a921bc4381921f08f205fca3086c103fe24345d9405fa8d202ec9a2404b80be08d432683b104ce026c0f5804a80830284086856f07760102083c0cd087a001201fc03f03ad03ee04f81450a662e0a07cc139025900fe893868926a900f68f8803f007a2c9a036c239298651dc03681f0807f578c299803e81e70b3c60c40ad8a8a14ccaf140738fea1e0400b4055a90a449c0918121119e131c262802900e64aa2023ca6905e6291201ad4c9008e00d439f92bf271600241f98055016e481a01ac04723e200240569469006a03cc06f40ada3e2105c056803e81ab0bd44e1407d85e62662023c70101aa1a74aa686cf00120dc40d2833728d208e4692841701f2091402380fb065a037c03e85731ee903e606a869d2a9a1b3c19e86cb066e51a411c84170c964b1c01f852f05ea2cf2079c00902aa03042b9856b192e0bd458a40c1838a081407c8188817b049c03ac1810749015639f938b0e0206941b7807507e641440e38224806b1c040d2833700ea01540be815506de192c20581ed0cce095c12e847f23e203cc3858035222e526c038810b018205a40b18243017a3d4a01ac035122901d603a80bc806b11fc01a859281e746a42fd82c481833d0c7ef403f818200fa06ac3370981030602380932ace030439a8ba281830fcc29495e2808f011caf187190e7e0fcc2a89206808f024c0609567008e09143c280d4808f024c0608785012603048d495670af2035457988ad11562c8c1a293471b06515c15282a305f20fa402394b68183024c38080c101aa03cc8f88af3020e28d40d2818e820f1b6c32982a1064600249a189a081e747c40a540d58126035417a8bfb064203cc54d8157267a1b8ca4a884d19ce4a0442c8c7b2356578a079c701034a31ec023c0472bc50356161834506a200244e440c18ca6192499d871701aa03cc36d8009020e0bbc19680c0820f2c8c4d08351268d03ce06a86492676194c0a58009065a27ec1a881c326860e1c88e94950f5e339c940910724fe31ea06ac7170c924cec06a811302950356324933b0012035417a89a081ab0a841a882f5146a2c8c11a8337258d03069a189b4812731041798b7a81230d0c15a817281130d9494740818ca20c9425440778c56188c06a816080df0a8406b401380260672011c0130045018600980908073004c01c405f8026093202ec01303bd016e009896e80a3004c481404f80260e4a026c01311c900b6009802c8097004c03b4037806e26d429789b8806f))) (q (q (ReplayFast.packedGroup 6 0xd444cd40278e7200143a04013802616da00cc9e30a662842009c013048a47c416b40138586004c51680771421004e508801300fd005619980648027004c8f882448027004c50882c300b1003e00680050a6a2d9c01a8533161d00365708009134a2d040028b4729262144889800d01222bda006c0051682002439c803500d9001639a8005001e003440194fb0af2009a006c01305e61cd4002800f0056004c00c801505ea003200ac735000a003c00c80550d9e01740aa8015138a2ebc5de8565018100560098017000a1cd4007802b00320154367805d0d6e0c9431e91f910922104407880522564abc0178029003e00dc00a85350a922df201bc343064a00dc5c58049171900de1a1863d0e0601142338a4f174a2df4a89866d106e05c41578bb7081e1bbc1a9913703fa0132017c6110caa00bc01b89b2805f0504aad40178bba17b489a8082801b2bac4cc86b70c7a0d0ca8985350019004e0078055000a1cd40098735000a003c01580170c7a00bc35a86cf048a0acc04f89c30686544a017c005001e015402e87350056005c29a8bbb1422154c08a856f005e005464b401780aa2f6400c8a2b014a0504a9b94a10f521b3c3bf805d1a3235042b280168057003c00287350af200ac013c03b0a0e004a00cc0550027009c3818579001200ec36786f1093e07ec0e092a124da173c8f083c500a2023c0e786650026006402d85928057003c00287030056200c4e88b7700aa0bbc12286cf00ba00fc6028c0f004a0434030402b800a1cd4179807b16f1004629a89ca801f1c64a6580050e6a003caf28bfc801f003c008871929961cd4381802b138226d45d0863d0d6e0c9438482111082292c895866d2bc60c9402291d3171214c411680af012500ae179800f8e6a1c6400780b480231c64a6580050e6a15e403a802b10062e7c5fd807119ce004401c8a9a805700142bc802b0073552401d402b80ea1c64a6580050e6a051c01c802b020500e61798b9b174200e452540758e6a1c64a658005039e199437783670102051c38c8735000a532c33286ef039e0d9c04095e905e601d204ac579007502064018bfb016a122c54d4075973a122c525407197f60c9405a40698572079c16c40618aca05547cd405d80e2026a02dd33703350156283800080730a8404040298c7a09b2002c00525060772007d4cb2bc900161b287270e52001400780df06220c2c1b283630e061b3c0c5802904d202542c993410eba00e4a1b400f86220c2c189836506c60cf4381800e8073246c02d4029a8da0172007c061007201a4014800f00aa02f201cc68901da4b7401c4029805205ec0ba81971db21a247654061a78a059401c8055835e164a014c0290b26003c01c868900d100a69a481af00ea53ba007c16f06f500161b283630e521c0c014859300c2030404e81c30142001408e81890d120e7c0978309001d00167f3859308ca1c9c19e87350e064f148ff800508a20064a9c86391fc60c7c02a87b309a6018a050c0c1033e05a40b68189278a04bc3448e7c80ab115c02a829e813b0d8c39a809d08722b4a04ec2f505e6536c51740618052164c1b283630e6a01844c68535132901862328061141e14d4514400f84c6003a030c2d70542195ca6e86b700bf0cc429b402986ca0d8c39387030e3200a4a65805f035a27e44c58207025e0a8412b8f3e80bf0d94283806080530d94393870300be00a4283812f224e072202fc7270e6a1c0c0d6812f02fa04740bc86cf03c50156344805f00a9025615b833329b609a4016837b0b25023e367811e810b070c1124083810a47c4041408595ca0bd45e54083979a14d45da403d8a5e00f203bc00900ee01fe29a8a2a80db192ca6383370e2e01b203bc00900ee14cc4f1407790061c6401a4059801201644f1852f271627ea038c6892541018e67d85351a2900b6031802d0e720c5a032c3310005018e031893500ca1c9c18b4063926a019411c826526d2018c18d836500ee305c88d889700e251dc0714077926a1cac016806504721d04132936900c60c6c1b2833d235a4c841358705007206bc2c9816500d201dc042822704dd01de2ee950701ea17d429a8a0e80d3060c1d2406386220afc15b932500e204140314065a99e4a3a029c1bf00a60542030c001029d004e0d9801280b3192c38786cd0159012e2c68060808b15a407f403981d2228201bc095006d00b63828194805306f402c4025811e033c0a08c0e8047046c09084a701de070200ac64d0e065414535802702f9004e2838240800b114c0ed80770331000e15e9047219215fc0028fc1208e43240c98e370006004c0a88025095612f425f84b727be42ec1fc80d301ba039c04184cf002a42fc0058159082e22ec01187c5036a019200ac177002900961f980138006411c009850703a608a2009c01301ce0fe2009c003005200b425f8511027a041401280dd00260fe2012d0c901ba00942cb93df01b2027492a804b03aa16ac93e806701f100b60018597097a06f482381632002039c9bf80dd06f622ec009c08300a2165c04180d906f600b4326801305c608849424029827a02ec82340038b2a00141d48fc1208e43240c9815101a601a482390c7000a3f040c98129008a03740b19001010600e4a0690c5019a0fa4ad087e30fce1dd420e80030052470201cd26d07e5) (ReplayFast.packedGroup 5 0xa400e801504e200e40208001002e1cbc01f80f7042609f201fd1a700a100ee001801d0e3d000e15b80170342005402082710666536c03480030112469c027803f007619ac03787050396190a01dc08b0061007600a846d008100560208271002e47dc06d801d0042011c2ca8665009a016c007803f05420bd400a803a809b013407b80518a4600c2026c4e30342003201cc0410cae016c00780390d6e11ac150805e803b010403c801c808f00144214045800a4432021c0172bf10106119853500ed00fe198805a807b382c6f5815f1b2d00ee4d580c3135100e6023853513d500de01b95e50a8e00de038852f00d900a600b910c80471b3c0bc4021800a490400295c50046008404a4023806e00a4002872d2b8a020c01189c0806f00a4002872d2b8a020c01e8039006e14d401d4037807e14d401b40398a6a00e201fc0630082270201ec0290a6a00f2011c023141d00a600295c508d9007e00f8044804733ec5588c95008234d200bc6f1002e001401085950002200c1b294fa80434a0c006401b8a6a263200bc6f1002e08c40c2801b0e0602141988021067a1c9c001907525660c2c0d180f102fa3c0a010c1850042010c01393f924820232010c0170de21a9434a80230246469c035802125a602c4029401b802e0e3401f40178a82005c013801b00a241d42ac80790079005e0148017169a1bc42374017800a46f437886ef010e0204179804d17560bd400b8ade810f1bc45264081975a020404c4083800a4fe2014c6f1005102066878aa51006494c1288d0a808307d432e804080ff00d4001407d804e165203dc0c9030e3ffa006c00d03c5018e006806280ef00340994075801a02aa038c00d2bd501b600694d880cf00340434061801a0ca2019c00d00650176006806680b70034a6f4059801a09ea02bc00d01d5002e006800a80ab003402b4051801a286a026c00d175d01260068aa6808f00344f84045801a271201fc00d178d00f60068a28807700346564039801a2b3a01bc00d1add00d6006833a805f0034059402b801a0492013c00d004d005e32b82a1002e0cc46a9402984aa00368f8800d0171003e0098802801b003c00692bf0289003e00786cd0079003e6a6800d800a0034100800d005247c417a800e801b0034014c803000a47c401a80fa801b0bd400695b923e200a4593852f168100a601482f3001a4e848f8864b068a020ca4392c705ea08d45174029801a4e848f8864b00522f4c34e864b274208e4aa6833d258e0bcc0414029801209cca438047046a4b1c17a8028801b47c4004802b15b20c7c17a807d0d160032014c345005100ae38584248053)) (q (ReplayFast.packedGroup 4 0x243678011000e1a2402a84c72542233a003c00300121b3c0088179000a045c3818007260e02dc01e40078016114400380851c15001e38186a90d3e157c2768041000e0422005c7030c62189c38280110b0a253c6f58de30abe02dc267843708b2139c6f38dd30096105c0054011800a003e01380f6800700340138333056e003c199804104724554a6d870501ae00b40018361000a05f406380308007000c1b882a10029003e16c825301b900260048155006a081c004800500ea22c403d4005808200140078003002226bc17789c68023016c00283310026028c1a5899905ea004a007c02700b60074002c05b000a004400b805a800b016c198800f00360bec033800502a1003e00f805b00320cc4417800e803f006c06a8998800b001403f401b8056006c88c80568037006400f805b056a0cfc17d8331021e190493a82f30049006602d86c10d6e27ec02d86bf003214d450540198036016c35b91190031006e00d805a801f04dc007401d806a019200dc6b70d86091200ac0090666005403040178666005601380648007009c8de80030086006c01391bd000600740198017008a05340108015009a165200ec05901f9006e00d805a802b005410f806505de0c2ca6d8a38802b14d40a184090ad20124039937c8007009c00180090076) (q (ReplayFast.packedGroup 1 0x402e4007805e569c01b400582aa001400387050e060db404b4007800e01f40028009023a008c0064009800a0024344800e801305f409740078006) (ReplayFast.packedGroup 0 0x41004e00040018004800300bc2bc8595000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28505 : (runProg 6 (evenMask 217) (s28505,get4 s28505 0) p28505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h28 h32 h46 h64 h78 h80 h86 h91 h96 h109 h111 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28505 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3775,(R Z7361 u64 64),(R u1 Z4 1)⟩,⟨Z966,Z5022,Z966,Z966⟩,⟨(R u68 Z1864 68),(R Z5551 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6318 u80 80),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z202 65),Z4096,(R Z7530 u64 64),(R u65 Z202 65)⟩,⟨Z1160,Z5258,Z1160,Z1160⟩,⟨Z2060,Z5718,Z2060,Z2060⟩,⟨(R u57 Z2914 57),(R Z6764 u80 80),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z476,(R Z4522 u109 109),(R (R Z7852 u64 64) u111 111),Z476⟩,⟨Z1471,Z5339,Z1471,Z1471⟩,⟨Z2264,(R Z5795 u109 109),Z2264,Z2264⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6944 u80 80),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),(R Z4726 u124 124),(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨(R u32 (R u28 Z1618 28) 32),(R (R Z5450 u91 91) u120 120),(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨Z2459,Z5958,Z2459,Z2459⟩,⟨Z3467,Z7161,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3828,(R Z7409 u80 80),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),(R Z5044 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u46 Z1942 46),(R Z5578 u124 124),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2740 117),Z6442,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z301,Z4230,Z7658,Z301⟩,⟨(R u32 Z1191 32),(R Z5277 u109 109),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 Z2117 121),Z5736,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2936 121),(R (R Z6792 u64 64) u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4590 u109 109),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 Z1501 32),(R Z5374 u109 109),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2321,(R Z5818 u109 109),Z2321,Z2321⟩,⟨(R Z3235 u64 64),Z7010,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z719,Z4942,Z719,Z719⟩,⟨Z1743,(R Z5471 u91 91),Z1743,Z1743⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6040,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3589,(R Z7190 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3873,(R Z7447 u80 80),Z88⟩,⟨(R u117 Z1067 117),Z5206,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1986,(R Z5669 u124 124),Z1986,Z1986⟩,⟨(R u53 Z2758 53),Z6630,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4314 u91 91),(R Z7756 u111 111),(R u4 Z340 4)⟩,⟨(R Z1282 u91 91),(R Z5299 u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2182,(R Z5758 u124 124),Z2182,Z2182⟩,⟨(R u57 Z2952 57),(R (R Z6882 u64 64) u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u14 Z602 14),(R (R Z4636 u109 109) u120 120),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u32 Z1555 32),(R (R Z5393 u109 109) u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u46 (R u14 Z2364 14) 46),(R (R Z5835 u109 109) u124 124),(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),Z7058,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R (R Z4962 u91 91) u120 120),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨Z1790,(R Z5488 u91 91),Z1790,Z1790⟩,⟨Z2610,(R Z6166 u64 64),Z2610,Z2610⟩,⟨Z3641,(R Z7256 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3958 u120 120),(R Z7472 u80 80),(R u68 Z163 68)⟩,⟨(R u86 Z1121 86),(R Z5227 u109 109),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2028 u111 111),(R Z5694 u120 120),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2821 53),(R Z6716 u80 80),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4410 u124 124),Z7810,(R u1 Z389 1)⟩,⟨(R Z1340 u92 92),(R (R Z5319 u91 91) u109 109),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2217,(R Z5776 u124 124),Z2217,Z2217⟩,⟨(R u57 Z3003 57),Z6915,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4681 u124 124),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1593,(R Z5414 u120 120),Z1593,Z1593⟩,⟨Z2412,Z5856,Z2412,Z2412⟩,⟨Z3380,Z7087,Z3380,Z3380⟩⟩,⟨⟨(R Z887 u22 22),(R Z4998 u120 120),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1828 4),(R Z5524 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2668,Z6270,Z2668,Z2668⟩,⟨Z3722,(R Z7299 u80 80),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3784,Z7381,(R u1 Z12 1)⟩,⟨Z970,(R Z5029 u109 109),Z970,Z970⟩,⟨(R u53 Z1885 53),(R Z5559 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2723 53),(R (R Z6338 u80 80) u111 111),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4110 u124 124),Z7576,(R u65 Z212 65)⟩,⟨Z1164,Z5263,Z1164,Z1164⟩,⟨Z2071,(R Z5722 u124 124),Z2071,Z2071⟩,⟨(R u57 Z2920 57),(R Z6776 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z491 u78 78),Z4530,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1475,Z5357,Z1475,Z1475⟩,⟨Z2270,Z5801,Z2270,Z2270⟩,⟨(R Z3180 u64 64),Z6969,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z707,Z4926,Z707,Z707⟩,⟨(R u1 Z1663 1),(R Z5454 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u46 Z2467 46),Z5974,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3495,(R (R Z7171 u64 64) u111 111),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,(R Z7421 u80 80),(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),(R Z5052 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1966,(R Z5585 u124 124),Z1966,Z1966⟩,⟨(R u117 Z2744 117),Z6486,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z306,Z4266,(R Z7677 u64 64),Z306⟩,⟨(R u86 Z1209 86),Z5284,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R Z2131 u109 109),(R Z5744 u124 124),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2940 121),Z6823,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4600,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1507,(R Z5379 u124 124),Z1507,Z1507⟩,⟨(R u46 (R u14 Z2352 14) 46),(R Z5822 u109 109),(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨Z3246,(R Z7026 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z723,Z4947,Z723,Z723⟩,⟨Z1750,(R Z5476 u91 91),Z1750,Z1750⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6082,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3595,(R Z7195 u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3877,(R Z7454 u80 80),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1105 86),(R Z5211 u91 91),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2003,(R Z5676 u120 120),Z2003,Z2003⟩,⟨(R u117 Z2787 117),(R Z6650 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4333 u91 91),(R (R Z7767 u64 64) u111 111),(R u4 Z347 4)⟩,⟨(R u28 Z1302 28),(R Z5303 u120 120),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2186,(R Z5762 u109 109),Z2186,Z2186⟩,⟨(R u57 Z2956 57),Z6889,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4642 u109 109),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u32 Z1559 32),Z5397,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u46 (R u14 Z2368 14) 46),(R Z5839 u120 120),(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,⟨Z3337,Z7066,Z3337,Z3337⟩⟩,⟨⟨(R u32 (R u14 Z770 14) 32),Z4969,(R u32 (R u14 Z770 14) 32),(R u32 (R u14 Z770 14) 32)⟩,⟨Z1803,(R Z5493 u91 91),Z1803,Z1803⟩,⟨Z2634,Z6210,Z2634,Z2634⟩,⟨Z3651,(R Z7264 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4064 u91 91),(R Z7477 u80 80),(R u68 Z167 68)⟩,⟨(R u86 Z1125 86),(R Z5232 u124 124),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2036,(R Z5699 u124 124),Z2036,Z2036⟩,⟨(R u117 Z2845 117),(R Z6733 u80 80),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4478,Z7821,(R u65 Z421 65)⟩,⟨Z1353,(R (R Z5324 u91 91) u124 124),Z1353,Z1353⟩,⟨Z2225,Z5781,Z2225,Z2225⟩,⟨(R u57 Z3013 57),Z6923,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z4690,(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5419 u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2416,(R Z5861 u124 124),Z2416,Z2416⟩,⟨Z3386,Z7111,Z3386,Z3386⟩⟩,⟨⟨(R u86 Z897 86),Z5003,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1836 4),(R Z5534 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2673,(R Z6282 u111 111),Z2673,Z2673⟩,⟨Z3732,(R (R Z7304 u80 80) u111 111),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3791,(R Z7391 u64 64),(R u1 Z17 1)⟩,⟨(R u4 Z980 4),(R (R Z5033 u109 109) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1909 117),(R Z5564 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2729 53),(R (R Z6348 u64 64) u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4118,Z7621,(R u65 Z219 65)⟩,⟨Z1176,Z5267,Z1176,Z1176⟩,⟨(R Z2080 u120 120),(R Z5726 u109 109),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2928 57),(R Z6781 u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z515,Z4550,Z515,Z515⟩,⟨Z1485,Z5363,Z1485,Z1485⟩,⟨Z2279,Z5809,Z2279,Z2279⟩,⟨Z3206,Z6993,Z3206,Z3206⟩⟩,⟨⟨Z711,(R Z4933 u120 120),Z711,Z711⟩,⟨(R u65 Z1700 65),(R (R Z5461 u91 91) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2501 u110 110) u111 111),Z6002,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3505,Z7178,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3854,(R Z7427 u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1041 53),Z5194,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1974 u110 110),Z5656,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2749 117),Z6542,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z328,Z4286,Z7735,Z328⟩,⟨(R u57 Z1239 57),(R (R Z5288 u109 109) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,(R Z5750 u124 124),Z2151,Z2151⟩,⟨(R u121 Z2944 121),Z6842,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u28 (R u4 Z560 4) 28),(R Z4612 u124 124),(R u28 (R u4 Z560 4) 28),(R u28 (R u4 Z560 4) 28)⟩,⟨(R u32 (R u14 Z1516 14) 32),Z5383,(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨(R u46 Z2356 46),(R Z5826 u109 109),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R Z3261 u111 111),(R Z7036 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z742,(R Z4954 u91 91),Z742,Z742⟩,⟨Z1762,(R Z5480 u91 91),Z1762,Z1762⟩,⟨Z2582,Z6102,Z2582,Z2582⟩,⟨Z3615,(R (R Z7201 u64 64) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3882,(R (R Z7460 u64 64) u80 80),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1113 86),(R Z5215 u91 91),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2010,(R Z5681 u109 109),Z2010,Z2010⟩,⟨(R u53 Z2807 53),(R Z6672 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4354 u91 91) u120 120),(R (R Z7795 u64 64) u111 111),(R u68 Z361 68)⟩,⟨Z1320,(R Z5309 u120 120),Z1320,Z1320⟩,⟨Z2191,(R Z5766 u109 109),Z2191,Z2191⟩,⟨(R u121 Z2980 121),Z6899,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z646 u78 78),Z4650,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 Z1563 32),Z5402,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2404,Z5845,Z2404,Z2404⟩,⟨Z3352,(R Z7072 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z814 1),(R Z4976 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,(R Z5501 u91 91),Z1814,Z1814⟩,⟨Z2649,(R Z6234 u80 80),Z2649,Z2649⟩,⟨Z3689,(R Z7282 u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4080,(R (R Z7482 u64 64) u80 80),(R u68 Z171 68)⟩,⟨Z1129,Z5249,Z1129,Z1129⟩,⟨Z2044,(R Z5706 u124 124),Z2044,Z2044⟩,⟨(R Z2857 u120 120),Z6739,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4492,(R (R Z7831 u64 64) u111 111),(R u65 Z428 65)⟩,⟨(R u28 Z1398 28),Z5329,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2238 u111 111),(R Z5786 u124 124),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z3037 121),(R Z6931 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4700 u124 124),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5425 u91 91),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2420,(R Z5865 u120 120),Z2420,Z2420⟩,⟨Z3417,Z7128,Z3417,Z3417⟩⟩,⟨⟨Z914,Z5010,Z914,Z914⟩,⟨(R u68 Z1851 68),Z5540,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2679,(R Z6292 u64 64),Z2679,Z2679⟩,⟨Z3738,Z7333,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3806,(R Z7399 u80 80),(R u65 Z23 65)⟩,⟨(R u28 (R u4 Z987 4) 28),Z5037,(R u28 (R u4 Z987 4) 28),(R u28 (R u4 Z987 4) 28)⟩,⟨(R u46 Z1926 46),Z5570,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u53 Z2736 53),Z6394,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u86 Z264 86),Z4213,Z7650,(R u86 Z264 86)⟩,⟨Z1180,(R Z5273 u120 120),Z1180,Z1180⟩,⟨(R u57 Z2089 57),(R Z5730 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2932 121),(R Z6786 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z532,(R Z4558 u109 109),Z532,Z532⟩,⟨Z1497,(R Z5369 u120 120),Z1497,Z1497⟩,⟨(R Z2292 u124 124),(R Z5814 u124 124),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3211,(R Z7000 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z715,(R Z4937 u91 91),Z715,Z715⟩,⟨Z1729,(R Z5466 u91 91),Z1729,Z1729⟩,⟨(R (R Z2505 u80 80) u111 111),Z6022,(R (R Z2505 u80 80) u111 111),(R (R Z2505 u80 80) u111 111)⟩,⟨Z3543,Z7182,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3861,(R (R Z7433 u64 64) u80 80),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5200 u109 109),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1978,Z5661,Z1978,Z1978⟩,⟨Z2753,(R Z6592 u111 111),Z2753,Z2753⟩⟩,⟨⟨Z333,(R Z4298 u120 120),(R Z7745 u111 111),Z333⟩,⟨(R u121 Z1270 121),(R Z5294 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2171,Z5754,Z2171,Z2171⟩,⟨(R u57 Z2948 57),Z6854,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4622 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u86 Z1544 86),Z5389,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u46 Z2360 46),(R Z5830 u109 109),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7047,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R Z752 u80 80),(R (R Z4958 u91 91) u109 109),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1776,(R (R (R Z5484 u91 91) u109 109) u120 120),Z1776,Z1776⟩,⟨Z2606,Z6130,Z2606,Z2606⟩,⟨Z3632,Z7229,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3886,(R Z7466 u80 80),(R u4 Z158 4)⟩,⟨(R u86 Z1117 86),(R (R Z5219 u91 91) u124 124),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R Z2024 u111 111),(R Z5685 u109 109),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2817 53),(R (R Z6706 u64 64) u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4382,(R Z7802 u64 64),(R u68 Z373 68)⟩,⟨(R Z1336 u92 92),(R Z5313 u91 91),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2207,Z5772,Z2207,Z2207⟩,⟨Z2999,Z6907,Z2999,Z2999⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4672,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1567,Z5407,Z1567,Z1567⟩,⟨Z2408,(R Z5851 u124 124),Z2408,Z2408⟩,⟨Z3359,(R Z7076 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z851 65),(R Z4994 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R (R Z5506 u91 91) u124 124),Z1818,Z1818⟩,⟨Z2663,Z6254,Z2663,Z2663⟩,⟨Z3696,(R Z7292 u64 64),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z175,Z4088,(R Z7511 u64 64),Z175⟩,⟨Z1153,(R Z5254 u120 120),Z1153,Z1153⟩,⟨Z2053,(R Z5713 u120 120),Z2053,Z2053⟩,⟨(R Z2881 u64 64),Z6746,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z440,(R Z4504 u124 124),(R Z7840 u111 111),Z440⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5334,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2242,(R Z5791 u109 109),Z2242,Z2242⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6938 u80 80),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R Z4720 u120 120),(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5429 u91 91),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2454,(R (R Z5870 u120 120) u124 124),Z2454,Z2454⟩,⟨Z3427,(R Z7136 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z940,(R Z5017 u120 120),Z940,Z940⟩,⟨(R u68 Z1859 68),Z5545,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2696,(R Z6310 u80 80),Z2696,Z2696⟩,⟨Z3750,Z7353,Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,(R Z7367 u111 111),(R u1 Z5 1)⟩,⟨(R Z967 u91 91),Z5024,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1871,(R Z5555 u120 120),Z1871,Z1871⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z6322 u80 80),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z206 65),Z4100,Z7550,(R u65 Z206 65)⟩,⟨Z1161,Z5259,Z1161,Z1161⟩,⟨Z2061,Z5719,Z2061,Z2061⟩,⟨(R u57 Z2916 57),Z6767,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z482,(R Z4524 u109 109),Z482,Z482⟩,⟨Z1472,Z5353,Z1472,Z1472⟩,⟨Z2267,Z5796,Z2267,Z2267⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6945 u64 64) u80 80),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),Z4921,(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨(R u32 Z1620 32),(R (R Z5451 u91 91) u124 124),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2461,Z5962,Z2461,Z2461⟩,⟨Z3488,(R Z7162 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,(R (R Z7410 u64 64) u80 80),(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),Z5045,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1954,(R (R Z5581 u120 120) u124 124),Z1954,Z1954⟩,⟨(R u117 Z2741 117),Z6462,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z302,Z4245,(R Z7659 u64 64),Z302⟩,⟨(R u32 Z1200 32),Z5280,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2119 121),Z5737,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2937 121),Z6798,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4592 u109 109),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 (R u14 Z1503 14) 32),Z5376,(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨(R u46 Z2349 46),(R (R Z5819 u109 109) u120 120),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3237,(R Z7013 u111 111),Z3237,Z3237⟩⟩,⟨⟨Z720,Z4943,Z720,Z720⟩,⟨Z1744,(R Z5472 u91 91),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6042 u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3591,(R Z7192 u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3874,(R (R Z7450 u80 80) u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),Z5207,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1995,Z5670,Z1995,Z1995⟩,⟨(R u117 Z2784 117),Z6634,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4322 u91 91),Z7757,(R u4 Z341 4)⟩,⟨Z1288,(R Z5300 u124 124),Z1288,Z1288⟩,⟨(R Z2183 u110 110),Z5759,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z2953 57),(R Z6883 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u14 Z603 14),(R (R Z4637 u109 109) u124 124),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u32 Z1556 32),(R (R Z5394 u109 109) u124 124),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u46 Z2365 46),(R (R Z5836 u109 109) u124 124),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3317,Z7059,Z3317,Z3317⟩⟩,⟨⟨(R u32 (R u14 Z761 14) 32),(R (R Z4963 u91 91) u124 124),(R u32 (R u14 Z761 14) 32),(R u32 (R u14 Z761 14) 32)⟩,⟨Z1797,(R (R Z5490 u91 91) u120 120),Z1797,Z1797⟩,⟨Z2611,Z6170,Z2611,Z2611⟩,⟨Z3642,Z7259,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4056,(R (R Z7473 u64 64) u80 80),(R u68 Z164 68)⟩,⟨(R u86 Z1122 86),Z5228,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2029 u111 111),(R Z5695 u124 124),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2822 53),Z6721,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4412 u124 124),(R (R Z7816 u64 64) u111 111),(R u1 Z398 1)⟩,⟨(R u28 Z1346 28),(R Z5320 u91 91),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2219,Z5778,Z2219,Z2219⟩,⟨(R u57 Z3010 57),(R Z6916 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R Z4682 u124 124),(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨Z1594,(R Z5415 u124 124),Z1594,Z1594⟩,⟨Z2413,(R Z5858 u120 120),Z2413,Z2413⟩,⟨Z3382,Z7089,Z3382,Z3382⟩⟩,⟨⟨(R Z890 u22 22),(R Z4999 u124 124),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u4 Z1831 4),Z5525,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2670,Z6272,Z2670,Z2670⟩,⟨Z3725,(R Z7300 u80 80),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3786,(R Z7385 u111 111),(R u1 Z13 1)⟩,⟨(R u4 Z973 4),(R Z5030 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1900 117),(R Z5560 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2725 53),(R (R Z6340 u80 80) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4112 u124 124),Z7591,(R u65 Z213 65)⟩,⟨Z1165,(R Z5264 u120 120),Z1165,Z1165⟩,⟨(R Z2077 u120 120),Z5723,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2921 57),Z6777,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4540 u120 120),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1476,Z5358,Z1476,Z1476⟩,⟨Z2272,(R Z5804 u124 124),Z2272,Z2272⟩,⟨Z3197,Z6976,Z3197,Z3197⟩⟩,⟨⟨Z708,Z4927,Z708,Z708⟩,⟨(R u65 Z1689 65),(R Z5455 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u46 Z2469 46),Z5982,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3498,(R Z7172 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,(R (R Z7422 u64 64) u80 80),(R u65 Z33 65)⟩,⟨(R Z1018 u92 92),(R Z5054 u124 124),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1969,Z5586,Z1969,Z1969⟩,⟨(R u117 Z2745 117),(R Z6490 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z316,Z4273,(R Z7681 u64 64),Z316⟩,⟨(R u86 Z1211 86),(R Z5285 u109 109),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2136,(R (R Z5747 u120 120) u124 124),Z2136,Z2136⟩,⟨(R u121 Z2941 121),(R Z6828 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u28 (R u4 Z554 4) 28),Z4604,(R u28 (R u4 Z554 4) 28),(R u28 (R u4 Z554 4) 28)⟩,⟨(R u14 Z1510 14),Z5380,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u46 Z2353 46),(R Z5823 u109 109),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R Z3258 u111 111),(R Z7028 u111 111),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z724,(R Z4948 u120 120),Z724,Z724⟩,⟨Z1755,(R (R Z5477 u91 91) u120 120),Z1755,Z1755⟩,⟨Z2560,(R Z6090 u111 111),Z2560,Z2560⟩,⟨Z3596,(R Z7196 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3879,(R Z7455 u80 80),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1107 86),(R Z5212 u91 91),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2004,(R Z5677 u124 124),Z2004,Z2004⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6654,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4334 u91 91),(R Z7768 u64 64),(R u4 Z351 4)⟩,⟨Z1305,(R Z5304 u124 124),Z1305,Z1305⟩,⟨(R Z2187 u110 110),(R Z5763 u109 109),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z2977 121),Z6891,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z615,(R Z4644 u109 109),Z615,Z615⟩,⟨(R u32 Z1560 32),Z5398,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u46 Z2369 46),(R Z5840 u124 124),(R u46 Z2369 46),(R u46 Z2369 46)⟩,⟨Z3339,(R Z7067 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u32 (R u14 Z772 14) 32),(R Z4971 u109 109),(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,⟨Z1805,(R (R Z5496 u91 91) u124 124),Z1805,Z1805⟩,⟨Z2635,Z6214,Z2635,Z2635⟩,⟨Z3683,Z7272,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4066,(R (R Z7478 u64 64) u80 80),(R u68 Z168 68)⟩,⟨(R u86 Z1126 86),Z5233,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2038,(R (R Z5702 u120 120) u124 124),Z2038,Z2038⟩,⟨(R u117 Z2846 117),Z6734,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4480,(R Z7822 u64 64),(R u65 Z422 65)⟩,⟨Z1358,(R Z5325 u91 91),Z1358,Z1358⟩,⟨Z2235,(R (R Z5783 u120 120) u124 124),Z2235,Z2235⟩,⟨(R u57 Z3014 57),Z6924,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 Z660 14),Z4692,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5421 u91 91),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2417,Z5862,Z2417,Z2417⟩,⟨Z3390,(R Z7115 u111 111),Z3390,Z3390⟩⟩,⟨⟨(R u86 Z901 86),(R Z5004 u109 109),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1837 4),Z5535,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2675,(R Z6284 u111 111),Z2675,Z2675⟩,⟨Z3733,(R Z7305 u80 80),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3792,(R Z7395 u111 111),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R Z5034 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1913 117),(R Z5565 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2731 53),Z6350,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z225,Z4120,(R Z7626 u64 64),Z225⟩,⟨Z1177,Z5268,Z1177,Z1177⟩,⟨(R Z2081 u120 120),(R Z5727 u109 109),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2929 57),(R Z6783 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z517,Z4552,Z517,Z517⟩,⟨Z1487,Z5364,Z1487,Z1487⟩,⟨Z2281,(R (R Z5811 u120 120) u124 124),Z2281,Z2281⟩,⟨(R Z3207 u110 110),Z6995,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z712,(R Z4934 u124 124),Z712,Z712⟩,⟨(R u65 Z1703 65),(R Z5462 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2502 u80 80) u110 110) u111 111),Z6006,(R (R (R Z2502 u80 80) u110 110) u111 111),(R (R (R Z2502 u80 80) u110 110) u111 111)⟩,⟨Z3536,Z7179,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3858,(R Z7428 u80 80),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1043 53),Z5197,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1975 u110 110),Z5657,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2750 117),Z6546,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z329,Z4288,Z7739,Z329⟩,⟨(R u57 Z1242 57),(R (R Z5289 u109 109) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2154 46),(R Z5751 u124 124),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2945 121),(R Z6845 u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u28 (R u4 Z563 4) 28),Z4613,(R u28 (R u4 Z563 4) 28),(R u28 (R u4 Z563 4) 28)⟩,⟨(R u86 Z1531 86),Z5384,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u46 (R u14 Z2357 14) 46),(R Z5827 u109 109),(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,⟨(R Z3263 u111 111),Z7037,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z743,(R Z4955 u91 91),Z743,Z743⟩,⟨Z1763,(R (R Z5481 u91 91) u109 109),Z1763,Z1763⟩,⟨Z2600,Z6106,Z2600,Z2600⟩,⟨Z3617,Z7220,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3883,(R Z7461 u80 80),(R u4 Z152 4)⟩,⟨(R u86 Z1114 86),(R Z5216 u91 91),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2013,(R Z5682 u109 109),Z2013,Z2013⟩,⟨(R u53 Z2808 53),(R Z6678 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4358 u91 91) u124 124),Z7797,(R u68 Z366 68)⟩,⟨Z1322,(R Z5310 u124 124),Z1322,Z1322⟩,⟨Z2194,(R Z5767 u109 109),Z2194,Z2194⟩,⟨(R u121 Z2981 121),Z6901,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4654,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1564,Z5403,Z1564,Z1564⟩,⟨Z2405,(R (R Z5847 u120 120) u124 124),Z2405,Z2405⟩,⟨Z3353,(R Z7073 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z840 65),Z4977,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1815,(R (R (R Z5503 u91 91) u120 120) u124 124),Z1815,Z1815⟩,⟨Z2658,(R Z6236 u80 80),Z2658,Z2658⟩,⟨Z3690,(R Z7286 u64 64),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4082,(R (R Z7486 u80 80) u111 111),(R u68 Z172 68)⟩,⟨Z1134,(R Z5250 u109 109),Z1134,Z1134⟩,⟨Z2047,Z5707,Z2047,Z2047⟩,⟨Z2871,Z6740,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z430 65),Z4496,(R Z7832 u64 64),(R u65 Z430 65)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5330,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2239,(R Z5787 u124 124),Z2239,Z2239⟩,⟨(R u121 Z3039 121),(R Z6934 u80 80),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u14 Z664 14),Z4701,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u32 (R u28 Z1607 28) 32),(R Z5426 u91 91),(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨Z2421,(R Z5866 u124 124),Z2421,Z2421⟩,⟨Z3418,Z7131,Z3418,Z3418⟩⟩,⟨⟨Z917,Z5011,Z917,Z917⟩,⟨(R u68 Z1853 68),Z5542,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2681,(R Z6294 u80 80),Z2681,Z2681⟩,⟨Z3739,Z7334,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R Z7401 u80 80),(R u65 Z24 65)⟩,⟨(R u4 Z989 4),Z5040,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u46 Z1935 46),Z5571,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2737 117),Z6402,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u86 Z270 86),Z4217,(R Z7651 u64 64),(R u86 Z270 86)⟩,⟨Z1181,(R Z5274 u124 124),Z1181,Z1181⟩,⟨(R u57 Z2095 57),(R Z5731 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2933 121),(R Z6787 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4577 u124 124),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1498,(R Z5370 u124 124),Z1498,Z1498⟩,⟨(R Z2293 u124 124),(R Z5815 u124 124),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3232 u64 64),(R Z7006 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z716,Z4938,Z716,Z716⟩,⟨Z1734,(R Z5468 u91 91),Z1734,Z1734⟩,⟨Z2507,(R Z6026 u64 64),Z2507,Z2507⟩,⟨Z3550,(R Z7185 u111 111),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3862,(R Z7444 u80 80),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5202,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1981,Z5662,Z1981,Z1981⟩,⟨(R u53 Z2754 53),Z6594,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z334,(R Z4301 u124 124),(R Z7747 u64 64),Z334⟩,⟨(R u121 Z1271 121),Z5296,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2176,Z5755,Z2176,Z2176⟩,⟨(R u57 Z2949 57),(R Z6862 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4626 u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5390 u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u46 (R u14 Z2361 14) 46),(R (R (R Z5832 u109 109) u120 120) u124 124),(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7050 u111 111),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R Z4959 u91 91),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨Z1782,(R (R (R Z5485 u91 91) u109 109) u124 124),Z1782,Z1782⟩,⟨Z2607,Z6142,Z2607,Z2607⟩,⟨Z3633,(R Z7235 u111 111),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3930,(R (R Z7467 u64 64) u80 80),(R u68 Z160 68)⟩,⟨(R u86 Z1118 86),(R Z5220 u91 91),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z2025 u111 111),(R Z5686 u109 109),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2818 53),(R (R Z6708 u64 64) u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4386,(R Z7805 u111 111),(R u68 Z379 68)⟩,⟨(R Z1337 u92 92),(R Z5316 u91 91),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2210,Z5773,Z2210,Z2210⟩,⟨(R u57 Z3000 57),Z6908,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z651 u109 109),Z4676,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1568,(R Z5408 u120 120),Z1568,Z1568⟩,⟨Z2409,Z5852,Z2409,Z2409⟩,⟨Z3372,(R (R Z7079 u80 80) u111 111),Z3372,Z3372⟩⟩,⟨⟨Z859,Z4995,Z859,Z859⟩,⟨(R u4 Z1822 4),(R (R Z5507 u91 91) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2665,Z6256,Z2665,Z2665⟩,⟨Z3716,(R Z7295 u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4090 u109 109),Z7524,(R u1 Z176 1)⟩,⟨Z1155,(R Z5255 u124 124),Z1155,Z1155⟩,⟨Z2055,(R Z5714 u124 124),Z2055,Z2055⟩,⟨(R Z2883 u64 64),(R Z6747 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u14 Z459 14),Z4506,(R (R Z7841 u64 64) u111 111),(R u14 Z459 14)⟩,⟨Z1447,(R Z5336 u120 120),Z1447,Z1447⟩,⟨Z2245,(R (R Z5792 u109 109) u120 120),Z2245,Z2245⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6939 u80 80),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),(R Z4721 u124 124),(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5444 u91 91),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u46 Z2455 46),(R Z5871 u120 120),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3428,Z7139,Z3428,Z3428⟩⟩,⟨⟨Z941,(R Z5018 u124 124),Z941,Z941⟩,⟨(R u68 Z1860 68),(R Z5548 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z6312 u80 80),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3754,Z7354,Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3778,Z7368,(R u1 Z7 1)⟩,⟨(R Z968 u91 91),(R Z5026 u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1874 53),(R Z5556 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2721 53),(R Z6326 u80 80),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4104,(R (R Z7565 u64 64) u111 111),(R u65 Z207 65)⟩,⟨Z1162,(R Z5260 u109 109),Z1162,Z1162⟩,⟨Z2065,Z5720,Z2065,Z2065⟩,⟨(R u57 Z2917 57),Z6769,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4526,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1473,Z5354,Z1473,Z1473⟩,⟨Z2268,(R Z5799 u124 124),Z2268,Z2268⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6964,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z705,Z4923,Z705,Z705⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z5452 u91 91),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2463,Z5966,Z2463,Z2463⟩,⟨Z3489,Z7165,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R Z7417 u80 80),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),(R Z5048 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1957,(R Z5583 u120 120),Z1957,Z1957⟩,⟨(R u117 Z2742 117),Z6466,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z303,(R Z4254 u91 91),(R Z7670 u111 111),Z303⟩,⟨(R u32 Z1202 32),(R Z5282 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2123 121),Z5738,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2938 121),Z6800,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z546,Z4596,Z546,Z546⟩,⟨(R u32 Z1504 32),Z5377,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u46 Z2350 46),(R (R Z5820 u109 109) u124 124),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3242,(R Z7021 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z721,(R Z4944 u109 109),Z721,Z721⟩,⟨Z1746,(R (R Z5473 u91 91) u109 109),Z1746,Z1746⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6044 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3593,(R Z7193 u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3875,(R Z7451 u80 80),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1103 86),(R Z5208 u91 91),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1998,(R Z5672 u109 109),Z1998,Z1998⟩,⟨(R u117 Z2785 117),(R Z6642 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4328 u91 91),(R Z7758 u64 64),(R u4 Z345 4)⟩,⟨(R u28 Z1299 28),Z5301,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R Z2184 u110 110),Z5760,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u57 Z2954 57),Z6885,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u14 Z605 14),(R (R Z4638 u109 109) u124 124),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u32 Z1557 32),(R Z5395 u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u46 (R u14 Z2366 14) 46),(R Z5837 u109 109),(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,⟨Z3319,Z7062,Z3319,Z3319⟩⟩,⟨⟨(R u14 Z762 14),(R Z4964 u91 91),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1799,(R (R Z5491 u91 91) u124 124),Z1799,Z1799⟩,⟨Z2613,(R Z6174 u80 80),Z2613,Z2613⟩,⟨Z3644,(R Z7262 u111 111),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4060,(R Z7474 u80 80),(R u68 Z165 68)⟩,⟨(R u86 Z1123 86),Z5229,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2030,Z5696,Z2030,Z2030⟩,⟨(R u117 Z2843 117),Z6725,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4414,(R Z7817 u64 64),(R u65 Z415 65)⟩,⟨(R u28 Z1347 28),(R Z5321 u91 91),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2223,(R Z5779 u120 120),Z2223,Z2223⟩,⟨(R u57 Z3011 57),(R Z6917 u80 80),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4684 u124 124),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1595,(R Z5416 u124 124),Z1595,Z1595⟩,⟨Z2414,(R Z5859 u120 120),Z2414,Z2414⟩,⟨Z3384,Z7108,Z3384,Z3384⟩⟩,⟨⟨(R u86 Z891 86),Z5000,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u4 Z1833 4),(R Z5529 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2671,Z6274,Z2671,Z2671⟩,⟨Z3727,(R Z7301 u80 80),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3787,Z7386,(R u1 Z14 1)⟩,⟨(R u4 Z976 4),(R Z5031 u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1903 117),(R (R Z5562 u109 109) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2726 53),(R Z6342 u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4114,(R Z7596 u64 64),(R u65 Z214 65)⟩,⟨Z1169,(R Z5265 u124 124),Z1169,Z1169⟩,⟨Z2078,Z5724,Z2078,Z2078⟩,⟨(R u57 Z2922 57),(R Z6778 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z512,(R Z4542 u124 124),Z512,Z512⟩,⟨Z1479,(R Z5360 u124 124),Z1479,Z1479⟩,⟨Z2273,Z5805,Z2273,Z2273⟩,⟨Z3199,(R Z6979 u111 111),Z3199,Z3199⟩⟩,⟨⟨Z709,(R Z4929 u109 109),Z709,Z709⟩,⟨(R u65 Z1692 65),(R (R Z5456 u91 91) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,Z5990,Z2472,Z2472⟩,⟨Z3501,(R Z7173 u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3839,(R Z7424 u80 80),(R u65 Z34 65)⟩,⟨Z1023,(R Z5055 u124 124),Z1023,Z1023⟩,⟨(R Z1971 u110 110),Z5654,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2747 117),(R Z6492 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z322,Z4275,(R (R Z7686 u64 64) u111 111),Z322⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5286 u109 109),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u46 Z2147 46),(R Z5748 u120 120),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2942 121),Z6839,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4608 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 (R u14 Z1512 14) 32),Z5381,(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨(R u46 Z2354 46),(R (R Z5824 u109 109) u120 120),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3259,(R Z7034 u111 111),Z3259,Z3259⟩⟩,⟨⟨Z725,(R Z4949 u124 124),Z725,Z725⟩,⟨Z1760,(R (R Z5478 u91 91) u124 124),Z1760,Z1760⟩,⟨Z2576,(R Z6092 u111 111),Z2576,Z2576⟩,⟨Z3613,(R (R Z7199 u80 80) u111 111),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3880,(R (R Z7458 u80 80) u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1108 86),(R Z5213 u91 91),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2007,Z5679,Z2007,Z2007⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6662 u111 111),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4344 u91 91),Z7770,(R u4 Z352 4)⟩,⟨Z1313,Z5305,Z1313,Z1313⟩,⟨(R Z2188 u110 110),(R (R Z5764 u109 109) u120 120),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z2978 121),Z6895,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z637,(R Z4645 u109 109),Z637,Z637⟩,⟨(R u32 Z1561 32),(R Z5400 u124 124),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2402,(R Z5843 u120 120),Z2402,Z2402⟩,⟨Z3341,(R Z7068 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u32 (R u14 Z774 14) 32),Z4972,(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,⟨Z1808,(R Z5497 u91 91),Z1808,Z1808⟩,⟨Z2639,(R Z6222 u111 111),Z2639,Z2639⟩,⟨Z3684,(R Z7275 u111 111),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4068,(R (R Z7480 u80 80) u111 111),(R u68 Z169 68)⟩,⟨(R u86 Z1127 86),Z5234,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2040,(R Z5703 u120 120),Z2040,Z2040⟩,⟨(R u117 Z2847 117),Z6736,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4482 u109 109),(R Z7824 u111 111),(R u65 Z424 65)⟩,⟨Z1367,(R Z5326 u91 91),Z1367,Z1367⟩,⟨(R Z2236 u111 111),(R Z5784 u120 120),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3015 57),(R Z6929 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R Z4696 u120 120),(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5423 u91 91) u109 109),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2418,(R (R Z5863 u120 120) u124 124),Z2418,Z2418⟩,⟨Z3412,Z7116,Z3412,Z3412⟩⟩,⟨⟨(R u86 Z903 86),Z5005,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1838 4),(R Z5538 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2677,Z6286,Z2677,Z2677⟩,⟨Z3735,(R (R Z7306 u64 64) u80 80),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,(R (R Z7396 u64 64) u111 111),(R u65 Z20 65)⟩,⟨(R u28 (R u4 Z984 4) 28),(R Z5035 u109 109),(R u28 (R u4 Z984 4) 28),(R u28 (R u4 Z984 4) 28)⟩,⟨(R Z1919 u109 109),Z5566,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2732 53),Z6362,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z251 u22 22),(R Z4194 u91 91),Z7646,(R Z251 u22 22)⟩,⟨Z1178,(R Z5269 u109 109),Z1178,Z1178⟩,⟨(R Z2082 u120 120),(R (R Z5728 u109 109) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2930 121),(R Z6784 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z523,Z4554,Z523,Z523⟩,⟨Z1495,(R Z5365 u109 109),Z1495,Z1495⟩,⟨(R Z2289 u124 124),(R Z5812 u120 120),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z3208 u110 110),(R Z6998 u111 111),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z713,Z4935,Z713,Z713⟩,⟨Z1706,(R Z5463 u91 91),Z1706,Z1706⟩,⟨(R (R (R Z2503 u80 80) u110 110) u111 111),Z6010,(R (R (R Z2503 u80 80) u110 110) u111 111),(R (R (R Z2503 u80 80) u110 110) u111 111)⟩,⟨Z3539,Z7180,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3859,(R (R Z7431 u80 80) u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5198,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R Z1976 u110 110),(R Z5659 u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2751 117),Z6562,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z330,Z4290,(R Z7740 u64 64),Z330⟩,⟨(R u57 Z1248 57),(R Z5290 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2164,Z5752,Z2164,Z2164⟩,⟨Z2946,Z6846,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z564 4),Z4618,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1533,(R Z5386 u120 120),Z1533,Z1533⟩,⟨(R u46 (R u14 Z2358 14) 46),(R (R Z5828 u109 109) u120 120),(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,⟨Z3293,(R Z7038 u80 80),Z3293,Z3293⟩⟩,⟨⟨Z745,(R Z4956 u91 91),Z745,Z745⟩,⟨Z1765,(R (R Z5482 u91 91) u109 109),Z1765,Z1765⟩,⟨Z2601,(R Z6110 u80 80),Z2601,Z2601⟩,⟨Z3619,Z7221,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3884,(R Z7462 u80 80),(R u4 Z153 4)⟩,⟨(R u86 Z1115 86),(R Z5217 u91 91),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2016,(R (R Z5683 u109 109) u120 120),Z2016,Z2016⟩,⟨(R u53 Z2809 53),Z6682,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4362 u91 91),(R Z7800 u111 111),(R u68 Z367 68)⟩,⟨Z1331,(R Z5311 u124 124),Z1331,Z1331⟩,⟨Z2196,Z5768,Z2196,Z2196⟩,⟨(R u121 Z2982 121),(R Z6902 u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4658 u120 120),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1565,(R Z5404 u120 120),Z1565,Z1565⟩,⟨Z2406,(R Z5848 u120 120),Z2406,Z2406⟩,⟨Z3355,(R Z7074 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z845 65),Z4991,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1816,(R (R Z5504 u91 91) u120 120),Z1816,Z1816⟩,⟨Z2660,Z6238,Z2660,Z2660⟩,⟨Z3691,(R Z7290 u111 111),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4084,(R (R (R Z7487 u64 64) u80 80) u111 111),(R u68 Z173 68)⟩,⟨Z1135,Z5251,Z1135,Z1135⟩,⟨Z2050,Z5708,Z2050,Z2050⟩,⟨Z2878,Z6742,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z431 65),(R Z4498 u120 120),(R Z7834 u111 111),(R u65 Z431 65)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5331,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R Z2240 u111 111),(R Z5789 u109 109),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u28 Z3072 28),(R Z6936 u80 80),(R u28 Z3072 28),(R u28 Z3072 28)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),Z4704,(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨(R u32 Z1608 32),(R (R Z5427 u91 91) u120 120),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2425,(R Z5867 u124 124),Z2425,Z2425⟩,⟨Z3422,(R Z7134 u111 111),Z3422,Z3422⟩⟩,⟨⟨Z935,(R Z5013 u109 109),Z935,Z935⟩,⟨(R u68 Z1854 68),(R Z5543 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2683,(R Z6298 u80 80),Z2683,Z2683⟩,⟨Z3741,Z7341,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R Z7403 u80 80),(R u65 Z25 65)⟩,⟨(R u28 (R u4 Z990 4) 28),Z5041,(R u28 (R u4 Z990 4) 28),(R u28 (R u4 Z990 4) 28)⟩,⟨Z1937,(R Z5574 u124 124),Z1937,Z1937⟩,⟨(R u117 Z2738 117),Z6426,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4219,Z7654,(R Z276 u78 78)⟩,⟨Z1182,Z5275,Z1182,Z1182⟩,⟨(R u57 Z2097 57),Z5732,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2934 121),(R (R Z6790 u80 80) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z541,(R Z4578 u124 124),Z541,Z541⟩,⟨Z1499,Z5372,Z1499,Z1499⟩,⟨(R Z2294 u124 124),Z5816,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R Z3233 u64 64),(R Z7008 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z717,Z4940,Z717,Z717⟩,⟨Z1735,(R (R Z5469 u91 91) u120 120),Z1735,Z1735⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6028 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3566,Z7186,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3866,(R Z7445 u80 80),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1062 117),Z5203,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1982,(R Z5664 u109 109),Z1982,Z1982⟩,⟨(R u53 Z2755 53),Z6606,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4302 u124 124),Z7748,(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),Z5297,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2177,Z5756,Z2177,Z2177⟩,⟨(R u57 Z2950 57),(R Z6873 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4629 u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1553,(R Z5391 u109 109),Z1553,Z1553⟩,⟨(R u46 Z2362 46),(R (R Z5833 u109 109) u120 120),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7053 u80 80),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z4960 u91 91),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1787,(R (R Z5486 u91 91) u109 109),Z1787,Z1787⟩,⟨Z2608,Z6150,Z2608,Z2608⟩,⟨Z3635,(R Z7237 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3950,(R Z7468 u80 80),(R u68 Z161 68)⟩,⟨(R u86 Z1119 86),Z5225,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2026,Z5691,Z2026,Z2026⟩,⟨(R u53 Z2819 53),(R Z6710 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z384 u80 80),(R Z4390 u109 109),Z7806,(R Z384 u80 80)⟩,⟨(R Z1338 u92 92),(R Z5317 u91 91),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2212,Z5774,Z2212,Z2212⟩,⟨(R u57 Z3001 57),Z6909,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4678 u120 120),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1569,(R Z5409 u124 124),Z1569,Z1569⟩,⟨Z2410,(R Z5854 u124 124),Z2410,Z2410⟩,⟨Z3373,(R Z7080 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z864,Z4996,Z864,Z864⟩,⟨(R u4 Z1825 4),(R Z5508 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2666,Z6260,Z2666,Z2666⟩,⟨Z3719,(R Z7297 u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4092 u109 109),Z7525,(R u1 Z180 1)⟩,⟨Z1157,Z5256,Z1157,Z1157⟩,⟨Z2056,Z5716,Z2056,Z2056⟩,⟨(R Z2884 u64 64),(R Z6749 u80 80),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z464,Z4518,(R Z7842 u64 64),Z464⟩,⟨Z1469,(R Z5337 u124 124),Z1469,Z1469⟩,⟨Z2248,(R (R Z5793 u109 109) u124 124),Z2248,Z2248⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6940 u80 80),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4722 u124 124),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u32 Z1614 32),(R (R Z5446 u91 91) u109 109),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u46 Z2456 46),(R Z5872 u124 124),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3462,Z7143,Z3462,Z3462⟩⟩,⟨⟨Z956,Z5019,Z956,Z956⟩,⟨(R u68 Z1862 68),Z5549,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z6314 u80 80),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3756,Z7356,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3780,(R Z7380 u111 111),(R u1 Z8 1)⟩,⟨(R Z969 u91 91),Z5028,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1879 53),Z5557,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2722 53),(R Z6330 u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4108 u120 120),(R Z7566 u64 64),(R u65 Z208 65)⟩,⟨Z1163,Z5261,Z1163,Z1163⟩,⟨Z2067,(R Z5721 u120 120),Z2067,Z2067⟩,⟨(R u57 Z2918 57),Z6773,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z488 u78 78),Z4528,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1474,(R Z5355 u109 109),Z1474,Z1474⟩,⟨Z2269,Z5800,Z2269,Z2269⟩,⟨Z3158,(R Z6968 u111 111),Z3158,Z3158⟩⟩,⟨⟨Z706,Z4925,Z706,Z706⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5453 u91 91),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u46 Z2465 46),(R Z5970 u80 80),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3491,(R Z7166 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R (R Z7420 u80 80) u111 111),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),Z5049,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1963,(R Z5584 u124 124),Z1963,Z1963⟩,⟨(R u117 Z2743 117),Z6470,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z304,Z4258,(R Z7672 u64 64),Z304⟩,⟨(R Z1205 u22 22),Z5283,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u121 Z2125 121),Z5741,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2939 121),Z6820,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4598,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u14 Z1506 14),(R Z5378 u120 120),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u46 Z2351 46),(R Z5821 u109 109),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3244,Z7025,Z3244,Z3244⟩⟩,⟨⟨Z722,Z4945,Z722,Z722⟩,⟨Z1749,(R Z5474 u91 91),Z1749,Z1749⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6054,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3594,(R Z7194 u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3876,(R (R Z7452 u64 64) u80 80),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1104 86),(R Z5210 u91 91),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2001,Z5675,Z2001,Z2001⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6646,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4330 u91 91),(R Z7762 u64 64),(R u4 Z346 4)⟩,⟨(R u28 Z1300 28),Z5302,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2185 u110 110),(R Z5761 u109 109),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z2955 57),(R Z6886 u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u14 Z607 14),(R (R Z4639 u109 109) u124 124),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R u32 Z1558 32),(R Z5396 u109 109),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u46 (R u14 Z2367 14) 46),Z5838,(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,⟨Z3331,(R Z7065 u111 111),Z3331,Z3331⟩⟩,⟨⟨(R u32 Z768 32),(R Z4965 u91 91),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1802,(R Z5492 u91 91),Z1802,Z1802⟩,⟨Z2623,Z6206,Z2623,Z2623⟩,⟨Z3647,Z7263,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4062 u91 91),(R (R Z7476 u80 80) u111 111),(R u68 Z166 68)⟩,⟨(R u86 Z1124 86),(R Z5231 u120 120),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2033,(R Z5698 u120 120),Z2033,Z2033⟩,⟨(R u117 Z2844 117),Z6732,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4472,(R Z7820 u111 111),(R u65 Z418 65)⟩,⟨(R u28 Z1349 28),(R (R Z5323 u91 91) u120 120),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2224,(R Z5780 u124 124),Z2224,Z2224⟩,⟨(R u57 Z3012 57),Z6920,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u14 Z658 14),Z4686,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1599,Z5417,Z1599,Z1599⟩,⟨Z2415,(R Z5860 u124 124),Z2415,Z2415⟩,⟨Z3385,Z7109,Z3385,Z3385⟩⟩,⟨⟨(R u86 Z895 86),Z5001,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1834 4),Z5531,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2672,Z6276,Z2672,Z2672⟩,⟨Z3729,(R Z7302 u80 80),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R Z7387 u64 64),(R u1 Z15 1)⟩,⟨(R u28 (R u4 Z978 4) 28),(R (R Z5032 u109 109) u120 120),(R u28 (R u4 Z978 4) 28),(R u28 (R u4 Z978 4) 28)⟩,⟨(R u117 Z1907 117),(R (R Z5563 u109 109) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2728 53),(R (R Z6346 u64 64) u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4116,Z7599,(R u65 Z218 65)⟩,⟨Z1175,Z5266,Z1175,Z1175⟩,⟨(R Z2079 u120 120),(R Z5725 u109 109),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2927 57),(R Z6779 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z514,(R Z4544 u124 124),Z514,Z514⟩,⟨Z1481,Z5362,Z1481,Z1481⟩,⟨Z2275,(R Z5808 u124 124),Z2275,Z2275⟩,⟨(R Z3205 u110 110),(R Z6981 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z710,Z4930,Z710,Z710⟩,⟨(R u65 Z1698 65),(R Z5457 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2497,Z5998,Z2497,Z2497⟩,⟨Z3503,Z7176,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3841,(R Z7425 u80 80),Z35⟩,⟨(R u53 Z1038 53),(R Z5193 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1972 u110 110),(R Z5655 u109 109),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2748 117),Z6538,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z327,(R Z4284 u109 109),(R Z7687 u64 64),Z327⟩,⟨Z1235,(R Z5287 u109 109),Z1235,Z1235⟩,⟨(R u46 Z2149 46),(R Z5749 u120 120),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2943 121),Z6841,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4610 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1513 32),(R Z5382 u109 109),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u46 (R u14 Z2355 14) 46),(R (R Z5825 u109 109) u124 124),(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,⟨(R Z3260 u111 111),(R (R Z7035 u64 64) u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z728,Z4951,Z728,Z728⟩,⟨Z1761,(R Z5479 u91 91),Z1761,Z1761⟩,⟨Z2581,Z6094,Z2581,Z2581⟩,⟨Z3614,(R Z7200 u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3881,(R Z7459 u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1110 86),(R (R Z5214 u91 91) u109 109),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2009,(R Z5680 u109 109),Z2009,Z2009⟩,⟨Z2806,Z6666,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z353 4),(R Z4346 u91 91),Z7782,(R u4 Z353 4)⟩,⟨Z1319,(R Z5308 u120 120),Z1319,Z1319⟩,⟨Z2189,(R (R Z5765 u109 109) u124 124),Z2189,Z2189⟩,⟨(R u121 Z2979 121),(R Z6898 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z639,(R Z4648 u109 109),Z639,Z639⟩,⟨(R u32 Z1562 32),Z5401,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2403,(R Z5844 u124 124),Z2403,Z2403⟩,⟨Z3351,(R Z7070 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u32 Z778 32),(R Z4975 u120 120),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1813,(R (R Z5500 u91 91) u124 124),Z1813,Z1813⟩,⟨Z2646,Z6226,Z2646,Z2646⟩,⟨Z3686,(R Z7280 u111 111),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4078,(R Z7481 u80 80),(R u68 Z170 68)⟩,⟨(R u86 Z1128 86),Z5247,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2042,(R Z5705 u124 124),Z2042,Z2042⟩,⟨(R u117 Z2848 117),Z6738,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4490,(R Z7826 u64 64),(R u65 Z427 65)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5328,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R Z2237 u111 111),(R Z5785 u120 120),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z3036 121),Z6930,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),(R Z4697 u124 124),(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨(R Z1603 u96 96),(R Z5424 u91 91),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2419,(R Z5864 u120 120),Z2419,Z2419⟩,⟨Z3413,(R Z7117 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u86 Z908 86),(R Z5009 u124 124),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1848 68),(R Z5539 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2678,(R Z6290 u64 64),Z2678,Z2678⟩,⟨Z3737,Z7330,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,(R Z7397 u64 64),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),Z5036,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1924,(R Z5569 u124 124),Z1924,Z1924⟩,⟨(R u53 Z2735 53),Z6378,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u86 Z257 86),Z4198,(R Z7649 u111 111),(R u86 Z257 86)⟩,⟨Z1179,Z5270,Z1179,Z1179⟩,⟨(R u57 Z2086 57),(R (R Z5729 u109 109) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2931 121),(R Z6785 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z526,Z4556,Z526,Z526⟩,⟨Z1496,Z5367,Z1496,Z1496⟩,⟨(R Z2291 u124 124),(R Z5813 u120 120),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R Z3209 u110 110),Z6999,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z714,Z4936,Z714,Z714⟩,⟨Z1712,(R (R Z5465 u91 91) u109 109),Z1712,Z1712⟩,⟨(R (R (R Z2504 u80 80) u110 110) u111 111),(R Z6020 u111 111),(R (R (R Z2504 u80 80) u110 110) u111 111),(R (R (R Z2504 u80 80) u110 110) u111 111)⟩,⟨Z3540,Z7181,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3860,(R Z7432 u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5199,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1977,(R Z5660 u124 124),Z1977,Z1977⟩,⟨(R u117 Z2752 117),(R Z6568 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z332,Z4293,Z7742,Z332⟩,⟨(R u121 Z1268 121),(R Z5291 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2166,(R Z5753 u109 109),Z2166,Z2166⟩,⟨(R u57 Z2947 57),(R Z6847 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u28 (R u4 Z566 4) 28),Z4620,(R u28 (R u4 Z566 4) 28),(R u28 (R u4 Z566 4) 28)⟩,⟨(R u86 Z1535 86),(R Z5387 u124 124),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u46 Z2359 46),(R (R Z5829 u109 109) u124 124),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R (R Z3311 u120 120) u124 124),Z7043,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨Z748,(R Z4957 u91 91),Z748,Z748⟩,⟨Z1771,(R (R Z5483 u91 91) u109 109),Z1771,Z1771⟩,⟨Z2602,Z6122,Z2602,Z2602⟩,⟨Z3620,Z7225,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3885,(R (R Z7465 u80 80) u111 111),(R u4 Z154 4)⟩,⟨(R u86 Z1116 86),(R (R Z5218 u91 91) u120 120),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2022,(R (R Z5684 u109 109) u124 124),Z2022,Z2022⟩,⟨(R u53 Z2810 53),(R Z6702 u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4366 u91 91),Z7801,(R u68 Z372 68)⟩,⟨(R Z1335 u92 92),Z5312,(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2198,Z5769,Z2198,Z2198⟩,⟨(R Z2998 u124 124),Z6905,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4662 u124 124),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1566,(R Z5405 u124 124),Z1566,Z1566⟩,⟨Z2407,(R Z5850 u124 124),Z2407,Z2407⟩,⟨Z3357,(R Z7075 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z849 65),Z4993,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,(R (R Z5505 u91 91) u120 120),Z1817,Z1817⟩,⟨Z2661,Z6246,Z2661,Z2661⟩,⟨Z3692,(R (R Z7291 u64 64) u111 111),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4086,(R (R Z7488 u64 64) u80 80),(R u68 Z174 68)⟩,⟨Z1151,Z5252,Z1151,Z1151⟩,⟨Z2052,Z5711,Z2052,Z2052⟩,⟨(R Z2880 u64 64),(R Z6745 u111 111),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z436,(R Z4502 u124 124),(R Z7836 u64 64),Z436⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z5332 u109 109),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R Z2241 u111 111),(R Z5790 u109 109),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3073 u64 64),(R Z6937 u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4714 u120 120),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u32 Z1609 32),(R (R Z5428 u91 91) u124 124),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2426,(R (R Z5869 u120 120) u124 124),Z2426,Z2426⟩,⟨Z3425,Z7135,Z3425,Z3425⟩⟩,⟨⟨Z938,Z5014,Z938,Z938⟩,⟨(R u68 Z1857 68),Z5544,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2684,(R Z6302 u80 80),Z2684,Z2684⟩,⟨Z3742,(R Z7342 u64 64),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R Z7405 u80 80),(R u65 Z26 65)⟩,⟨(R u68 Z999 68),Z5042,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u46 Z1939 46),Z5576,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2739 117),Z6430,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z281,(R Z4222 u109 109),(R Z7657 u111 111),Z281⟩,⟨(R u32 Z1190 32),Z5276,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u121 Z2112 121),Z5733,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2935 121),(R Z6791 u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4588,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1500,Z5373,Z1500,Z1500⟩,⟨(R u46 Z2299 46),(R Z5817 u109 109),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R Z3234 u64 64),Z7009,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z718,Z4941,Z718,Z718⟩,⟨Z1738,(R (R Z5470 u91 91) u124 124),Z1738,Z1738⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6034,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3577,(R Z7187 u64 64),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3868,(R Z7446 u80 80),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5205 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1984,Z5665,Z1984,Z1984⟩,⟨(R u53 Z2756 53),Z6622,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4306,(R Z7753 u64 64),(R u4 Z339 4)⟩,⟨(R u121 Z1280 121),Z5298,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2178,(R Z5757 u120 120),Z2178,Z2178⟩,⟨(R u57 Z2951 57),(R Z6877 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z599,(R (R Z4634 u109 109) u120 120),Z599,Z599⟩,⟨(R u32 Z1554 32),(R Z5392 u109 109),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u46 (R u14 Z2363 14) 46),(R (R Z5834 u109 109) u120 120),(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),Z7056,(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R Z4961 u91 91),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨Z1788,(R (R Z5487 u91 91) u109 109),Z1788,Z1788⟩,⟨Z2609,Z6162,Z2609,Z2609⟩,⟨Z3639,(R Z7254 u111 111),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3954,(R (R Z7471 u80 80) u111 111),(R u68 Z162 68)⟩,⟨(R u86 Z1120 86),Z5226,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R Z2027 u111 111),Z5693,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2820 53),(R Z6712 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z387,(R Z4409 u124 124),(R Z7807 u64 64),Z387⟩,⟨Z1339,(R Z5318 u91 91),Z1339,Z1339⟩,⟨Z2215,(R Z5775 u120 120),Z2215,Z2215⟩,⟨(R u57 Z3002 57),(R Z6914 u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4680 u120 120),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1570,(R (R Z5412 u120 120) u124 124),Z1570,Z1570⟩,⟨Z2411,Z5855,Z2411,Z2411⟩,⟨Z3375,(R (R Z7081 u64 64) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R Z885 u22 22),Z4997,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1827 4),Z5521,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2667,Z6266,Z2667,Z2667⟩,⟨Z3721,(R Z7298 u80 80),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4094,Z7529,(R u1 Z186 1)⟩,⟨Z1158,Z5257,Z1158,Z1158⟩,⟨Z2058,(R Z5717 u109 109),Z2058,Z2058⟩,⟨(R Z2885 u64 64),Z6754,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z470,Z4520,(R Z7848 u64 64),Z470⟩,⟨Z1470,Z5338,Z1470,Z1470⟩,⟨Z2254,(R Z5794 u109 109),Z2254,Z2254⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6943 u80 80) u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R Z4725 u124 124),(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨(R u32 (R u28 Z1617 28) 32),(R Z5447 u91 91),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R u46 Z2458 46),Z5954,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3465,Z7156,Z3465,Z3465⟩⟩,⟨⟨(R Z964 u91 91),(R Z5021 u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1863 68),Z5550,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2716 u124 124),(R Z6316 u80 80),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3763,(R Z7359 u111 111),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28505 ok28505)
