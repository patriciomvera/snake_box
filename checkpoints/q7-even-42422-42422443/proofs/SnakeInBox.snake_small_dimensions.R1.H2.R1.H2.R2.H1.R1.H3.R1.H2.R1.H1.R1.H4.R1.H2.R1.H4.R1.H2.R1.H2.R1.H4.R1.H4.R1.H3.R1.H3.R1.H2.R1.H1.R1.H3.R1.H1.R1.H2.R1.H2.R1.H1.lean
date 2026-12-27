import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s41176 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3211535) (lf 8191147093527231856678) (lf 548869)) (node (lf 88859811120682653817520134) (lf 16912449543) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14295834821) (lf 1117019159478976566) (lf 14295834821) (lf 14295834821)) (node (lf 811043) (lf 1153011673955860492) (lf 811043) (lf 811043))) (node (node (lf 1646761) (lf 3522875) (lf 1153043564893814872) (lf 1646761)) (node (lf 103915728511117) (lf 11678236718) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980237) (lf 14630518874) (lf 13758980237) (lf 13758980237)) (node (lf 1958091) (lf 8560081961807954444302) (lf 1958091) (lf 1958091))) (node (node (lf 1204243) (lf 3391851) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 126455380754476) (lf 12550824099) (lf 12550824099)) (node (lf 12544308436063486623764) (lf 9298122900026426048596) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007157) (lf 738672804676976662) (lf 2007157) (lf 2007157))) (node (node (lf 88521357582479) (lf 94567060602924) (lf 88521357582479) (lf 88521357582479)) (node (lf 94905178115550791936065562) (lf 112162266251316) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 119311441764505) (lf 140754334122032) (lf 119311441764505) (lf 119311441764505)) (node (lf 1007675) (lf 999907975236206618) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1335431) (lf 3326231) (lf 7231952435987167510576) (lf 1335431)) (node (lf 3288670245) (lf 954876376337989637) (lf 3288670245) (lf 3288670245)) (node (lf 127008023109831) (lf 918836586081779770) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798886) (lf 8560172032700990390284) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81000834017446539126980612) (lf 3293511) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34637770711055) (lf 13691502668) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405532684431) (lf 16912449648) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484301) (lf 8559964871516177481748) (lf 16980484301) (lf 16980484301))) (node (node (lf 10182981059645083369476) (lf 3252619) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101716973740197) (lf 9298140892434703007788) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106587207) (lf 1144031961552912470) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 7305658333195195957270) (lf 2023543) (lf 2023543))) (node (node (lf 19327623184) (lf 1116991671687872519) (lf 19327623184) (lf 19327623184)) (node (lf 1423205656064114740) (lf 927840486801653812) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 12765696389844703002650) (lf 140750239850558) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2089087) (lf 1153012774809681952) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1351813) (lf 3309861) (lf 1153030368069730352) (lf 1351813)) (node (lf 8560118009301034123428) (lf 116557158940756) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047159881) (lf 117661435084876) (lf 7047159881) (lf 7047159881)) (node (lf 62129454243881) (lf 7969660050658608447502) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9961593105863866925062) (lf 3424599) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131404458745999) (lf 1144027565653999694) (lf 131404458745999) (lf 131404458745999)) (node (lf 7583932433) (lf 9371909871923351961676) (lf 7583932433) (lf 7583932433)) (node (lf 16040911023) (lf 7231862348601457147924) (lf 16040911023) (lf 16040911023))) (node (node (lf 7895918115861830975622) (lf 3359103) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772796967) (lf 117659421818926) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804653084887) (lf 140754333827084) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577781975) (lf 8191237156723686408214) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476983971) (lf 102263507779642) (lf 11476983971) (lf 11476983971)) (node (lf 1432213954964701230) (lf 14630469686) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 53332690034775) (lf 7305550241306580729868) (lf 53332690034775) (lf 53332690034775)) (node (lf 9445881521099197104318) (lf 7231979448788838760480) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 598033) (lf 3391797) (lf 1153030368875036732) (lf 598033)) (node (lf 6862972516324592599178) (lf 9060614240) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698520779) (lf 139651802185806) (lf 14698520779) (lf 14698520779)) (node (lf 893027) (lf 7010483402019495477262) (lf 893027) (lf 893027))) (node (node (lf 2214731791) (lf 3408225) (lf 2214731791) (lf 2214731791)) (node (lf 97318524526737) (lf 126454441230432) (lf 97318524526737) (lf 97318524526737)) (node (lf 14698586323) (lf 963883577471844430) (lf 14698586323) (lf 14698586323)) (node (lf 974899) (lf 7969840197942238478356) (lf 974899) (lf 974899))) (node (node (lf 50031738707979) (lf 113260301951054) (lf 50031738707979) (lf 50031738707979)) (node (lf 66524279119913) (lf 963865985285799982) (lf 66524279119913) (lf 66524279119913)) (node (lf 1777753) (lf 17180680218) (lf 1777753) (lf 1777753)) (node (lf 136905641238745) (lf 792723697592205338) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 99517413531813) (lf 14630838362) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161584323) (lf 113257214492726) (lf 14161584323) (lf 14161584323)) (node (lf 140202699612319) (lf 6493929530858903093260) (lf 140202699612319) (lf 140202699612319)) (node (lf 3514795) (lf 6936768495413189017636) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548871) (lf 3326223) (lf 1153022670817132582) (lf 548871)) (node (lf 127005338443943) (lf 17046683655) (lf 127005338443943) (lf 127005338443943)) (node (lf 47834058006599) (lf 113262180548666) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443580581) (lf 6936768482219049484300) (lf 16443580581) (lf 16443580581))) (node (node (lf 1812045835) (lf 3350935) (lf 1812045835) (lf 1812045835)) (node (lf 130303739076749) (lf 1294390) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062962225558880396) (lf 138553095848026) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1663147) (lf 1153022669206519822) (lf 1663147) (lf 1663147))) (node (node (lf 3422740499) (lf 3285391) (lf 3422740499) (lf 3422740499)) (node (lf 33538930286643) (lf 139649520484396) (lf 33538930286643) (lf 33538930286643)) (node (lf 119311307530437) (lf 9298194957620464107604) (lf 119311307530437) (lf 119311307530437)) (node (lf 8389566549) (lf 999881586956779542) (lf 8389566549) (lf 8389566549))) (node (node (lf 122606352326799) (lf 11678048302) (lf 122606352326799) (lf 122606352326799)) (node (lf 103916399648939) (lf 119858847760436) (lf 103916399648939) (lf 103916399648939)) (node (lf 136903762026649) (lf 1130531062167699512) (lf 136903762026649) (lf 136903762026649)) (node (lf 2056379) (lf 140753058463770) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1597579) (lf 3277083) (lf 7231970450385677025328) (lf 1597579)) (node (lf 7046832169) (lf 113258623926350) (lf 7046832169) (lf 7046832169)) (node (lf 8486466157489772093574) (lf 963872581281824826) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407277777063) (lf 8191327223218675843084) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13758472331) (lf 3490127) (lf 13758472331) (lf 13758472331)) (node (lf 97318524510375) (lf 14631026778) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071970524325265550) (lf 139654889193596) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7584211047) (lf 1044916484389945364) (lf 7584211047) (lf 7584211047))) (node (node (lf 117110136283283) (lf 3449251) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916265447589) (lf 98967723868206) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 1144034160576036954) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 6789194535126662774806) (lf 8121147447) (lf 8121147447))) (node (node (lf 158336117121040) (lf 116557158711350) (lf 158336117121040) (lf 158336117121040)) (node (lf 12685107373) (lf 963869283820683316) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967331868874) (lf 140750776721478) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 14093884496544365527102) (lf 7231916398394055458848) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 188423) (lf 3326247) (lf 1153049059767681072) (lf 188423)) (node (lf 3959808043) (lf 117656670437462) (lf 3959808043) (lf 3959808043)) (node (lf 14564270277) (lf 13691125836) (lf 14564270277) (lf 14564270277)) (node (lf 13282160193960348811304) (lf 5903633721598635327502) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 113810124972175) (lf 3227993) (lf 113810124972175) (lf 113810124972175)) (node (lf 8781505959783715651726) (lf 116558836662356) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396716463577138528272) (lf 1135019264605683788) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 1144045712428351662) (lf 1153012774004375572) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10268893333) (lf 3473791) (lf 10268893333) (lf 10268893333)) (node (lf 31339772698647) (lf 11677859886) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415255) (lf 846758100450377748) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496543863466164280) (lf 1153030366324899862) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1351717) (lf 13691297868) (lf 1351717) (lf 1351717)) (node (lf 140200551768223) (lf 16643981366) (lf 140200551768223) (lf 140200551768223)) (node (lf 69825498701911) (lf 5903624713299868942348) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304291885304) (lf 1153025968949411872) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1253511) (lf 3424567) (lf 1153030369009254462) (lf 1253511)) (node (lf 26941055082509) (lf 138547525812320) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893197963) (lf 126458065109076) (lf 13893197963) (lf 13893197963)) (node (lf 1007727) (lf 6493992582353198022670) (lf 1007727) (lf 1007727))) (node (node (lf 3288473613) (lf 3359079) (lf 3288473613) (lf 3288473613)) (node (lf 97318457376912) (lf 139648580960368) (lf 97318457376912) (lf 97318457376912)) (node (lf 14430134467) (lf 9298140911126400680014) (lf 14430134467) (lf 14430134467)) (node (lf 111830139851395718072385586) (lf 1153025968144105492) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1270064576834265098) (lf 126454441500774) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 136901614280873) (lf 9150566940944269787182) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332287348809) (lf 846764697520144416) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303956185273) (lf 140748628738074) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6641602578041397330052) (lf 1106016) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 945866985711370435) (lf 981902372551442486) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 140202699514015) (lf 1153003977374351372) (lf 140202699514015) (lf 140202699514015)) (node (lf 3211529) (lf 8560118002699601379364) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286739) (lf 3277077) (lf 8560145025396877279270) (lf 286739)) (node (lf 1035920284480454790) (lf 112159112298572) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98531217785703672605851654) (lf 12483035194) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134156258181316) (lf 8191147079233580695564) (lf 134156258181316) (lf 134156258181316))) (node (node (lf 11476770955) (lf 3227973) (lf 11476770955) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 126454441230390) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989263) (lf 16643981408) (lf 6375989263) (lf 6375989263)) (node (lf 7584194637) (lf 1153029266276384782) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161191059) (lf 3457393) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286613) (lf 8486421102795223040044) (lf 33538930286613) (lf 33538930286613)) (node (lf 16443449557) (lf 9150566962934502342742) (lf 16443449557) (lf 16443449557)) (node (lf 2040053) (lf 7010483406417541988374) (lf 2040053) (lf 2040053))) (node (node (lf 122608365592727) (lf 95666572230702) (lf 122608365592727) (lf 122608365592727)) (node (lf 1126003273486450858) (lf 136351522422836) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 9150562459341049888920) (lf 882808887701962812) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1711436586065756220) (lf 8560027928508030550048) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 7158066364012550996100) (lf 3277089) (lf 8560136023695180660784) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 113257214492679) (lf 12416524455) (lf 12416524455)) (node (lf 598087) (lf 9150566947541339553850) (lf 598087) (lf 598087)) (node (lf 131407143297191) (lf 1153049057351761932) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552868493) (lf 3260753) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524477583) (lf 16644292728) (lf 97318524477583) (lf 97318524477583)) (node (lf 5302231113) (lf 9150512914241415659596) (lf 5302231113) (lf 5302231113)) (node (lf 8523735143) (lf 7010483405318030360596) (lf 8523735143) (lf 8523735143))) (node (node (lf 7822230218758660702340) (lf 3219847) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702591025301) (lf 95663954509870) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151174) (lf 138546787516512) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798679) (lf 1153018271696814102) (lf 7986798679) (lf 7986798679))) (node (node (lf 1335331) (lf 7516635143) (lf 1335331) (lf 1335331)) (node (lf 16980091061) (lf 1144013269855240244) (lf 16980091061) (lf 16980091061)) (node (lf 16980336845) (lf 140754334449752) (lf 16980336845) (lf 16980336845)) (node (lf 141304358887647) (lf 8560081971703559094304) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1237127) (lf 3408175) (lf 8560145035292481929272) (lf 1237127)) (node (lf 11611234467) (lf 1117010363385823239) (lf 11611234467) (lf 11611234467)) (node (lf 1663051) (lf 116562057658446) (lf 1663051) (lf 1663051)) (node (lf 16712016103) (lf 8559964868217642598414) (lf 16712016103) (lf 16712016103))) (node (node (lf 113811198697611) (lf 3391835) (lf 113811198697611) (lf 113811198697611)) (node (lf 62125695688749) (lf 117658348159062) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107603027) (lf 7896161339924160348238) (lf 6107603027) (lf 6107603027)) (node (lf 13577312605488510992432) (lf 7231916391796985692180) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805780629) (lf 8926396423) (lf 10805780629) (lf 10805780629)) (node (lf 93696104730989123407855654) (lf 7600977388355065577518) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653068439) (lf 140754333892628) (lf 135804653068439) (lf 135804653068439)) (node (lf 141303956300009) (lf 1153043560464629782) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 88253503491431971867082756) (lf 13825531982) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1144019321196232862) (lf 963882476215304246) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 69825364451407) (lf 6789068428839538032652) (lf 69825364451407) (lf 69825364451407)) (node (lf 17249042680) (lf 8560181050895361425440) (lf 17249042680) (lf 17249042680)))) (node (node (node (lf 1253509) (lf 3227961) (lf 1153043563148984382) (lf 1253509)) (node (lf 90673421238059478307651620) (lf 1135033558995271782) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 139652204838996) (lf 1679437) (lf 1679437)) (node (lf 811051) (lf 8560036925811680657422) (lf 811051) (lf 811051))) (node (node (lf 401425) (lf 3506535) (lf 401425) (lf 401425)) (node (lf 3959857203) (lf 918828887084285996) (lf 3959857203) (lf 3959857203)) (node (lf 8043744303020015894674) (lf 1135020364117311566) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007219) (lf 1153029266679037972) (lf 2007219) (lf 2007219))) (node (node (lf 12684894349) (lf 11543814188) (lf 12684894349) (lf 12684894349)) (node (lf 136351858458776) (lf 1135002771931267118) (lf 136351858458776) (lf 136351858458776)) (node (lf 66526426865737) (lf 140754334023716) (lf 66526426865737) (lf 66526426865737)) (node (lf 9445854497302812360888) (lf 1044931877552914458) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 30239724216359) (lf 1089648) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953832472922519257092) (lf 1135024762163740726) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1144036915530023070) (lf 140746883809292) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3326217) (lf 1153029267752779812) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204357) (lf 3211543) (lf 1153043561538371622) (lf 1204357)) (node (lf 2751782949) (lf 1117004866700378188) (lf 2751782949) (lf 2751782949)) (node (lf 127008023060679) (lf 138550948364346) (lf 127008023060679) (lf 127008023060679)) (node (lf 134156257886372) (lf 8560117989505461846028) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 909820592747806859) (lf 3162439) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1433647) (lf 918836589168787514) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 136354877866086) (lf 113813078204559) (lf 113813078204559)) (node (lf 7315497005) (lf 1153043559927758862) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220629) (lf 3424627) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 927836087681400876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771093) (lf 117655261151318) (lf 134704738771093) (lf 134704738771093)) (node (lf 16980549813) (lf 6789140491931134230550) (lf 16980549813) (lf 16980549813))) (node (node (lf 999903581619609750) (lf 918833288956182580) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 68723570860085) (lf 7896125296833490157620) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232909905947) (lf 999902478013808700) (lf 52232909905947) (lf 52232909905947)) (node (lf 17249050813) (lf 7010510433512864399392) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 303109) (lf 3178789) (lf 8560172052492199690288) (lf 303109)) (node (lf 15637749925) (lf 1135020364855738446) (lf 15637749925) (lf 15637749925)) (node (lf 5973286981) (lf 1144016568389992506) (lf 5973286981) (lf 5973286981)) (node (lf 1108013067185733798) (lf 6493920524759159963662) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 9961448974183116652550) (lf 3424597) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 96218744414351) (lf 1035940075085283404) (lf 96218744414351) (lf 96218744414351)) (node (lf 7584096335) (lf 8486466156383682871372) (lf 7584096335) (lf 7584096335)) (node (lf 8523735087) (lf 8560009907512451268628) (lf 8523735087) (lf 8523735087))) (node (node (lf 10256777044238822162438) (lf 3441021) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9002839869819446395028) (lf 837765194645454894) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110882003) (lf 138001326563388) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712130791) (lf 8560136009401529499670) (lf 16712130791) (lf 16712130791))) (node (node (lf 87650737709102135901454371) (lf 918836587491065914) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 34638576148527) (lf 13690830902) (lf 34638576148527) (lf 34638576148527)) (node (lf 2072789) (lf 5903597691702104670220) (lf 2072789) (lf 2072789)) (node (lf 140203773386943) (lf 8560118000500578123808) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 335879) (lf 3211569) (lf 1153043562746331192) (lf 335879)) (node (lf 12550791339) (lf 119855828041818) (lf 12550791339) (lf 12550791339)) (node (lf 6107521091) (lf 126457662455886) (lf 6107521091) (lf 6107521091)) (node (lf 16712016073) (lf 999877188910268430) (lf 16712016073) (lf 16712016073))) (node (node (lf 7600842263877932630150) (lf 3539291) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62125695672337) (lf 119857371414618) (lf 62125695672337) (lf 62125695672337)) (node (lf 5839151171) (lf 9150539936938691559502) (lf 5839151171) (lf 5839151171)) (node (lf 958515) (lf 1153018271562596372) (lf 958515) (lf 958515))) (node (node (lf 14563942553) (lf 1294469) (lf 14563942553) (lf 14563942553)) (node (lf 1515577) (lf 927837187193028654) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 1130525562327777302) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775456441) (lf 828750296124751898) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10773132750418941878276) (lf 14362386518) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 4765294659) (lf 963883575726948406) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612375) (lf 8559955859918876213260) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260675) (lf 8560289137286418513952) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1384593) (lf 3391803) (lf 1153049061109858372) (lf 1384593)) (node (lf 103915460059301) (lf 139646433361927) (lf 103915460059301) (lf 103915460059301)) (node (lf 5167947789) (lf 14362214486) (lf 5167947789) (lf 5167947789)) (node (lf 2056429) (lf 7231916388498450808846) (lf 2056429) (lf 2056429))) (node (node (lf 10805715085) (lf 3260777) (lf 10805715085) (lf 10805715085)) (node (lf 3959840787) (lf 116559775957036) (lf 3959840787) (lf 3959840787)) (node (lf 48933972254741) (lf 1144027563506401358) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056403) (lf 8560289130689348747284) (lf 2056403) (lf 2056403))) (node (node (lf 1220749) (lf 94566926254124) (lf 1220749) (lf 1220749)) (node (lf 1531963) (lf 12080037940) (lf 1531963) (lf 1531963)) (node (lf 12691900407449987498056) (lf 846773495223779376) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 9445854496202495295672) (lf 140750105313306) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 56628540137507) (lf 16643981319) (lf 56628540137507) (lf 56628540137507)) (node (lf 13490495683) (lf 1135026961187029046) (lf 13490495683) (lf 13490495683)) (node (lf 6510288929) (lf 7231844329804901122060) (lf 6510288929) (lf 6510288929)) (node (lf 3260685) (lf 1153043561404153892) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 90119) (lf 3244303) (lf 8560081975002093977638) (lf 90119)) (node (lf 88859811120685952419553286) (lf 16912539772) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14295867589) (lf 139646433361974) (lf 14295867589) (lf 14295867589)) (node (lf 15906709701) (lf 6494001588452941152268) (lf 15906709701) (lf 15906709701))) (node (node (lf 7379454317793767374980) (lf 3195197) (lf 1153049062452035672) (lf 7379454317793767374980)) (node (lf 130304812916909) (lf 12080889908) (lf 130304812916909) (lf 130304812916909)) (node (lf 15906480325) (lf 126458467762266) (lf 15906480325) (lf 15906480325)) (node (lf 1958059) (lf 1153018271159943182) (lf 1958059) (lf 1958059))) (node (node (lf 1543675923) (lf 3441003) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 11543642156) (lf 12550824083) (lf 12550824083)) (node (lf 12544308434414017740820) (lf 116555749523540) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389599349) (lf 792716001010728982) (lf 8389599349) (lf 8389599349))) (node (node (lf 105014166282391) (lf 1116987273641295879) (lf 105014166282391) (lf 105014166282391)) (node (lf 94905178124557991190806554) (lf 113261777895476) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136903762043081) (lf 846777891659677752) (lf 136903762043081) (lf 136903762043081)) (node (lf 2072827) (lf 140750776483866) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597575) (lf 3162395) (lf 8560118009296671146032) (lf 1597575)) (node (lf 3825541157) (lf 963883578881130574) (lf 3825541157) (lf 3825541157)) (node (lf 7896134315035445444742) (lf 927843784262795322) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108202919607636519910162470) (lf 1153029266142167052) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 9887797121270329483268) (lf 3342663) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 91277957943850287122169894) (lf 13825720398) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131406606491791) (lf 17046683760) (lf 131406606491791) (lf 131406606491791)) (node (lf 16980484269) (lf 1153003977911222292) (lf 16980484269) (lf 16980484269))) (node (node (lf 1243039680132456452) (lf 3375481) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 101716973740181) (lf 1135001672419639340) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106587159) (lf 1035947767908532314) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523817079) (lf 8191102048734865047574) (lf 8523817079) (lf 8523817079))) (node (node (lf 158336117121040) (lf 1089590) (lf 158336117121040) (lf 158336117121040)) (node (lf 103916399665325) (lf 954862084565925940) (lf 103916399665325) (lf 103916399665325)) (node (lf 12765696389844702937114) (lf 140754334236734) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14093884496544902529118) (lf 6789194540624220913696) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1613957) (lf 3162407) (lf 8191327243009885143088) (lf 1613957)) (node (lf 1400875) (lf 116557293158484) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 119860458373196) (lf 13490512069) (lf 13490512069)) (node (lf 66527500754985) (lf 8191020979543525720078) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 96216999387275) (lf 3490135) (lf 96216999387275) (lf 96216999387275)) (node (lf 7010555477762724118670) (lf 963886879093735508) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7584096329) (lf 981896876469731404) (lf 7584096329) (lf 7584096329)) (node (lf 17114718415) (lf 8560027921910960783380) (lf 17114718415) (lf 17114718415))) (node (node (lf 963853893275631750) (lf 3383707) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339772796951) (lf 119858445107246) (lf 31339772796951) (lf 31339772796951)) (node (lf 122610110881943) (lf 846754801915494414) (lf 122610110881943) (lf 122610110881943)) (node (lf 2039929) (lf 8560172038198548529174) (lf 2039929) (lf 2039929))) (node (node (lf 12013854883) (lf 102262098051079) (lf 12013854883) (lf 12013854883)) (node (lf 105015911243935) (lf 786486) (lf 105015911243935) (lf 105015911243935)) (node (lf 53332690034767) (lf 1152999579327774732) (lf 53332690034767) (lf 53332690034767)) (node (lf 9408965512754617893054) (lf 7305766425083811184672) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 598057) (lf 3424565) (lf 1153040264479834172) (lf 598057)) (node (lf 1417261) (lf 136348368306272) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 117661971955796) (lf 13758980235) (lf 13758980235)) (node (lf 893003) (lf 7305631307199385174030) (lf 893003) (lf 893003))) (node (node (lf 3288473615) (lf 3440993) (lf 3288473615) (lf 3288473615)) (node (lf 797232803100295312) (lf 10604118112) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14295916739) (lf 9150548944137946316878) (lf 14295916739) (lf 14295916739)) (node (lf 811091) (lf 8560136008302017871892) (lf 811091) (lf 811091))) (node (node (lf 1270046982567772170) (lf 113260301967438) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1405154423445291048) (lf 9298122879135705120814) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 53332287348821) (lf 17181925402) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905641238713) (lf 140748494503962) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11611218085) (lf 786437) (lf 11611218085) (lf 11611218085)) (node (lf 13624729795) (lf 1117005965339246646) (lf 13624729795) (lf 13624729795)) (node (lf 140202699579599) (lf 7305586270103599759372) (lf 140202699579599) (lf 140202699579599)) (node (lf 3547567) (lf 7010555471708161441828) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3178773) (lf 8560136018197622521894) (lf 155659)) (node (lf 127005338427555) (lf 17046757502) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630687899719) (lf 116560715481146) (lf 56630687899719) (lf 56630687899719)) (node (lf 15637979301) (lf 7231916387398939181068) (lf 15637979301) (lf 15637979301))) (node (node (lf 1812062219) (lf 3547567) (lf 1812062219) (lf 1812062219)) (node (lf 130304812884109) (lf 112160789856310) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 139652607492186) (lf 1695823) (lf 1695823)) (node (lf 1126030764565676202) (lf 1153024868229808142) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 3422773267) (lf 3375473) (lf 3422773267) (lf 3422773267)) (node (lf 31339638579221) (lf 7600977387255553949740) (lf 31339638579221) (lf 31339638579221)) (node (lf 14295916741) (lf 981902372954128470) (lf 14295916741) (lf 14295916741)) (node (lf 8389566517) (lf 1044917583901573142) (lf 8389566517) (lf 8389566517))) (node (node (lf 122608365609119) (lf 918829990421299246) (lf 122608365609119) (lf 122608365609119)) (node (lf 9224227824150620029098) (lf 12080382004) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1117012018962530504) (lf 140749837197368) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 2072701) (lf 6493992592248802672672) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335443) (lf 3178785) (lf 7305757426680649449520) (lf 1335443)) (node (lf 7046897705) (lf 113258758144078) (lf 7046897705) (lf 7046897705)) (node (lf 8486466157489704943750) (lf 963872582355566650) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805324288199) (lf 8560262104693537964044) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112711552835723) (lf 3178833) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015240155307) (lf 1294432) (lf 105015240155307) (lf 105015240155307)) (node (lf 1071978770998050958) (lf 927853679867445324) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8523751535) (lf 140747420680212) (lf 8523751535) (lf 8523751535))) (node (node (lf 12147957909) (lf 3473785) (lf 12147957909) (lf 12147957909)) (node (lf 103916265447573) (lf 7600869301964008489006) (lf 103916265447573) (lf 103916265447573)) (node (lf 47834326425623) (lf 1135026961187209306) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800679) (lf 6936768487716607623190) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805829785) (lf 117653515976709) (lf 10805829785) (lf 10805829785)) (node (lf 139100906021037) (lf 9150548929844295155764) (lf 139100906021037) (lf 139100906021037)) (node (lf 14698586317) (lf 140754334302278) (lf 14698586317) (lf 14698586317)) (node (lf 115457101795695841518534718) (lf 7305703374689027883040) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 319495) (lf 3391789) (lf 7969840217733447778360) (lf 319495)) (node (lf 3959775267) (lf 117656804655190) (lf 3959775267) (lf 3959775267)) (node (lf 15638012101) (lf 136353133035596) (lf 15638012101) (lf 15638012101)) (node (lf 13282196222757367775272) (lf 6493929531958414721038) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 113811198713999) (lf 3277145) (lf 113811198713999) (lf 113811198713999)) (node (lf 8781505959783715618958) (lf 1117009266424610900) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396716473472877395984) (lf 1144026463994642508) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 7584210993) (lf 6789194534027151147028) (lf 7584210993) (lf 7584210993))) (node (node (lf 10805780631) (lf 3506559) (lf 10805780631) (lf 10805780631)) (node (lf 65424767508519) (lf 136351119769646) (lf 65424767508519) (lf 65424767508519)) (node (lf 122609976631447) (lf 1130506870495608852) (lf 122609976631447) (lf 122609976631447)) (node (lf 13872496543863466033208) (lf 8191327228716233981974) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 24741763391523) (lf 13690830855) (lf 24741763391523) (lf 24741763391523)) (node (lf 105015844126878) (lf 16912449590) (lf 105015844126878) (lf 105015844126878)) (node (lf 69825498701903) (lf 6051198665889813790732) (lf 69825498701903) (lf 69825498701903)) (node (lf 141304291885304) (lf 8560172043696106668064) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1384583) (lf 3473719) (lf 8191327250706466537534) (lf 1384583)) (node (lf 33538393350157) (lf 126451354222599) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698504387) (lf 14227996756) (lf 14698504387) (lf 14698504387)) (node (lf 909387) (lf 1153011674090078222) (lf 909387) (lf 909387))) (node (node (lf 139277) (lf 3408231) (lf 139277) (lf 139277)) (node (lf 97318323159184) (lf 95669054717996) (lf 97318323159184) (lf 97318323159184)) (node (lf 14430134419) (lf 9371927887421373104206) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 7305793440084505690132) (lf 2023669) (lf 2023669))) (node (node (lf 10805747853) (lf 10604118023) (lf 10805747853) (lf 10805747853)) (node (lf 136901614280857) (lf 9298140893534214635566) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526963769431) (lf 972865487086747680) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956054201) (lf 828759092217905178) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1368103) (lf 15436128358) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 1035945568885194806) (lf 1613893) (lf 1613893)) (node (lf 1144036915530088654) (lf 792710503452590092) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3227913) (lf 8560136017098110894116) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548899) (lf 3293461) (lf 1153025969352065062) (lf 548899)) (node (lf 1035923583082487942) (lf 112159112429644) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98531217821732469624815622) (lf 126456320278586) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 134156258181284) (lf 8560081960708442816524) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 13624254603) (lf 3260741) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 136350046027830) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232104501263) (lf 16912449632) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584194605) (lf 1153030365788028942) (lf 7584194605) (lf 7584194605))) (node (node (lf 12013723795) (lf 3482023) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 918828889500385324) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564368533) (lf 9298140915524447191126) (lf 14564368533) (lf 14564368533)) (node (lf 16712114389) (lf 8191075027137100775446) (lf 16712114389) (lf 16712114389))) (node (node (lf 122608365592719) (lf 1135002772669693998) (lf 122608365592719) (lf 122608365592719)) (node (lf 1126004372998078634) (lf 138550545711156) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1117012018962432152) (lf 1130511271226540092) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1711436586065690684) (lf 1153011675298037792) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1089541) (lf 3293473) (lf 1153024870511509552) (lf 1089541)) (node (lf 15637749927) (lf 113258758275150) (lf 15637749927) (lf 15637749927)) (node (lf 5973286983) (lf 9298140900131284402234) (lf 5973286983) (lf 5973286983)) (node (lf 135805189808295) (lf 5534689832924518449166) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 13758734477) (lf 3342673) (lf 13758734477) (lf 13758734477)) (node (lf 105015240155279) (lf 16912728188) (lf 105015240155279) (lf 105015240155279)) (node (lf 6510207053) (lf 9371873843126332932172) (lf 6510207053) (lf 6510207053)) (node (lf 7449927759) (lf 7231844334202947633172) (lf 7449927759) (lf 7449927759))) (node (node (lf 1237015) (lf 3375485) (lf 1237015) (lf 1237015)) (node (lf 6936804533563976614036) (lf 95665028251694) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103366625961301253300994070) (lf 139646433362016) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986798647) (lf 8560117995003019984918) (lf 7986798647) (lf 7986798647))) (node (node (lf 2617548835) (lf 136347495350279) (lf 2617548835) (lf 2617548835)) (node (lf 16980091053) (lf 9372080995515052818484) (lf 16980091053) (lf 16980091053)) (node (lf 1794253) (lf 140752387334238) (lf 1794253) (lf 1794253)) (node (lf 141304358887615) (lf 1153018272367902752) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1368199) (lf 3457327) (lf 1153025970560024632) (lf 1368199)) (node (lf 12550774955) (lf 119855693693018) (lf 12550774955) (lf 12550774955)) (node (lf 5302231115) (lf 117661569302606) (lf 5302231115) (lf 5302231115)) (node (lf 15638257865) (lf 1153003977508569102) (lf 15638257865) (lf 15638257865))) (node (node (lf 113811198828687) (lf 3440987) (lf 113811198828687) (lf 113811198828687)) (node (lf 62125695688745) (lf 117658348290134) (lf 62125695688745) (lf 62125695688745)) (node (lf 5704933443) (lf 954876377143345230) (lf 5704933443) (lf 5704933443)) (node (lf 974965) (lf 7969786154746709934100) (lf 974965) (lf 974965))) (node (node (lf 12416393365) (lf 136348368306183) (lf 12416393365) (lf 12416393365)) (node (lf 93696104730989123407855638) (lf 918829987938271278) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 792716004433461270) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956299993) (lf 1153049058022850582) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10773096719422698307588) (lf 14227767301) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 139650795946142) (lf 112156629106742) (lf 139650795946142) (lf 139650795946142)) (node (lf 69825364418639) (lf 7231790286609372577804) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162371) (lf 1153030366995988512) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1384581) (lf 3277113) (lf 1153049060707205182) (lf 1384581)) (node (lf 90673421238059478307651596) (lf 138547391594608) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5167996997) (lf 119861129461846) (lf 5167996997) (lf 5167996997)) (node (lf 614443) (lf 1153012773601722382) (lf 614443) (lf 614443))) (node (node (lf 9731956877) (lf 3539303) (lf 9731956877) (lf 9731956877)) (node (lf 3959873587) (lf 102266124582956) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 1144027563506270286) (lf 1744981) (lf 1744981)) (node (lf 2056439) (lf 1153030366190682132) (lf 2056439) (lf 2056439))) (node (node (lf 1319053) (lf 11543830572) (lf 1319053) (lf 1319053)) (node (lf 1116994424494424216) (lf 1144009971320225838) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 66526963769417) (lf 828753597545512998) (lf 66526963769417) (lf 66526963769417)) (node (lf 9445854497302812229816) (lf 140749299908634) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 56628003282983) (lf 917511) (lf 56628003282983) (lf 56628003282983)) (node (lf 11953868501719538221060) (lf 119853210615862) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6510338137) (lf 6493974566855176880140) (lf 6510338137) (lf 6510338137)) (node (lf 3178765) (lf 1153030367264423972) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335429) (lf 3227927) (lf 1153049059096592422) (lf 1335429)) (node (lf 3288670247) (lf 1135019264605519877) (lf 3288670247) (lf 3288670247)) (node (lf 118211393151171) (lf 139650460008506) (lf 118211393151171) (lf 118211393151171)) (node (lf 1892455) (lf 1153022669072302092) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3211591) (lf 1155085) (lf 1155085)) (node (lf 34637904994343) (lf 927843788423544890) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609439694991) (lf 138553901154406) (lf 122609439694991) (lf 122609439694991)) (node (lf 2072813) (lf 1153049057485979662) (lf 2072813) (lf 2072813))) (node (node (lf 46732801122323) (lf 3473779) (lf 46732801122323) (lf 46732801122323)) (node (lf 93091568007182266614972436) (lf 9298086849239174463532) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14295802005) (lf 1135024762163822678) (lf 14295802005) (lf 14295802005)) (node (lf 2007253) (lf 8191093041535610290198) (lf 2007253) (lf 2007253))) (node (node (lf 999903581619609742) (lf 918833289090400308) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 68723570860077) (lf 918833286473154612) (lf 68723570860077) (lf 68723570860077)) (node (lf 52232909840411) (lf 1044938474623098940) (lf 52232909840411) (lf 52232909840411)) (node (lf 16980549821) (lf 7305658338692754096160) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 565253) (lf 3195173) (lf 1153029268558086192) (lf 565253)) (node (lf 12416589993) (lf 963886877416013908) (lf 12416589993) (lf 12416589993)) (node (lf 7047028805) (lf 1144016568390123578) (lf 7047028805) (lf 7047028805)) (node (lf 1108016365720617126) (lf 6789068429939049660430) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9961593089371192508422) (lf 3490133) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 105015105904783) (lf 1117004868378099788) (lf 105015105904783) (lf 105015105904783)) (node (lf 7583948817) (lf 963882477960216652) (lf 7583948817) (lf 7583948817)) (node (lf 7449731119) (lf 1153009475469443092) (lf 7449731119) (lf 7449731119))) (node (node (lf 118208171548823) (lf 3473789) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857884217955877012) (lf 112161863598126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748167) (lf 846753702403866636) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130775) (lf 1153024868766679062) (lf 16712130775) (lf 16712130775))) (node (node (lf 11208532131) (lf 927843786745823290) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705591) (lf 13825065014) (lf 69823216705591) (lf 69823216705591)) (node (lf 2072781) (lf 6124958620587021942796) (lf 2072781) (lf 2072781)) (node (lf 9445881521099734106334) (lf 1153022670414479392) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 598023) (lf 3244337) (lf 1153049060304551992) (lf 598023)) (node (lf 11745452171) (lf 126452897726560) (lf 11745452171) (lf 11745452171)) (node (lf 6107521035) (lf 13825343566) (lf 6107521035) (lf 6107521035)) (node (lf 16712016041) (lf 140747018027022) (lf 16712016041) (lf 16712016041))) (node (node (lf 7600842271574581174406) (lf 3318163) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11215841098488869093392) (lf 1035947771666677850) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107586627) (lf 9298113889528636407886) (lf 6107586627) (lf 6107586627)) (node (lf 1007735) (lf 7969822183543728963604) (lf 1007735) (lf 1007735))) (node (node (lf 14564139161) (lf 1294343) (lf 14564139161) (lf 14564139161)) (node (lf 31339772813353) (lf 8486430111093989425198) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076770979996205891734) (lf 140754333909014) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775325369) (lf 999887084514967578) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 99517413499043) (lf 14362402902) (lf 99517413499043) (lf 99517413499043)) (node (lf 5033746499) (lf 981897974504865846) (lf 5033746499) (lf 5033746499)) (node (lf 122610245099679) (lf 1153002877862707212) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293443) (lf 1153043561135718432) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1646737) (lf 3440955) (lf 1153040265150922822) (lf 1646737)) (node (lf 95119232770189) (lf 139647037456496) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124496039062568972) (lf 136353804124246) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941707) (lf 7305703364793423233038) (lf 1941707) (lf 1941707))) (node (node (lf 11879456909) (lf 3309929) (lf 11879456909) (lf 11879456909)) (node (lf 12550840499) (lf 117659287601196) (lf 12550840499) (lf 12550840499)) (node (lf 64327135043605) (lf 9372081009808703979598) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056371) (lf 1153043560330412052) (lf 2056371) (lf 2056371))) (node (node (lf 1548437) (lf 1035922479140667399) (lf 1548437) (lf 1548437)) (node (lf 34638710399003) (lf 98963563135028) (lf 34638710399003) (lf 34638710399003)) (node (lf 12691900407449987481672) (lf 1130506872374657072) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 1024123) (lf 1044939574134423578) (lf 1024123) (lf 1024123))) (node (node (lf 56628540203047) (lf 16644104312) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758931139) (lf 7516979254) (lf 13758931139) (lf 13758931139)) (node (lf 1585320401457315872) (lf 8560009903114404757516) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293453) (lf 1153049058962374692) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155655) (lf 3260687) (lf 1153018272770555942) (lf 155655)) (node (lf 96218610196643) (lf 17046683653) (lf 96218610196643) (lf 96218610196643)) (node (lf 7822338331541218279556) (lf 1144050653250650166) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709669) (lf 7305658327697637818380) (lf 15906709669) (lf 15906709669))) (node (node (lf 1138699) (lf 3309885) (lf 1153049062854688862) (lf 1138699)) (node (lf 130304007577741) (lf 927840489888661556) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758931085) (lf 14630649946) (lf 13758931085) (lf 13758931085)) (node (lf 2056395) (lf 8191183109130111352846) (lf 2056395) (lf 2056395))) (node (node (lf 1812111379) (lf 3457387) (lf 1812111379) (lf 1812111379)) (node (lf 837768498751226002) (lf 136350985551916) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12544308436063486509076) (lf 1135023662652194900) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121131093) (lf 828744798566563862) (lf 8121131093) (lf 8121131093))) (node (node (lf 122606352326807) (lf 1144008871808172039) (lf 122606352326807) (lf 122606352326807)) (node (lf 105016045559987) (lf 116560312827956) (lf 105016045559987) (lf 105016045559987)) (node (lf 136903762043033) (lf 882806688678707256) (lf 136903762043033) (lf 136903762043033)) (node (lf 2089211) (lf 1044953867785797658) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1204363) (lf 3195163) (lf 1153022671488221232) (lf 1204363)) (node (lf 7046766629) (lf 963883579015348302) (lf 7046766629) (lf 7046766629)) (node (lf 8486430125394151096454) (lf 927843785336537146) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563297027211302) (lf 7969885229540465754124) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9731940491) (lf 3457357) (lf 9731940491) (lf 9731940491)) (node (lf 91277957943850287122169870) (lf 14228373588) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071978770998051014) (lf 138555109113976) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 15906480301) (lf 720657306387431444) (lf 15906480301) (lf 15906480301))) (node (node (lf 12147925139) (lf 3408249) (lf 12147925139) (lf 12147925139)) (node (lf 103915996995749) (lf 1144008871808729132) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232775721031) (lf 119854284406874) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147495) (lf 8560036930209727168534) (lf 8121147495) (lf 8121147495))) (node (node (lf 19328139297) (lf 1105974) (lf 19328139297) (lf 19328139297)) (node (lf 12685107381) (lf 9150539922645040398388) (lf 12685107381) (lf 12685107381)) (node (lf 12765696388194831515674) (lf 140750642503748) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14093884496544902529086) (lf 6936768493214165762080) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1105927) (lf 3211559) (lf 1153040263674527792) (lf 1105927)) (node (lf 3154485291) (lf 1117009263874179079) (lf 3154485291) (lf 3154485291)) (node (lf 14564270279) (lf 13690994764) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642313) (lf 8559955861018387841038) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113809185431691) (lf 3178841) (lf 113809185431691) (lf 113809185431691)) (node (lf 8781505959783715651750) (lf 116558836531284) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7584096273) (lf 9150566957436944203852) (lf 7584096273) (lf 7584096273)) (node (lf 17114718383) (lf 6494001592850987663380) (lf 17114718383) (lf 17114718383))) (node (node (lf 963857191877664902) (lf 3408255) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 34638441930791) (lf 11677728814) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415303) (lf 140747018625038) (lf 135804250415303) (lf 135804250415303)) (node (lf 66527500640313) (lf 1153029266813255702) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013887651) (lf 1116994970222804999) (lf 12013887651) (lf 12013887651)) (node (lf 140200551866543) (lf 15435874358) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825498701915) (lf 5534689831825006821388) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304359002361) (lf 7969849211738563002400) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 9740205152083120275460) (lf 3359031) (lf 1153043563014766652) (lf 9740205152083120275460)) (node (lf 33538393350187) (lf 136347495694343) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893198019) (lf 119860995244116) (lf 13893198019) (lf 13893198019)) (node (lf 892971) (lf 8560009904213916385294) (lf 892971) (lf 892971))) (node (node (lf 139279) (lf 3490145) (lf 139279) (lf 139279)) (node (lf 97318457409704) (lf 139648580960352) (lf 97318457409704) (lf 97318457409704)) (node (lf 14295916691) (lf 9371909873022863589454) (lf 14295916691) (lf 14295916691)) (node (lf 811059) (lf 1153024868632461332) (lf 811059) (lf 811059))) (node (node (lf 1270064574753816586) (lf 119857371717722) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1405189058262908968) (lf 981880382721572910) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 48934106603593) (lf 792721501991600160) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905641107641) (lf 792724797103849498) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12148088997) (lf 1089632) (lf 12148088997) (lf 12148088997)) (node (lf 14161600707) (lf 116554675683382) (lf 14161600707) (lf 14161600707)) (node (lf 122609976598687) (lf 8191029985643268849676) (lf 122609976598687) (lf 122609976598687)) (node (lf 3383707) (lf 8560081973902582349860) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286731) (lf 3195157) (lf 1153024869840420902) (lf 286731)) (node (lf 783718705347707014) (lf 927853682350473292) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 56630687948871) (lf 117660227125306) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906414757) (lf 7305703363693911605260) (lf 15906414757) (lf 15906414757))) (node (node (lf 5033385995) (lf 3178821) (lf 5033385995) (lf 5033385995)) (node (lf 6936768500368374268044) (lf 113260301500470) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989319) (lf 15435874400) (lf 6375989319) (lf 6375989319)) (node (lf 1941613) (lf 8560145012202737745934) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 3408241) (lf 10134659219) (lf 10134659219)) (node (lf 33538661834773) (lf 7896125292435443646508) (lf 33538661834773) (lf 33538661834773)) (node (lf 14295916693) (lf 8486484176279750525014) (lf 14295916693) (lf 14295916693)) (node (lf 7852433461) (lf 140747554897942) (lf 7852433461) (lf 7852433461))) (node (node (lf 105014031999119) (lf 927837189810274350) (lf 105014031999119) (lf 105014031999119)) (node (lf 1126004373065261234) (lf 126455917625396) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 977398781112287384) (lf 140754334187576) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1711436586065756268) (lf 7010501426313609642016) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1597587) (lf 3211553) (lf 7969840213335401267248) (lf 1597587)) (node (lf 11342766245) (lf 1035941173053407310) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 9298122885732774887482) (lf 1646665) (lf 1646665)) (node (lf 135805324288167) (lf 1153040261258608652) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11611021453) (lf 3211601) (lf 11611021453) (lf 11611021453)) (node (lf 97318524510351) (lf 15436333158) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071978770998018190) (lf 8486430127586663841868) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584211023) (lf 6493974571253223391252) (lf 7584211023) (lf 7584211023))) (node (node (lf 14295441557) (lf 3506553) (lf 14295441557) (lf 14295441557)) (node (lf 101716973625493) (lf 810743597954924590) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 1144034160576168026) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800663) (lf 7231916392896497319958) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805829777) (lf 8926265398) (lf 10805829777) (lf 10805829777)) (node (lf 16980091067) (lf 981883681256456244) (lf 16980091067) (lf 16980091067)) (node (lf 16980336853) (lf 999917871176597592) (lf 16980336853) (lf 16980336853)) (node (lf 141304358953183) (lf 7969786161343779700768) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 581639) (lf 3457325) (lf 8560136028093227171896) (lf 581639)) (node (lf 3959775243) (lf 117656670568534) (lf 3959775243) (lf 3959775243)) (node (lf 15638143177) (lf 138552156323916) (lf 15638143177) (lf 15638143177)) (node (lf 108807751488355205487591464) (lf 7305586271203111387150) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 96217938911371) (lf 3342681) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 1135023664934125652) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 9371981929517390020684) (lf 1728595) (lf 1728595)) (node (lf 7584194609) (lf 6936768486617095995412) (lf 7584194609) (lf 7584194609))) (node (node (lf 12416393367) (lf 3539327) (lf 12416393367) (lf 12416393367)) (node (lf 34638307680279) (lf 138550143057966) (lf 34638307680279) (lf 34638307680279)) (node (lf 118211661586583) (lf 1130511268542185492) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643491687329514818043960) (lf 1153040261929697302) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 29140078338083) (lf 13691314252) (lf 29140078338083) (lf 29140078338083)) (node (lf 139650796044462) (lf 17046683702) (lf 139650796044462) (lf 139650796044462)) (node (lf 52232909938767) (lf 6124985642184786214924) (lf 52232909938767) (lf 52232909938767)) (node (lf 17249059068) (lf 1153029267484344352) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1646727) (lf 3522871) (lf 1153040264614051902) (lf 1646727)) (node (lf 33538124849165) (lf 126452897808486) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698504331) (lf 136353669906516) (lf 14698504331) (lf 14698504331)) (node (lf 909355) (lf 6494001589552452780046) (lf 909355) (lf 909355))) (node (node (lf 3288604689) (lf 3424615) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 98967589650476) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 1035941170838765646) (lf 14698569923) (lf 14698569923)) (node (lf 2056437) (lf 7969876226739257507860) (lf 2056437) (lf 2056437))) (node (node (lf 12684894357) (lf 10604306544) (lf 12684894357) (lf 12684894357)) (node (lf 101716906541208) (lf 1035923578652721198) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332287332425) (lf 140754333990944) (lf 53332287332425) (lf 53332287332425)) (node (lf 136904835801273) (lf 846773490995822618) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 30239321546787) (lf 15436144742) (lf 30239321546787) (lf 30239321546787)) (node (lf 46734412128323) (lf 117655261069366) (lf 46734412128323) (lf 46734412128323)) (node (lf 1004422578034032798) (lf 999876089398640652) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3260681) (lf 1153024869706203172) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326229) (lf 1153030367398641702) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 112157702848519) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821735768226848774) (lf 12483166266) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 129757942939812) (lf 1153018271025725452) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 11476787339) (lf 3293509) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 139648580960310) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644899552838074382) (lf 17046683744) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389501005) (lf 8191327224318187470862) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161207443) (lf 3359091) (lf 14161207443) (lf 14161207443)) (node (lf 33538661720085) (lf 9150503889449974857772) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704738771141) (lf 9371927891819419615318) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712114357) (lf 8560009908611962896406) (lf 16712114357) (lf 16712114357))) (node (node (lf 855771900802154638) (lf 12080685108) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1548349) (lf 139650057355316) (lf 1548349) (lf 1548349)) (node (lf 1117012018828214424) (lf 891816086956720188) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 14020088513050675347516) (lf 6494001599448057430048) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 106501) (lf 3326241) (lf 1153025970023153712) (lf 106501)) (node (lf 11879653541) (lf 1117005966212005966) (lf 11879653541) (lf 11879653541)) (node (lf 7047028807) (lf 102262098362426) (lf 7047028807) (lf 7047028807)) (node (lf 1108016365787996358) (lf 666610811921399822) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 7527046280383705464964) (lf 3375445) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131404458762415) (lf 17046945918) (lf 131404458762415) (lf 131404458762415)) (node (lf 7583948877) (lf 954875277631717452) (lf 7583948877) (lf 7583948877)) (node (lf 7449927727) (lf 7969714097152671875092) (lf 7449927727) (lf 7449927727))) (node (node (lf 1252030384766599174) (lf 3391869) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 9002857885867424759972) (lf 1116988373153005614) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151126) (lf 1144050653250650224) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 1153022669743390742) (lf 7986667575) (lf 7986667575))) (node (node (lf 2886000675) (lf 12483338298) (lf 2886000675) (lf 2886000675)) (node (lf 1135011022429913260) (lf 12482723894) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 2072795) (lf 140754334498910) (lf 2072795) (lf 2072795)) (node (lf 141304358756543) (lf 7010591498306157215776) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1630343) (lf 3522863) (lf 8560172056890246201400) (lf 1630343)) (node (lf 11611234443) (lf 119855827910746) (lf 11611234443) (lf 11611234443)) (node (lf 6107537483) (lf 119860592590926) (lf 6107537483) (lf 6107537483)) (node (lf 15638257833) (lf 792711602964217870) (lf 15638257833) (lf 15638257833))) (node (node (lf 6420178585566483398790) (lf 3473755) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 62125695688721) (lf 1117010365936238678) (lf 62125695688721) (lf 62125695688721)) (node (lf 5704933395) (lf 8486457150283939741774) (lf 5704933395) (lf 5704933395)) (node (lf 958563) (lf 8191147083631627206676) (lf 958563) (lf 958563))) (node (node (lf 14563877013) (lf 95668115922990) (lf 14563877013) (lf 14563877013)) (node (lf 93696104703966975552176150) (lf 7822347324439237607470) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061571270) (lf 846759199962005526) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956299961) (lf 747685501624123418) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10773132748219717271556) (lf 14228168788) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1144019321196232862) (lf 1117004865827602486) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 12913288357932668993614) (lf 7969660049559096819724) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3195139) (lf 8560262115688654241824) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1646725) (lf 3309881) (lf 8560181070686570725444) (lf 1646725)) (node (lf 103915728511147) (lf 138547525812336) (lf 103915728511147) (lf 103915728511147)) (node (lf 5167996941) (lf 14362083414) (lf 5167996941) (lf 5167996941)) (node (lf 109412288176133264657432618) (lf 6789194530728616263694) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10805715087) (lf 3178857) (lf 10805715087) (lf 10805715087)) (node (lf 3691405347) (lf 112161729380396) (lf 3691405347) (lf 3691405347)) (node (lf 48933972369429) (lf 9150621001731984375886) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023635) (lf 8560262109091584475156) (lf 2023635) (lf 2023635))) (node (node (lf 1548449) (lf 918828890909671468) (lf 1548449) (lf 1548449)) (node (lf 136351858360472) (lf 1035923579323858990) (lf 136351858360472) (lf 136351858360472)) (node (lf 12691792317210438565960) (lf 846767996055027750) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9187586568371679461560) (lf 1044936275599491098) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 56628540153895) (lf 1106032) (lf 56628540153895) (lf 56628540153895)) (node (lf 11953868503918762827780) (lf 119854284357686) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 53332690018337) (lf 6789122472035066576908) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195149) (lf 8560262117887677497380) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138823) (lf 3277079) (lf 6936804530807277813808) (lf 1138823)) (node (lf 3825541159) (lf 1135019265209892940) (lf 3825541159) (lf 3825541159)) (node (lf 127007486173379) (lf 7600977394952135344186) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273252903) (lf 1153024868095590412) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887652990688889487364) (lf 3227975) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941189316623) (lf 102265185370170) (lf 26941189316623) (lf 26941189316623)) (node (lf 131406606491847) (lf 139653412798566) (lf 131406606491847) (lf 131406606491847)) (node (lf 1941709) (lf 6493929535256949604372) (lf 1941709) (lf 1941709))) (node (node (lf 1243022085866012676) (lf 3506547) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 93091568025196665124454420) (lf 954857686519414828) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9002984002601856041108) (lf 1144031961552781398) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007221) (lf 1153011674626949142) (lf 2007221) (lf 2007221))) (node (node (lf 999903581552427150) (lf 954862085975212084) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 68723570810925) (lf 918833287546896436) (lf 68723570810925) (lf 68723570810925)) (node (lf 50033349713947) (lf 140750105632828) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980484285) (lf 8191102054232423186464) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1155205) (lf 3227941) (lf 8191246178216592326704) (lf 1155205)) (node (lf 15637815465) (lf 1035944471454072916) (lf 15637815465) (lf 15637815465)) (node (lf 729161) (lf 113263388508236) (lf 729161) (lf 729161)) (node (lf 1908841) (lf 7010429358823966933006) (lf 1908841) (lf 1908841))) (node (node (lf 81605370723237347941498886) (lf 3359063) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015105872015) (lf 1144026466142371916) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583932489) (lf 9150548943038434689100) (lf 7583932489) (lf 7583932489)) (node (lf 17114718439) (lf 6493992585651732906004) (lf 17114718439) (lf 17114718439))) (node (node (lf 118208171532435) (lf 3506557) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424645268) (lf 113261375242286) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 1130506869958737932) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783975) (lf 8191210135125922136086) (lf 17114783975) (lf 17114783975))) (node (node (lf 11476967587) (lf 954865384510095418) (lf 11476967587) (lf 11476967587)) (node (lf 69823216705583) (lf 14227767350) (lf 69823216705583) (lf 69823216705583)) (node (lf 138553096569036) (lf 6493893502061884063756) (lf 138553096569036) (lf 138553096569036)) (node (lf 9445881521099734106302) (lf 8560136014899087638560) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 335877) (lf 3260721) (lf 1153025970828460092) (lf 335877)) (node (lf 12550758563) (lf 8926396512) (lf 12550758563) (lf 12550758563)) (node (lf 13893214411) (lf 136353267253326) (lf 13893214411) (lf 13893214411)) (node (lf 1117020816129196200) (lf 6493974567954688507918) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1187857) (lf 3342687) (lf 1187857) (lf 1187857)) (node (lf 11216124826914660876304) (lf 119857371545690) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6107586579) (lf 8043744299713359953998) (lf 6107586579) (lf 6107586579)) (node (lf 974947) (lf 8560117993903508357140) (lf 974947) (lf 974947))) (node (node (lf 7969822190145161576596) (lf 1294471) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524279136309) (lf 927837188266770478) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798002144061472918) (lf 103360737280026) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956283609) (lf 1044923081459761178) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 11611185315) (lf 14630469637) (lf 11611185315) (lf 11611185315)) (node (lf 13356277955) (lf 113256140750902) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612367) (lf 675616911664529420) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326211) (lf 1153049058693939232) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1384601) (lf 3473723) (lf 1153043563685855302) (lf 1384601)) (node (lf 103915728511141) (lf 1144050653250650119) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980293) (lf 138552827412566) (lf 13758980293) (lf 13758980293)) (node (lf 1941675) (lf 7969786151448175050766) (lf 1941675) (lf 1941675))) (node (node (lf 11879587985) (lf 3342697) (lf 11879587985) (lf 11879587985)) (node (lf 12148170915) (lf 119858310889516) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063486623812) (lf 963886876006727764) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1728691) (lf 1153049057888632852) (lf 1728691) (lf 1728691))) (node (node (lf 1548429) (lf 94566926385196) (lf 1548429) (lf 1548429)) (node (lf 33539064422427) (lf 102266661453876) (lf 33539064422427) (lf 33539064422427)) (node (lf 119311441764553) (lf 140749300326448) (lf 119311441764553) (lf 119311441764553)) (node (lf 1040507) (lf 140750239547418) (lf 1040507) (lf 1040507))) (node (node (lf 88858040197222780681601030) (lf 16912449541) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14295802051) (lf 138546787385398) (lf 14295802051) (lf 14295802051)) (node (lf 843875) (lf 1153009474932572172) (lf 843875) (lf 843875)) (node (lf 3326221) (lf 6789194543922755797030) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 286727) (lf 3293455) (lf 8560118003799113007142) (lf 286727)) (node (lf 127004935774371) (lf 17046741118) (lf 127004935774371) (lf 127004935774371)) (node (lf 1630279) (lf 112162668904506) (lf 1630279) (lf 1630279)) (node (lf 16443580613) (lf 6789194529629104635916) (lf 16443580613) (lf 16443580613))) (node (node (lf 1006739467) (lf 3162431) (lf 1006739467) (lf 1006739467)) (node (lf 130304812884133) (lf 1144013272002838580) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906480269) (lf 136354072559706) (lf 15906480269) (lf 15906480269)) (node (lf 2056363) (lf 8560117990604973473806) (lf 2056363) (lf 2056363))) (node (node (lf 1812127763) (lf 3539307) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 138550008840236) (lf 1482805) (lf 1482805)) (node (lf 14564368595) (lf 1144030862041153620) (lf 14564368595) (lf 14564368595)) (node (lf 8121131061) (lf 891795194289274902) (lf 8121131061) (lf 8121131061))) (node (node (lf 105014166282383) (lf 11678031918) (lf 105014166282383) (lf 105014166282383)) (node (lf 105016045559979) (lf 117659824472116) (lf 105016045559979) (lf 105016045559979)) (node (lf 136903762026697) (lf 972878681226281016) (lf 136903762026697) (lf 136903762026697)) (node (lf 2056411) (lf 140752387293210) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1335435) (lf 3244315) (lf 7010609521500759752752) (lf 1335435)) (node (lf 3825606697) (lf 981897977390645326) (lf 3825606697) (lf 3825606697)) (node (lf 8486466154191170060422) (lf 954865382027067450) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777095) (lf 1153030365653811212) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11610988683) (lf 3440975) (lf 11610988683) (lf 11610988683)) (node (lf 91277957943849737030778894) (lf 14362591318) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 999912930287337614) (lf 139654620758136) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1957999) (lf 792714901499101204) (lf 1957999) (lf 1957999))) (node (node (lf 14295408787) (lf 3424633) (lf 14295408787) (lf 14295408787)) (node (lf 99517816152213) (lf 9372080991117006307372) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775720983) (lf 1135026961187078234) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147479) (lf 1153012774138593302) (lf 8121147479) (lf 8121147479))) (node (node (lf 158336117121040) (lf 112159112134710) (lf 158336117121040) (lf 158336117121040)) (node (lf 139100906021045) (lf 8043744285419708792884) (lf 139100906021045) (lf 139100906021045)) (node (lf 14967070931) (lf 140754334285892) (lf 14967070931) (lf 14967070931)) (node (lf 14093884496544902398014) (lf 7010555469509138186272) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 122887) (lf 3309863) (lf 1153043562209460272) (lf 122887)) (node (lf 3959791659) (lf 981902375437156438) (lf 3959791659) (lf 3959791659)) (node (lf 15638012103) (lf 126457528238156) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642281) (lf 1153002877996924942) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 96217938927759) (lf 3211609) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781442908838841073806) (lf 1035944473131794516) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396644405983100600336) (lf 9298140910026889052236) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 16040714415) (lf 8560036929110215540756) (lf 16040714415) (lf 16040714415))) (node (node (lf 963857191810515078) (lf 3441023) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638441930775) (lf 126455514972206) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441649815) (lf 140754333843470) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466164312) (lf 8191246163922941165590) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 801734203301724323) (lf 13690830853) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 140200551866527) (lf 917558) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332690001999) (lf 666609712409772044) (lf 53332690001999) (lf 53332690001999)) (node (lf 141304291885304) (lf 8560145022098342395936) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1187975) (lf 3408183) (lf 1153049060572987452) (lf 1187975)) (node (lf 33538393350181) (lf 138547391594592) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698537163) (lf 14227865684) (lf 14698537163) (lf 14698537163)) (node (lf 909411) (lf 1153009475066789902) (lf 909411) (lf 909411))) (node (node (lf 2214731789) (lf 3514795) (lf 2214731789) (lf 2214731789)) (node (lf 97318457409680) (lf 138549069316208) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698602707) (lf 981897974907617358) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 8560145015501272629268) (lf 679987) (lf 679987))) (node (node (lf 1270064576834265106) (lf 10604290144) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1405189058262892584) (lf 981880383795314734) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 66526426882133) (lf 828750299010629664) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956185305) (lf 1044926379994693658) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12148121765) (lf 786439) (lf 12148121765) (lf 12148121765)) (node (lf 14161633475) (lf 116555749425206) (lf 14161633475) (lf 14161633475)) (node (lf 140202699579551) (lf 8559964867118130970636) (lf 140202699579551) (lf 140202699579551)) (node (lf 3178761) (lf 1153018272636338212) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548875) (lf 3227925) (lf 8191210143922015158310) (lf 548875)) (node (lf 8486285992611741450374) (lf 963882479369502796) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98530627489893313900199942) (lf 119859250413626) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443285669) (lf 7969786150348663422988) (lf 16443285669) (lf 16443285669))) (node (node (lf 9597722763) (lf 3195205) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 10603986998) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302181903) (lf 917600) (lf 5302181903) (lf 5302181903)) (node (lf 8389533805) (lf 1153025967741452302) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013707411) (lf 3441009) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286629) (lf 918828888426643500) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564368581) (lf 981902374027870294) (lf 14564368581) (lf 14564368581)) (node (lf 16980582645) (lf 6493974572352735019030) (lf 16980582645) (lf 16980582645))) (node (node (lf 122606218043535) (lf 1035923580867362862) (lf 122606218043535) (lf 122606218043535)) (node (lf 1126004373065261226) (lf 12080513076) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1117012018962530456) (lf 855787289937690684) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 14020088513050675347516) (lf 8191093047033168429088) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1597603) (lf 3244321) (lf 8191201142220318539824) (lf 1597603)) (node (lf 11879653543) (lf 113258624057422) (lf 11879653543) (lf 11879653543)) (node (lf 4899528773) (lf 981886979791339578) (lf 4899528773) (lf 4899528773)) (node (lf 128108608413863) (lf 1153043559793541132) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13758505101) (lf 3244369) (lf 13758505101) (lf 13758505101)) (node (lf 105015240155303) (lf 1294448) (lf 105015240155303) (lf 105015240155303)) (node (lf 8781650092016033906830) (lf 927853680941187148) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210991) (lf 6789122476433113088020) (lf 7584210991) (lf 7584210991))) (node (node (lf 14295670933) (lf 3187075) (lf 14295670933) (lf 14295670933)) (node (lf 134702591025317) (lf 11677384750) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 9372081016405773746266) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800631) (lf 8191147084731138834454) (lf 8523800631) (lf 8523800631))) (node (node (lf 88521290481808) (lf 8926396470) (lf 88521290481808) (lf 88521290481808)) (node (lf 12685058221) (lf 98963563479092) (lf 12685058221) (lf 12685058221)) (node (lf 1794261) (lf 140751984681048) (lf 1794261) (lf 1794261)) (node (lf 141304358953151) (lf 8191147090228696973344) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1171591) (lf 3359023) (lf 1153024871048380472) (lf 1171591)) (node (lf 11745468587) (lf 117656804786262) (lf 11745468587) (lf 11745468587)) (node (lf 1044953874296258756) (lf 139651667968076) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13282196226605859799080) (lf 8191029986742780477454) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 113810124955787) (lf 3359067) (lf 113810124955787) (lf 113810124955787)) (node (lf 1450033) (lf 981902377114878038) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 1144026463994773580) (lf 5839167571) (lf 5839167571)) (node (lf 7584161841) (lf 7010555462912068419604) (lf 7584161841) (lf 7584161841))) (node (node (lf 14563877015) (lf 8925921287) (lf 14563877015) (lf 14563877015)) (node (lf 34638307581975) (lf 139649654702126) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 1130531059751780372) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496543862660726840) (lf 8560289131788860375062) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 29140078370853) (lf 13825515598) (lf 29140078370853) (lf 29140078370853)) (node (lf 139650796044446) (lf 927853678659469366) (lf 139650796044446) (lf 139650796044446)) (node (lf 69825364451415) (lf 6493920523659648335884) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249059064) (lf 7969885240535582031904) (lf 17249059064) (lf 17249059064)))) (node (node (node (lf 1187973) (lf 3178809) (lf 8560289153779092930622) (lf 1187973)) (node (lf 59927477723173) (lf 1117019159478976519) (lf 59927477723173) (lf 59927477723173)) (node (lf 8043708269824413548682) (lf 138552693194836) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811083) (lf 7305658328797149446158) (lf 811083) (lf 811083))) (node (node (lf 270353) (lf 3457383) (lf 270353) (lf 270353)) (node (lf 3691421747) (lf 11543167020) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 113257214640206) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 8560172037099036901396) (lf 2007251) (lf 2007251))) (node (node (lf 1319061) (lf 138549069406332) (lf 1319061) (lf 1319061)) (node (lf 136351858458792) (lf 95665028595758) (lf 136351858458792) (lf 136351858458792)) (node (lf 66526963769429) (lf 846766896543399972) (lf 66526963769429) (lf 66526963769429)) (node (lf 9445854497302812360920) (lf 972874282441244698) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 56627600613411) (lf 917509) (lf 56627600613411) (lf 56627600613411)) (node (lf 97926090784102505085681668) (lf 1117010363385823286) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1144036915530088606) (lf 1044912086343434252) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3293449) (lf 8560145024297365651492) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138821) (lf 3162391) (lf 1153040263003439142) (lf 1138821)) (node (lf 1384489) (lf 112159246647372) (lf 1384489) (lf 1384489)) (node (lf 127007486189767) (lf 136351925076026) (lf 127007486189767) (lf 127007486189767)) (node (lf 134155989450916) (lf 8191183108030599725068) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 13624270987) (lf 3342661) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 12483543098) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609439695047) (lf 15435956326) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389500973) (lf 1153040261392826382) (lf 8389500973) (lf 8389500973))) (node (node (lf 945853788350218387) (lf 3391859) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 93091568025198314593337380) (lf 9298077842039919706156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311307415701) (lf 1035945568885276758) (lf 119311307415701) (lf 119311307415701)) (node (lf 2072821) (lf 1153009475603660822) (lf 2072821) (lf 2072821))) (node (node (lf 999887088878010510) (lf 12080701492) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 33539064504365) (lf 7600977391653600460852) (lf 33539064504365) (lf 33539064504365)) (node (lf 1794139) (lf 972880880249536572) (lf 1794139) (lf 1794139)) (node (lf 141304224719037) (lf 6789149504627947126816) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 172037) (lf 3506467) (lf 7969876242132420296752) (lf 172037)) (node (lf 12416524453) (lf 1117005965339246599) (lf 12416524453) (lf 12416524453)) (node (lf 598085) (lf 1135009369001033786) (lf 598085) (lf 598085)) (node (lf 1108016365787996326) (lf 5903624714399380570126) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1171471) (lf 3391829) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 927853684028194892) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583948873) (lf 9150539935839179931724) (lf 7583948873) (lf 7583948873)) (node (lf 8523735119) (lf 8191075026037589147668) (lf 8523735119) (lf 8523735119))) (node (node (lf 1252047976952643590) (lf 3416479) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 9002857885867424759956) (lf 102266258800686) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511405016791359471638) (lf 1144052852273938544) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114800375) (lf 8191201127926667378710) (lf 17114800375) (lf 17114800375))) (node (node (lf 3422871587) (lf 12483354682) (lf 3422871587) (lf 3422871587)) (node (lf 1564735) (lf 102261024309302) (lf 1564735) (lf 1564735)) (node (lf 1745101) (lf 5534662810227242549260) (lf 1745101) (lf 1745101)) (node (lf 140204310257855) (lf 8191183119025716002848) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 139271) (lf 3178801) (lf 1153040264211398712) (lf 139271)) (node (lf 11745452195) (lf 119855693824090) (lf 11745452195) (lf 11745452195)) (node (lf 6107553867) (lf 13825212494) (lf 6107553867) (lf 6107553867)) (node (lf 136904835915977) (lf 891790796242763790) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7600770206283894702214) (lf 3490139) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 62125695672361) (lf 1144031963700510806) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107619411) (lf 954876378217087054) (lf 6107619411) (lf 6107619411)) (node (lf 958547) (lf 8560081965106489327636) (lf 958547) (lf 958547))) (node (node (lf 12416458905) (lf 1294341) (lf 12416458905) (lf 12416458905)) (node (lf 93696104730988573316399126) (lf 8043708253324154880046) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8191327264458147414166) (lf 1130506870629826582) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775456473) (lf 792721498568917018) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10773132750418740527108) (lf 14228185172) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1597507) (lf 954876376337989686) (lf 1597507) (lf 1597507)) (node (lf 122610245099727) (lf 8191020978444014092300) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227907) (lf 1153040262600785952) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1253521) (lf 3359035) (lf 1153043563551637572) (lf 1253521)) (node (lf 97318390292621) (lf 139646903238768) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 126458199326806) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958125) (lf 6936768483318561112078) (lf 1958125) (lf 1958125))) (node (node (lf 11879456911) (lf 3228009) (lf 11879456911) (lf 11879456911)) (node (lf 3691405331) (lf 113261241024556) (lf 3691405331) (lf 3691405331)) (node (lf 46734814781461) (lf 1135020364117442638) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023603) (lf 1153040261795479572) (lf 2023603) (lf 2023603))) (node (node (lf 12684796045) (lf 918828887084204039) (lf 12684796045) (lf 12684796045)) (node (lf 1116994424494424216) (lf 9150620984139798331438) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 12691900403601495457864) (lf 846773493613166640) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 9445854497302006923448) (lf 140749836845082) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 30239724199971) (lf 16644087928) (lf 30239724199971) (lf 30239724199971)) (node (lf 117111478853827) (lf 1117012562409111606) (lf 117111478853827) (lf 117111478853827)) (node (lf 6510338081) (lf 7010483400919983849484) (lf 6510338081) (lf 6510338081)) (node (lf 3244301) (lf 1153040262869221412) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204359) (lf 3293463) (lf 7010591507102250238000) (lf 1204359)) (node (lf 7046766631) (lf 1135019265344110668) (lf 7046766631) (lf 7046766631)) (node (lf 127008023044291) (lf 918836585008037946) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798918) (lf 1153025967607234572) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9887797105876965343236) (lf 3260743) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34637904994319) (lf 102265185501242) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609439662223) (lf 16643981424) (lf 122609439662223) (lf 122609439662223)) (node (lf 1941677) (lf 7305586274501646270484) (lf 1941677) (lf 1941677))) (node (node (lf 1243039678052057092) (lf 3539315) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 103916265447603) (lf 9298113870836938735660) (lf 103916265447603) (lf 103916265447603)) (node (lf 1761367) (lf 1135024762163953750) (lf 1761367) (lf 1761367)) (node (lf 16443416757) (lf 6789149499130388987926) (lf 16443416757) (lf 16443416757))) (node (node (lf 1318945) (lf 98964972896308) (lf 1318945) (lf 1318945)) (node (lf 1423171021246464044) (lf 927840485727911988) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 12765696389844703002698) (lf 140754334220348) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 9445872513900345131196) (lf 8560036935707285307424) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1220741) (lf 3260709) (lf 8560181059691454447664) (lf 1220741)) (node (lf 15637881001) (lf 1035944471588290644) (lf 15637881001) (lf 15637881001)) (node (lf 860233) (lf 116561923440716) (lf 860233) (lf 860233)) (node (lf 66528037642343) (lf 7231790287708884205582) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9961593105863934074886) (lf 3408215) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 131403384938639) (lf 113260301779022) (lf 131403384938639) (lf 131403384938639)) (node (lf 7584096333) (lf 9298122895628379537484) (lf 7584096333) (lf 7584096333)) (node (lf 16040911055) (lf 6789140490831622602772) (lf 16040911055) (lf 16040911055))) (node (node (lf 711652314142883974) (lf 3539325) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638441930803) (lf 116559910174766) (lf 34638441930803) (lf 34638441930803)) (node (lf 122610110881991) (lf 972854491970469900) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783959) (lf 1153025968278323222) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013838499) (lf 963872583764852794) (lf 12013838499) (lf 12013838499)) (node (lf 69823216672815) (lf 14362001462) (lf 69823216672815) (lf 69823216672815)) (node (lf 1826911) (lf 6789041407241773760524) (lf 1826911) (lf 1826911)) (node (lf 9445881521099733975230) (lf 1153024869437767712) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 335889) (lf 3309873) (lf 1153029269363392572) (lf 335889)) (node (lf 12550758539) (lf 7516979207) (lf 12550758539) (lf 12550758539)) (node (lf 13758980291) (lf 138552290541646) (lf 13758980291) (lf 13758980291)) (node (lf 909421) (lf 6789122473134578204686) (lf 909421) (lf 909421))) (node (node (lf 1140973581) (lf 3375457) (lf 1140973581) (lf 1140973581)) (node (lf 97318524526761) (lf 1144034162723766362) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430150867) (lf 963883576398102606) (lf 14430150867) (lf 14430150867)) (node (lf 974931) (lf 1153022669609173012) (lf 974931) (lf 974931))) (node (node (lf 50031738707987) (lf 112160790323276) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524279136297) (lf 9298086850338686091310) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798001593970114710) (lf 138001326243866) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283577) (lf 140748226035738) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12148056227) (lf 14630821978) (lf 12148056227) (lf 12148056227)) (node (lf 13624713411) (lf 1035941170838618166) (lf 13624713411) (lf 13624713411)) (node (lf 122610245034143) (lf 5903633720499123699724) (lf 122610245034143) (lf 122610245034143)) (node (lf 3416479) (lf 6789194542823244169252) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646745) (lf 3506491) (lf 1153049061244076102) (lf 1646745)) (node (lf 97318390243469) (lf 11544018988) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 139652339056726) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056431) (lf 8191147080333092323342) (lf 2056431) (lf 2056431))) (node (node (lf 792721505079378060) (lf 3359083) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 12148170899) (lf 11543511084) (lf 12148170899) (lf 12148170899)) (node (lf 12544182333624451366932) (lf 9150548947436481200212) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1126035163149123762) (lf 720658405899059222) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 103364831641740) (lf 94565516541959) (lf 103364831641740) (lf 103364831641740)) (node (lf 94905178124558541550665770) (lf 837768494254080052) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136903762043093) (lf 140749300523056) (lf 136903762043093) (lf 136903762043093)) (node (lf 1007707) (lf 140750642249754) (lf 1007707) (lf 1007707))) (node (node (lf 88859811084653856798556166) (lf 16912523388) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758963909) (lf 139646433230902) (lf 13758963909) (lf 13758963909)) (node (lf 811075) (lf 8191093036038052151308) (lf 811075) (lf 811075)) (node (lf 3162383) (lf 6936768496512700645414) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p41176 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47361cd839d16f91fb63f68064a387068c8e1881a9a3b231c406c931101934568e087e890bf20bc0d4480790be236c4034d0b820604da672cdb50f0a342c66fccdf0b82170c2e28ce499bf337c67985cd1a39337e2e785d119bd342e3c387851a2a34a4673cce70ba6342a68ac7870f0a3374675cd150b8e33aa66ec5c90b9633723fac14f027d05a60b487f4a397251c434c92910d1246649489190dd1218649b88609193248446451c990561ffe49787fea38f068c8e2c8c92387248441751bba37630628e0c9310fe946fe0ac91bd81fa020a8ddc3bb179546e63fa8931103146de45a8500a36b20ec3f451b390f2219a3f6c7ed023e2424408510f8af6019488788caa3631fac49088ae907b248441e51af82b6020a8d6d08d0e12198c3c651ab89ce0f9421150978752425a8d4c3030602453a8afc7850d8a457a440c881111623628d3c7850e7a1af43de51a58f020eec47251a381fa06ba460c929118122a647388a8a343222c44048ef922623ba88fc563210125063c083bb223d1e964a088770efa1e94370837ea33f23842fd519da17624ca8cdc4d70b82167a8ccc08105d5465e49b88e0a32b1cac35887a2a327103430f51918896020a8c7c1631056208e4978822a31b20c48c5d10f00c946264178871924221c28c3c2390cb921d646d8874a30b135c29a47e58d561f928c1c6ab0f4524164828674a3031cfc3dd51518f121bf4180830322a216a28bfc70917491f7e3ef8934a2771dfc22a8695227545f612c868aa28f1e2412c83c50d8a1f0c37b839291a3034c25547e58efe23443f29146a2f71e2412c83c50d8a0e2c37b87c2919f094c1d480b305251f9646787a30fca1b4c499878ca2f3250c46751478efe168c2d0866b228d1ea63be87a891cb1cbc3d348d18ef625044a287e50fbe24cc46891788fc31f84472487380ca21cc1b351798b46168433186d70f1945de1d482e4a2c3158c29a458f8d2e45843d1458b8b1601fc2c7517589c6139401842e78f120f1c3e142e585ce01e417251738f1245122aec789078e0e4a102c2050599155e2ae86f50aad45c635c877d0e5e0efc3d2516f88d21194018516d8efa1e348b5c85522d31df439586b10f4918962fe8624a2cf1afc21091658e8218ea8b1c45d227d458642a8792a2bf0f143de515d846608b430948ff8fca23fc33a49018cea0a8c480893710a1235e3f088d6a2b71a548acc5d10efa455c3c689330fca233c4a090aca2af174422b86b70efa1b4c36b87a3216e167a8aac93711a1454e236915188d600c28a7c46308be00c28a6c7a3216f42dc468514b87561a8c1475149a256251a8a3c6df0f45451627385db0b51450e39685d30f45229648988a4a2831b44485c935126e2432427c693224e1b444278943121544fe35290faa27b11543be913b928a1f7c46889410fca24cc3c686d70b3d44e635591378efa1e9289ac7170d36184a899c1c3042944c6069825907860b22897c259059144b634f90fa90ab445c4a047e38fc62152895c92911d944a612482a2a24f091416882a286e30dc433a512581f60ba2891c67511aa244c482512181660a5288fc2f306fd447612482f307051e8e3be87a2a237056c1bb5119919e445e4a1893290a7244c4295115841a1b041085113821a04c2888c053041a1b04868436586ca0194439c873221f24243f6433d87ba1092199c3330de20cf2886c053045e0abc106510b901a05a6498882c82cf05a40058166a213039c0d0504b8222043c37f405d80be0174044809c9dc3000c00281629db70bec1c5430d8dee1bf42aa430986120c2c186904a86133b841848edaa20f14e42a086fe9f9f10f42188fcea20b44147d1822b1f61441611382291f713f5621e843f1fa9440e01f815301054406317844721cd18c6318868aa1ff1c7419b50fd887e10dc7e54497892e422287dc78904a61a2a87cc15b089a43c287bc6bf21eb117434550f3843608a47cf50e780a6439a878c0530462020a877c3cb0d8a0f3a876c22706c543ae12786a508c21a2a874c07b00f2019c873c211005e109a872c055088e020a871c6cf1fb943867c787b51f25437e7d787b51f6543763c2873d0dfd436e197871106dd43661ba836d0e2a0cea86bc32906d943561ba807f0cb920ee498883aa19b014c86650d1845a4342869c157035d434602981bb0421433e0298231219b084400d8082a197014c1178212913324bc44c47958fca24cc3ca50c98f061a6c38b879ea18f431c3ca89330fca21dc48a837f0ce21ba2863c6610cca4316374837f21872464494887aa18301dc2c650bf899e158c29850bd8d8e12ba849c4e70f0e424c2d4846b084942ee4a18876a1731df4179872f0706427c3d250b78fbe2512277c4ef0b5142d620d8030a1670bec19d50b183320acc0cb50af9036248440150ad8efa1adc22b87a30dbe167a855c787212542a6224876ea14f422c46f50a58f0e139c2eb84670b51428e2018618a1431c2c34b839d0f1d427e4a28879926e21e284ec2f106fd426e225865ca1331df446788d10fca1f7c49989450f1a197c3d1509784a60e3a84ac35d0e9522ae3ff892f1155424e23384e70b51424633a894506e324dc480436f86e201f41b7508f8e061a543c7508d8efe13442cf508b92862502277c4ed09de00c2844c3e30855421e03b807d05d5) (q (ReplayFast.packedGroup 6 0xe2a201c69d0805476e8ed90b8a4ab079c19a52539e7e14a48365251a2321e3a927c6970f1d4936115821d1251492e8aa87df212549263ea8800a48f04e440b87dca48b1c6c30852438e2e1842920c6c5247f1cdc3dd523d88aa244a91dc6c5230148e634a878ca46f1a7438d84038806184291ac70324671a549149231a2321e32917c6a10f3d48b63619180a45715ac840522989ae489622a859ea41b115c2cf51db89fa475645c88d2a37b1c142b78746a35b155c2aa84eb027d466e2b58746a32708f432e513d8e6e449e36187baa2432304298511d848a2412253c681094d445e1ee8426a1af1f4c3ee50c78ace1d1a85cc455211923b601a88eca15b1dec863509d809e48922c7c77b0b1d424e3bd91ac909f0b4442744ef8f0e13ba685c7312325250e347913c926f015484949318ba242b2497c3bb217124a62fe920c924f1e248ed49218f02427248fc0491a1524762fe91d4923708ec8de49158efa445a489c77f233524460a6836c92131abc89349078d4a4482102c257040923e61dc911c91cb1df447248f7846e435a311c5fd0c45047601b811c8c3f17f430f41d78072075a0e9c03903a5075601c81d483a300e40e843f180760fc21f7c03b07dd0fce01d83f2814300d4050409d806a027204fc035013d028e01a80a28273012409c4137809204da09ac049026902e602380b8817b011c05e40bb808e02ea060c047018102fe02380be83ff012c0ff4201809608020fec04b03f9048e01b812287eb00ec1fa41d980720762101c04b0405048601b8120823f00dc08f4411809a1042209c04d0825103e026840e882b013420a47a78efa1e9a310c5fd0c41212e49b884a916f24dc45b47f192861fc2474c94311d122f64a188bc90cb250c43247d992121f62449c909112520fe484883e8ff324243fc48e7921223e242ec90910b92016484880491632424458489f9212227a3ebc9210fad227649088f691232484448481b9242206a407c921101d222e490889c90db222c43648c391ce230a45dc8e711752416489890491fb244c48848dd9252249a431c92910c522e649488b89113222446e48979112225a47dc88911f9233644488cc9167222445948a39112228a46dc8db11f5221646d8884908f236c423484191b621023eac9310fa9223e498888e910724c44414825926220923e9c92f0fa5221e4978886908724bc42146e9923e1ba2481c91d0dd120de48d86e88fe324543744675920e19d23f7c9030ce906e641b81b880cb1fc403247e98fde01923f3c7e900c91f763f38064802b1f7400a47d98fb200523edc7db00291f5e3eb80148fab1f5400a5227929a1eaa1bfc78106fd0e0e3c0838287031e041c0478d8ef61e323c9c77b0f25423e3bd908e8f571df43d545a38efe168a2cfc77f0b3d16863bf85a08b4b1dfc2d2520b80aa482a904c04f24111fd602887f4919f1a9446751ab80aa46aa84bc789212d46063c29180a267014c8995111845a444288ac0532229444e01f9112867b015419e514b84a6452a898c6c72261450e35b9142a28b1e1c8a24edb8f123b6a24bc055092d44061199100841b014c106420f80a6083a108c053042108560298214884f0154213442b80aa10aa212c0550849108e02a842288530154214508980aa42223dfc7850f7d1ef63c287bc8f831e143e047bb8f0a1eea3e1c7850f85084e029821287271e241c945a98f0e16a206cc04f01b105060288140828701440a1414780a2051a0a2c0510289036e02780da81ab013c06a40d7809e035a05ac03d016904c601f8130827f014409f41e9808207a2202c04308090e2e3c4838a871b1e241c6438f8f120e3a1c8c789072142863bd90a08f3f1e0c3cf52058ef64812697c77b1a5d380613582671c011f4e3e98014a44b035404a9223812e1a2a910c065023a20343f4521fa00a40941a48f30a43b1b3c80d521ba09241143a29024a43332845a682d1160d485e21383e50dfd485612f825d0dfe484e27484eb006148467df85f920c5483e7ff901d06923caa906c6b10c41482e1f18424a413025c06b5207809e014c16352058efe1e0461952038e22184c3b8823723f534be3bf877d1a5d47fe8ff80550aad3a3e747829d202542a638890a90c21480639d87130afe1dca8ffc73b0aae15641f284248ef3137c28e47778eee1bac3bc51fd829e05343b951fb8ede1dc48fcc15b06d947de389850b0dfd47d622e84aaa3e716142ab47958ef61e528cbc5fd0d6a1ccc8f94935a32e24d28f9c1fb0c411e963bd87a48f1f1dec3c751f184a60a428f7c73722bd2136489884ca3db3fb47728313209d47ae22b908ca3d30e94859c03f00821c5485951e79046058a3c8c77b0f214276124909ca3cb09d4345511789ae173c2d047a58f1e445c3d248778b9e1e8a3cac79510ed478e18286fea3c31e0412483b906fd477e01f804105f60e9419d51dd90a621f2861d0c30dd1345668a8064a3b70ab4159839291db019468a80a2914f23b449488a6a3b315fc2aa4d719b0235c41348d408b1f17142c751d78f0a1e2415983d0a3ab1ac430f47eb92421fac03248359166068c4448834a36346c403251b580ca46d40e851d3905644228e8c14d010547160d391c50af1473e4628817925e205a8dec1572379245e49b89170dd128962948a24a39b4734579839915d9) (ReplayFast.packedGroup 6 0xf243e053f78d4a4c7a9fac89710294fce0ac8592a7e305bc76c50858d9e42129f7c23505294e9634793a4a7db17dc82353eb886a1faa9f4c08105d14f9e33d8689051d49be0a4926ea7cb088c01c804923154f8e0818529027114562c9858d0e261ce437f45098a12145437f53e18206047c7e080baa7bf143c20253dd890a10129edc8ef106d4f3617f8372a72b210c0ff4fc581e64e527e0c80f10053ac69e68eb1086e3f147e053d98206047a9ebc1031f694f56304904aa7a708b410653d180c2018c0e8884110261fec08e800b01394ee6030800d00224ee29e7c54702854f3621f8fc6a7971db432e53c98a3e16327e2c43d0a1e3f129dac76d06e53ac621e8fc51d6210b49da8594a77302749a2811e9f87041408f4eb19d6210f47e24fb5923e3e6640c8f8d901a047a788c00b013d3ac621f8fc7086e3f042188fc327723ac49e2858a9d634ee421b8fc108623f0c88b843f1f8e18bc7cc814f1e220554758810302b63ed403184f30c163e3418981b3024207549e3c84110254f163289116a763021c9d853c3a38220029e0c69f0d1609ec30953bf823a4d6409b53b9a77e161403e842d086210fc7e193b91f8d4efe21b8fc10a3e053c78881551d62040c0ad8fb500c610b4218843f1f863f1c19e862f0c163e647c6834903660c4c09c81d51082207a9dec06900e201f4127825b03d24eee17f8030a773108432e40bd810e02f29dbc06100c609ac16d53b181764ec440053b58ece3f229d9c10702ca04dc40d8826a763470404f53af811e03cc06b53ad8dba1b949d5d1372753427c1bf53a788ce177c2d450b5a4264dcc2aa813d21694e968a0878ca6af45bc9ab53a383164e8607e90d2a73f4df40838803103604da9cec1b303a9464602191909a9b00dc01d8d4ca7371e243c19399a39a2e4c9cbcb07072e30629cac08f01694e4e1e680d3079d4e4646e8748a71f173c95d538d89e21bfa9c5c7270ad6170429853898e3e45d428e53878cbe44da861d0c312414e162e09042a7071fc4491538185e642b29bfc10702694df604580baa6f703bc0728e5ca06f10f421b9036a6f300dc01d80391d81475e07b82b323ae4272327c7e911b6193a9bbc65f0f194dd60a68374a6e7484c2ac537180ee0dd29b7c2490549445e2219116a6db23744a3536b836607429b4c0f705c54b063c4825925814d9e34b8792a6c7094c9b19340a6cb094c1c753638de20e429b0c4cf0a014d7e0a58144a6bb03d406d535b823a4d664068818a6af1afc34553558b6a32129a9c2ef25e14d46112918aa61f0f14987534f8e061e429a6c7010f214d2e384924ea6930e341c786f70d061ef29a3c09d268b1fe4408534380ee0ba29a0c6a307561e7a99fc6950f254cf636f866b0b3d4cee12c8392a673094c1d4838aa66f252c49e87a90f4e197c369878c984330942598c20a66b1a0c1c9533387961ef2998c6a30f3d4cbe38f86fea65b1cbc5e3532b8d7e1d0421086348dc31b843d5532987322482993c6b90f514c963848790a64716e463553218e4a246298fc24f0d154c7607380a296271a54589531b89a2168298cc6c5078a1f0a98bc1e706754c561d292eea6270bec90a8edaa5a304bc96853118dae48e2987c25922be1bdc1c9485b90b621c41b352558e3a4952986c78d10aa1e9a985d21507214c263a086fea55f117435f92aea60f1a74982c71d0c214c0e3889296a60319bc2cf52ff8e6e1efa97ec6970f194bee385870917452dd635c8b749a6b1cbc3948d34a5f3079c19952f78ace14d297ac69524a14bce0f3861296271a5c58952f18bfa1ccc48c52ef85f60e3288ec6bb22394bb638f812f0a394bae12f838ea5d318f431b52e789061a2a972c80f02394b8e3f88932a5c303bc8c6d18d03414b7e3f58802a2c3133c8b052dd8e0648e296dc68905254b660a78144a5af03e424452d58462084a969c07b035d4b4638f8336a59f055c1ba52cd85f60cda933c3a924cd0a1e143868aa597052c09f52c9901a1f9a963c1e7258b1a7c30c52c380ee1652960c6c70d15429e39685630f4e429c2fd52bf84a60e2a95ec2fb0dfd24d638485630f2224d42fd51b19172237448c850106161d2a264d1b109914aee391870321314ae64a287df0f194ade12e92b584be45d2959c1db051d4ac6268929ca52f1ce494b52af88421292956c7090e5a158c95185fa8807194420152ab8dfe4aa61f08404a54f1cf435e87baa13342642cf86630cd61e3442a87a2a54b1c3448c529d8e12492c84c859f128a4a72951c8e111be1f7c84592a18f1a197c3d1529fa116167c94ec66b0f454a6e3b786350ac2101c29852998c7a101c31a52978ca24a3e31a86390cee1b048ae928f04194a5642a878ea5271b0431a5291837e07a245dc8bb12794a3e0dd8612a51b0f74211528b9186240a944c6bd0e7a11142268634a50f096c06182c8a50b04fc2ad528384660832940c15306d949fe27c8efaa4fb45542cf527b8e1248e293cc3ef112e019293bcd0b0e8e49d64748922a153196485443ff8d3a0ffc3085273922e2512938c2590599490e34d9242a4df043409f526d8fbe2492935c14d027d49a60ad8594a4cf094c1c852658ac6467e925919ea4c70e941c852618e0615bc92589250e95497e843925d84760db292dc2c90596095c10852598a622304469525784b2))) (q (ReplayFast.packedGroup 6 0xb40a149a1809639cc1188e8904663a6c03e89530c1e13cc2b087450eee2684189830f1c8e3a2c086816d294a399a4a9c60f009639cc0268e930266351c38f94b912a6153c2a394b31d2e0bb40e182fb13f2084410a8233046248ec74d8e890e8a26cc4e28a7d14de1cbc1dd8357239645a24fcc04d1d26254c0258e730a8e3a5c2a78e99297218bc21092a71d3627e41188e890e8a28dc53e85cb14c927e60268e93009639cc3178e9b0c1e254c38f85471d2e52e48e28e6721d252c24a9c04b1ce6013474989f912a605340a790e71d123a5c31787451d35254e528860f0e3e012c739804d1d26351c4a949f9a97227e2a5ec60f09e6016c0a5814f1cce3a5c2fc857aa9732944307871f060e13cc0258e73009a3a4c0028d470e8652e47238121102a2334a5d910112a605340a78776a977183c279804d1d26016c28f85470aee3a5aa5cc10d0292050c38f94b306464802528ca51009a3a4c222844300fe183c38f851d295f137c272814294a304bc3074a45829e151c44ec4450b21183e44e804d1d2629142a38e97295e391c5288e910e221c74303860f1d352946a578e47009a3a4c52285471d2e153c74c851f09f217cc52854af913a1c748894a518012016c2ba83f31126232a522d4af1d2e0134749804b1ce6440474d94b90286053474487770e8a2914528856314c952e644e810d1c8e1c4438e860f913a012c73994211d121d1452289a109f20c4c748860f1cd552be0268e93113a053c22287110b2122760258e73009a3a4c6a3889d029e151c2228953828600b4a1d8633084d22760258e73113a08c411987771d1252bc74b489d9a8e0134749804b1ce62274733814b12a63a248748143005650eca5bc633042143a60258e73029601347498d472966070c10894a706e9254e44e8e6702963a5c0258e73009a3a4c6a3895321d2153c74c85f313cd43a60a190e90c6650eaa5ac4670955254e44e8e670296254aa57d4af1d35254e0258e73009a3a4c6a38953042200ac0e194b30285254e74b804b1ce6013474980511a8e18bc31994a71d3650ec3a2814312a6106404154b38a9a154c37f489d9d2e012c739804d1d26351c44e854d0aa61bfc0e191c5042208cc1188e9b0ede52c674494af8e8a27e28e2c04d1d26351c2a9854d0dfe147c74b85f9009639cc00280570c5e529c74d91c50e8a3a24a1083070646391ca56c1a7105a203408e51c580ae016c8e2489d9d2e012c739804d1d2652b430d862f0c66529c74d8d470bf2012c739805700b60164a578e890e8a069c417889d0c9552be0a6942102860bfc08a86fea95b012c739804d1d26445c86891010c2d439e03f807d21cd52ae1188210a95304340a48142a94f18bc319876ea94b0134749805700b6050c28f854f0a8e068474c8e97105e17d44648574a227052488954a3837607a29c5c4d727150e2e180825d07154a0e31d92830c69528630c82390c212d4625f84b916a1527e34e83fb0c31527635282948ebf1d543af86fea9370144027819ca9334544a4a5497a9260e42a4ad4930725454637e9150a9271a2412e825f09dd4a7626885d1253952463979136a6831c3c9a0548f8e824cbe26f932ea91b248c3a552f58e5a135c84c5229a5ea48a2a45d2950f45522626b94849a1717f4685548786ba415aa42c78d2907446490654818d8617a4173547f8e4e15ac936c78d24da1d1aa3ec421265651cc2af863b0fea08cca3dc02b041951e62ec87c2a4ef1ab42fe863f24ed51de0a68144a8eb17f431f874924ea342a474c8e9126545462d4846d22a151ce21087410aa921de3968876a8e31fac42f546f8d3e0a4aa36d1730d120e4a93fd07724fe42029ddc25104aa4eeaa35d1a1129a44daa34c4612289428e38d90a2a8cf08d4171485981d20b6c04e91c110b1519689b866d06fd13d643188dd12320c6427a874aa8c71d2446e890ea6db1d0431a4837920a20da955d36d226d47fe954840507ba155247bc73b0ede194432c8773047e44f48ff91fd122223dc18f92ab0c31518617787f0a8bf4834a2ec8d7127a1e4aa2dc24706fd4ad637e942d256a0e42a2cc6f70669515e305851ca8ab079c34f828ea7234e444a35453a11644daa28c6ab0b8a250c3d1544f85fe049419b544d8e160e643c752f38d3e4bca989c7892625512e384878ca893465c0fd944791e621b41ab544582260454a21c7610eae1bfaa20c0e10341074618981d0a87f05343b2875b287b050ca1dc11502261bfa9fbc45d0d8e4fdaa1cc40f286f228c4045435a83e1f72a19c4f92863040c090542f8cee1a042444481890e1204345483581de20d4263542d860209741c8542b823a50a61b1942790ea204aa12c69f0c25508e0738035024620443fc918b0006027aa10c14d04620dca424c61d03fe10544518848a1eb101434e90f4a83f205c09a51658b16165403e91650cb9507601a80eb0fb9506e31384a1084950663158545084d505e07380350092040c3f6541582ae03d48c85413a38e15d2a08c32d02614f2e22693caa81f1c7430c540d91462082256c4f907b20fba253c4a709593d1e02680491e8d502e35e87c2a72b17e48404839a72a20e2a04c3ef280f225c3fe54058cba500e03e8592a80341042498e82a7ff01dc2c9534380fa4d0a9fed3f5023d4fee2238428a3eb1b0c8fa53f98d8a) (q (ReplayFast.packedGroup 6 0x4ef6add95b5205a085c012801f003200ac0168d7b2b6e484cacc95bd1ffe0844106862f0e8240c437f8225279a0bfc7f081e92b4a4ef434f84052b7f0a4c23f8630ab7b56d481695b70a3e018c02f821f043240c47f0860b205213e42fc9412ab33085c22384192b3156deac98f2b00be085c2fc81a9105620b440b880d2b6e01fc221837320520c1ca1955bb8e3a0dbaadbd5931e560404adb902f2b73149c09b55b7805a108c24595931e56017c10b81010056541c73b85f9026a069c41587ff017e0a640f8820d1ffd56d610b95b382b60dd2ad8c15b2aad56be03183d9081e12cc1f755ad890a55f470455ab888e109aad4c15b2b4f11342c955a5938a07a2ad1c76b206556760ad876d089a1642979d2f30341564e10b959d203a0534ac9836cab431c44a1d559d842e00ac6bd821d044608ac7ff8fe1206208443169590ab37559408e5593829a564c08a82171af656747ff82192b363f82acec14d2b3a40c4ac9810d0226085c6bd862d2b224362ab8d5711ced567e9728802ab3b564c08a82171af608941158fe1203a0534acdc32f0e720dd2ac9c2170056564caccd031043e563aac9cd7b2b26565e38e943aab2b17e4a7b5593821a044c10b86eb066e05343ac8374ab231824a1d558f84223ffaac6c02d2b12040408f880d105a017cac5c5f90351562627984f9080a40a2ac3c3dd08861012ac2d0cf0b19560e224858cab0303ac23c809eaaff06140a2557d8112027aabbc73f0bc65492456c8af115a222c8e095532ad310c420751c3a38604da867d0cf1eda55dc79581072ad255f406e80f501f239dc704808b2afe027c9d887f309161244411902f02ca165c2f6557f88f2143c814557da19e55a4ab7c159035d4f8643a881ea19f55dc7958f6d2ad206b49f0902f0312062c73b9027011655bc1a3834f203a3ffc11890cf0b0e4b3a867d027068e40741a78fff0462041c0ac84f327e61c4c86781630eda1d6c3b590f1104e00fc8fd880f1d9a0c1c090556f9eda55dc795810709e655bc7cccf9929b1433e8138347069e0eec80e8fff0ed643c486791a7140d4f86ab481ad1eda55dc795810702b213cc0b781731d9a3824044811f1016205c41194d9123e059429685c10b9a40ac222957d204e061c9f08e76aafb0d1c1a7901d1ffe27948785577aad255dcabdc1731c1155e6118836caaef55a428790292aee06140c0902f1cee037c23c8491276155de0ac8144aaeb11240415573810e037c05d53e181be4f82ab8c2bd204d55be2898eccaadb50ec0a055699f4a03bc2898ecd09e655a4ab58f2b2acf040cab3556b829e050aab4cfa501de144c76684f30202559e08f9565901a558e41681a0aac31114211555f820653daaaec52d081d556e11c90e4aab31b0c3e05557847e0ddaaaac80f0245554e007809eaaa3087410c901d065a3f829f5c04d27d5553e00c801f010555360df8304802f005c00e8082865f0cbc19086feaa9710c424684c6a84f509c091554980924632aa3d43b2a31551648b88eb0c49550e24293deaa831cec39c8426aa7f01341ec9278aa7b04c419183310dfd54ee1ee9117084654e635f863681230244049868aaa6f124405d5535854202e2a51c22d294554ce41781a0aa63123c05d47ed806e1fb2a97c037087a1fb2a96c3d90c3a1042a95c28305c954a604384790141549e01e80f90105549636187c2a6330f24106522d8bc64c62250c5e32459126624c84a10d15548e15682b70d1554862948136aa3f0414189811caa3b00bc20e820ea9af0874a6b551b888e18bc9055519829e150c0a055178fd221d41b15515807201242209350aa27041ca88d1c30269347608f8d1d0ae9543e2a581150281482624d9208aa1b1e643e5550b84460d1c1b15509885210ac03d802901b1541e24f8422a18301ec860550582b24b4e96993f2aa07083ca80c02701a953fe10c939ca9fb137c2bf87130a3953ee44f918b0002103aa7cc095055a0362a7bc1a32216047aa7ac443093e4a32a79c2b1041e53c601380d8a9df022c05c54ed8076462aa75c52929d303849cf54e7956a2a5c1dd8a88a9cb3044a71c3bb1785538607787e6a9bf226420854dd88f203ac05154db86220472a6cc1030269535e1a28362a9ab0c549b554d39022047aa68c0f3011e0352a67c041007a0a52a66c0e72997022404e54c982aa144c2ca54c783120b328dac1b32369531607b94c385660ba2a60c08f01b152fe0ad84450b2952f603c807706ed52ee03f808106ed52e629394b1826e473c2ba54a581be462aa10c0e7011202749e7c16903454bcea0f882aa477224c40e51cb819212aa8e2c5c121d3135c2d050e791b61fa2673d1c1013929f63d08cdf19cd29be11f836c94cb1aac391913694a31c74979460f8092183c72949a18cee19f4164495388660f6427c84130aee227c465460f9a8e01340258e931ce6268431786330c1e254c3b787710a8e50fa4a9cd47009639cc0268e93134218cc307943b12a626cc74b495392a6012c73994211d12351c0268e93134218cc307943b0c5e3a6c30d805b00b21d1432588e7119652eca5e8142946f070c18249f9a946271634f86109343012c739804d1d26351c4d082110056070c30794b321ce050a307c71b0c1d26ce0a793ce9343012c73990d11cd60134749808100fa268474b8547084e) (ReplayFast.packedGroup 6 0x147c09b495382b2165214bc4f92b121214814428d851a19f414b41399d9a04e479589531f4a3e340a58d7b09e6182c81484f9205a5114a19c44d0b293e3676693bd12a63e947c680b1020250ca9dec02b2ae1254e9de8952aae30134025902b296e3ffa9dec1391e563b340779551205a053c22693bcaaa303bc08084f92b294ef676681391e563e3405881011af651149de84f30fda164c026854720554ef609c8f2b1af651142c885492b214e26a2285949f1b04e47958113022a00b46bd842d1f1a40ac3059029087240b40a785158a8e145421341398c1640a421b81392056111c7668049006e02c4016938928324ef403b80dd0fba205c9ea8025003e00640158d7b0eda56a4909832f06e54ef60248037016200648729457103a4ef48c5545782b64f560808133026e04d428f9101241d4e2609c902b0c1640a47668049026602c40808019205a13e49c493d521ca0574a19c7ed02e64f8e0758e08a7ab13e402480b1020203743f65389809202c408087ed003203748728157252d491e012801f003200ac9c441399d9a3e3409c902d12a604041ec84f907e6223440b952082733e3409c8ecd089a182c8149247279b04cc00f801900560374041815b02b240749078fa5068e08340709570a48f0f640248133006e02c401587dd00ca226444b83f309e6491c9e682112aa6483a9e6c44d0c361944209851f0b21491e099815b203a483c1a38211041a409c30d82bd0822123c73b4f8d885e254a09ccecd009200dc0588f8d205a1134305902907b2491c80e8139279a019444b83f309e6162c3a18364a79b007c00c93cc8273113402480b10202007c00c851f027220748c593cd81ba020c9dec159252f03bc7d25247889a0124058810102b61db4aa795a901ba147c923523b8a3e162a867d40d08253e367c689538c1640a2058c0b1203a08ac81882231fc208747ff8217005635ec4a9943327a9254e058901d043a3ffc10b802b12a60842857d0af02693e3627c83d927c648ec1f94953816240741118fe1045640c430590291d9a08747ff95931e56186c317902b1f1a40b49de852906c2254a7c6c0b1203a088c7f0822b20623e343059029043a3ffc317902b07b2194430d858b2b263cac03181010a3e104c4518821026d3e360158ecd0162407410e8fff042e0844058901d04463f8411590310c1640a4279821d1ffe018c317902b07b20fcc7b68629912e20547e143318c521972058c2171f1a0db405881531d9902c61989031044a3f8401582171f1a02c491b871b2b4a1004867836d02ae3e94ac6902ca19f085c7c6815b2b460dca7c6c21700560cc4818821f1ffe08441128fe1003e006401280b122ea13cc0808d7b060e0bfc094832f291e3b3431981212056202c7c690cf20593e3640b95931e560404a904331803e00640158025016245d410b802d1af6049c76683312056111ca5b8fff04323f847c6871f065e5064a2b4f8da76a1824a2b4331ab263cac10b8331060e4ed48168529042e4ed481680b109e6018c080836f0aef1d0c23fc5771f1a231a198c119016213ccac98f2b042e0404090880b102e0cc4814847f2a4240b223fc15b0eda181c9da93cd0c160cea198c101016213cc09088111126018c1ec83f28163564c7958217016240ac23f830705fe4a5c1988ecd2aa20cec3059029277a40b40ad95538eda0dd2aa8c71d08fd0cc694b847f05fe085c0158d7b02220cc4aa886ff1ffe50ce3168210a77b14a4031943309f2202c40888151132224c46695af0ae94a5e01580b1277a085c818821f1ffe08443a087390c3611fcac982251fc20cb4766902b1e564a5c81495532b6640b2aa9c52912a613e43238cfca52f40c401580b1277a085c10f8fff04221ce41ba802b0162085c818821f1ffe084430d847f2b2608947f0832d1d9a0c1c8158f2b00c6017c080802d00fe056c202902d08e214a42428e09023a202c40888990ff2554c209447f8162085c015802d1af65664acf9031044a087c7f08fff03d25694108820d222a1a7c94b824f06e60a4c345807f08fe1012acfd599016240acac98f2b00c6085c0158d7b276a40b4294959f04223ffc10c8fe10c1640a41ec95b71d9a13e41f9888d1132205c20981f527c556de0a9904b0eb20dcaacfd29706dd4ed60ad93b4ab3302c401586eb277a1d8c1b753bd842e40c410f8fff21b7084488a863481634ef438893bd042e00acacc9031043e3ffc1088739041a08947f090db1af6412cacf81e92b4a1a7c12784432b0e0a4c058954eab3f3b349de821700565664818821f1ffe084439c820d044a3f8486d87431af60c1c19784eb1eda567cad1902cab3f0a64ac98f2b00c6017cacf807b088640a427c9433101620543ff88cd0af617e42f98fa5205e06bc0c494ef1ced567e02f8217020200b4aa784230916032c73b959f26f956669de8743042e00ac6bd8759088e1d8c3b694b7209640b47ff8ecd04323f84305902909f21944816959300c6017c012801f003200ac0168425084e122c28f92130ab215dc24f88c51cee1ffcacc50dba77a436cadac769206552de3178210a1b74ef41b58217005635ec8188225043e3f847ff90db03d25694108820d0d3e093cadf9586a77b085cadd94b71d9a4b3c9de8fa4ab334df47b654b7842e00ac6bd815320960dccaa894b71ffd)))) (q (q (ReplayFast.packedGroup 6 0x44604580e1273e4ecc2e191c2821f122c21140018a2a3e9409c810d1e56044408780b1020200b407794192aa2382496f803b2052000407993cd205a17e48e1851f2ae14f3600f801902aa55d2000d2df000255ec818802d0272043c08894190a2a3e940778f6d005639dcad4902b2b46123c401888b279a1042ad4d2df007640a409c802d088656a40938404ab534b7c01d9029016204e40868f2b0a2a3e94016810f02225064aa884851c114b7e0168139021e0444a0c85151f4a03bc0868f2b1eda012405881010fba462c3ff8817106204dc28f95a920564b7c73b937d0916108c222958b20594b7e09c810d1e5614547d28049005a043c088941901de02c43ee95a920565544704801f003203cc96f902d02aa56be2228082a5bf02c409c810d1e5614547d2802d021e0444a0c804925bd56a609c810d1e56040428a8fa51eda205c09b81350ffe2264abd9031016200b408781112832554470480ef003e006401584072a424f34296902d205e0554ad18e7701e6020c224902907b2104424593af0326409c1a3834f203a3ffc88a82110c6a1d6c1ba55a3811654c2abdc02d0272043c08894190a2a3e94077810d1e56012405881011af6568c3ee88172af604dc815851f2a4240b40aa844d2886164aad1c03b007240a43058fe0aaf7111c08080b102723db40868f2b0a2a3e94016810f02225064aa88e0901de007c01587ff102e04d409b851f296e108c907848b22064df40798e76a83310b421f8431206250648155551806a03bcaa454199af610dc21e9029205a181ca0c86fe915f1d6c3b2904a8a2b05bc09cc8af2aa2052c28a902d1d9a55ec27c902902720134023902b1cee110c07a954ea7c711c4abe41399d9a04044578f6d2aa2145481681392062110405893e3006e462c408811d060e1f9c8e0802b02e63824044809d04c607a47f0831312224072abdc8af2aa2052c9f181392062145481684411d9a02c4080801f00321fb408f804d008e000c408902b1cee1fe407a8083088640a4ac0957aaaa34f8c09c90310a2a40b47668fa52b46554481455a38bf20404a7b85f9006e02c4ad1844320564fac42f55a38bf23db40169589052e11c47048089279f4f3c04f559f9f4a06140d753e381de03acabd8fa49f6b13e48148443052e4f8a457c1392062145481684411d9a02c40808f2b009222bc81484f90fda3ed42938529205e40acaccc0ef01d603947d28e091cee563e24f8189275d22be79581392062145481684411d9a22bcac78fa50882012401b80b125bf03bc2fc9470915f012401b80b1020200b428f85270a5240bc815844308464b7c24587eb0fda22bc2b1958908e2131aacad01d0e8a11faac7d58f2af5564e4518064ab23226420a558f827240c47958515205a3b340758049088200dc05887dd102e247a9e6c61b0c3a563a96fd50701ca39da28ac139206210fc28a8fa501de4f3481584450ac23b3401b80b1005a5654211848b2b223cac0a78f6d2a9e564c73b804725be4df2ac8c0ef006e02c40808d791aee01243ee918b0fda205c408811d0e1a564409b8135099e1cd429882ef251556460779590ab2b03bc2a3853f1e5640bcac8c5f72b21564e079817eab230124a3855279062068a9e6c5151f4a03bc9e6550ba066515e3ae875328754f3602680b1027240c421a8ecd006e14548c68fa48a2b04e48188ecd0162007c00c8159087e14547958049279a40aca2b95270106382406e80f5283a39dc3ff848f010e02eaa2bc4491f1b3e3481453d5811256029e6c5151e56012409c9031087e05642b08ecd006e02c4080801f00321114a9380831c12037407a941d23161f9c73b87ff102e208c40891c11eda021c9be8fc3023a027cac0813702ca173438684cf23b514560ac802d1af6045408993cd2056111428a53cd9eda04e4818843f02b23b3401b80b10202007c00c802d009a3e3481484492a4e020c70480dd01124fac9dec7ed0fee13cc04f939d88e210127c6c04d1eda10fc01b80b102e6382468ac08901d63454ac041399f1a4ef409c8fe11d9a00dc0588101003e0064a2b9591205a11349ce80830b260374079851f1cee4f3448f8f2b0a8e3db4815808b08624b7ca9853cd9032203408f84f30b294e7622693bd006e02c4080802b029e056c795901d06260474405881110261ffc40b883f10ea4f54a85902b204e4e74ac993cd041a462c14c82bd1cee02fc204891eab27040480e80b128554e769ce8ffeab233b349de8f8d005a4f7408080b12a5e03bcac6c1731f4955c62938529205e53d481553dd89e64f72a2bcf8d02723f84766802d2ae213cca2b902d27bb13e4814844b27b9515e3a180b10202515aab8c1390e8656d40808ecd023e204c43a8fe1016240749efc31306cd4e262a385929f1b38240758e091f1a040476693bd016254bc7668e091f1a4e2423893bd020202c43f6842d005a40b421b93df20514e26080811f10221fe49c44f8da77a3b3401b80b1005a13cc7c6902d09f240a4225840508e203ac21e87e723824e2604f80891ed93e3627981391fc23b342268d7b1f1a3cac0a793889f1b02c40808f8d0e86515e3b6901d06260474409887506cd3e3622680370202254c7d280e71f1a047418383132b6240727c6c049089a02c4080880b1022205c8c58f8d28ae10c48154f8d8b22) (q (ReplayFast.packedGroup 6 0x6d60818f98822b10dc1ec848d2ab9043e2a781408163552c24688ac80271014ac383df094900066bd8001010201f428a8f2b0026147c058902d2a16164a058c0130a3e1454795810d1d9a00dc7b68001010202c401681b7022a56242b18471052e3824075957d0fee1ff43f588b3009a131c087902a822b004c28a8f2b021a3b34000807d00f202c4080811520560134292902f0fda03bcacf41158a2a3cac0868ecd0162040408a81b51cee011c3f641b5822a00b400080810026147c28a8f2b021a3b3405881012a0e40bc2f9811f0fda205402588cd1ffe15ec1188233203a1d1481841158002004c28f85151e5601f407780e51f4a39dc0c0814480271454795810d1d9a00dc00080b10202004c81581b7022a40c41198239047e06d47ff8fe1203a40b402583130c0e0484408881523162334acc85770ae9181e0008115206208cc7ff804b002640ac0da902d036e1454795810d1d9a00dc7b68081016200b47da93dd2b121f9c704847106974704abe4115802640ac0db85151e56043476680371eda000404080b1020200b41a5902d022a40a43038237045a40747ff8745009611fc7da95890fce11c48e095ac8c0f0454814834b205a004c81581b70a2a3cac0868ecd006e3db40008081016200b47f086071f6a562423884851c1255f43fb880f0fd6547c025901d04623ffa303c34b205a004c81581b70a2a3cac0868ecd006e00040588101023e11fc40888150e8a233480e857504623ffc025918b2b3215de2f9902e822b0d2c81681b70a2a3cac0868ecd020213e430385770229181e28a8f2b069640b40868ecd09f206dc0008101046e565208ac5151e5635ec009902b02260454a59834b205a043476684f900023f843038231203a0ccc3a283130e362e92303c5151e560d2c816810d1d9a13e40db810108fe18f40008241002640ac28a8f2b022a154c6bd8113027a0d2c816810d1d9a13e41f58607265e0dba303c63d0c2a19dc31b8ac90c7e2b1a08ac34b205a1454795810d1d9a13e41f5863d002640ac08a8001010200b4303864d2af61bac28e8cff0e8a407411b86168c9b0d2c81685151e5604347668001046208b480e8fe106661d141898baa8c0f0d2c81681b70a2a3cac0868ecd020215da1a5c01320561454795800100fa02040168d7b0a8e164caa095a0836f00b428a8f2b022a044ca0c41b58a2a3cac0898115000201f40408d7b28864e22009c5151e56044c08a800100fa02046bd8013086610bc21a902d205240c4a2186070b261524a1d40138a2a3cac0868ecd000206d47ff8231203a08b47f083131eda02c4a8f880b1022226441f81b7205e0d2c207801303a90d2e026800100f2009424584931cee4a5c06b41b78a2a3cac0868ecd000206d47ff822d1fc208c480e8f6d2a3e1454795810d1d9a00dc058804d1022462c0778fa5030a56a20dac04d0a2a3cac0868ecd006e000403e80790162040401295851cee4a5c06b80d509160a640db901d036a0d2c7f082392062187420a889b11422264406884711b623143ee811d04060d743268145098a150c2bc902c869706dc80e85151e560434766810106260d2c08e41b5836e407428a8f2b021a3b347b68001036a08e47f0951f000206d411c8fe10a2a3cac0868ecd036e4074189834b902220fca7f41b5a05e06dc80e95851cee000403c8025009a4a5c06b80d50d8e0a6424585151e5601f405890310c3a105444d88a1101a211c1018345028a409c85582bb036a3e9428a8f2b021a3b340008081020200b46bd811f09e643d47c641b7ab0a39dc012800100f2013494b80d50532035c24580b1046e08fc7f09031036621220dac5151e560134ac28e77252e0094000807901aa3db4ad8810d1d9a0a6406b848b016204046bc8d772b6a40c4995861d10922a4420a8adb001a06d40db83450696226c2cc880d104a047408f81630e1a4312adac5151e560134ac28e77252e009400080791eda043476680d7091602c411c8fe12a3e204407794faab631454795800100fa051294bc5151e5604347668037000201f404080b10202063c09e8181205e3e9494b918b0fda20c427981a30bea163481655858a2a3cacad895b501c23e940c2902f09265612adac5151e563db4045804d021a3b3401b80b10fd6200c9be95350926409c0c8902eab6314547958f6d009a04347668037016256a47d280e10fd6200cad155a98002563603e8079035d561602685151e56043476680371eda00040589585082a18748188239047e3f8480e80e523162044a8f55858a2a3cac026810d1d9a00dc058889901ca1f72907c0d701aa122c14c8848a1cf439c32545158a2a147c000808100fa483cac2902caaf7108ca9c8426a41f483c7b65575810e55d2907c5150a4e40bc294902b005a0004040851f084610f4a838e77091656640248133016204049be880310361fac09a80391fc208dc116920ea1471a74851557581be027a96fc69d0c25145696f8ecd0a2a05bc7d2557184f61a2aaa1c3d92ad14e7e2469568a5bf00dc024800101624b7c41f939f231610fc8188233047208fc7ff8fe1203a06cc9e6c31303a94e7e0758e092b1a145628a8f6ca5bf207448f45158092040409b881d103247040008081016200b407791c30bf240b409c90292a86143c70493e3080904e601d84372315) (ReplayFast.packedGroup 6 0x55162069544a4d352ec934560d899e5832b34c40d0a61599e26792f6accb17f4359845712094c862fe9320acc7159cb30d0c72c9f593c27e5643a2a61bfa90ac2f30e12590a38ac73b0e2a0bec90a9262a2a70bf48a9565f8ca24caab2ecbab0dfd596e2679612acb319c4372837eac87133cb2156578c7a0d643ba56558e22570a931c2fb24c5594e21f87eaaca31b1c255564f8c7a0fac308564d84b20f0c1c7564b85f65702b24c7390c69591e37886f70ee959162e691eaac871cd4856564180a6015431d563f8d120a42419c83303a94e063949380ac7b0204107563b8e520bbc27a563983f62422b1bc6a90c7e1c943105635a392068a9e7c08901ce4f3ab19c69d0c214d6e9ad8134ac63041408e54ad820a52b2b17d10b034558b608281628a0700dc01d8502ac5718fc3928748ac531a7430a56278d5a1b42b09c5fd2c25478e016802f23c5589612d82570061588e23388d0ac430464280561f91de342ab0ec7d91039586e27386feac3300bc1fd95c2a18f1c1486355dd8e0a5772b08c7052c21585e36384670d15431e39390c6ac2b421caf648d991b257c286bc0e721ad584e3988918abdf4b1caf7941904a2561c94152e983d64ba2b08c5fd0e4a572a3edc8410fb556c617e95b0ac1f1af439e8636ac1b159c28048d98f02234c46c8919234219c41c144f58e0a13d2b05c449080957bea0c95eeab630944ad856098cf61a2414a55ef8d3e4b1caf79602ac0f095c10581c6ac03503cb008612ac0b0f84b0052f78e4e4bdab01d2c714a258062258404a62f1c7498b41db83b60a52affc3df08dd49d60fd9274a6e301e49b855fd878a09641c755fba92645441c855f987261a0c34487c32bef1bd42d455f5878a4ceaaf9c5fd0e6607ec9dc55f189a211542d255ef87be1a2aaf6c23b06e957ae35786d0abd31944af3c7390c6d5736ae195cd080957961ef8404ab7b0f0cade55e380ca22cc26355e18e22194498195df8c26185c22183dd0d3a1012aeec7270ace1d2a873c43f21cd576e0aa8130abb3015420f8030abaf1a042d455d5829e0502ae9d5870c22111ca5043e787ce13c2ae8d15d0421573e18687f50abd5286a50865d0c215736ae18081089607a430952758e4a1aa431f862124ea1d226c3cd87124a572e3bf84d1122d5726309909b0c31571e1ba8338ab8b03dc17555c38c3252840f448d18d8e2342ae0c25907860e4a93ec87709ae173c93e894490d70d44151885310d551663759458a567094495955bf8c7a1b42adec2591db556ee06484a6ab6f04340a055b58cda44da8a9c6fd05fe454c2d455b183b6071aad6c3cd2b530bec9335391a7222992ad1c4470845518ea3186d0a52b4a5489b559fa89a4674994545b85e20e5ca2d559986ba1ca43a455458bfa55128b2c44d22c942d62f290b4a6171e2498550918efa4242aaec68f2ab9552e347954a816303ac058553f885e54faa9ec1532a7953ee02694faa8bf170ca2f50a78b92429a90ac7892429485e02a9216a8d71cbca35550b8e3a542aa0cc3af28314a5e21b92969f3311047cc4111820e04428e1c10723854f2e11f93caa80b1134a0254498e6651229d6c667275949962e09264a3b713448ed484f8d5e213aac4c2f32b11561635e9584a9231aaca4851b3886646caa9dc0e52b4554c60729530aa6f0394a9b552d887654b2198c233066154a6221953aa9e70394a9454d584325352a0ac0f729e54ec606f93b0a80f08fca0a44ad886612b20e8c22303a106e630081b8a7ff1cf4a0353d381f64ffa923c14f27a502ae23180aa825304a492353b5847e4ed2a5bc233296d48b639f922ca6d708649b5541182a65042a0dc4472835342e3598d0aa6c70eac9b140bd81be02f29bdc0f126f54936395924c96271a3c58944038e22100a494c72b12512476395891c91f31e0447c527781e649da307c0470c1d530607994c0a8171cf4a0552c78e3a4b1a946c443251944460dd9110867b110c19e55958d8e034c166546b877651ac4a05589848e0eec1bf55858e7a4a0a848c5fd212245a2aaed2b929212eae17f8baaa35346a41c8554ba52a5242a85c1e7258e1214a4e54f9a34224fc3c85495835a06ac04154198e3a079c483949f04aa094401882ff024a0cea2d1c5a3216e1eaa9d5c65f0cca4eaaa03c5e7281546be11d91aea7ff08d413f82eaa7bb08d40f453d38a92050a9e8d42d0722096410653b9922e219c1a852dfa5be10129c4c43d01e21f7295ec71b0c2d4a5e075847907ea501c0515277811e4ebc36380d4a3671494246840ea18b020403f820d215f00ac0a150ab80921faa817d30503d140b6040807b05d540ae3888612a05303dc06c94f92445409e031805f0146501c1f84fff84b60afc9114fb58d8e12a27ccc22b0fd53e3601d88910fd600241f748ab9156131a7b6c169221138269dc93d09af74704aba4d79853a53ba15dc2bb0d1520ce420883299ff21744184bab85fa00c25d2c53f0bd92b6e0dd93d2958f0bcc1ab91b306fd2a463c492bc925f1b141e487bc91ff0bf417f916e915b1bbc37a87728db74df408390ae859701ec9ff42c385961a0c16142a58d5e0a9233ac6dd0db619d2424c5fd0d5223fa3fec94d0f511936398856724ed181e37e85a7292915de347944c815702ac12a80988a2b092449742978bc21efa0dbc8231015))) (q (ReplayFast.packedGroup 6 0x4c2b69d15509a2169433795caada31aac35b8ceead9f01440278194acc3159c3829660a51f1844ac3928ea613139c984563b86ba0eec17987230f0251949d6963aad8b564cab456b7848e51aab4fc1fb10f621a41a85301927224cc48c9179260159a639485672bba0d1c29a54618bfa5182b22d43b028d584691c8855228551b63a085db09ce157c2aa8635027650caa30c63f27055156161823324b54c4e0a68142a53b1aacaae5093849e5152481c24707365b348ce837e8c9b424c32685972dc11936481864d2126361e1d690c8920732043a187cf0c9a424c4818d871b430eb41c64d8798ea159c3a184f30b162f0c394870505da0bec5c5836f06ba361caee4903991e19348498bc313d22794382873f074e2e2c1ae8aab27fe59ac6469275168919364818c111786193464a83bb05e61ca4382906f191e29946d0969ea0df1d0c3e7500fa34a251c48c86672d4d240e64085b5212519365e18c1105e619342df940b191a2aac4818c752cd651e45a28c81191e07ecb0896c4920719342df940b191a17f45e182f30f024e0c31f8c8e8c9b2f0c555864d1902240c2f096b727fe2d146468c8f077207ec31f906f201e4a661198212a36f07ecb1b464d89a22aac5e182f3236e469c6469611117e4a643df87c10e7e1b0c326529997861ca42f385e918ea59a462b51b795562f0c1798781191e46dca058c8d0bfa584431f88eb2706465c63a966b168946de5e182f30f021eb42f385e90f6231d494c8c5692071e043a184f30b16240c63a509393d2279498991b70b7e52648db85bf2626324c8498c9517861ca4640929d18ae2aaca3083bf168a0964069838f02ea066aa30d093192a32042688c9326261d0c3e58bc30e521c146d092f7262a0bbc5c551b7a626324c8498c950e861f2c3bd8bc30e5227a44f2870509e64ac46408aab270e181c9d3858b18ea5b6462b84cf0ace46dc8a18daf0a6a251c1a68918a70f176c8a8946ca627324c8498c950e861f2c5e187290e0a304417983bb1b425b649898c8109a24bda989cc93155636843bd85b3214a45147be8c4518ae114434a92390d6e4a5449d837d12094bde3bd89171232251449c9386a127324c5e187050e864c4c63a84cf2126304497b85bf2d76502c55586f7191a17f43bd93392cf22bfc5c590a128c224ca97bd2f719024c4c63a8567099e1d0c279858b19262f0c3948705249622fc49291850a622aacb22873d191a103462b85e92de241aa97bd093182227944f48aab0bc252628dbc8bf0fbe1c14b675093a62631d42678c930ef62f0c39487050e860bcc84985bf2d76502c37b8c8d0bfa4bc48db893902325b343c88aff072a0e6498b8b8aa1274bdc6408bc305e64c4c63a84cf19261dec38296450e7a323497888d31272424ab22c74326262aacb5d85e92da54a66b22929911a54bde5e182f3262631d4267874309e6162c649877b0e0a240c2df940b191a4bc4b68490397860bcc2b384cf0e521c1455585e11b5a41ac48187f11186248c97b96f1868e1d2a989c7430e7e5aec2f38aaa8e331c8c8c143a78e320e9c98956a78efe1e8c4a396a712894e0e38284cf2705598e2679662acc31fc445a89232cc146de38284cf0ace1fc48db56ef85a21b42587c6930d222c3ab76c91911a6167ab75c50123aa167ab74c0d30d8e2344b73c68905915b963be85fd0d6220dab09c6912c255b8e38c83b10f3d5b862da8c80ac2716ec6225299899e1c1494c961319195b7e3de87bf2dbb1b0c2f65121a242251ab6dc68305254e1e9c3878cadb31d0c279858b0f9631d42b3906cadaf1ac43124ad18b9e2b42b6ad23123d55b4e3a196c90c994a663938567099e230446e85312532431ab68c9392d9f48e42d98c44ad9b0e6c9a554f9873253e2971c2f125c65132b65d119263519363828c8f18ea32343268c56ad931f448d35415845e5052b63c0f501ad5b164759636ad8712d46984b9f973e2e6aaa2c1fb0d6a55126bcc0e31af15ae60df86fea8f35ae4a3c5691ad225ae634096b8973f2ebc25a8b9ead831cfc37f56bf864a1bfab5ec8792cb20dc2b5dc7d10f7d5ae627385d90b515ade3629478ad6b1774a9256b3a176516aa3cc73f28f156de0a495b6ad6310843a086bf250542463589090920317f435a81fb120145368a690b8ad5f034c16156ad91ae42e2b55d0b72d5317448f556a79232455498046e98efa1ba2b52c5cf2561514ea298932ad4742dc906546590f65192374d3ad0dd224648d09465928e51929d6c67127595a860668098ad3f572c4a254f9a9f22482b4ed06320be13e477240a1810e037c050569b88921652b4cc6ef0abd589611782e28aaf15642ab86f909d613a402a9624ad2f05d46cf517d8f0a1b148be53e980f64fa2875c7850d8a43aab4ac5dd224d5a4e2f387bead2317648c055f98bc20f1cafc568f8e7e179c1735625ac4a1a2ab46c2fb074a495ab45c45d09115a260ca87b5032d4d6e081935aad0f0f24b42c5e92a4959a62b39668ad075764941568187564afa92bc3c524ad51863949460acff1af431a53838e4e4e0c863531f8d464c7ab0ed61d026d59ae39f86c52cd559f62f4940aacd7179cb3548d989a22362b3dc04300821862b3cc3c7262959de17d930aaceb1cfc2aa5673878e425ab38c5c323d559be31e932aacdb1b14b35c3c90f85) (q (ReplayFast.packedGroup 6 0x1f7c1dd872905e6074c38194530706136c57c970924722bf42d98af489b71c0c2d78afd10f616dc57a43838706074c26d8703128a1f7c4a388dd07761ca4179871d0d3e2944b3d863d0e8e236428a887b2e12275ca0c8c3e91b31c0c2d99239188a15bc61f45158e3a1a7cb3d89e12472506462144db8706074c6b283990e0625143ef83bb0e520bcc5c2970924722e242d98b808707074c6b283990e06092c1dd872905e60e0c1ac84dd09b621ec2db8b8089b7092c3948d6507320e0c1ac84db09bb04bc97c44db8b5e2e221c1c703128a1f7c4a388dd0e9218f4528923724722e02126c2510419074e12681d30cd90936649900f03a631f44a29155247a16dc62641f98e3627120e9c1d328de074c80793ab18dd074e64984f303a604bc80785c5128a21e48aa894904960eec17981f906b20ccc0f38b07048e0e0c2db8c4d244a2c5c65041f9928a403c27981d3025e27f43a187a10f96171428f82f30e520eec4a3886906ae45541bc835303f216dc1e68b4d189a3ba428a92250206058426d909483f3251c43483bb05e61ca41a881eb06a6251480789fd0b8a147c1ab887922aa23742db8c4d049a48940b0815f0dae136c09b8749103218f43ea88d903f2326a0e9c7430f421f2c807851f06de2e4c4a28879128e2374434886307761ca4179878106ba1c1ca2d8d8b123213740e9500f9912403c2d7946f834a3412807d00f28de322266dc72918fa336c5c9546f8b5e19b63a187a10f9631f43368c6ea8db062ca63500f991216cc62690a50966317a684c24f0d3e585a58bc6ab1a11207e281900e86371a4458b41d38e520d74acc835306a204dc10f881f1032203408f81d30635403e3948747201e1d2a97bd2f7099a4c342df85a8a01f1d142fd80ef087e403a67fccff034151962e2930c8fb700e43ed94fe86af012c024835690f71a542ccd30d24724bdc2cc8933211642ec43d5453873635929d5c7290e0a33a298fc5e528e54256394835106a607dcb0e500f86be4632684c6e30b3a34063c082470d262412674c2f30f021714268900e99b715ac84a4b97897e2e5a566c783263d19b6326856f0e0a1ca43a182f30f02147c2e484cf0b165bf48d245a39ace1744b51424d870619b433985a284970e541268d65049633a44a644d58d8e13524a6d3ab1725092e1ca94531aca09341258743048e5624a3591a10d4e1ac435b894d234a16fc2e485c519b62b346444ce9872a0eec179872928ca2374434886304960d74383959906320c5c1a98351043e074c40993d883a706cc0e94acd88ce2b3427085a8959b34246808acd084251b266dc5c519b616bc6745453872a09346b28c92a7570ebc5834d658e5235929c4d2c90241359638189409073171491246e9836620e40ea44d581a60b1a126c24d0e0e092c1d884d38b722e12126c5b9072a0eec179872928ca2374434886309a60d74acc8319062e09343a5835306a2087c0d9856b09aa247c40f81d39082074a26ac3950496091ca3586ab18d5134e1d8824b170909361ca872907760bcc374946511ba21a4431824b06ba566418c874b06a6040c22085231a39092ea2983950e0a35941dd872905e627f450086e928ca4eacb1d84d509a2133c26988dd1726322463e946f19421aac532946b1292093412588fd27122942a37c395160e091ca3586b7214a317aa29c3b10e0a0e541dd872905e61ba4b1d84d10b6a2e229c0c4210abd2e8635b8ba09aa7091c6a94d678d6e17443d54d658e52250617983bb27561e3c4a0970a9aa71aaca3548d98e821b0431b487f8e8210642aa487bab6a0e0a427c5fd27b6465a28ac6b90a2920de09e81988e9b180417a87f08ca7094ca37464d834a2f0a0e6c7052cc5069632681a5075a19340e690c88c9b5c1c3298c94839b069432681cd20dd194e0d2864d039b0f1c55541a5834a0e549c08c1105e6279c4f187290c9a0edc38284f307660ec457f8b8b06ba516c43e887b10fe229443188dd11ae0c6418b811b0392073c0e687170d36184c30c85b50b7618f41f5844b190231143a684052be2115434c857107ae058423d87d3283906960d290c927010696a298c8109a24e04b868c8f2c2619343d787b30f0a3044179878113ce278c4f489e50e520edc382874309e62aac1e48b4504921abc38b869b0b76311422a88d9106e057c0b085fd0bfe180464687d7251e20bc31e86550ca6069442795ef17160dbc1ae94951acd213e6478b450d5e1ca41db8aff05ca0b4442794631aca0d240c18d52a8a716d49c0caab2e22324cb868c1113d22794394864d076e1c1427983c9168a514c64084d127020e641cd8b8b15fe50642de545398220bcc3c096910bc231d49539453099e3234aa28c56ae231d0c3e8570d98223254b869711072a58ec1d88b8aae235c34b87d06f21915c3664a97078c9a1c14b838c92ae174eac94a570989a24bda4a0c9330cda42ec4a05707876e4a7464757058c7e5c0e0fd884eae0309249c8531f8d8e4c7a9b6c6c126d95bfe3a0928e95c318fc57056d9803e5b62b4ac0670169514e2ee84672bee5a529c8c79506fd4e2631e87d327221d1c368835f27114bde97b86610cce514c3c656fd928e36bc48c554b8d56552ab7dc3dd1f695be61798902adef576431d56f5871e1a0cb47560d8e0a5832b79d3012de31a3c3c656d980d2) (ReplayFast.packedGroup 6 0x325497e893322f20734b3896fca18f0734b0b8c1b0e52094c1d485b3191616dc64a8c710b864984a8595ca839b3184381961718361ca40e68c4f247224ec49c88ef1172237465190c7074a0becb4983590e3e31c438e9255259a2c2408c960d18fe59bc5a7825924c55a4e65187030e9258ac31e8c9d26565a7c63f50c78e061ca4ae587490e9658ac31e8c9d2d26431a87bc0eb2a5d431e9958c7e8e3f0e94097871f25990736630870321ee24e446e88b9218e18f465196d70c7e1a746388c9d265631fc0e695dd0e3a572a87bc78d0d1e328a863c93b127223bc46e869d2c2e306c22e92c12c2e306c3c48b4f232e327487b825d2d6231fc86396fd8b6e31c2b37c7030d5e46dc1688c9d2cde4e92b6bc63d246d5b4e26b85cd241958768858122a7770ebc09792c72c3a4c5c1fe93baad9b040c3f656a388aa2412b4fc7030e965a4e2b58c94acff44d4a518636acd30e645ca5617ac2e074c2db8c95194612fc62746e984321ba2b31c43b07e1586634e9618a5eb171497a56618e565b5ab27c73f2d25588e2ef9622a80f013ca03563ba1ca020c02784a691ef1c4447b51b18e0e46c2907c21f241d587634f83af025e4b1c0f38295262e0ff40538baaac2f05840e98c70ac270bccb4f8bb28fdf4bc43f755ef87722a02ae5c35d172951be39e967e86af1984a2641a58f7643bc3df416186ae133c268816118e606942d98c4128c312fc63c538395b6577a3a6c1c104290d5e1ab95b50f16058427987430b161d343e88dae8e9b1c141ab87290f020bcc48c89390e99336e261918c90c31af439e8adb0c6d0d5eada81610e0a13cc394874305e61e04ae581a50b160d5c65087d128c236bc64d89172706249466d43578e5216ec2da83570cde24ac469891310ca32121abc7050e520bcc3c0891710c222fc49285c12cd20d5a9c1c71d28de1cf435e87050e520bcc3c089170fe24e0c45f88b50c7a13f4b3f863707d6101c30b853103be07942df940b26322acaae5c16118f231f40d284bf0b763102adac56f0c9956668aa8912a01f15bc3828917201d551602680490a6d531e45c88dd039951be0b0870509e6074c394874305e61e0463f84cf0ace162c3e78daf1232245c3f88939124a22d4aee84fd06ba0fac5ca92c70e3a2c24b3096cd0d3632a2a29c69b2cf54efe0398041007e01c41ba8332a75721e447c416182c24eacb4887430b6a1f42961c07b258542f606990bca757074c55a81d31946058427393a7034a12e46305381a33a2eca97bc92b11a5490e04593b2a3c31e1439f86ff0abe0c3484ac14f10cf50ec09f45a58b76310a0b0c5a502c232143a181a510ce1f442508d7389723152433c5a502c2219a495c69b0e2e15bc38288b911ba3332433c5bb10cb12fc62148618f021c142b789190fe224e445a89230e9a13f48de8c89103f0fac31e924286af1ca438284d10ade0bcc3c095cb0fe2219c4708925116a0d5c40f41618e0a1ca4268878105e605843c587430e9a24e498092f10b7e06943e885c309424a9c62c474d8f1a1e4491c92fd0d1e0e644fa89f1171e2c0ca0c8c4882c30694394870509a21d0c179878102c2328455987d10bce59ac9538b4d0e9a326a0b0c1612cd62abc2dd84bf154105862b787290e0a134428f874305e61e042dd87170d3642542fe86610bfe180433391e10c7a46f44958925124623f48aa88b710c25b4c43296710a0613f4280816102be0fac30c81c915b64bdc1b7938106ba35cc18b804b06f61f541a98819123d4e065c09305897e2e3a97bc1df03ce4bdc25f86d125f32cec1688af4a5ef316cb588c96a3c313ccb7f8c47097e325a84ac56f09a21c14ae5900e94f72e3c59482d115d929de1ae8b288e9b18fc42745a583a6322c3a6870509e6074c39484d1034a15bc2de847114ee198433785ff1952512c49c8933117223748bc850109fa46f43a585a508760fc41ae815f112e205408e4a778f020bcc39481d30ade134438295cb0fe22494499874b06ba29eca2592fd0d1e29da53dc69d14f52ece17991e094f7134438281d30e520bcc3c095cb0fe2249445a87470e9613f431e835d07d64c145d94a7794f629dc5d894191649403e3f88925116a3336b2791bc8e9b074c3a68c8b034a15bc38281d30e521d0c179878109a216ec38b869b199a18f48de8925116e2184ae584fd07d618640e4900f07622e541ae8316a01f1f3c6ce474d83a6322c0d2856f0a3e1c140e9872905e61e0426885bb0e2e1a6c666863d237a249449188b72b965b4c432874d0a0614042ff837b02c2057c1ab87d30fb2202c40e891f06a60d7408e4ccd89a213cc30883eb09fa22d43f885fd2dfe325c25f8ccc9b17040c9df4d6584920dfa28ac7412701074e28a83bb03a646945328b17991e1714642466d98ce1714632459998aa171462b45158b6a0eec39481d314ca0bcc28a87050cda1664b848c848b3319b40e985988cdb19b428a870507761ca40e991370d6e197c53282f325ee119c62d466d87761ca40e991370d6e317c28a84f3214a19b243dc68909a916668d28c930b8a322228ac3bb03a6299428a8729226e1adc32f91a505e621ec64285c50b3223662db8c668b3317146498599188921ee2d78c6f18a2119c97b45158e063282125c6a30f9e5b8a0e9c1d30496136e3d0970e87071f3c86441d3928a))))) (q (q (q (ReplayFast.packedGroup 6 0x30f28b9c68f22b145268ca91492cc145ae7c98dfd04d23eca69bc64d1921347e88c93249a332d0c1688afc9a1f1a7c328902a8027112c0094cfd8e46171438295b5253e523267bd5b50e9533862bf876e86570cac1b64cd789ae4e3a65dc70324d932be83e848f1d31309639f84e715c52c768aa87df26224892573c6b72e252afe35e873d2c81298622284a4949b0104aad4981888a26cc2a3879b805a108a2d6c5ad0b92173c69245ad9a3217146874461abee309423085ad0f36260468f85c91a6126061d685bf130217245268a4f2bf5260652e8a612bf516b62d6879b8b6a34da2d6c5ad08ce45cc55745ad89ce16b42df8c5b0b9629745308d311a061e6c326873b193d16b64c093a70b5a34c42e58cf6930316b45734461abee118455f898095c7014402a855e945f28cc517803095a70bbc1ae84f4957f328c57185cb214a2afa4c0d5f708c2328c56985c915c525f637b95ce88c357dc6518c250b7e1184a4d949912fa2934852898092fb16fca4d94990b922972230cc252bee0f0c23085bf192e32bc4a287df163a2974530897c963b16fc2e485cb163a28cc517897da2a257ec1ca897c963b429458e8a4d149e0e54afd4caf995e17242e58cbb22e22d848528b5c99772fb48528be0995f2dbc8b88bfa92fb1e1c4be8b1d19de174c68c934d26112c769d384e1163925f62e485cb264a25f46708cfd185713849d3497d8f0e4294984871b19ad181e92480ba88c316fc61586070b521184657897d1466172c5304caf9856260651785cb14b925f6afd9499072a0edc8b489450fbe1e443c9870b0d2a2c4c1d18b9c8c0f30ac30d86fd09ce1384ae086c912fa2604303870919ae174c67e4981949e174c519497d949a174c51746078b7e1bf44be839509ce30ac358872b0f0e181ca4983b7252a1a3434a868b08c232bc2e98cba92fb0e441c68253076e45b434b898112fa57ea615c5bf274e1bbc37e84e1185617248b583b722d225143ef8b1d072a0e4433e825325f61c2497e967b1302525a97dca43148257ea58ec7910f264bec38486972b522c728b5d3a7293629743034c2ba74e138437e90a5149a293c67e94970c0e1c241ca83b722d61e42612d5f7187630d42e485cb1856429461255f7abee5d7455757858e225e12bc3d5e90d3e194456d902aaf0b19449c1575d878e30523cdd5fb22a21e6cb2155f7aeba51e4afb8ae30b8e2b4aafbcabf0b7e549423395f6aebb16fc60a95f9abf21bdc37e975c93ab27544eb8082af070d2410055af80aa56babc0c8c90af5511ea238624aee71ad4bb9577fa2f21b8c906565188ba5942bbec2f10e164e42bbdc6d90f1d597638e878708da5972b21c7870dfd584e38e878709ce176439f9642a7531cccb0952a589a24a923cac469019e12ba1c0c7950701359e33a8d668b3b167448250ad8dc61b5436e86e52159309e61389328f4b1e94bbd86d927515dee89b86d30f495de61cd9588aeef0eeca4857758d1e1e3aad1c63b0c6e0f8cad1577387722ecc0fd91dd05455dc6347959e84bb0c0412e8392866f1c7419d8337046e4b3abb7d15f05c95db626b976b8b9e1cb484c561b8f0e586a453d661114e1252bb4c71d008200fc19c4ceb99be33aaae3c71d00e6010401f80712b8d5cb6b968bc4a7071cf435e946f270618da974c6af0d1e1e3449d885305a2242497493a48a6f1c9c3a58747068614da5edc5c10b8e2f6abb3c4b918bd5cc62f39730aecb5d945e35763aec63032bb2c16118295d8e0b08bbeaec330640b08bcaa36b012c8da575f982609245a3575dabae1f0a8cdc72723355d6e1cd8b08aeb319dc252575782fa1222baac1cd1799589607b82b12c49507e0b08bb88a6f14dc31e840728dd30ce1de975497f330cc0e98bf8a1db507c43790ecaeab0efc5da4c27a11645c25f2cc2703a62f92139c0f101d609ca94fd179253d5d4eb3890b7a16e5c9aba8c4b3198d5d3e8c48362ae9b0b6416b9516a6c3158c9b0494187362502ba5c5e12cd9494692891eaae9301fc0d746e1899e158c27e44538efa1adc229890510fa2524370837eae8f1cbc5e44ce98e5e33a2b52c72d2d49168e39785a2ae8b1aac3d442a5848a0b4415257438b662fdaba0c5b30bd95cfe17992f0ad975b2ca25573d8ac64112893c5e9224d587eb0f88d4ae770414acd5739883a4a0ab9bc72f12815cd623385a8ae671a3ca2557318fa24a9aa3ec6bf28f957c6af8911924f55cbe8f3880aae5b0584609572b8a86162a936c7250d1e18fc93648e98d1e58dc474878cae5322f48b057278d6e17443d157258e261dcab91c6c3094948c622284268dbf1a5436f86d32462489299bd13b266e1e9c46b86df10715c8607e82eaae3f4d149ec571d8d5649f2b8dc7370f8a449ab8cc5e922795c5e2e4872d23055c562e79232ae271c8c3d157118e36184ab87c5c525615c36177870d122d5c2e2e2914cae1305640418445094d5c1e26f857f0ab15bfe25284a901a617bab6bc7370f8546d610c91b4ad43021c05c569f81ee0ba2b49c145027e1ceca1d566fa08a3b6427c903aac1b0ea4b265389820a4e22ae5c8110241542e07d82eaa59b0964b505261845e0b32837c4d109f907360e68ca92c2e306c8378d86a18f428458441cd839a431c62784b3192949563ec882902c5431e86385b31915431e8638b090e06) (q (ReplayFast.packedGroup 6 0x2652494c95f12f627dc514872312fe1df449c899f1272237449d88ef12be25ec4fb91690e061c8c3a48929068a268a4cfc5fd0082010c31e863f0c2e1c744d78a41133e0e745694a2992e227c4127895f12f627dc381803d0082010c355868f0d3e0a44a6782cf072a5dd449d88fd0da218f430a4a278d561a3ca454a2386ba268a50ec9cf2286276250ac45524f9284e718847920f1284617d95c6803301c400c8421263e4a124bfc5b712fe324450c8a0d897e327a4bfc5b712be0104021897f14220ae438d861914ce19ec34f8a5d0e0625e497e8933211612d438c8a290b7e23444b3497f92be1c8c4bf85b70082010c15c871b0c321a7c5068a1d12ea284c38192fd127224cc46e908b0e8e17cc38c4a0d941a12fc5394a0d8e4600fc021870325ba24e449988dd22f21d1c8cd85610a3a133427084df1072291a4f9c5c50e3125fe02080430c7a4af24b2c5cb15cd25862e586b72915257e4bf8a0712be27cc4b0968712b12586038803f008601d43758a1492bf27cc4af8a63146a12e464f495f8b7227fc4af84df0b5e01044b08a291446289c2e09235214628324b0c95f0dea16bc4b085bf2cda25944b349618b7227fc4af84df0b5e01044b08a4914a648d48518a1092c316e44ff85af0e36257c26680430e06010430c868d290a12e452b495f8e3627cc038803f008601d428e85932cd625844b384b30b6e257a4f9c73712b25a1c4e789f313c9297e347945e94631a3c3c94a158dea1cfc2c9851c938711e4aba497f92fe281c4e1895892cb170c4b249c38e6e24bcb43966d2e961f142df89831386273c4f9c4b913e1270e5298a2914ba299c4d8c7090d1e5b524c2c711258925fe4fb897f130626d40b089a28e4b1c9431f91bc930701d4038807300de27524bfc97f075a281c3e8930e92ff57f4503497b857227fa4bbc70328fd25ae86682c492a30e8c85948578d2e5e6a359c08701be5ef4b5045d38ba6288c2e48a288ba7172c2e98a488c67093c1754631ab6a49b215fc68f22d90ae638b945285170ecc12786a3299d035e029804f0d121a0416640c787b20194a9f88a309e64f242074045808a1a741458de51e8e031c7a786b3142a035c15f40c785720a2c6f280c7008a011c727804b1e4608cc30186051e823c6c23c897704d24da479742bf85720a2c6f280451e8e25fc50a84791e820f74202860d0a1e3c6c52f8f4b04da17e479b81751e250ae634f80448517011434f80471c9e011433e86771ab212047e240d7888611e47a040c7808e393c0258f23057a3cf41588f2f05320014001805700b2031c13180d71e6e0b6c42b88231e12099e1bd816281af031c022828b1bca098c0238e4f00963c8c1588f2f0532000c02c8858818f012c79180c721a23c6c0238e4f05623cbc06b826904ce37940be8f3681af031c0238e4f00963c8c15e80450cee3d1c4bd897f01ae26143e196d70e7e260c880863f1e9d035e025804d2291031e7a3804b1e4618bc7a780471c9e0ac43194045808e393c0258f231e8e356402280d705720afc06380cb0d16546c7a786b312d5035e0238e4f008a03cc6f280f71e5e01e40258f231e8e08341098adb038218bc78d82911e9e09a4359897e808b011c727804b1e463d1c6ac804501ae12640e0863104191aceb4f86cf1e5d18c67a3804b1e4618c43178f4f045e18ce79786cf13e518c67a3804b1e4601146ac80471c9e035c3a6849881af03640148027012a025c318963d084901160238e4f00963c8c7a38d5905720ac415e82bf1ffe12647978f3d0d16035ca8d8f4f0d9e3d1c1f18451008a254451886330d664224105940b136200c453c83bb1386229e18195c08d67011c025804d083259ac5358a790d66229a319c95107c6011490584230c660824105808326e605640cc569f80963c8c0238e4f056208bcb4f54a5806a011ca5241d183a24f1e9e3951ea19f039409c484f86263b8a423c733109d2106867891e840306cc030805f108e210446d820129fe0d7432557dd80c25f72bf0c18d05660352beed7dd026d5f7e00783eeafbb207444f840eafb703b40d457d981ce3f0c9a2d3452af95f5e08294f6afab10c48c557d3886a462ab17d62f02455f4641581a286970d2c3f357cf820a1fb2be6c23f23215f2e69b8c66af9358d4a7757c78f321f42a58c10729615f163fc88caa20708fc88157c38a5a4ecabe0c4330fd55efe1cd878e99bb08943f64a7d99ba29f2bded3c301395eee07391c2af73205cbc557b7a382558abdac37b18215ece2ba95b50af15ec6071829f29dd5ebe07681a0af5b0224074809c802320b441d880d04460c4c08e801103a95eae28f891eaf53037cb5057a7830206babd2c04b043e1f9a006c00d01395e8e07e934d82964d32910c10324415e86136936aaf3f08741a481fc99ff03b467f82daaf3b013c02982cc92171b444859774af37091c9c8579984660842bcbc0e12f2b5e3405c5793810e2162bc8c0e12f1f53bcbc6c7ff2f1720ac0d05189a3120682bc4c07f01020db2988d31119450cae0a9832aaebb1e643e657138b721f32b30d755194d57de0c390d2ab9f306c1dc8bccaab708cc107549787260ed2a49d33b07695236189942aa71f00e41119470862f0bc41cc8316a69b060c0d75311969e0b445844d079922193468353098c9a319a97dc45508ae) (ReplayFast.packedGroup 6 0x5802533c03b2a7d298e2e2909894bb0064226823d237d0476a9b85f72c6900f6081811c801f11e47c687f7013e000c007803c94af03bcbea4a5388f2267a15cc5f3057129265598a97073629fa332c7df10f20bc4a26866506fd291e6139238948319dc33d84a8947b0154028857f0e76156a51dc06900ce06ba51ad73310aa5c5a514c39b1565288e1a28b2e943b06cc0e84a198946126c345431980320154211916f06310ce638e83389423150c96c4a0fa97a06ba503d1c72f6527fe4ff95b51922158c56a49ff958a2b0c2b58aca93ef03d486949f1829a04fc0a28551287527ae218843d1c49279613597ac93bf14b48e149d9886a25c24eac449148a561c1ee95410a8e1c4432d869d22ba55ea1a5c0350695273e07097d693930384be449c1802244224dfc805113e02ec007840e937b0f6421783f282a708c40a9832306d926ee01a80eb0fd126e621b803b29c113a628b8155089216542c687650eb61db4457953d282213a496f49b5809a158cb6249af89be1cec8ec49ad881a4e2a4d4c07b00f219724d3c0d30d8e0f0c938479580321b1c3a084210c7642f43ca820b22de484c09e855e93471c0c385917e933f039cabe499d886e10fc83a4999806e00d46e44995955e12d4550498b8e761c4c67049878d2609141688270930b2b9454783bb153925ee0a696930e3a0db2488c91126ea1c74b49497180724d424a8c71d05fe0cea485c25b01a20262282c4bf096a308a27fc5050dae13fa427c25905891c6600c8083235e08f43b844f58d8257a4a5195e08633108cabd84270c4e12aa15cc52700e75ecc8e7891e80df006402891d080870d1ca6c403d807611e421b9278803719dc34182948033006c4da801900864b1c01e897080832ecc8ce908e807b00f44bd839b008225ec1cd871912f6006438e89f70e0627c43c786af05a2213c49d40418032006c38e80410086185c328895113e100f600c804100861a34a07401b89ea006600d89c9003218f418c401993e21c6400d899505721abc4ff89c90e161a3c00c8971073a0b444854019803201bc03982e9007a010402186a512f20a424c1c48f20fd25fe74d90730542406a00dc01b139e12d42598a5c92f31a24244496b8e165bc2019ced9062a40ca00dc033140e00644c389f112f2006c16782d112e21a7c4b5497993e2265415c801913fe261c4da89a312b31a3c03ac3b92b3d006e4f8897b132a01d400d87190e6e1a3c1db959f136a52044ac401b92f6265400c89f7130e1a3c3858019003601cc357820d13460d74394927528c627ac31e960e80eb0104021807300ea25e4375873d0e6e197430b4979aaee26544bd870b0ef65494b5a85bf13e227644ef89a309ae0bbc39a96f292eb0c4c7c5496b807a01048f849678a7e16324afd0331c2a09b47f349518032261c4b882d10032261c4f589b513460924bb945d38ba6413418a8edc9283115c891967080670ae4019484f91fa0104021967b0c2e1a34adf4033806627fa31bc3131db1174e187884e86330104021962880671c644a0803280e30afc5324033806601c4037807300ea27544f886ab0e1255744d1403f8e124a72019c0190c6e00cc499908b0b6e262c8b889a6806718dc4f8868f0d565bc43858033129223f42db80190082010c4c58999257a4b1c31e96ef12e900ce021803f0c6e27c4b7887030ba653f43699183006616ac18c9717141d174e02090a314310c66524872d13e2460c2e98c2b063124a63968928929f1cb42e4948a92830efc4d147a587361e92494c5c90f451d261ca93248e3300644c344f58e3a477a1b9d183057f2154b78428b89264ec200cc28b00320afc27a8951049e0dcc4af89a313e226d44ff977710aa1c62145c28b09e91c6638c803d00825dd493d8395293a272227ac019057e0dcc4af897113461c6415c89ff09ea1cbc4a047198e1225ea2b8c6ab0da10afe1b9801912be01c40378041008601cc03a89950e1a15c415c87110c2e186432889ff13e20bac33b867d13d60afc1db896a8c6f279425f89f08ae30064020804313090dce4c1857105720dca2b8c0412146269c4d784bf13590dce4c189f106e6257c0218019007e53f4037807304c60bac4ff85712eee28744da913112b115c64af8019128a21e43ef97792142265427ad1e913690dce00c87130086010485186190d3e25d425f897886ab0124b6643198b92259a019c0331492171452340338b92173c52940198032267c499908b12722374434892912be25ec4fb870312fe010402180330c2e185437586ef0cee0d544ca899f127223744af897b13ee1c0c391831914461d2a18cc97b14520e74039807100320dcc4cf893912be27dc38187230efa010c4d1886306ba0bbc27a831909f236121aac723135228f44ce8a410c6e0d74177871903d61d2c2df83550ac204cc2938559147500ce4cf893911ba25ec4fb870312be1c8c31e87491446265400cc99f1272237449d88fd12f628a434b895f13ee1c0c391897f0082010c0398075060e1c74508940f0c2e1a7431e865d0e921d1c1ac85612ed21bdc37e8033137a27044dc8567137e12d400c89ba806700cc0e989a9129e26bc2b886ab2e9a1b424cfc97b14521a5c4fb8703133d24a64bd8a290d2e27dc38192b912f628a434b89f70e0624a44cfc78f072a4efc4bd8a292142))) (q (ReplayFast.packedGroup 6 0x1b4c5d68b9b142a1aac5d746d38e165dac64044c98ca213222aec6d30aba0d342db85af190227a46228bc30b9e44ec8d28c11074a3e2a369c55d09be31d22aec34d09be13342db85af0aba1b4c397872d17a248e4499917910722fa23a7c5c50dbd15761a685af0aba321437e850d0b6e1d3c3f8c3af262d1d3e26685c5253e24cc37a8c490d2a44ec3c987a3232a0e54353874f182a3e2cb2089ec8e9f46941cd8aee8abb0d3428686fd099a16dc2dc868f0e9e171494f945112661e4c1ca93170aba2bd43e5c39b180d1d3e2db85af10c9190e369872d1a220f6e2e2909925ea1b7c65e434d8b5e16e426f85b7099a1bf41a6864307b63132321c5c90b8a344a264c7cd0edd0f6e2d785b90b6e133437e84df069a0f6c46b883919110f6e26f85b9129631f439687a70f46465435385b919360edc37a86fd0b7259048dd916f07250d3668d8d2719921cb45b5845516c6235c4a5927d0f4e1ae41db8b71267646ea084c5af0b7204242db84cd0dfa137c1a68b6b0e46141c285850d09e61fc44a48947128a252c47788c111ba45543f08b630ad617ec29885352a8a2fc4077843107b61f2c48a922514362fe42648643249a1d3a5fcd6370c7e4c043a74bf1ada65d425b5c5c90b9e349a1edc7230e862d8c2b585310a6a10c41ed87cb998e12fc69543db92260f6c208889b0f9620349ec8ef696c7349c9128cc88fe31c8c3f88d270b9e21dc3d386b9076e2dc499d8c3703a62ff23f8c7230b921e8c3d386b9076e1fc45b5933b17f11fc639185c90f4619ac8ca856b22864a7c2cf88df11a617ec46080ef271614d421881a1105620b444c880d08224f641ec8eec869b344c65f8d1b1072235c4a5937529320edc35c8b63267630b40e98bf0821316bc2dc8d2f09be335c63985b70b5e042438189450fbe48e4b788cc282131c0c39185070a16143426684f3069a172408487a312664dda1a6c5af1901042645e87030e4615ac2e495450a6a4a8c29887a30f4e17ec32f8667086203bc3c687f112720d3408488dd036a04d48cd874b1dda207411594ec99af1c0c66b84df0e4613345318c7496eb1ac43558b74aa23041c1bd918fa31e0682a7cc269299953860448162849b093c126548d847608dc14650cb820a5232862c22f00de432c20c90c4866b0cd417e820ca9ab037ca6554cf806a03a48c554bd868e54428e7c579239e04daa4ec0eb2af9526639185c50f4519961cc8664a92b1f14250548b89722cf2a44c66b0cce5bb2619cc33165e0eec59b5409ab0211e4a04547f820e0592a3ecc4905a22ceaa31c7110dfd517e9ba85c52d594cf62e293750f4e1ea446b933ca8a71a7c815544f82aa145cac1544d830a56daa0cc1072b714f2624880bea77f037cb1a97a88f571cbc9ba88d70b8a1df4268859f0cd619bc3d5970d12894eee39c865127531c443b853878a7e17aa94dc73925354dd62e2894b0f4e252c39785c52e8a2f1a9b9c3ad0b792b1669b8ac4999b15bc6665369aae6021cbde5357812202d29a8c62d21a14cde16895eaa6171dfcb51530186923cf2760c753254927be34e87890d1644fc12f96190061277601a8039007600dc6e584851d81274e4f789d313fa4c2c4f149d393c6274c4f785b3097e271a4e9c9e313ba27bc95c89d3097e4c02985c4bf0b76271a980c5b7138d4bce39b8772a5731c2428188bb2de14ade11b836c863b00e401b831c9fe300d401c803b1fe24f4c71152b5a4ce43ec1819148a55b0edc99452a5a096576a281c4d10a050c7645c88630a061b9c18e50ed868e43b2942cc0707322e0293cc10702c549d614f8c24a4e30d249ad526d846e24460a6818312214946a6a8315107e204401e40198032584a909c0192cb9483e00c9494a4170064ad751f180325c228f4c0192775477e00c963aa3b30064b4151d180325bda8e5c019293146fe00c95faa36b00649c343a780320e9a2abc0190aad46be00c96768e2b006438a51a9803257628a9c01922a5467600c91a891ff006447f517f803250625d5c019175545d600c91aea2df006495b5151803245428b6c01926ad42d600c90b4a2d30064985515d8032484a8a7c019237d246e00c891aa29300648b750f98032453a878c01922e913be00c84eea1cb006487850cf803243e2859c01921c900c600c803081070064041508f9c3a09a47f650898f0a5b0283ac3c72de93e3610992d504661dda2aecc4d154200647c68c4f139a4adc37e855c9f1b138462184df1882170426689cd0e5a298c385929f170224cc7c5839507461e4c34b8af49f17006495a4f4f8dea1be437796449e971b1435e820e9e8f1704a444a57809a295a15cc43d05713d063bf92a4941f055c5074f3d820e4bca79bc04d2f813cbe1cc977c92fb1bf44be4f23807246d25f2c64d17c93c6e2e293369e271c24b6a4f098e1249423edc04b0fb5276602689d88f2b17943ca4e4f808e433a18bc70b062d389634b97be9bcb03d4afb4d858d02568a6acc45d239523a638188e899c30ee49d44c2b8b924ab2485c10529b511a6234890a984f03dcbf04c2581c253ba573c3c72bf12a4638e8a9095ab1c74a2743358e3a0cd219dc71d067528f626f8a3c808b01240224ad38bb2309247bc78511ed2b2e21a920e8fb706cc3ed4ac38efe4c0254ec72b2dc929e63a0947c94e71c2ca7c4a6b8e3a) (q (ReplayFast.packedGroup 6 0x36d42f98acf14fa36c425284ab14c20564289850f00aa03d40c08da71a9a020c6b18d5b042e012468a81731a811a1e3438d4b2d2d1a1e6a5816f0de61a1c379817328d6468c6af468782e60e54343867927420a4c3c4878314911bce69e946b0df21bcc57186ed030205cc0d68d570106364c9cd92cf0b061dba9cdc3950df643fc6af939b04c64fa414c93ef9a8e1acc6a04d938df21bcc22684470aa9355e1ca86fb0d0e19e46ab90ff1abe4fbc9cd4d57872a1bec11b948d06764e6a69ecd3d072a1bcc37c855f0ab2111457186fb0d0e19e43c4878302de05cc6ab82931abe4e6c19d8237241e29226afc3950d0e19e414986fb21fe4e6a6abc17302de34f41ca86f30df2157c2ac844515c61bec34386791236453c11a90ff052a4e6a6a5c7850f061f3269ec6f90de6157c28f816f02e605d46a58d571a7a357c0818089026e20648e0880d2b0252747e18d9329db11c42799586a8d71be4379814b02b21562a2ec5c30b96322aa04cd6d0bee36d268ac4371a294fd621b83d928114fae247953b286e550a9f0c0eb0fba1fac3ff87f72ae612cc04f53df8e3a0c9e19386fe9f3701340258f9aa007060c48887890f0a0f3a7fed0031ffa08a410d90069ffb400c7fe821f2045400e10e822b044e400a9c6d009043640929c5c21f04563e5a9bbcf9f043a3ee29a5c437010e5022990d3f513794c6e0a7920aa61b08acb2952eb84464f7a971c2b1045e0832951d63106f6204c442839ea4b30d1c02193e106c54936975803099fb134467e522f860625f28dbccd517ae33648db8b54a453327c25f84b9196148961fe803099db00bcae14cbf997e3e1a611caab09722a8a5eecced18462d646708bdca427061c9ae4e6984da39a28efd0d3035e05643b951d5897e2bd278fc21b044e3c7a8e7d71f0139469637f91f72c0945be3dd818b0f7944fe741848f208132be6578491091a3a4a863ce47091e3bca84cc223044e3f9a847c437001d38063e281752191257e4af8e01211d30b676f8e471d563a8c6168ec89fef5224b534ff38d2e09143bd84570d763fcc48288d51276483436b92fc9fe71b8c36a94849f1707ec4744f6387fa185a78ec4d724b25b4a776c39b048e1a5cbbd837e9a5f43e489f4d2b849e34a634f868a9a4f4c6c88c934a8f4b091c3d241d98d56076268dc71d2d7d0766123839b28d5075e1ec889107e1003601e88110ff220fc0ec81d700be003213dc27b1a2706f40f44d11820e10f4a58850dab6a473a24cc22b006e4faa1f3c50d0b7a13c41f3817907c2122213ac27505061262686c48f2a7650dc2084cf78a52040c23f4ceb82b2163266fc77b25c533363828ccc99af2b6c1198334998f1864b2a802b037e4e32662c6c72dfd2fa63638be8983b009c60e4cc3838608425d4d2171752109a65fc5f71ebd22b6456851c97d71cbc395872d17d532f60ca819901a617aa58cc4bf163132e6add91de987310f42bd4c3781ee020a618c0eb01e2373a616c3490db52b9678e8e6b1f263d8c7f994eb1fed2b4676f8ebb1d563b249808ea2959f2b3c5688ae482831624a228140984303ac0778dc897431aac5d04c1d804a0c1246fc8df0bf52ffe35f8b0c97f30bbc39796a697e3014c119808297d3034c92d4b11975257342028b1097a3013c5204ad98d5e1ab43548b5a95a32b4456c4bb796de12d45ac4b19896a2c625d6d1d521712dce39d970695bf14146108c348a0b141460f84b918392b5e7b986cf1f112b3e5678adf0b822b5a567c5c90b8a2b3a59cc67d0cee5e72598cb3118722ffc1dc8b7296632cc459c83bf176d2cc61de83bb16612c460df8618961b1ce458644ff87d613fa586c6512cfd2c2e5858b111a162c3253eccdf14f92ea6016802f06092e9e27894429733020403e858c94fb29f46758d2896ff3b9c18990508c9f10ec3274b7b8cc61b5c2cf4b6b8e160e64b9b4b69875a50b25b1c22728e12cb623592129437177c8e5499b8e1e1f14917491580ee0db23a3c72722562374990861f0a421d1a432c30307191e9e3828cf68e9f0d74394874a8da70fdc2c3851c866f05d419b44c988f2376a1edc17d02ea37f423c8fcc869b08e411f83388213042464a81090b6e313c2d7810907b60d3426486d3060e1c2c6458c1b2cd2170491446d389920d341ed81090b5e143437e8c8b18362e54321839507364c5c584434d821216e41a68ca88c871a54a2e923c869b0424505834d07b6042437e85b70b5e45bc6458c4f247a235c49e926324ce431c5ca455d82ea3e2a264c5b9021232a21edc4df021231fa1a6cc950213137c2db85af069a1574369810907b61cb45cc874f174d0f6e084855d0b5e2e2426f834d0aba1b4c08485c5099251441ed8ba88993133494f89330b6e266c5ce868f0f260e547c5928487b70d3436985c50aba042437e8a1528a244ec35c87a7076e2cb499d8b7f234a2dea084c34d0da604242d785b91a5e137c37e84cd0b6e1c2c264864307b6344466285c90d2a48e4986893912660edc84587a30cce1ae448c8b6905e24cec61844c9869a1b4c2d785b91a5e141c26f86f5099a1bbc2db88650e561cb448a85c50dbe132465c491589923432432c70b14c621942e482bf198648e449c893321161e8c333891905de2fd215fc2bf2e2d21963858a6318e51b4e2ae834d0b5e137c26685b718ea) (ReplayFast.packedGroup 6 0x3e4478a8dfb044209a47048354a0a310d41aa501bacda0362803c43b1a953dd63b587d09e9f021c8e74f25975600c40dd833a9def5e3405d4ef39d563a8c77b8ef329d6391a785d5b1014e43c2020c6cf00813b1e3c28e87a8ae050a738d61d2211394602697d29bf3038c0748dbe9a9f2bfc1688b4493c7048c88597da90df1dd4279886f129b515c394486f9bbe37e421d835486c71c7456a92d10dee1ca47bd404186c601047dc80ed09e604bc76e8401860e35e2020c041044e10041d88363025e0c1c279886f1d724f64409887506ce1d0c3e88fdc90df03b443781032b3521be0768227034220bc43883670e86253214ec299057a399407194ee8083089c20083b106c60c1c27980410246204c4068875105a0d9c3a187d12f5e3f72020c3630802089c38f812f060e3a8475c80ed008221bc7638ea910b20a74773494d8fa23bf214ec12f053a03b438e83cf0b6e278c4a68ef50a0e422496c494d8bea3be43da8efc90b34624a6b4041825e3ae411383af07620e5418383251d863aa42db817d1bb253e404482690fee21644a68af315de2bd4438804106cd21be09783631d42100438f8339025e3aa491b8eb901da353c11383b10e3a0c1c8688adb291e16bc0be8dd9011221bc728974f221121be6a78f4f0dfe437439c886e9ca30a648849795105e391443882bd031e0d9ca05841893c7279c4f18c45097a51c214ec0ed031a0a74722440186c604bc18384f308023ee476e8d8981da35e6ab2812288030d8c097830709e6089c2008d791b1236c49ec8349101a3e7c70cc82d2f5d36267638eb91d520d240768f3c9af310041b1822725a21bdc56a812f0e3a0c1c27985b91af21f443ba85890a1e15fc0a18f251d423c547a1804b024620344dc4d79844e0b3c56b921d21c6012c0768efd02465f3c406882d098606a247fc3451b611f2637e87f5028e4bb44be833d11fe12aa394c7750b1215fc0a1429d853a5e3a200c363044e4b4437b812f06661c7c18384f322222b6c2dc85af0b6e10043948db127b2204c43a83670e861f4420c87bd057a1f2407680e31cc91f26081959b21c51ca614c812f060e3ae40768d791d520af4bc78e4488034b44097833322221bdc868822d044e0bf456a871f060e13cc2008db10246204c43a83670e8618d42dc85af0b6e10643e887bd26324a9c7a9854f028d106639496172eaa30646078c1128a2301a200cadb0532444437b90d10c6a014c37e86fb025e3a844d992ed07ba2eac3068fff012236221b1c363080205d40978edd09e6413420c81731e66386413580e9239e02247ba440182ea10041b1812f066643440b987c909e604bc56d829902e60af46c493d9102621d411382cf060e0d9c3a185b90fa22b5c718808910b24f6440887f905b20d5425e957c9b13089c7718dd91c8a09acbc947c9844e04bc18384f31af24f644058813104621d42dc8db106ce1d0cb6487c89af33b9c754885d820e43b2200c363080205d442e49a19bce5eb4785485d89e61c74097871f13420c1c091881110ba00dc113833308322b6c79c8299057a394402380e323164edc0b98de69343353ca148ea08803089c1b1840109e60c1c0918813110a21d46d8836702ea26823e4c7432c2e1f247188f89011258b24d0c743025e0c1c199841921a23ce44d08f7b234d26863a1961707421e2c3e48f528803014c167812f0e3a353c7508ee702964044722829f083205c46ec86b304d23b0c11690d115b60c944d0948f0c22100490781448833052c0298ad5066604fc0a1822d21a22b6c0d6936d0832020a1b1cd8906c6401c279812f1dba4f6440587ff060e0b3c7fe8e7120a235e482d871f07960a641e784f3025e3b749ec881110ba1ebc0ba871d209a3a1c0d781590eea3dea743c0dd01f20b6c1358e189af3061c7ba8d791d0d3d9e04491ce86c713cc6c4836327b2204c43a8103059e3ff4183942b06ce0d2480d87431ef50d8e0978ec71b120b3c7fe836290df1f2477e436386920c1c1b1886f102e04bc09a81071d5139c61a7935a9b131c7c0978d891dba3a840a5812f1d8e353c16790111c8a0a747388ee70306051409f8f67079d39c61db834505862cba6c4c71f060e13cc7388f33200e362414d90111d0e038c7ba810529de3f067e08120a023052c07a97a69d1b30cc5a74e71a7360b3c7fe830709e6048c40588130ffe21d41b3874320e639c47468f531ef716e43e84e8da812052c3c2901128d606047468d791ef539c63c283451e4a052c738946b828a04fc7b3c73f05fe4cba738c1811ce25ec47b350738e861c7ca46834520e651ac1e7548d8f9e406a9cdc2cf1ffa1c7c18384f3273636c46c454098f0a1c740a58183281151ae0c187cf1ea541ce3e790729b131c746c490511e6650a60a58183079e50260a2813f0e7e50ea9cdc2cf1ffa0c1c27983b71b623ccc803829b0296362459782c30302364c82d4db1a852048a6c9c71d027e0514b4982ff09ca42243e74d5f9d720d5478a4d578d3e0fbe388861080133f0cbe788110012224c1f74d4da61a1fda6a5c049006e0d543ee84f3102e5eac2c646f38b26165428f84f327ad1a1e2228547029e164a0d5c1ab1a9650220d5cd4b0d0e1bcc0d58db49a7b0564ac141ab8f0e1e14342867f0be62b3c53e8db1035629842c646f38d0e1e1c3c286850cfe)))) (q (q (ReplayFast.packedGroup 6 0x1c7c56a92d104ca1624328860b0b6e16bc30284dd198648040a186fb09e63f149ab925b058e019c06e83cf0d124db40cb83e914ca122c9c34a658c1e30b447fc0371c563b9c78f918d1e2d22b683b907d1d3238bc1ec934a8d971b04b204265808207ac097833304724b4417e86fb089a0e7c32e84dd0c0a16dc13286cb254e1af4ac2853f05964fcc9ab817e8d9701040978333047207ac22684dd04ca19742db86cb0d7e2792365c307025e0e7c38f92d100820ccc11c81eb089a137430585b704ca19742dc9311079a220c17e86f72c8205fc0ac93f3241e06bcb5886ca910705cc6198fc91dd2220c7be46cb81ea183c3658ee5209e387482f8f79006e089c68a46cb8d962bfc25c8af68d971d441cd850484cb1c7496886f7025e0ccc020871f047207ac226865d0df60e7c132892f254e551c2db84dd0b7213cc52486ca8ea35d9c6494265859e0e7c0f58041089a04bc199823925a21bdc32e86c12c82182c2db85af0c0a137417e8ad50e3e16e4132817f02b24fcc90781af079e03d494382c9175646a434483e88d973b947738f3a84cb1bdc3609641240a0bf437d8ad5059e0c1c0b98fc526ae024406e82cb1756147c8d483e908a21a2423282c9076e09947728fbf2e763de2132c26506632bfc57b84b315e9099634982652cc21aac198894914ca1ea46488c870b863172198c6ab120a35146b08da927d636920f5c39f008204bc38e81eb0ee622b437b860b067107ae020839f0b5e1c7c2dc82cf025e07ac37e84df06724b441a68395075e16dc084817d066219d690c939b1a9d0cc626f84e509c61bd437c892f0d8a06942f6846905821974868806d26d90b0655f81df21e107ae020812f0b6e4bb43058333075e44440978041073e16e438f85af0b6e4bb43058333075e05f40ba82c10c060ce417e86f705da1bec225892f0d8a06943de83b71dc60b3c12d84691dea1a2c2f681eb296e11442ad8133072a481453f86930d961414123837f10fa46844828675215a2b1c5e542c18c06182c19c844b060e13cc88887510d061a0419886c70d820cf432e806b042e0ff45d58099019a0b042f8830d14fa416477d907111fe40623a8c60b06721bec22587511dc72edc32e8e0980d627025dbc6f72c8227061fe8baa8ea30b3c12d84691dea3ffc16480ff079e2fc40ae813b032229f482c8fdb1c5e3bec4e08ff8873f01045db8041073e0ec43fd839f075e0ec41ca80410b5e3b8c3c28ffb064a38243a8888509be4c746a792190b6e4e6e9cd8af515fa190c57d539b85a251f45a1864316814c761cf8ffb064a3b8c3c280411c121d4444285af07620e542db82cf09c6139491186c50f0a4c74027936d8c0a077c77a8030a63b137c16183c921d9488e32890d09ff70e7c1d780410b6e3824888865b1ff5462652b8810a223353c8ea84bf28f93fee1cf812f06721bf4704804125da16dc77187850d8a3fea879d42706cd43b65558aa115662a9c3218aa89ff70b3c328860307fa330c77a8bab009e481c34480551f6a3be64f489cd0966274277ac25b24460b1a771c39f07621f3242dc4bf096a315a16dc22710b60b6a5dbc7691ef52d465a88bb716a53aa60528baa93cb279470ccb1915e92796168947d096a2cf24d0c65d157e020a14ec5b90ff60a721cfc0410b720e7c3fdc7670fa10e7e020829d825e09a619992d10dfa182c9764041859e04bc2798041053a2b5c77c86cf060e38c477e80e9020a048440887f9299627941348ffb0652419a14ec6cf053a0104097830709e63be42dc85b702ea3dd43e887cd0e863fd41cf812310221fe43fd8a511dcd221638e86fe8ff7268479c826b1bcd0e7e6ec8ee31d523bd44f2826b0fee1fec464888518720e7c2f9837b1c313fd62dc87cd0f0a1f4439b83691eea055c7fa959725da04fc0a181ad030a3ef44d74ff582ae52ba7dec0550886020a7c2c10729713be60b9829c9dcf03c4715835505ae475457f4e2b897a130c6224e199df21ed4773429d853a04bc3678efd21c60b3c56b83071107220cb184e0987621f42617ccc321a20cea60fc78502861ebca1d429d853a01041d0c5b91ee90a7602082cf025e0c1c279829d0742438c60f8329185e2b5a60fc6cf21c638c477e812313c6204490887f904d612fc98e43a1983e16e414e8041025e0c1c279817f06520e8436780f11c123ae21d0c7d10e860c1c27986cf0742048c40888150ff223346c48e2b1f0a53e47fa4d898bf230e2617c6cf1c623bf4b1888110ff253e47fd4c1f8d9e010414e85b9183e438c097830709e638c47388efc983f053409787cd0f0a05fc18f87d10e6e565c997814287433aa477a8dd91d8653e42fc843d2f8a15ea14ec2cf025e0c1c14e90e315ae03b4367973b1df90a7636785af008204bc38e84f30b7216dc0be87cd0f0a0a74028814d21da137c39f92ed211250ec197813f0bce59d422183dd1756184c0528093011e19dc87284ab2c1e0cf214ec7cd01e20c1c1d0812310161ffc6c48fbd1faa3d746af822121e60b5c7c892a315b60a747e34883901a38621d0c0f1060e3b8c75c8ea91d423bd421e85f929620684293882d105e3be444188c90f6a30e498a8ee706f630bc60f9235074143b62dc814d02860bfc83981289e4b014c79250738f9a1f443aa878523ed39360238e4ca0b7038c0748db89c13) (q (ReplayFast.packedGroup 6 0x16dc0f58785234a0c7c548839f059e0cdc3658ef923d205fc4b982c4866f1d6438e876d25da04bc2db8785234a0c7c2d7836b125e1b1492085ed02fe0cdc12780ad240e5f3219bc6031f8a2edc1ee83df09510b16061809106d6010411f876d25da112c041812f014a182c4e0833a83d702440f5839f018601043ac876d25da0b14097860b067605fc061809106d6010411f876d25da112c51e8083014a27020f5c39f0186024402087590eda4bb41628a910b6e0dac3a182cf03d60f3488883370c160a3219bd2ed089616bc11f812f09e602b403797cd21665b3c2f78acf05b741f477d8f51210210c467b42c5859e04bc1838329063e05f48fb8d511ada35046b88d6301da58c4044934683d71d643b692ed0b6e16bc1b5823f059e424c097817f025e182c4a8814306761bec3018a91059e3f143288cc307fa0b0c5db90ef0d8e17ac0cb409183d61bf409783370082030c11f90d503d604242db84e109be030c1cf85b9008202441ca83af065205f433a82c1a54e2afc27084df0dea1bf4b03892f21e211a42f6409182121af437e812f06760b0430286f9012205fa0f5c041018608fc9678041018608fc097871d03d60b6c22693cb02b60b1437b82ff063e0bf4190820d0a1e164c30c867725064744905834d814a05fa162c2db01860e7c020812f0a1e0b1216dc1eb0082030c11f85b9025e16bc2db92ed0c16426c30183fd05b61bec18f82fb06ea01a48f48e090d7a2edc0bf42db86760ebc88841eb8082030c11f95b303d50b160ad844d0b264f2c18384f3291e369c6a88d6d0246204444989e3137a36ac29f81aa83d70104061823f025e4bb4225860303d60c7c16d817e83d74bb402080c308960ff4301823f2136182c1cf82cf025e0cec1a69607074a05f49b8823f079e4bb422585af025e01bc08b81eb05890f3e0348374858b08fc225806f0d8200c412d8469079e17c416482c5012e18b47ff855719c907ae09781170d8208fc1ba80690062096c0668099058e1a143168884818707ac28380c284cb1b14911936c818709940ba80c282835bec5d540c384ca0ebc0f5871f073e0104097830709e6030c0a087430eae13542db87bb93ca1b2e36197192665135698883cd1866414c6b08ee8828309941cf85b9075e030c1ca804103d6113438f812f0e3a16dc28784d502820d341e586f7234e1ef433b94a089ab0e540a0834d0dee449c4f2434d8e3a0d3486e865c82830c1c279814083b30b445a54141a4324c441e68c3303b2414c7748703044e552c6d840c384ca01040f5844d073e0b3c097830709e6135406187430b124804532944302821eec92085af0b6e05f42f6841917e20c941d783070d951eee09780c3073e480427983070e8613542d788ac8833032c07f40c389aa09941d7804103d61c7c1cf85b9025e0c1c27984190dee0bfc19287f50b5e16dc287817d1c12069406182330d970b3c53f82d705b245ac56889e31c563b9c25f94231bd1030e37b844d0e3a197430c86cb0cf619f43dd8469013217b4061858113411eee17e82ff17560fa420e91a90bd9106602081eb089a1c7c1cf85b9025e1c7419c834d0c16197486e85af0b6e10646c644d584ca0ebc02081eb0e3e0e7c2dc812f060e13cc2d785b70a1e05f46fc858924021d5c6d49443125e0bfc0a18cbd0e860c1c26a82331a8a4e4c30787bb11fe2b4226ac2ff02860c9417e892f0e3a0b3c3288619042219f426a8d449bf337e437b892f1c13076420cd66108321c8c5e18bcb178251445dc41d9acc232945828c1703b22f226fcc44d059e1c7418384f306720d3432e860503be43743608da9291e1bfc2c9862d0c5601a40a78ef5022e00c41f484651a8936a66a88d6d1ce235026c6c44d069a1974360871d0672077c30282cf060e13cc6488a65291e1bfc2c9862d0c5601a40a78ef5022e00c41f484652451335eb5793931f692ede9ab809100ce2eaa532cd511ac23632441c8831c12426a441c6c1176d0b6e37b86fb0cba0ff436086cb01222eaa132c4dd11060b6c1cf826524024b440f58041025e0ccc11c86f7089a1c7c2dc85af12e6483c66b83cb14c9335e2f78acf149241924b9c98905a225ca441c4dd110522b62f78acf20b2358477d4883825e05fc0978041066609941cf85b70b5e0b6c0f5860525a2335c9008ad50b12050c37b86fb0e3e0c1c27988ad0796220c9888a658f7a5b740d248ad9f8a353c0ca8197079a1ee425c8a648f770b3c02f8c3121e637e216dc39f04ca480456a92d103d616240a18743008204bc19982390dee1c7418384f3053222b449786c50f7636a466184dd0b5e16dc2f6848b1dc605cc8ef80f501ba0b6c61682d721e63b9c79a4ee3873e4b4437b88ad125e0994900804103d604bc19986c50f7608e46d485af0bda122c6618ad50b6e181426e858902861bec279817f1f8a29969ab80dd14c936a6328804085b70b6c76f8f351c363d3c7444da5aaaa1fda456c39f04ca480456a81eb0b12050c09784f309ba16bc2db88ad0d8e35162f58a7d1ea23b9c77d48ad873e01040f5812f06661c742268239059e1c7c96886f704ca1624328860b0b5e48042798d4502e622b48ef83cf01ea5152456c1ad241e482c027920724b61a240c58fb514fa22b26a2c12f1a8a05fa6b0c22721e535161cf804103d604bc1998239059e) (ReplayFast.packedGroup 6 0x1f443a187fb06660c1c10b822d19ba30c43168ed71b9a3b42316c743060e18b2618c62d186137e604881750a1e04bc07e8a65258e0baa048c50f258e02423e5c7cb200936fe0778fb2986f537404e80871d210b6e7338dfd010e0b6a1edc03b2a910d8e0278c3681230d8c0ad8091047e554a048c5b906c63dd41ed850f0b6e0104097830709e6024476c81231022224c3fc8e150803412481d843f08f25f7cac040919db23f1456b81050242202c3ff937b15ae024474184b926f90d8e1ed85b9008204bc1b187fb1db20f6c020850f06c616e43fd8401060e13cc091881111261fec70a8dbf2075374670390211b7f10dc6ddc47907e913267b98e1514a640ea200c5b7008204bc18384f31f8a3b647d98123101a20b4a208e8286c70f6c2878041025e0d8c27988ff099210046dcced71b9e3b2c6fc8ed09b4b560481d4ce580a6020a26acec719c9132647f8fa921fa44140078df286c70f6c28785b7008204bc183817d1f8a4dec26483631db25cec56b4363825e010428783db02fa16dc7e284c90e3e16e418384f30f9a0d8cb4484d514923b3226ad37b1af113267d48fa31d5a3e948828f571cba242c727881087b736e417583db09921db49b844c987b636e4175850f1b4a1324287850709a9369638e86790c211f2e21f97a489ab1c7437f8321257913263ad937087b736e4a85812f07b60bac06e95c505ca0a6428785b70b721c7418384f30e3e4b4456a86fb0dee13543fd8da51dca376c77884c9252e1f2c6264da59af22f466fe8c251ccd135627984d51c0635e487e8fdd1f7637f45e88fcc89ab0a6427987d10e5213546df8da51b5238ec71f8df91c8936a69df84b9097e4ec26d2cdd11ba637146ec886f845600ec21d954889ab1ca414c84f31af213cc26a886f184b048c4e7c80b10221ffc3fc89cf017921be6fd8df5045621ba1edcdb92b8a542c17285b70b5e16e40978da90b723dd414c850f025e30942dc8f750a1e0c1c2798da5020a048440588110ffe1fe470683da9b4b36947044da9ab8a542c17282990a1e36a43fd8dbb184b3aac75d8ddb1c8e3bc461293c314a536ee3fd8299060e13cc6dd8123101620443ff87f91c1b38246128e9114a6370a704cdf11cb6270c7bf4dbb8ff60c1c2798dfd1f9a3d7c0448da52b0136a617580dd2b8a542c843850f09e636ec6d48e039dbe3bf47788ddb1bf308ac6e6c43b001d36a61ca8da89b7f43f47578dc91d722f447594dbb85d60374ae2950b05ca0a6418384f31b7636fa1edcdfd07b652726dfcdbf1ebe0414090880b0ffe53bc7334dbfac5e048c40588110ffe1fe425c80bf1d22370c5298e5a9b770e54ae290871b531f443e6857f1d8e36a26dcc50f047a08d495e4db79f9a3e6c68a8f5e9b6312fcabe4dab9dfe3d549388f589b531f346d3d68921d936363e687d10e6e5a12316d0f3204618b47944d719b9e383c6f08cf71c1935867b08f711e0654547b74bdd8ff2027c25a84bf17b90aee87782bb079518b6075862c9a8b10fc218907e99cb3a043168e4a99bb373c70a8de11c063dd49388e0699af278c0914c2d9bd636f46e78e0d020a022c7e0953097a308ac0074acf9da63a9c74e8ed71daa11047c24ab79d064ec470a4a65846a08ec1994a3d8246278c7368e4b24e239d24f1c80b10221ffc3fc9573139f12d4aba49c19b9e26866de8e131bc2039431649959b7636fc9388db691ff03bc0758df2879f0f3c72e80df1be521ee077887a915b12fc25c8ab690f703ac0728db88f77431c61647579e1a394ca9d8f488d971bcc78b46759f623c3c316c43f06a915769df8a8f1ba20d246e64557820610fc66e44d5806e397c7248e65009200f4115843f2591109602780f301050f3e07380e11b79030e7628ecb1d9e030c511439f932a2a8a1a6ced91e6238548e780871d050b061a3935a83d7409476c900524e23cc20a0cf6b1ede3d947538f031bd6012c10e810321ed030e76282a11c7102467418fb31db2273c7b94041859e07ac02083af02e6079c146404183d6030c02080910eda16bc3ac823f073e04bc38e814112e60b0428e94fd021215743658659241e0d32160c39f0282353c0f5817302ea16dc02082cf0c16257c8ea414183d605d4061804101221db43ac839f059e04bc38e81410a3a04a437c86fd09c6042419d892f23be019c132414183d605cc0ba80c3008202443b685af0eb20dac11f839f059e04bc279844b0a16501c3058a910676254437d8141147a483c4bd855b07ba0cdc2348baa82830bf438e8143058224bc92091df0bda019c234914902810b062258651222e1d0c16085ef094e0b12160d117035a4334162887b19ad07ae0f5850b258e0b021a6c5ed03490b6e6fe8ebb239e3c5a160c5b705b6010406180910eb20e7c160834d074a1eea1a6c0c301220b044b981eb0dfa0dac020823f025e0cec32c81df01060d3487842c183d6142c2db82db01860244272836b09be138c37e86f9008216bc3ac839f059e04bc38e892f248217b41e7832902fa0b0427184df2b5608fc16784190cb218645e88082879f0cec0bf8265003a5a5216dc10903d50b162f58a7d05b507ae061804101221db43ac836b073e1c742db92ed03d61e148d282ff058a128419b96750ab6179c09f433788960f743288424858b010406180910eb21c743b692ed025e))) (q (ReplayFast.packedGroup 6 0x1f4439b86ff063e0b0c06184f3060e024413b964702820bfc0a39577066e0c66091880d105a30b488484008283112c07f937b02ba06545f882c30282030c0918aab10221fe418c865b1f790c666d88c2c853b142c38e85b90f9a1e143e887370dfe024418f964708960bf417f804304ee03fc09787b5053a08ccbcc8bf10c5e4c640ae897d028d0a762dc87cd0f661ed42db850b0e3a1e143e887370dfe024418f96470c06112c17e82ff15221d0c021827701fe01049bd812f060e13cc1428051053a0fdc09d83fd17560c640428c2d08021374821811d1cf910067568cd71cb90fde02882c58cb6020a14ec05105fa0bfc1e581470f923bd48d489ae850b1ecc3da968907960b1c34484ab038d09de0be850b012216e4097871d0fa21f343c287370dfe2a4408b836906d61da414282c528de0a746178276858b16e43e8809102fa1f3439b811706d6142c38e87850dfe0bfc16281950802066a162c50b0e3a16e43e687850fa21cdc37f8091008605f408b836906d60a1419785b705890a1602a8284858b1c743c286ff073e1e1436184a914820f7c9f38bb6853b0dac1b482ff0f6a0f2c0cb8051262626bc142cfbd07ba3aa213bc5b90fa21f3439b8091008605f408b876906d616dc16186c50f6a26541e482c72e0e1a24a948fb5038f22b455541178e3a0a743ba40bf8bee4e52021c0430476024409780bf01fa055c9d0972105d2071c02783630302033415895b121e24bb41fb80311756045a0e3c043047602fcb9092c7008608ec05f972101fa0ba4127829904c64e840ab817302ea02442d785b9025e142c7de81c7058a09dc3058603052909de38e827705090b1611d92cf04765c8407e82e9049e0a64131873b0e6e1ce461782c514fa17ac74c86b31c5d0b169d095952746129a142d3ef0dfd09de38e86f70ede0dd20e3c12f0fa21f343b486c528de0f2461782cc817f010c11d80bf009e47a4ae240bf825e0a1405f87f105c902fe37d8285017e1574021823b012216bc097871d060e13cc14c82c504ee147437a84df0212457c49781a52dbe17b415782ab14ca04bc19d81c7075e0bac234806721e109de38e850b0dfe1d6413b46fb817e010c0978a65050a02fc2ae8043012216bc097871d06760ebc37d851d0dea1dbcb0a46fb90f6585438e84f30e86262c3b787370e72445c3098a4114fa17ac84084dd1fb50b166a88d41184a351a142c0bf008604bc18f817e84ef08ecb0a837500d247a205fc55d008608ec04885b70b5e04bc18384f327a603eca85912510b2098c0538277050a1bec37b86fd25da02fc225888300de1d0c1b58fbd17e2156c3aa8ae5091657fc16286c50d152b965728ef30246202c40887ff102e20fc3ab936b0206405ca9090148eab3f4c7e78f171fae33dc75d40bf847602fa2aec043025e157442c875514cb0ca40bf4a3d88f256043fb889107e9273e33e8257049e40ba3aac55d0b721f343c280430fa21d54442850b0ed24af242cc17d27a60cea2aec0430b721f443b4823b025e0c7c05f817e89bb17e48e38d88817f2944a854043825e010c0ba8a6509ba5c82021c12f1ba205fc0488043025e374418384f3075e0b9405f95c52c4a0acc10b823d0aba308475d8edf1d922164774455d8aba03bcb1784bf098617e4a118e2c8abb00dc7d08f5f1faa33740259388817f0b9414c80bf1d76273c72340bf90f60b9414c830709e62f44091880b0ffe58bc25c85f9017e3a5a021c0910b7204bc38e87d10f9a1cdc3ba826901221c742dc87d10f9a1cdc3ba823d075e0bac06e82e50d8a421cae287850e8604bc6e884f300861574acb899508025b5a4e7ca3d139d26563c283c91b25157614c89950aba273c51e8e411c7638cc71e85f9020e52f251ecda9139217e46ea455dad120a6415787b5139e15746e28da91c6515762ae8e411c8610f42fc8f848abb36a42ae85f71bad273e71a8da91b8d265675a8e371d4a372421e808b2f52200c40088c9238228f42bd404381221c742dc87d10f9a1cdc3ba823d075e0bac06e82e50d8a0a6484395c50f0a04bc6e884f3132a5b5c021959708031e146c985e70285010e18381231af2202c40b8401139e377c6fa80431bed2656048871d0b721f443e687370eea08f41d782eb01ba0b9414c90872b8a1e143a1812f1ba20c1c27982af0f6a0f246c981231016204440a87ff0ff223344ca8d892c5e17dc25c8e292ae63a526d5c8ad2c5d26565558dab097e53bcabe89949ba305f49e983329b9b3ab47ca8fb1043e19d266ec0eb01de37f2618c0872a6d28f625f809e89ab4e2c9bb44019cc239240218e5e8243381c6e78e131c16378411590068123024426a8121047e1db496741219bf216e426a8f75012205cc2878041025e0c1c2798ed91c2a2b5c082812110221fe4449840093430dec56f44d5812205cc0ba850f008204bc6fc84d50c591ca621b83f28c5b40cc812903b1db238547b9890b01d611e49a244d59bf202440ba92d10dee2b540b9850f0b720104097871d09e61f443fd857f0b0e1ca431683070ff61f443a18c311b720c1c3fd87d10e8630c43e6833302b2048c40888931ba228f407a89a119ba2b6c14c89cf09aa08ac7404cdd8246204c43a8ffd06cd2686709822b134128f60ac8083009e014c51e8cdc9863056406e805f010630c40298cdc8c5b) (q (ReplayFast.packedGroup 6 0x1b3c78a4285a20a003e279800e84ef1b3c6fd41418d9e3f2a090c5130a1e029404e876b0ece1c4c00b84f311fe048476590211e52408c9ec843b009220441aa897102ba3f7a090c09d014a143c00b87130ece1dac08b85870b1213cc0a088ff024209dc6dc411782ba045a13bc355001e3cb2134cd5f08623f420dfc0eb0ce902960bc80a482bb085c4fc8ffc828310dc21f9038822f088c1158fe4814b143c04e87530ed61d9c3898743002e13cc0528123025203bc08b86cf1e6641540248103086e1fb410b82211ffa27e47f4411781de1e142798f29204205040248103086e141c3f686ff042e06fcad240a5814a03bc08b815d044e1b3c7778ea1007610dcaa4415d81de3b5c74e886f1da1045e07784f30b6e05f408b8e2b02ba089c879835506223ce20aed031062235e2052c01709e6441487e826502ba03c42db817d0149099675686cf1d7105766af86cf0ce905067948fdf204601242ab41299d961b3c76e41239f461b3c7dc411781de1b3c21f822b06aa042479540a59f4a19d418880a482130c44879409d8ea61d9c3898785002e141c287809d2579030e026804b1e41029626284c11735027611a96b92b49017e029822f0105010e87e843f086254a47e8404180823b741128ebe8083088c1158ec2802f017c00b901101220274097804300820c1c27990451db23ecc0778276813b017c00b85b920221f342dc87d10e86010c0488041025e0c1c279815d00be1e1439b9597002e013c079808f013a0dac1b480830286137c0a0409d81221cdc0be811680bf005c0218091008204bc18384f300be02740ba8173014a042497680c3208a3b647988e151ee610f409180eb01120d5440891cf0ff2257ca4e860b097e41243238c9081871d0c8228ed91e6210f40818cf708fe410428f852729ea411a052c4f3060e010402180910e3a04bc00b805f013a05d40b980a5208a3b647988e151ee610f401b8123009203ac04493891022473c3fc895f2afa560425f903b1922182c3239048814b03d439b92f323be37940c492fe813b017c0218091008204bc18390451f663b647b985f901de52b202fd713002e010c04885b70b72010409787d10e6e017c0ba809d1d9a3a9c06189f71bca59e46c689a11d9d02762dc87d1025e017c00b80f502e61cdc3a18785009e010c04885b700820c1c2798123102204a41ac836b06d21da44fb8de5010659e40c48d8d2e0e59b4a0580d92a120214052844f0a160cbc3fc80eb15be02745ee8d6106f609b47f14129812205d409440c3825e030a02fc5b90fa21e1439b84f3060e01040218091025e005c02f874302bb23fc1348123102a233440887f902ba0994abe84bf2c5e30e47d642699da6137475642659ede13747ab415d91fe37cc132962e80bf013c2db812f02fa03cc0478fc500be0dac1b480830282138c2728f251e150506097871d110a1b4c5d5405f825e1c74968833302ba1dd437e81e123224bb200bc05f002e05cc0218041025e0c1c2798ed91d06335c70a405f802e05d404885b9025e1c74b89805f00a2052c7fa92d115aa0ccc37b86fd027e1f443ba92ed035a08e48c840a593d635c202fc5b90fa21cdc3a18785002e05cc0ba80430122010409784f302521da402f80a51da6373c71c8ed7087a00d40438047147a3b44285832f1d7a08949f0910e814b13cc09780410086005c0b985b90fa202440ba81290ed2017c1838123101620443ff87f90282122c052832120e60a14ab9937d1bd502963fc8d6126fa36f405294ca828313cc18380410086048c40887f9002e1cdc3c281730282142c13482859b7a39549ea8e7884d3142c27983070082010c04881231022224c40587ff025e005c0b9805f13c6383c6f58e0b087a4df425a83f4828313cc09780410086005c0b9805f02ea22140a083211b7a392c72a80a51ecd017e02f80eb138105061b4836b002e04bc0b98043012216dc020830709e64bb40e381ad1f7a335c6164129825e1cdc061c71d04d21dd2052ce691ced005e048812f0082010c18384f305fe1c74048812f0282147408484df09c61bf40948041008616dc2d785b909e61f44061876906d20dac142817f0676050c3e8874326f60c1cb44831927a23c9486880a7014a005ca378a49082e3b346d58fa486334dec6e683190bda122c1fb84dd1da50fde091880b09ba1ffc73e937d1edd0c6614e962f159d0a162dc80c301220504094871d025e147426f87d106d6050c08485b70b5e0e546d3426589ba12fc7698f6f2fb2383a061c5b90fa21c74048812f0282147408486f50dfa010c2db80410e3e4b443ba833902fa488c38e851d0dfa1bd43e8877506721d0c27186f902524dec18384f3050a014413283f7018635e418c43f78f6a4dec18c829d09ba58bc7694319880237ca142c0ff02ba293414282c30632030a0a0c04100860244097830709e6050417fd37b208a3ecc76c82778bf258ba0a0c277028204bc0bf429d8bee17e482141418a161c742dc87cd0f0a1f4439b86ff05fa1d0c021827700824dec048812f060e13cc18f9647028208ccbcc862f041a0a6461684011b52137473e414189e60c1c09780410086142c13b85b90fa21f3439b871d0f0a1bfc18f829d26f60b0c06181410336179c6c6928d185a35e42004141825e0104021829d0a1616e43e6871d0f0a) (ReplayFast.packedGroup 6 0xb363528b99218234f4675815909124a240d786890ea258240c482e921a20b326c4c5e12ade05fa3e4c0490f9135e622495e49ae33ff406187ea9ac3113432e807d0b21357e218843f207d351e944946f2c1e108c017820c87bf05f41ef4cd788ba119c2de43df8002162c3c28cd707bd34be0dd8f4a87bf0f7c3d986830002162c3b3875d173234bc33b90c10d8a0ba414886c3285e1ec46a38199073d351e0ac81af075e0674a7895a49a5f00042c586c50f621ecc3e28d3d089216340a78199075e0ea454b8a8915022a0c55995ef14e533de4e9918c99cf06646114cdb952e2a04541959f15650f7e1ef80010b161d9c6ab4cd7829e3a1a61ccbbd17762f047898bca985f13748c64c2d8002162c612c7c50b7a0f862f085dd073d057614191e4822f045c0ae8fdf044a408a1efc0010b161d9c3a9875d08921e141ef858d00d2309496f802f07c200b469783af23c530963c2847d04f10f7e224840528a60f7c13c4c218102500a5eec1212bae5b5a5bfc23d06c5299611a836293c7056c532494d845e330a3a8c67b25b5174e33b96da87431c2c5c84287888a10a213cc279050d0e3e9a193e90b2508163678dee83b308f4ae241c383b22c12000c3a113c60002007c71b284900060078159000208140d780790ea61c4c0e189f70f0a005c283850f0dfe4a4495e4305873a2bd212fd149095108567f0901d06263b32102c00f02b2000496941c3801e05644fb850f03f106b65dc84bf1785049e5bf8fee8003003c0ac80010bd2179c4fb812725122afcb07946f241e08b494692bc824f003c00081890f6a1ec42f485e702b227dc1828f7b1c0225346108017024e528c16181ad071a0974432838f252219f412f806b244a49120d6d2370a39049e007800103121ed43d687b10bd2179c0ac89f7060a3dec38985871c02253461081ad0f0a005c5ee8053219a070cafe82c9040a096c87891e30062049c57885d3239a1d420e1c2150386142495e4c21801e00043da87b10bce05644fb83051ef6161c0d6818900be0b9417582cd046a19f48154c1fa39a4e5a5dbc4b9177525362c38189035a056400b8395076a09745db8259129a0b225dbc215002e48dc60f81c9176d307e1728bdd8482483c5cfc9d1173712e44f44305801e056400085e713ee1eb40d685b92ce60c143e84289851255c24a6c05f28d90c1600b87850b0e1c4c4e2945303ba078c284954f060900060078f7b0ece15fc2c387531c0259b45cf894d2a4a52040c383db157e583c90782071736005c55f86c3095647d48a483b517a244440004bd1a39a26825cdc00f0afe161c3a99525030e0f6c3b3960f2cda2b6c3618b9b02e24f9c2554b9b801e05d41464b978cf658fa4a6c00f1ef61d4c7008713129a2e5cb36801717a20f1c5cd4bd18f861a0c1c7966d035a1e1400b85070dfe067460e80d8976f1c7c5a889a10e165dd449d884d130e38625cfcf7b0ea659b40078e010b0e15fc3b381ad02b2017c172960f173e54940c383da973f59ccb368017173716dc28e4b9782ea003a578cb8309722e2a572cb3d05a22bda56ac08100da47c40c395248ba7000436785d2938348a4648494d93822532567cc1719322f245a583b9289125363c28f7b0e261d4c4a64a65a976164a51ec037231927e601890f107d127de3b395a693d7053cad3859301021124857871b2b49278e2bf8f7a938316e43fd400f801e3dea4cec1a122163f0a4bacead12ea3e8a2e9c5d31fd50c6e34786930635003e00787531339268662684bf192526760a7857f0e261e14a1e4995829e307a4bec3c912b30f1c28ec51d16a122b6026804b008e39ba442c23504fa4a4437f488384fa0b92437c44d230d216634d95c28fe300dc01d80351ba51f260268e4c850b1acc0d088310f920a1411382211e310a16359828514ae12fc7838e9f2fb2378a3e4c1a1105a203402493d90f92336c14247c9844e088475f475596322bc238fcb9f09722e5a165d08705951bee10b82131ff91be607b836305be035406d8029012e109cb91411782ba045a369c0f111fd011607785f7008a4632359c037007200d46e542cb859646642c9467595020b4453f455d894e11141ed451d8a3a12d45dd8c5f1706256460445578d9e3f1a0dfd10504ca06fc6f9451d967631345dc8c0712b22e02272c3130019138e22e84a889bb10c44ce44c1868e3cf223fd4d10bd25302234c08b1ded113e113821b1f2d100607780490272549a1fec0f3011e406c9d7431986324082142d379034620b4418880d14ae0a1402493d902723baa142c1a3105a20341428e9e87ef14b408397dc85ff0bfc78743f5838600c21edc6c30956129c232842686ab03bc0d1882f10621fac52b899c81870124061400f801e3dea19dc6c524b50a167e1962f1e0a0c4c7804269a39a48620a0d7b9026d04863c287af070a1bfa052c2cf0d9e09940918f151f223d747e38347219502763678268801f005c38987670ed60274287812102ba0294078800f028105761148221044e05747f4400f8ece003c21b833b09e6559c1424277810e4424bca882d05a2339a007c27707b6003c197c6cf1bcd09de13b832f06771b3c7a1432f806a5522142c51305090c663679054850b1b3c77742778d9e38820a0c50f0ece43f43b3876b014a143c09080f1013a0504142827685ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaf45528ab314fe2a0438492e8814b451c9c180a4819f2a945598a7f12062a5a052c6c30f0a157484e80d50cf600a49189722813b29240674043800a4b6400585dd000212ec3fd858b0eba16f4093800b000a0004860956f02fe0e540498b9905d61b4c25d87fb0f0a1b0c2ee87b51eea162c3ae8043093e16fc2b0809d28de0bac55589570342042c261882f2a0635c204ed105014a02720dfcfb11eae37cc98687f72af902965558aa7126a2aca021c5bd08ba2e642df85610952101c0df817f090a1204021827b13ba045c555895b098602920dfc395019d042e1ca8aa5155629fc5538ab315522ab438484d11a4e1a4ca2589350e6224e456188b905da042c28084c52bea566c18383b4819f2a945558a7f154e2acc55484d11a4e24d4925937b117e14c429987351e790276369809d037d001600585e90126001400082e70f0a1b0c1c58fc508ba12943088199078e1ebc53080d3019e12ec24087fb04c20704017957a8c23053c308814287170b9c2f48785032e0e2c2538611a8ae2912002c00b0bd21b0c00084bb000a05541cfc58d19ae2982020c5b309e1001600084bb001636341e483c70b161d743a98743012643045cc82eb1eea1fec6d8839f0bd21b0c0bf83b50c2211742528a6100824c6c00240418f0a0ce44309216800b065c067845d094a0ed418386d3175654741ee80411ffa0012308cdb10b7a4e9c23384ed22a61294530833915b655ea25dc7c50b150e7e005800105cf17a467590c10b161d4c56a412996fa2e145bc81611721002e09494a9025205e41738001173236c4860812902aa020c944920b289e162c3ae87c50ed61d4c3b38093001612ec1cf82eb010610b4b36818701b2084c0428ffd018658cc2de85970da6279467b82ff1eae3eacbe18fae89770004094944f0b161d743b3800b09760e7eb19839e897705bc0cb42e780024304094944f0b161d4c00587c30d8a0b9c0bc942e85cf0b9c06d816f03310b9e0ce839e80833ff402041df9a7a1222094c0010b161d740ef89950002002c2c587670ea61d740948c1f05ce0ff4b448c2285cf024c000800b0b161d9c3b587530eba1f1409481df0f66307c1738c2288c719f44bc43c1874a0f2a173d0c117320bac3c2819705ce59b418c8d4708c60254143821302fe0ed418392e70fe2030c7fe86d3185e010218cd01b032d077e09480010b161d4c00596d703be0c641fe819b18450c6600081290b16002cb6b81df285e11242c6814f19cd077e69e8173285d04a604980012182162c3e2875d0ea61dac3b3800b02521ecc0ef831902fe3f1405a802507160e7a18cc0010b161dac049800b0ece1d4c3ae87c502521ecc0ef8319076a265418390c102fa2e6425d81c705d61b4cb3683c089775a240e3431982520f1c1cf41df8b7a430469e956f02ea0b9cb3686110cf630b2094c0010b161d743b3800b2dae19dc3e285bd0d0216a4276960b0c21002e000858b0eba1d9c5d4800b02aa0042005c0010b161d9c3ae8ba90016053c008c3ff0b19002e5d4809300021ed43d6858b0ece1dac3ae87c5183e00440058043890a4c1a020c6d31332010a005d0c117320bac369858b060e11c43a18887034220b48e0880d03be0ce417e84bb251a0014020959b007a58c4005809f1bb900160d0882f10e220c41b381290632566c0028138897751bc10884ba83bf43045cc82eb260e0c1c946848328de077cae884ba910f1b4c132910513320bfc0918da724b23ac21e0c0d91a8e25d4013821113a644140214011983e43045cc801102fe049e24284870c21029697080a480230bac0be83b506f209740f486d30f422bc405281a11056221c4ba82990782049c3678ecf203e00447f149759a8e084c14380c31ffa364a160cc390d1e2f2a052d105014a0b0225dc0c31ffa36ac26284bb18ad0b0613282ff024625d41608fa6983f0ffc675409988c6026210acc1f0429309662284b918792ea60008ba90b152a3e54784b915190e2eab58196841351bcb078209057a03fc90542cd871621949264093859a02cc0494465aec231ba1efcbab21fd024e00080930b150a26b968c6881270b341ef80010f0a1d4c3ae90c1173236c4144815502d630946dc87b31b120554905875d0ea61294253867b01261194a618ec120964acc0184d8987fa36240868da89b731e14a9283fd209636225d4c7c5073e17842de428980021d743b382cd0f0a0a2435e8dbd1aad0a2661282cd000236c43e2875d0ea61dac1ef878502e616f48df8db90f663714233828914c22ea4b914dc5859a1d74612875302e636e41fe8995032e0e7a6decd79278136e63a982cd2a4a0ff40cd839e9b6301b4034858c984b00046124da9ad120e7a6c4c39f0286065a144c28906650b36000858b059a1d9ca278d56859b00042c582cd07be43045cc83272dae36246d4817e9b57274c6c980438086369a6d4c6a51732430469e8159035e12241e482e90ea1369e13282ff009248826c4c3df00020b342c5876b0ea61f140bf858b21822e6419396d719d605640d78ad507920b9c17485bd0ea230b62d486fd21fe14721f3c2af05d10c9e36282e90ba50b36000858b0f8a1d743d683df0f0a0b34760944f209630b435285b309120f9c1939608859b00042c587c521821ec43da83df1b1216f4166817e9b2733dc26184b718ad) (q (ReplayFast.packedGroup 6 0x267c2f687f708ba122435286752082075c81d4043926a43045cc8011014a0004021847f01665d04ab782e926f6122c33a8fb31ee611a47414043814a16cc00080a5126a162c2dd8b9921820ba4008956f0e6e11c43c285ed2dbe1b0c021849f01aa42740148027004a1a9427895d50156162c0aa95db0b1a1c74226877081571b4c3c2817f07820ed41c2820d2886030c1a68ad71a8a255a021c45d091643045cc82e90b1611c42548ab70cea1a9424493c52751004649a858b0e6e0004497801108fe2e64052878502e602ac0ad876500861ee41e381790379071643e9048837b02cc054817d090209840e281bd21b1010e39b80428157000405289350b1616ec0088737125e11fc0b985e10bd216fc05587b903220f1c05980a90b161e140ee848104c200bc01581c5174d07768608b9905d24dec2c5873700021dc46a3871d050e084c1da87c91ffa09a2055c58b0e6e00043de81950cee053c854858c8023029449a858b015656740ad8765002102ae2df80a5126a17a42f081dd032606442c58737000224bc8608b9905d225d43698471015605542c6920b085a4a2422687c904262b5c7fe834b069902ae2f080a5126a17a42dd85bf015607741e381930322162c39b8001125e25d40bf83b50e3a1dc4328824c8583324c62b8c811e12319a126c0010b161cdc38e877102fe16ec8608b9905d21e1414382130d3a0b04bab861908be346c12684f085831f2430582798da60f946c99099271907762dd80011732162c39b892f21820ba44ba91a70f7a0a1ca17944f089216340a7815b0426030c3698ad10582216c4308103138a3e82055c0a5126a17a42f080011732162c39b892f21820ba44ba85bf12f21ee40c8819303ba05fc05583af23f10776352944f02f61d4424440ab8b761a948608b9905d236c4000817f0156118cbab829108be2b6cab081dd21f2093608080c30fe21b4c3dd89c51f9a37f47d98f5f089e3452055c0ab0d4a098c0008b9921820ba42c58db108e21e1423e928d0d1609e43e48251049a26543b0949f006204043e486d307ca1eec4e2c2c12b36364c1ad938c932b1b4c7fe834d1a8a23b24bcd67312ea162c39b892f21821e143de942f0ba611241d7858d029e065406c8029004a3074278946292eb162c39b8d3d285e45ba4acc0ed20b5255e7fe834a926b16dc05242699b263efc13490de910f3d4c3678f3090fb401430e90408ea71a0433b875290c30d3c1a4905290b73cfc79383451e691d4e28792d68b13087480545078e1e4cc2085c82502c9029609380a50bc2000408582cba19216f20fccae1192102962d781f9014a16e42df850683f3029408585b90a1e144c04885e903f205fc4be8001234e50143a941f9814a02444f1810b000216e4287851302b205cc0c595a726920b2c31686cf03f22f4483340a5824e144c08580a502fe162439b8511012200042dc9719125e11fc000892f12b2010e3c280428f5f2bfc1ce8b8a814b049c39b810b000216e4b8c818b125e4d24052475383f24af47e289eb03290b2e0fc82ca8e3f14145a8871f14e62682308c0fb224a14ce03587188a0f18445584117957618fc55c410b8216045c289858a869b38543678e30822f045c085858b0a1e141c288878501220d34a02873d110a4b14165434d938a0b2a08bc10b0b1616e4000810b1842162c2838511012216bc0ba817d022e0d342f686c3093e14cc1c5d405071514ce8d3873d21ba18ec1c282bd28f628da1c5c4f305090d362c584f30002064c8d39405050b1b4c16d41178216162c2d7811705090b6e56b800b133a0b9a142c39521d9045e0ba810b02fa1b4c2c580910002143c2888285029e569c56b814f0002569c343858b09e6308488d860f13d6045c1c542858bd205d4085817d0da6162c2d780910002308428785070a2213cc3c281950f6e1ee41e386ff23c60ed488d8c1d2ac2098c237834d05b614cc1424611954e2aa455992351541042e0bd810a8a6709e494842bb844e463213dc78509360aea085c12702161cdc000892f17324304174810b21820004b8c85e10e6e24bc13d819301b21ef401480270cee16f41d8870f0766573213dc53302162e6400097190bc21cdc49783950f0a18441e385bd02fa0ec4387879d076647ec226876d0cfa27941db827b00961fc470a903b204a3dcc10e8d148cfb2c448d246119732000439b8195029e163422685bd07621c3c8fd453382161784270ce010b7909de72d82771be11376217918c897703dc38c43e59f763d7c8b58fa121c2287475d439f96a214146b2887d11de23f499b8b191615042e085812687171374be782e79db21b3c77e4127954212fc555410b8122042c09383c70b720ed213dcb510a0a1c7c35789e512424774894412782161cdc00087bd0cee02442dc83b504ba143cb2a410b8e6e000449797192ce60ecc052c0910a39024e42d8c24808750f40ca400ba1c63eca002c4e12e69000600084bb000a055400586c3073e000425d800502aa002c2ee944f13ee162c3ae96330b79001600090c10976010c002800b0d86024c3c287fb0fa21d4c3ae96d7076e0e7c03f80a5021611748fa84a5024e0af4b07921705da033a093c04300161b0c002800109761fec86087d10eba5b5c05283ca82170edc36187850b7a52d423397352e461bf41f292172af6) (ReplayFast.packedGroup 6 0x2f9468343cba08e500455b439f834233fc41582270ffe386cbd48e88871f40d4798834720490e2e7988d8b1db10c963cb875d0fa1090612083252a990d96a2e83648143028416897a886cb1664630433ba0f21b3c81d4331811651fa13bc277015702ac0d043279cce4ec46fe431b9abe20d218cc48d20810b7e82c8efb05be0c4c7fc42e181d64d1216fd059208e3e1c838885d1ea10b6e8429046842b08545cb9758850b3a649d88e2e84f31b1cb738fb4849b3d6c7db8eb71f1e28747ce4215972e0a4434184a4840b195488b41eb9fb21b3c7d741e383c6003a0e4c2e105be020a05ac2051bd502460f19452804f00dc1b2401180aa54e420e83f4800300040088091227a009a052c1c9130d024604880278b16144c01340918022000401381550122029492080b52482120205ac73702aa146413c40a5800200440528091004e48fc0bd86830cee490417280b5052906964579410816b48fc92082e50e6e1e140bd85130d0606940f392a4814b0044000923f0d0619dc920802702aa52a404882e527d205ec0bc816f052a29940cb4091804e0004008923f02aa144c0528091089a1632052c179289e50ba048c0270002004491f87850e6e144c0bd81790ba619dc1388681012222bca08895f0661024622f8770804f000400892a70122009caac92d9031a1572013c0010022024410a8285071e0004008802701224a9c0a78143004a0a14052824d135207ac05a40a5800200440488215004e5304052937b050a162c27982da850b12a40484215a7f24b620ebcfa11f7628747c9409183ae02440008011254e08541424293889a464a13cc5870c2107ae13c850f1ac1075e0f5800100220a14013817d06764a9c2ae8fc5012253441319559057a0a640528c21280a56cc0058ffd19fe075a142c1eb01220cec0e342799ac221bc28892c483d70004008913d004e1cdc1fe92a7050e02440f542718e1e1e7a0f5d13d195e2a8a0d2c6f10722069206dc0e501e23a0a048c00100224fe4013809101b65304b8c858a81b702940f54091800200449fc8027254e13cc06d80a502fa02446109405071e278c109800b05ce2b5c0eb80ed133907ae008819681b7000400880270e6e44f41fe8197014b05cc013c0270676036c052800100224a9c0f58215aab2157415982e527d24d0c37c40db81b6009c0008011254e0e2c2c541eb814a071a06dc0a5004e5412020c0410f7d0296013858b014a05fc28784f3000200449fc8027254e3084a02838f27e6084c967834d05ce10b47fe8ad70c5a041490e80e900961fb2052c027000200440ba84f327f24a9ca02838f050901063e086f72669009e06d815b0022000491f844f004e560ca1740278002036c3b680270022490402082e5060e02940088001089e009c06d924100820b943b68307069a0b9c56b81eb0b2e13820f5c1050112077e0b292e5104d01060088001247e009c02080db06d2113c860832681b7000401380410e6e1c743b8844d089e33ac0bf4041800200449208027075e1cdc97f923f0e3a036c020913d089e50bc22481df060e4a9c1438b990b1a056c3b8860b0426030c172821504e2353c0f5427185ca17dc13c42159d7609849ad8f1681b71e140a7943c8083009c0ba83af0002004492082e5060e01043b680a58da6002c56b973b05cd01060008737004e1c743b8863d089e05d41d7801124820ec41d28395247e19dc97f83b7227a43041e5831b254e065c18c80b7005229ac0e48ad90a0a2d441f2839f13ca4dbc17988510eaa212c1384027804e113c0008011247e50bc22480412482118a020c011000248fc341867700820a4c013899b227a113ca17844924821cdc052858d02b6085430593a8814b009c0088001247e1a0c33b804105264bfc227942f0952112492092a7078e2e642c6821302b619d40eb40418002004491f844f004e50bc05290c125fe44f492080db0e6e1e1406c8029004a3074020946281b70f1c86080da879f25641e740a5814a12a639b8785029e56840a140a580020044953913d004e48fc224844f03be4bfc1db9241032e16ec5cc858d02b602941d48a8f042619d490f41df8d0219dc0ef4481a7d21632231d3430b19075e8198ed9204a0c440eb40278002004422780270e1e48fc340845f8dde16a42de4027889e2e648fc845f0002004489e844f21821cdc3b8844d0b1a053c0e3913d02fe48fc33b92ff0e6e0c6401480272b9a0ecc4be445f889e00040ac8737173233ac226836d0ee1113e2db809100220004227913d038d113e2dc801100024bfc1e3913d248214721f2c50504922d421e0cd130d150cee2db858a84f703840738dc2842b2bc410a9219239a47b2134caeb160e2bccacf8aec84c33eec78b83491f4109362268d610cba08e485141dda34e0cea0ebd0051e6249c4812416983820832055c82b105a1ffc8e0937d133e370a052ca81152e2acc5398a82813b1b4c0058ad7069a010e0d08169133d004600880a5126a4304ab785b30bda00042c585bb0e6e010c36287bd23de2e642df87850ac202ac9fb809d0d3a09ea04ec1bd080e02720dec45d1f6902ae3c282eb27ee43ac2f64043802224d4860956f17320294238800105d2010cace815b15ae1634905842d089202ac23f80b30cea410481d8e832a76075c40140ab95ae002c238834d0b66))) (q (ReplayFast.packedGroup 6 0x13411380e9085e1fb2050c00b013a053ca1986870a86113414582e7058a02740058549029e50cc0678215089a150c145868700a2532430780ff17e2020c19780a085cf002c0a785b728650a2ea6484f31ee63b6447f899c842b4ed4194831f281e19e499740a18472028204ec17d013906fe61995cf1d190316045811c813b0274173813d0a8e05ec2a1853d00161d843b687670e761d0c062828b037e3ecc6fe838b08f208543058fcc8517031404e82e70a8e150c0058585089a06fc14582c5842a08e465c8092842b024c069821522210a2e062800b0eda1d9c173854702f6150c47f8f73208e385476c9025208204142fb8035009a10c4acd947106b606b20dfc2e700a2002c2c2844d01fe0b12050c6b3079e1ee405040c585ce151c2a1800b0ece11c406281bf1fb63f4c6fe828b1ccd06fe06282e70a8e05ec2a1800b0eda1d9c2c2844d037d0b061ec842f082506fe02881be81430f2c05082d705a60e7a050c7f10c1e06848c6882d23820e242178e910142388a0dfc471195e03fc16081bf17e2020c197823913ba183c1e783d588624632062c471013a0b9c09e817b0a7a002c3b0876d0ece1cec3a180c507173d7c7d98ebb1f7637f46b68089020a089c074957d0dfe1fdc3f9887110460d9c9758163060e3e4c1bc954c818b002c3b3809d05ce0634b2794690a8e150c2c2857f01890e267c1957d1c4d0d3668d954c818b1d9c2dd8471018a0b02197c22727190b067b99047065e3852062c767089a0e5432d8cb90d9a0b042fb80c4814320ac41687ff2382028219dc5f703450c6e23882de824320ac40b891f026e04840838dc685cf027400587670afe0b9c18d85e501250c6e04981970332128485280d326e60f3218cc82b105a205c8e082ff2aea048472942ff9bb6247c6f442e788e2002c0be817b0ece0b7e28f82db8da609840d0882b105a205c8e082db1d4604846ed42db923e3c34a4e8de8813b027409342659132104a130cebb1bfa3d7c4258f1684833aec7dd8f171f260984189935a816b03147ed409d8b6616ec1ca809d0169031671781231f0d02d62bf84f0813b16ec0be869d0016196c238876108ba122430583fb013a150c2a384a50cfe138204ec48b02fa05ec005876d0ece027405a8ebb1f7637f47c9916b09ca3c5a05ac00b02fa1614226804f0106106405a800b089a16140278083018a05f420c817b0ec21db43b3873b0a3e0e2c36682410a72099413bcd411ac6354402d8d5a84cb013c2508a190dfe0e245d594e719b5090628f838b042a19d205ac17d0da605ec00587610eda1d9c226851f0a7e14eca0d80b51ac606ac8e18d5a816b12842bf873b0dfe43d41c483d505be17dc555409d879e2adc13b83268017002cbe3817d016a053c0678175069a027423c833a816b5f1c0ba86d30169033e287969a801705d40054045923e26fc40e400b808a033c00541eba14a16f20dfce2727623a4a091cf6d133d033e02280cf0a860b6c2a3817b0afe160c28f81bf02fa351417380370da6048c0f586cf063241042fb804d034651c441586412b2107ae83f8a130bee10140d183d7105622649cf41bf85b611c40be8123869a048c36783190bee0c6a091d07f0bee02c2067c045001601140674121905620b440b91c11e2204da067c0ef016b002c28f8ad7110e041c0a0405baf76247c25f845e808b05d43ae876b0f3216142bf858302f605f4369975d019e59ac022813d0a7a151c844946f22661bec05a94792aee16f4238805b1332048c7cd81bf0d9e155c7cf829b1445016e36989d31b26016c3e440b580a20f1c0c680ff0482020a022d75d019e179c3d0817d0da605ec3b585850b06147c022910504ca07ac17f891f1a96208425b84c311121752022c76b02fa033cbae85e70afe1e642c1885d0b7a59ac36980b528de048437d8044865f17dc9e7404593a6364c02d804513cd02d60bd817d019e5d742f3857f0f32160c0cc885d0b7a11c436983c70bce147c0d0882b105a205c8e08867076a098c05180b5065e38446f085f723850cbe367832f123e3762433c75d0a761e142bf873b1a36577a42ec5e70e76139c42e855e9097212c48f485d8bce59acbc28936909746e4abe4209820e04da067d75d0f0a1d742c2873b10ce5d743cc857f072a033c2ec85e309e1033ebae87990afe1cec1ca80cf0abe139c2de84f102431174b9140cfaeba0e543cc875d02fa212c29d908902420bb41db85850afe160c1ca8a9715662a9406790ad0d1e1e4c1d78cdb12722a0c1048aad126e2a243998f411551212e2bf94792aee13c23e4c1a1231a20b4026804b0006470404f8e048f830e5427847bb951a172c54a47b9897a46323cbd4e91d351d5607081a28df31c0c9d246e781d6423a08ec0ef02390f9e11783e68d131dfcb32468181ca4f2232ac693266d0c76386831c8c6f1c6c7b1401995a60062048c65b012118c61168d2e8c5b178457345378dce14da308c3a5235d0d2e073834a8b331c1431845878e8247622aec74123a11476344919c8a3333cc25a8cca87173f9c1c58637204913c65528aa315562acc55484d114bd13862c29692895315042a4819685830b04240cc9518ae174464044638bca129c2a3819688bf46e44cf444f8e761c4432d8770883b4aa4ac3855e87fb06542a1819a87eb1bacb4c43e59922) (q (ReplayFast.packedGroup 6 0x16042bf857d00b6003c29f8543012e55dc3e6800b000e147c13080e88143002c0508007012e016cabb87cd001e1504251849b01ee02c4156804f022e0ea40ae94e71b45045e00590870156160c090871881634d0c44193e905ca2dfc141831b02b9028602d800f0bae14fc05081bd0b79028602d800f0bae001c04b95770f9a150c00582610a7e147c1728263050205ec2de84710141003e02d8097000e02c400585810afa0984abb87cd022e0d8c11a8b7f009e005c00780d103920ed4493825d245e0c0c20d8030801f003c1724117802e137c2bf848b0016147c25385470a8a10841498329052607e438d81ab110a143c30b40b180b6001c04b95770f9a02c408b86c70016429407b804f0b7a11742528545083202ac56281ab27ed045e00580f7009e4d0c9f482e922ea0932058c05b016259440f540b180b6025cabb800b000e09843e684a70a8e122c28f82e5050221ec0f58471050a0c9c0bd83190675025e005800704c2016c245851f012e150c2a0853f0bc6175c3e6827d05660ad40de85bd0afe0a4c1948117097e07e204bc00b000e016c04b857d0afe160400b87d1094209f436382b3055e129c255916700aa151433d868505260bfc1c285092489025e003805b0016025c3e687b30162475c159952a8163016c00380970f9a1ecc8fa94b50b79025e00584a104fa1b1c15994b52ca216f2003c05b0016090406980f705d20b9411e81e300b60adcabb8d8d214a002c12080d305ca0ea41d7828104c603dc174823d047608bc10b93e911064d0c02785e50916147c2ca873b0e321bb437782750abe35140c091130b7a11c466e80071662387c83880b120d1001e65f800703ae3aea003c6b3012e001c0e842b78016016c12080d301ee0ba411e82e527d2220c9a182b70afe1f4425082e6856f514c2ca424180b605d4231405b812616dc120805b038d09f617283a907a109860ac91a2848316cc02d87c08157421c96191990b29028643d826101420c643f981a307ea0e2204bc8ed2bc617dc717405b80b6002c055804f01ee025c15982b70562090213bc2db0a3212e46594241acd61f3400581750b7a139c2ed9145239642c433d8d790a92151c20c8b2d22ca0ed413e8614812f002c07b82e501b20a0c01480972c16451416f40ab80b602ac00581750b7a0ff425484e70bb60f2c1e18ae3216219ec5968d79029e0ed413e81c9089a1852055c05b00160b941d483af02ea0ff41db871e80b7002c055839f2cd61f3402d41218de21c74a4b405b82fa05ec005817501560e7c15880f7009e147c1e7964f00b6150c2a0853f08321074843815b050609f41d4824107ca048423e82772a4510760be81750b2a033c04095c5075204841f244198b0a10721cfd3430831016e05583cf2c9e002c0be817b02ea03dc0278837033215240a7854708320adc158841d0b2a50ccaf680812b8a0ea41f280cf197e09f41318ff100b6057487c81b1073e07462fb8efb20b207447fc441d8b061c640e486f10e3a524a20cc0f727d20b9417480910b290f3e00582b3298a4d0c9f4823b049b113c2ca40ab88e2002c167839502ea05ec0be83fd10f60edc05583250f9a3dd43e887fb0f0a1ecc3da968f2cd65a24a2b888305ca014429e854704c60ebc0ae908928de43e451b81b1083209341e78c5f146224cc85d8af118124ca459e4419883a315c22f84b70832508472c44b7891a37049e78e5688bf12442478419279e3e0220ec8ad15b21acc25c8c5f0d1e28c42fb893b11fa1b4420c93b10146353474244199c2e375c6f681d11bfd02ae005817502fa21ec1fe817b08e2147c05585430a7e0984050882b10161fcc0d1838907ea098c17283c3076a12e418384191bb64ec472344199b1658c478643f5814610c425c8ddb1bd201146e140ab82ea05f423881970a8e32bc193887b18ae02ac65f42b5856a0abc31d43cf8922123473140e982f605f4074887b0342028441543cb89ce16a2090c47102f6337425c8261034220ac09088991e92550c7a2439f9bfa13546db438b8d1e4504518434d8d1e1f92197c73f0f7d0aae15582b50d150ca67a98fdd0f2e3e2218dc6ed0c250bfe1da81c907a10b9e8bb83cc85bf5d5c2de400b82ea002a09ec13d06990b6e25f8518858b3a3c14d829f1ce50a2e8128f311db2496481a42158862210204ec4311a19016e33c86850911002e005809d2f8d002e0be805b0016030e2db81268017016c005844d013a5324a19814f018503fe648864d1969030e28f8ac5097e0b6a02dc17d00b502863ff88170eae04dc48f81071d55016e005844d013a5324050805b0b02030c074c6cb1d75030e02d80a1013a002c2878581089a5324369851f05be0684415881705fe11e47a286f31de1016e050800b089a0274a64943300b6056c28f8fb31d763eec6fe8f17123e089c02482df103a12f4a67405b80160274050844d2992016c2f280e901fd016e005809d089a50cc03e865d0e82056c05094c900b603a420e80c3084203fe16f84bf096a27043268cd281871fc407683f50abe139c2de879d07620ecc16f8619294612f4061832f2319016e04e800b089a0284a64851f1e623dcc70a805b1db103a6005809d089a0284a64831a8143002c226809d299215240a786872866033c279821501423ecc7af8fd31d763eec6fe8fcd020a) (ReplayFast.packedGroup 6 0xdaa3b8c35d17851dae60b835d176903a60748093191d1d86625835d177104f609e8c5c8ea32dcc3e845d384a61a8c2e987510d151d7603c89148eb3052ca1e43c184721a741e0475782b616323a7c5e91b1a55623a4d195192d1d1e94f88de889f158c22743bda33625dc49286632b3106e646b81b881430ef40508d648e3f194431b45d98bb232a238ccc9703f62d2237dc3c729021bdcb4046ed89ae170456146d38e0e1d3a366c7230e060dca365d1b1128d1ace68c8c848d0f250c36f918287ff1c4432c83fe8d0b177c8df467f89ae13446314679970a31b41ae8bbc8c2f185c59d465795de0efc575464f85a22cfa31dca6f0edd185e62783bf17711856328929a8c2700bc21345f197122f041ae8c868abf1cb42af45d9969a0efc5e545d78e065bc220dc7110835175634b911c8b534d9c9a7933f1629157e397855e8b03318cbb18c7a8afb2f046328161190d0f9e1688b4083d717f40f5425787ce08f4b07420b84ae082a20bc6bf082e195cb244579a83e30fa2b7c14d2879157e3918bee8a83133c2a0455787762f022a2c465194915063c082f10e1a430a29dc63d07dd14e6388876e8a67079c68745198e121c2c5c244f19a462fcc8cb8b64868358ac1a0874689b317fc26c891889cb1afcaf344e188ae448cb6944d58e16291a236c0e511564df2235c46d08d6035c01844bd8b7e0edca4d91ca8977418c79d852720c912de26793da89571c2c66f44a98e6a0bcc48c44a39a9e323a24dc3ab26c911f68d0893f146111be38e90ff08d31bdc3b8446399a215bc671445f81be1b6a229c27b01be399a0ebcfc303ae58c2074c09301d1113e66c856b19a1107611382292099078e0f18fbc883308dc0f44329865231ba12dc41904b5106e6768cc6883302fc1fa425b817e3f5a04cc25b01310ff63b187590dfd0fd62f98fda83bf04140ef43e58ad6158c65b43d1868e04d21e7ca8315660e6454b43cb8a4a10cc2bc43afa3924df21c0c70b05e20e021cfc3112e7509de0778f3c824309dc09042c7978e0eec54f420b84160b1a1c2c38518c615bc63d4389971248f45c043858ad6158c636436b84ee34ca194caf90736302a0e8c36b03a10c9e112864e864b0944018431b8452462a18cd34324b90bfe070846885cf2e241ce8afc85bf324c608839917150b6e1e191b484fb09f464f42b79786585c60842b5993e30ecb0b8c02855b327c5e3835d171d0a4eb308c0f1782074c64342839a6630d40e98bfa84fb5d9463542618b8a13447fb424d8fa25dba120cc152c2e2f1a09ecbbb06ba2e0a050d1a10ff9025e0278055094d003e003800f191d016e26896ea801f003c1d6824d001e025c02d83a904f9016e00783a9012e1f34007813d0786161439d85832b821bc402d80a0827b0b9404b40a181420ff2007c13d04821c3ca4a87c50f0a025c39d83b30b760b9413e800f248109061268097027a09f400383af04c20e542bf824118d509f6b3582e4827b15fc0038c6b04fa16d4141813d04fa001c1d88c85171e1c34142cce9178d0a0e0038c1485030eec5e3427d8afe001c6358395000e3284384813d182a5cdc5e3413d800e328a04bc097000e323a04bc13d075a04f404b857f000e0a0413e8c6a8503139c2ec9691064a2f7213ec13d012e1cec0038aaf29020a046508c8504fa316a140cc850b86316a13ed1eb22321d2213ac3c72c9d04f609e857f000e31aa09ec13d0b6a025c09e8007155e52541ca966b182a321462d8b49178e59c44408bb2827b04f4126c007155d04f62bf800718d6025c126801909ce025c2f387850afe1cec2c183b5079605f4b488b97064a217409e961a84c359ac5a48ca1182a2e3c2d98c490d2a01d45e3424d812e001c1ca8241a40a30546508c850e12134468f967118b612843b38bc7264a4cac179893925e2325a0fcc79316f61e420f5c77d0e5649cc8ca41d78e1a476a0e8c369010506ae8ab8791126645e4845893081a319446ab40978afe001c0688097075a06aa090cccf096633e204bc0d10afe001c0d585b5000e2abc2bf800718d6001c1d883b31946025c4fa8c15190a323c5818b8f1892134434c824705e21c34a2f8455153a04843ca8c96812f15fc0038395182a321458b92fb16062e3c62d8c4909a21a6412382f10e1a025c54e8121039313d464b41ab83d6067664780e998b612cc62440d18afe001c1ca85bb01a216cc5578ca118d6328c6479325126645e484580e92262049c5fa917116cd049e384811789a24cb453140e9990a1c242688a632ce21cbc5f040d18b66001c55785bb0afe001c1ca8ca101a211746358007190a0e54003857f01a2179465180e9076e048485e80d30a8e0672074cc8f0b8a045a068cc6b190a134406880e918b5048660a83bd1691045e9258945267903a6a41932481a303442e285d119dd034669985c319f102c62e28adc81573d0449c40978d6e1a64123945b08a6468436e92268017539464a4007800e16e400387990016001c1d980ab0e761c3c2c190870b76016c050809708c6049a050c04f0975003e29c800f220d025e00385bb0125016e84380fd0a665c82007c3b1075a1e0c3ce85b50be21b143de91e30556307423740078016016c04b800f0a7e02842be8581002e001c02784a3093602c406881c9076a013c493825d0606143c4fc40078142)))) (q (q (ReplayFast.packedGroup 6 0x411c087854f0f3503068088e8302de3b640a59035027e06147b99047020a022c0ba903306f6058c4138829101e201448590250922022c06082a12c6240141839578827f404474190350c1e05bc76c80370296360409f958d035e4d7c7b9802b0202037407c808b1c2a099c8238a1111fe15448229041227e50ec21e9531127e1c74401826306da07a43f590992049099e045849126fa20040ba882504ce40ca4bac97519151d5629e953c875f03841d78754951720bc1b09780950708ac7284a299b0258c44858315204a49b47f346539ee604148198e151452203cb18890b060e40941e7942d0ca528a63fb8827299628a4a704a7781ce038470a8fc51d05298e2b08ed9020603bc0d1882b238653dc3ff851f0a5259bc531904094d705cc70a4a6582ea40ca531d4f5251a081674180db09164df20f1c20503c5297e279858c946f22dc7f34a2382b628763b694328ca740cc18383150ca610647f349cb887a10c421b9045208240ec24f853f2519271e0bc8ed89363040c9f283132b951f9606d87e492fb08fc859490781d630da467c4b917050aae28e85b7055514761819266855702cc1d482530a3a241c46782350d4a1e2484b82ab26860ba449bc131125b03f40bf48f7970212d45c748e38e5e5192457c0fb115d1dd6bcc94ab0ee922f636287bc80c301840d145418116040c415882d0ffe205c411880d29de247c0b1803d27b21cd42a048b7a1a206ec88a964890b70dec93c47a9820e0d3c09a479f810e011c0738035126e51c233ec29f2f2d199636386c10679175673983491ca5057e0af959a866b08bc19a45a1a3fa55b2295c85b123d14863bd85d48a0714ac2908f4c8837319c2818aab18ce193464887370f8a1c3c3c285bb0b42179c2f090c90d3642a41d883b308364aa48f184048b43319c3268c910f8a16ec387923f0cee5b8c3cf83b30b6a48fc33b87370f0a23dc85492030cfa106a281c64d19221f146c3440ba9020f1c37b8da087cb5adc5e142f799020bdca7196d107ca102c67785b91a065aac3d4440bada2005c2dd87a9128a45542058cd3217232aa205d1eb08150f96647801718ae324c4d88c6685ef323c5c582f729c60f92205ccd30b7612d465a43e58b7216ec633897d18890bde1bc82df29c60bc4ba293ad128e25143328cf107ca34142db82f687cb3d043978bfc85ef5b0c664408d943a312c2dc80ff0b6a310404685c11885023662085b901fe0f942da840b18861c9c267877f0e2e1a6c49588d30b42167c046866f08b2403c17a82f70a061e9c66683432e5222d2281c1610e0a1c9c2678925124622dc45e85032a8a4952205cc410b7203fc1f285b518861c9c13b892d099e1c5c34d892b199a234c47188b50b4217ec45e84c51e7a458219fc1f5189631045dc85b5188616e461f87050b9e1cb43be80ff19fa098419f834326ea230c8b041f598822874622872d0b922ee46249183128e230485f840712961f844a488ef0d56158c4e389cb2606311c2fd840b098a463432081f4943b16e461f42778ac609da3a3c5c50e8d28663e293408e971ae43a544b78bfa1cc425b8d0a84ef235c3f088c3238a17ec13b918494271cdc3e296de866b2b6c19a49f9a34e064495348778e5a21dc2e784d7224127deb3e9577084d26d64da8b3e864b095419249ebaeb6306a4f3d5b702fd278e1128fec93bb103449349d3805e08424e2cb432b3e2e222abc557181d27065e08b43232e320a2bec57d181d26fe2689352936b2cdc597816116951fbe2fe87ee93534a745e0469f8e22194434f928e93332ee4bbb8c06932b32749a98bcc92fb42e446b894b2e8915e62bc8c068d331a4434c8b248af315e462545d18ba242dc8f5497998de5aa462f485590aa5d121c5c6ab071525de1ec841292eb2d0c1df8bc092b329440f3876906651886b0f96d286831c0cb78893911ba1dec354863f068223a20fac1f50c410f9e1f38afa92af111c8d5494397d644da3b1c76313e1095e03c825687030e641c047b58b9248aa050c6b90141078e0f1958687570eac3da44538136114a49fc0df26d1082e360820a818f00ec0634937808e4f8249ac431136914de36c85368c231c7430848f7801e23da334c6692d4d24c601b8d14864f00e419346698cd25222497c22719fd004637b8010924f173478e47a58d2e1e92132c2650fb9215e1cd8856922b16dc5cc48ff8a9e051246fc19128ed22be13f946690f72ac4ada8aa490b74d64a18434790b60d1c43d44638aa252a2227c44f08c51ed69b287b526c519d633a8aae915b2a0c558835d1511218680988611e7d22ae1198168911351ec09f4887800e0002442cd2b2945074e55e8abb1532074c545474b8e464aac3a54883843e39420e6cc9f039a300a440c8372cc121f6007877290f70d3c80447618ec22e02438c0ef027121be6528b9306ba2f2a162c2c5206a40141508e8290cf4104741903b27d63dca2c4c22b0b112176317955a8ee332443b88b8a906f1c8cba347c18e461cbc3e047fd8ed62df23fdc4df0ab51fc601b87ea8387070c64f47e589224df23e4cb2f14ee2d2a3e0c72b18011efe09d836c8f7317cc7d645a38922123473d45859786325464085a318ad160e2c285830105120632883ee86cb0d94240479d8e164a723ccc72f2ea51e5e118911486d717e468841218242) (q (ReplayFast.packedGroup 6 0x116022851f017a3cc408490471ee6041c0c581891d0601240048053018e042c01781b1041607040dd82c917d23f9c2158039208214a4822815903be020c675875301d1042e0298009241e031c14c8045017a3cc408490471ee60624741818b00920024216810b208a14a482084470886412481d80db007653bc4018f992156409411287971fce273c164410b8212411c0c581890012031c0ee80450a3e3dcc741808b017a3cc40838445208209e4a9d85eb1002165c08540c780a6042482381891d063dcc0048197208a06cc107861b018e112422281c483670424823818b04ba06ca0efc08b089240eca9d83d9249106ce0849047031640d400481b304250716820903b07b202720cbc109208e3dcc05e8f31020e062c81a8009032e20741e89025041a4b5412e81b2832f011428f80bd1e6214a4820819720920424823818901b6545456d8fe68367469c0df4197888e21743178612808b04248238f73017a3cc40838045208a04dc40c8d1103123a0c40e88050116036c05d84b30389031e004920e808b0424823818902e200240228055241d011608490470312036c05e8f311ee6041c0c590351d063604820886703fa10c40638045103a3b641e8812389d24092084c0bd1e620024060904502b2048c741804f01ea482c0419041089214b481d81151146208408441238182411405e8f310012048c296904100aa11149074123816e0304822812302e3112422288668247002490780bd1e623dcc02a9041018e2074084c91f27e1031e402953a818302f47988f7300fb149c2f98d1080670c1c29540099ee600cc0b8800901823ecc05e8f3102de01f2060c17108e203040918e14818300240b88033018e3cc40bc807d80fa020476c86f30b6e2e6428f800f0182362a063c1710012031c2a38914801305c4238821702123cc405e8fb3032e002470a4197817a048c7d9400988e212140bc903b2cde3b64077903700110426019904502e211c410b804902123ecc0ef91c1133e38540d98197103906ce0b88471006641140848fb303be47044cf8e15020e031c1ac941907a204d482390350692064c8028e830466038490d8777036632420efc03302e211c40848fb3020e012410b881928320f4409a9047206a0d240c990051d0608cc11680e120923f9c22080390fcd042608381c5103204dc1e88527021107168e0882502e63854aba8e83030e077a0d9c471042e17dc2fc9047208a121429f903b173210dc279851300123b620cbc48510e240ea084c109206905c606381711f66065c70a80e70366411c2fb93cf034611e4416903b101a561c279851b1f863b620d9c1b3032e38540b88fb3042e063c79889cb2aa106ce0b88fb3032e38540738035042e183c8c68e831f66442417f882d238212c44cf419782e23ecc0198359042e065c0bc81b302fa3b6481983112e760a2c07081931d05065e01981711f66065c0d98f30832f411c0b88fb3018e085c03e80790266065c7e280ef0bee470c200851f03c640ea0b8c033017a099c79881c51d06061c81a83d11032203441281df1c2a05c40b5903312163b620efd035017a3cc40448344838b00cc05e8f3104ce0d6410b81731c2a0714823818b206a0e3c1e8845f103220748e094a5096255d20e2c0bd1e6205bc76c8a650116242c188880b1b16077c3ff8550818f031c7d98a6b1ee6022401a80332082031c7d980bd1e62041c0e2881d1032209410180df1d06061c81a834590b62992101c04d042e5f520e2c0bd1e620f4409b90350a5a04260c59046818f41040268217018e385401a80e707a9031e0848f3100663dcc06381b382fa05e48198ed906225cec0708a771d06098c0c692a3206904268208033021205f40bc85af20663b641888d8b0a3e14a45cc90448213031c8208033042e01f404081b30b7a13cc0be817920663b6418881091b161d0c29486f3208906ce0be90c8818f41040268033042e031c70a803503663ecc05e8f3101d610c48c587dd103a1ffc7b9953b020e3a0c1e88187206906ce0638e1508e2085c820804d08620d2c7b940c788e24104026803306b2085c242903b086e00ec1a28fb301de06cc06387dd1fce122c89f848d108608e411694c1208e40140e282990326063c1c78202868b41041ec80bd1e6207f406380db0312411c1fb8f7283fb410489f848d0312411a0d9d04107b200ec21b804d042e01f403c808101de26e43ee888f1086598c8248bf1200a06cc063848b227e530414c81fc818f013421b803b042e1f7444c8a6700fa0204aa195e3018e5cf20fec033042e5e7c0fe8f31068a063481a4033a04a1e6c7d980ef047e1f2c41382371fce00e403c808100fa4394802804b042e1f9c41d8fe729fe05f40bc8032904f10fc82447cba04a1e6c7d98e15046e3f9c01c8079010201f4872823f2092085c21f80e7200a012c8c6479b82ea02f479882371fce01e4040807d21ca4014819816f1db249440b9895e8aa31734ab94267817a3cc40838f72827f1cec388877281830c4481940bd9ee6052c80880c103064d3403d813f02de3b646c0958d1222409474180f91c2a021c06e8037020a154405e829904ce1fdcac094d5207605d4819895f29b6182c406904911121f2a133c16f1db2099c060455182de3b64060880304cf203c5148a64827f3a0c2458491227e) (ReplayFast.packedGroup 6 0x1ee0919033021204d406d90450eda209c824804301de002403d8449088a40ec82081791db213ec27b80c71d0649dca6893af091654cc01d804309e6042c798804901de00246c0888b101e1fac08a952d2c6208948239005060e3f9c9048884818f036c8228449207600ec2229041008613cc0858f31020e01241ac80ef1afe35f404580c727d654ec24795110a5e200c36d888b05ea54b49dc412382fa0422085c0db208a00246c0810b024504d608481791db205f481280ef073e40ca084c10901de5edc264412381b64114be5972b27d9042e0a787652d25042670a804309e6036c822819f001211240848f31029e49bc067858d001e05fa084c0db208a11241f580ef008613cc08494c90b16165476c851f02b6048c26090248213036c822844907d603bc02184f302122e643ab944f204a3b642608123026a042c80297b72afa11c420293bb13a504d608380891032205c8e0880d104a20acabe8165034617040eb4123820e022409b93b31b162064268870d2382209427e94cd02c65acc45a4109820e147c09a8136808703bc084817901b6411408485131c2a048c0214135902e474a091c00918ce12fc5644109933a3b6205dc0db208a0024a9d80bb2082122c5d240db801217e4555407da8724df2030c627093a4fea022c821102e233441580612f65002609181352382002482281091e62036c74180451f663dcc264836b00fa147c294904729ea4102091c009208a01147d985f90246002482281091e62149c8238f73008a3ecc0bc8a628247002482280451f66052440b882b024505260848f3104123dca09ac82d001241140228fb3024703bcac54009808a3ecc091882d0012442470a400981b63a0c0a480451f6617dc823819302123cc47b981070246206409a838f02b640d43d49005139603bc024800901e6109490590cf0892412481d803b0fce08947f388b72b65048e0a9817902a6470406d8e83029201147d985f7208e064c81a8f7301de04247988d81099213040914153904a20348e081091e6205240228fb30bee3dcc08385611db23f0cb18870d060e054c70a8089293a294c8ed816482a701147d980db1d0605242fb90471ee603bc0848f31032640d4260902502b60024bc484248293054c82381091e62052476c8103006e01147d980ef00923dcc0d194f713be470c41784f32082147c2228757204a4c349809049220240120a9c1091e62052476c8103008a3ecc077804901b63a0c004819313963dcc81a94ad034653dc260951323860c1c41884f3204a0d3c28f911b276a43040ad90052092482c4b88a36829301147d980ef02123cc406d8e831b02052482381931ee640d408394bd204a13a40d19513105a0d3c8e090050992054c0bb838d2f6a40ca0a4cf7302aa01147d981091e62052470a97bb279e147c23c944f207505260848f3101b63a0c00480f3084a482c2249041207614b408a940d0411042606d8e83008a3ecc0c6818f208e042476c81490bee40d47b9817b0a2640cc889837b25de30420a4c1091db2036c741818f208e3dcc0228fb3208a17d40a4843d02da38549e78a0708e211e4292903b2082146cac3416d8212271a0b4c525140d05260228fb302123b6407381791c29042608480451b7d042608480451f66046406d8e83031e411c7b9882d105e20344648fc309e60524822966f0bea56d41e590412b0e11c424293cf1c29052606d8e831ee601147d9880d1f8613cc8e0818f208e053c2fb864d19220524007858d089205f42644149808a036c7418f730012053cb188307023240cc0bf890b084a5e2481240db9ee601147d980e1038a01147d980e10342036c0a48f31020e022c0b1824902d20c1c0228fb303820edc0b680e1008e20ac41688310ffe205c41d80bb04124dfc17981b10e6a1aec812886b065a06cc01c8fe6836301147d9829900124c04802820d15b606c47f3909903a905a60228fb301c20714004816d008a3ecc0e081491e624a0481280db03ba1aec08383b701160384198816308ae092414c80451f6600246bf8d7d1e7a4c04802912902d22b6c4288fe710f20dc45d9868d04de0e54187828f15d9077602282ff1f6507164129562829305b40e281791c2a05ec88981c10322411c0868149008a3ecc6c0944105fe20b424991c12082050ca66854d0aa64f7c4af41c5838205b40228fb301c213cc0c89047021a05240228fb30a26146c822903b028617d421c851f28250706022816d016e066c0ca80db206a0a848028299001252a42f3820d04ba06fa0b6c0451f660384ab280451f660bfc0228fb301c206842458ed9008a3f0c0b68f31020a022c05b882b104605942cb81c1076e066c89f854f0bd64a344fc82872cdd0706022816d1e623ecc81a8191018a411a0b6ced9020a01147d9803701b6022c0708047016e35f40998195076e05b4415882d10621ffc40b8823101a02ec104937f02c61aec39a854105e606cc124890b10d506ce28f848b03e207dc8c587d9085a10241eb84232081065e0ad97890b1905b602294411f65042e1a4937e821301140d08fb281b70114bc88fb2808b02f47988109208e06240c58f731d0640d40458045200a0d3c06d88031002206c41294d91db2216c0b6903281b7042482381891ee6062c81a8045200a3a0c15080db29dd031e0ef84452081))) (q (ReplayFast.packedGroup 6 0x405c94c908283871f4425085e90e9e0f241db80ab02da1a3c95381c32ebe32641448f2f002e2e320e1c1c318f63e2c5a041c38d1e0bcc9538341169601d40fd8b9103822944963863d2532445c56790190a5a40520e0c1c303630b9400440ab82da17a405587d1254e128460c8bb5182e304c1a08c0c815706c43a783c9076e05b460c8bb5166e02ac57981c103a212fc60341d1a46e100c31e9703182507063478b37176a302cbc2944b182606de49d88532c7102ae0b6874f07921b0c0db8c072f0e05b460986c30d4a1e1422e868b04a209542f48d5902da26dc39b80ab07fe1c4496381d103ce0fec0188bab20960ce2055c16d176a1ccc2fe8c1916fa16cc2db82ef12d6303c0558c0a836f12fc0d841b38e6607eca2341b182da30420bbc39919c105c631f86af0d1e1c0c47496f10df232ec025829b03e624e416a856b0ae6567c46e89ab2a2e58aa0b6c3c70e9d057e5c38bbf06ba31ea0a9cc212b650526386965a826b048c2d989a11941048e0968399182a048c2d99284825b0b7c09688cf171d04b60848b89025a2e4c28c8b7d026a59a45c783cf274e0b7c27382bf170d04d65c78af1026a04245c48787132e4e642ee84670d8634a412a84ee826b4e6412882df171e04245c4878709722e0c23386c31a51042609a8b8317260b7c2e18b8f11ee1a3c7898108826b04b45c982df16fa14645c281352cd233a45bc4135970a2e4c28c82df16fa2e3cb788939126622e48bc813509422e1c93291c526c203bc0af41359726146416f8b85171e5bc449991790d1e165c3bd8b7d0fa20524942838908aa57c45c383cf06fa59ac424813482931f445c98519170a2e3cb7889390f0a13443bd8b7d27324fdc5bc82f325e204d6bc28b8c825b2e4c5c785b7250a048e25f82de82231c4c289812d0c765c92085c28727f61dba084c5b71709036e113822b0da1033e84a854925b102a69638a5108961d9c8ff409981520262063c3771aae106205ec44512cd028e0868143248e1d52006c00d1d1605d40518dc3001a3a2c0638e8900a2394c034806b1cce114c0d0882d06da0cac4068307007a391a051c00d02fa3a2a006c0a31cce05cc00640bba4320022006c0a31cce05bc6e180c71d12014c73980511ca601a472380bb1cd6003495b8e4700a2394c183803d1022014c73980bb1cd6031c74483210146399c1ca80551d2601ac30793170c163a6c10f8435299e5c84004400d9b86019c035800d060e02f4131826b05d6002205ec0511ca6370c01e88110ff2241a05dc26d24a1003674880511ca6040c0518e67018e3a2402a8e93004201ac036800d1cd607a405d84f309f23a5c4a9876d1aad02ee990811e81470154749802100d6028c05d8e6b03d2098c0848dc304f6033c72380db1d220f6405e8479204d02f602a8e931d2210bc0288e53018e3a24034806d282e13cc27c8e97017a355c2ca40db80aa3a4c0298e730c1e182c74d821f086a23b423880da819f01ac01081e904c65b64067851b1d21033e02a8e932db2033c27980350c1e26f444788910fce1fdc02e8e5a8213028c05d8e6b00d600840f480531ce602cc13f8009043603b408480551d26183c01b80db09ba3a4206dc0551d260144729802300da182c2028e9b09e6414205dc0511ca6015474980531ce600e410c80db02f202ec72340db81b63a440298e73014601447298dc304da4944723851b2db1036e0298e73043200e402a8e930c1e10bc06d8dc304f609b43f391c1299a396a06dc0db021305e472340db80a639cc10c803900a2394c02a8e930177462405d40a381de0c1c0288e530146391c01e8811112600dc0638e8900aa3a4c0298e7311063a6c06d8e6b0c163a4405e89bc81b70c1c0288e530146391c01e8811006e015474980531ce6086452b40a3860e031c74480551d26014c739802300da0cb40978e6b01b605e46e1826d2f423c8c41e842f0fee3a449ce80a281b705e413d40cf885e10cc74885171d2d031e02980510baa2692060c18b147502f627984f914463a5a05dc315007900361368315001901ee19694a280870f6401d804d044a019445188972cc626f425f84b309e60c9cab48743247500260218fb3017a3cc403d9045018e14a482080c1208e3dcc00480db019e2002004c0431f6605cc70a8f73011202f4798807b208a031c29490410a3e030482380bb1db2099c00485ed251a165cb378165036e047a06dc49f0409033e0218fb3018e02ec76c807b208a02f47988009101a4f642b18aaa818f02ec76c80431f66099c05e8f31123e362c40c91c1101a20940ba81731ee640cc70a80891216216ca709025206a0e5c6f294d51d05030603d9045008603047d940bb808605bc7d9407b80863ecc0b98e151ee602240b78ed902ea40cc03d9025121620443fc80bd1e620c4405d874324e24014409887501d65604a4e94cb207611c41b3895f0a1e561c3058217116d02ee0218fb302b2033c6d2407b80863ecc0b98175001205bc76c90d301ba432432940439ee6010c27980db208a0024084813502b6042c798810700f6162c2ca80cf297e147c81d904102e204dc1ec93af103a122c44f956880f7010c279813502163cc4083804901b641140ad810901de1db4824882700f61d5c28f8137103a20144b88fe7046e1094741808b248604442cb80bb208d) (q (ReplayFast.packedGroup 6 0x3415081f6803f27d4102898912ba00744db82490d5e1a3c3c5800513f60edcb278737052e276c4f081f30bfa27443bd84e0803b081c00e820b1472083c4b7401d840e081455f801f003a0084011806b00da1d0c32e822d043228bc04bc0970bd225b210ccabf043218fc516820f12d108b602a804f131a264c52081e284330edc029804f12fd084e5158aab041f17a404b4207840e280c105c3b713f61cdc3de867703c716e40f1420793ea2afc105806b00da1d0c32e820684171d0c5368a710b7228fc25c8d36840f0154027863f13060032102c3b70f0a019c029804f00d60b0c06b8b390d8a18cc345420380ce01ac84b82e283ef013c006805500a6123c80a41e3adc6008401190c90e2e0ecc2dd95cc83bf07dc3c587cd03be078c2f0895c83c725740ef81f70bce26943c58005157e078c4e841fd85de1bb20f1c1fd0406078c52784b91495080e52a84b914b107f653684b914b5078e4f4840d0e6a12e4259892703c6285a0fbc1f713ea27a425f85bb139907de0ef8a7514d21f343d88055009e12e425f8a3909c6287a0f9cabf13d9078e2db81e283d3013c02a84a713a1078e52785631485077e0278055094e2e7c4fa41b3836640f20e8c3fd2aad032e2e1920c80274cac226916704661d0435f9641002614540a78083094e56ec0658a788027137c27586ef2656459c3a086bf2c82129495780130cf645240dd86188367123c73f41ad85ca4c4400440ab800a17a4b8d80ab035a102c13e41ad8b720012055c1b3000a16e40d685e90d865a3c055971b097e15e20d9c5e903a20014b3e80ab07920b941e380012e3616d40d941d183a2034c1e485e92dd240b41ed41d1800a0b9400080ab0bd25c6c2da840b036716e420d89b50afa0e142c0938505a247520d6c00502ef16e420d413b978e02ac0d640b78bee1ee2055c5bb000b01d45e3813b02da17a405b966b000a01d4055827d2aee0edc5a486c323021cfc60a8c6b14e60bcc4818b8f01522c0a0b8d3810f2102ae002807502da09f436185e9027605b405b9577076e1cfc00280750f0a025c0558c1518d65be4581413b80ea328205bc0050e9e0f2405b85e9254e5e143e840b78e9e0f241db800500ea05b460a8bc718d6328463c8b49192e1e041798709099e211c53988570c7a2e3c5288b02800b001405b965f2e6102de2f48005254e01d409d8ca102da30543618c79016e1c0c64f97870806323c5818c490736190c2d78c84816f30545e38b4907720bcc65087d12f0e100c0d9400582da01d460a8bc702762d241dc82f3194217a464b80b72e32128464f8c790e0605dc002863d246e05c40d9cb1316060e6cb80400585e61e0442384d7000a32120bbcbc7171e0ab40bb417193ea47a205bc075178e325c399813b0e3205b460a8b49077209241798ca113ea17a43e8817118f202dc563839907362e3c8f48b02816f122c5e381b3080e1ad41dc82490bd214b425380b7054e00144288c85163a070e2db8c4883671ccc35a83b904920bcc31288eb11e621e43ef87e310da23e477682a722520d44071822705ba201c9be41718d6a1d444d78133080e06ca09dc5e927f20f246c6412d84ae0ba2091d6b122ce108420b820719ca04ec8f940ab88ba35640968d2880eb01d40558bcb05e605c464985e90d865b5c1db87372cda1e043c2812308ba35642d9869d0d1632240e8800118fa135c2e081c32432077a0e1c711169a2f2c50185b722fe5e1c6378b9319361c340e141df85ca410c2b18c6f002e48dc1e090a283a32d341248bcb14061e04b2f8c9b0e9a07ec09682e5160e4864349963912024004428859b275504b6048825504a2160c85a4123934201d634785e90d8605c4b6b83b70e6e59b4055878100ea1b6437282f105f20bcc59786af04925bc449d884d10a624140d68b79134a16cc8bf8bc115de116422d839b12121f6c4c34075815605c40e8868f0bd21b0cb6b83b70e6e59b40b680750e162ca4096847d03c501d62f487372cda1b0cb6b83b700ea1a3c0b6812303be567c096970083bf16dc25f8b3a824717a439b966d0d865b5c1db81230d1e1e040b689c52de224e449990bb03c65e140ef41e3ab3e04b46b241df965e2cfc59489bf168d048e347816d0d861e1423385af024614649c881d7048634a413441d1815605c403a85e90d865b5c1db801703ae077c49d81d10b664e9c8ea84ed0b66580a0efc0172e66275c0ef8af883af091c1cd847d06fd074639b85e92cda074400b868f0daa1c244eb8b3f15f231943578249261645fc61f41d18bd25bc449c87850e6e59b436196d7076e07443c081d725e2005c361978513da2c040efca51258e45fc00941dd8e6a1bb20ebcaef035a26948bf41d1802e1c7434784cd0dae1bfc9d396f110ae0bf449d8933217607445de84d11781074647786e30f02074459f8c650d5e09242ce88f883a3133c2688c7315fa5ac44e0863d14a101d634785e90e6e59b43c08bc3168a0bcc03a8b8b002e319c38496f11272074426684d1274e32020e8cbc325e25e1464641c3abe6595c4234171815605b40b881c305e61d3c64997cb19220edc1e4868f0e062d14b80801705bd070e5e18171815617a43a787d107924a9c25081c317962cbc5e481711789070e3e884a1000217a4953874f0792070c5a68ca518fa326c0fd863f0ad6) (ReplayFast.packedGroup 6 0x192a136c5ff09f20fca135c0ef0675099e3ea808902e634ea12fc22f00cd09562a38d95009a094c21a959284a717fc2fe851f0a8e365421a841284a3086c10f8d770406366a127c5ff0e5101f6249807c84970224107c16b1a7507d60458d5c83c31aac3568cfa83b70b94b90822f28d9071e89b84bd0f45034634e80d0832b03bc24694fa82631b0c8b1412d8efe2502095c7cd035904963ec94d2822316e40888c6a82470b94004864f15f104461478c6681a3117496040b1815a02c469240ad8b8a2aaa054c12f0221029e38587031722005c64f40838b161ed200dc6a30766029c09681790036093c0e3401b814e079c2dc80a7025a04943c183b30d465b8c0958179051a076c0b785bb01a2048c041801b20520a5412a95a9015a16d43e781bf2b5a4fa4098858714a202a431e85bf037e04845a885052e8a0bdc4a484bf097223bc6569197179d04c6a548a7d0bd616340ca906b02622aaa0edc6f70dea51643af95ec824709440ed4083814e1a8c096812502f204ac09185bb0b720ecc3c1808303c21a0c38e8a5103ce4b1cae48659051a561c1b1825e83c3029c351812d02f20ecc0e3c1e70529020e0e382670105071e35f9738826312fc61f833f0ac63302096c0a7025a1a8cb7183b312b104b605380ad0495048e05686a3014e5b8c1d981e102460ccc1b487ce8247029c0f083b302f20a3411e8a50815b029c2dc83b304de5f2cad4828a814f048c09883ab0d46048c09881c70d7a43ec39e851d0b720ecc3c1917b0f8602b42e9914b014e2b6ca16820f0aba3612056c51d025a4d0c0568936838f048c1d9825307221bc437e86a30b720ecc098826f01a2048c00695d32f9659cc1d591e1097e0232098c131038e048c9b187cf03ea024489241f5824604c424d83b701a24d8c3e7851d014e0ecca16803124ce1bf437b86f1038e09ac056809b05921aac00685b50b721a8c8a5828903ea024434f89431292229447782cd07d6569431e84bf08e6024c278805324fa345c13683e8859b1a4423d845505990a26a1680310dfa1bdc048869f04ae0a24364912d07c615540c8855a8263071c09182530a3a16e41d986a30f06174c14a93e9268608d4098892d009d071e091851d076650b40e380531599071e09180d12c1a00340e342c98246003464a82c9189d048e16a812301a216ec16fcc4f097e325216ec7ef17990b6e25f8c3e8517034425f828a85ab0ecc2dc80d104de0a2c25f97ca859312fc06842c7a1223232091c5b5058e0b2416a83b30d46034435585b905b6115425f84b524fa319c2688aab0efa31d45c58c570e1a0bc40918bc3191a5ddc978894685b716ec06886ab0b7230fc2688c45170217143868bf917710b562dd80d118860b3625f8c80859316d460785b9181616ec0688505058e0b2416685bb01a21aacb2f8c130e56453460342cd8b76034435581f508aa49f425f8c288247179409142c98b8a3042163c2c701a216e4be584bf0b76312a147c4bf051d0b1e1d984da858716ec60340d181a2323a156c23f00dd0aae2da8c8a854f16ec627428f8b7630fa145c5bb0af109ee5de8c0b2c2e31b213cc33f189d034613c80d10b720ecc137967304f903462dc8c6b26aa0a2c2dd828f0a3e03445d6827a851f16ec9aa83b307060a2c2dc8ca3189231e485c873b11ae252c8ca869f192d03469aa84d1051616ec1d9851f04f642e446980d1193e1c9c49540d18a0e158c351828f171e42e446985630efe1c348ed936107d6046406883ef192e1d9c3b4830902910a3e4ac92c7023213fa145c5b5162e328a144c25700d9048e8b3932b040a048c56d88ab015a0a52143c5ad1a5a1704690427b867e333a13cd355264609ec64f82792ec909ee13c9323076609bc2dd8c4919460b1ca2f427984f2327c2dd8a19264656a424d83b7178e09ec66787ab173909eea2f8ae884f30ecc35187432b52126ca169363001a1f3c3d98c49041e12cc62d426f8f8a141a136c4072ba6561c29d891c83cb196c0f2902a80271084009426b87a6126a134c7030779003600682aa84cf0034192425f801a097a12bc00d0b05092600691be848700343424237801a0b6a116c00d07bd086600682cc8427003450d420f801a4ad2105c00d2f99081e00689ee840b00343ca4203801a29720fbc00d220507ce006920e83d300341d341e3801a18420efc00d0e2906be006915281af00348bf40c1801a45d205bc00d22a1025e0069190810700348b6406d801a42d2035c00d22d101a6006915c80cf00348a74055801a246a029c00d2291014600690f880630034018404f801a020a011c0b71f5d008679390150a52405a00fc5c92e2e1d2200ed00d0692413a006c1df001a280c34d81e2801b27a40068a0b13ea1a3c00e87090e16275c00b8996803b00744f085b3097e273200ec0530b8a456497a837313a2276c395916713d900360ef801d001a007c04b8a32803f07a40118021003d008e2f185e712c500860348067035e179c000806900ce06bc02a8051018217a479f9069144a41b200fc0010426096c4ae85e913a100765cd89f4801b27d400683b7003a425c10189730011007606b8b3922f9003655f8055009e01ac0368205003a1e2c00f87430cba00844c8898f0c7e003483f848f12aa00144c6402180d62afc036801f0e86197402789f50432))))) (q (q (q (ReplayFast.packedGroup 6 0x22c08287d32f15025e01c8d690006364469c85ff0bfa0434a54851f011e36642a1818f0322118c2a5854f1b2e350c6c78d5d1b2a10e4070808b12ee226c445888f10060fcca7792752a6a13cc14c8d771aea444ca9e8334811f023c2fb8d68811f35740018d91011e365c21c80971a9213e4314826c812f000c6c8808f1b2e10e42fe94a90a3e025c6ca809d12ed025e6b480ef295215342a9851f000636440478d97087235a469c8601051a0c1c38e93df296635bc1918d83044620cc0d3408f807235a40018d910076053c0478d5d013636640c78d43008e038404580968137053c0478d5d1ad2050c01680390006364404d8d951302111424583af1a8606340698d8f10ca27dc0df409b8bfe17f4217826b091a537c415408f9ad2000c6c885fd0a3e150c2a38d991b2a10bc4bb8899105609aa01ccd6901362aaa001c003011e00e46b4809b8bf217dc6cb8a111b3100e66ae800324de352401c8d771a72052c9af92cb0226028c6cd80c50136360c41f860b10220322051c00326be147c0a5808f24de352401b80391aee03c42ff85fd045210fc36782550c92365c47a85f31132366420988ff1b29023e001926f007235dc2fe808f02964d7c96581130146239c41f809b1b3608a421f86cf0c91026e6a48d39018a360c11382890135028e001808f2596044c9af814b1aba49bc6a48d391022028c6cd80c51b06182c064d51f1add031627581d10c162542051c8cb0006023c9af851f24de352401b80391aee03c4114843f04aa5ecc6cb408f807235dc6b4808f10625f6a047c0030bfe227c04792d91422147c2a38d99273e3652047c89f000649bc6a48d69006e00e46bb85ff0bfa365c21e80a31b2a023c2098d830a3e51da051cd97087a20fc473800324de352401c8d770146147ca3b8d83044e09bc144809b1b35028e6cb8d491aba041468e84f32b0e12140bf40038006365c01c8d7701e235740518d99030a063c0c88d691a86363c2fc963524e9028e6ae80031b2e10f401c8d7701e234e42f980a31b2a110c1ee80c5030606046c78d43053e1244340846d1006202423888c91166561c265871b09e61b3c2ba8d9b0a3e109c3158758818b35740518d950006365c2f985bf007235a4064818d018a350a064c3dd088610f46bb80f11b1e08640d3882f11925ecc28f928d2dd227dc59840a38006365c2f9843d0bfe46cc292809d91322314bd94003807235dc0788d39029e02746b48d5d0006352408694a90a2e444c4d992470a8614f405193df1b2a36646c18d6f009a10c42fb938e800700dc04e8d690892053c01c8d7701e204140648003011602246a18d3b031e10946cc82170bee4634a7b843109e627546ca40c9820a02746b480370892053c01c8d7701e218042ff811d1a86063c6cc85f704d653dc41584f30fa601340258d951aea26044ea80c919c9047601c8d77018a19f46cc81911b1d027601c8d770c0217fc2fe8183030a06046ae8d8f1b32350c04e829f008e022c6ca868113662004080810d0faa00dc6a4408f844e03b40268433011e462c5b1851f1022158c0a38101023d023e2ff85fd08660992037c08b0fa500e608e803900de147c6b48d970bf210f40778d97140e35a2037c08f1a86011ca548d49006e04746b480391b2e17e421e80ef00de360c42f8f990fd6366c111809b8c1635ba047c09b1a7652a46a4811d1ad200e46cb85f9087a03bc0378d83011e309c6c781250286051c03f81691b2a0f7494689f70432034c5984125806e00ac9718d75009608748c6409ba952047404d817e812f18042ff814302021f4cbe84039823a35a40378d831a7218042ff814f089200e46cd823d16fe025c6a180fb008e34ec01a8087028a050ca548101288a352409284f30b2105162ff851f0a86151c6cc8d95186250dc9cf4039829e03bc30085ff045610fc01c8d6f046a013c1b180fb1a8634ec0238035283a021c12a87d30202050a01cc22b00720954a548d5d1a924f1c144411d80de360c2fe811d1b2e1124101806704be366c2c482351aea35bc0a292d92952060c0c08d491b1e350c18982a10dd1051601c85fd04a6095410088a0823b03f40a5806f1b0618042fe843d023a017c0278d75042e08f411a804b1b3635bc137803911ea23ec46d8065108626ec07281ff1a76350c14c808f0302035208ec43d029617fc2fe844b0886366c6ca826f11ea226420991b30a3e55fc6cc406f9a7217fc2fe814d04760474105806f1f7a366c2248d95028a35a41ba8d5d12f602740c08d42828b365c11d806f085a18042ff85fd01de17e40a28d492952147c1468413060e0cb444d8d6f107608940ea414581de013411d806f085a05342ff85fd006e0a3c69d81451a86123c20888990fba0894164d3d31add0516300808f02d20514a68851f05622b2c6ba41699b2e17e4077818f02d23662147c1190136067c0bf411d81fa03dc07d8d691a8634ec08e8d97087a0a3c3cf411d829a34e408e8d490a2e028a08ec035010e011c69c86010bfe17f408e8d990a863574082809d024a3654279943f14890a3e03180fb1a7603dc6a1808701fa35a406e814d0bf20a3c6a4925d060e52b46ae428f8bf234e42ff85fd2952147c146871d064652cc6ca8413286e54c2146d11309e6504a145c43904d90a2630093cc84df17f43a2822b0882) (q (ReplayFast.packedGroup 6 0x3fb203ccfbf01de150c831854f20c210cc7df851f2422281a039c107009203bca1a406f8376528c56d910d04c60a64497800880cf413c115805f8c16419a02ec04d0c1e53d483040479c3a055c07e8893008e419c4be820b0406418482f906308f212b4025c16f1dc9011e70e804b008e3fb2025ce1d00aa08ec02e805f0095017602e906080bf0cb4940405d9c3a03ac01a8e51110640347bc87f9100a387402e953b04c65894745404b912610b4222844320be5a746dd4047912603ac02a842d01fa089402390632a2a52944b889d91e763a2c0259061201a0ac48624047885a1114224906120be0f6423c83f0806718241f582351b3e03f4101906300be3b94b4e8047209e055c4be906126a250ec79d852900660db202fc20320c603f411a8151021a293479d8f7928f64184158852927d63a2a023c20306b2009401683eb045a5a74a51827f1c3a528c131929680730b847e14015846a019a001c003006e00d401c8d488007357403c80891a7601cc4068825008e35a40018d5501de00546c8805f1b2e112433786d50dc6143c24281792b0e35246ca8fc3086201bc27e808f0a5a22d48bc90bb0b3e1d5c0b38d830982596203cc0031aaa041c02486010bfe1f54039c82d008e35a407781a0808f00546c8805f1b2e11240018d55009218042ff81591aba041c0b98d3b006a03ac04487d50fa6202c3f980731a8603d40278217008e1f9c6a484312afa3f0ca768d9480e7000c6aa810700f5011e2ff8601000635546ae810702e634ec01a804901121f5442280eb002a364402f8d97089201e410b87e7008e10fc6cd406f8bfe17f410a405f8006355402f81071ab9017e02f8d6900e6352404b8d4300de021c1258d5c80df000c6aa852700de3662043c0031aaa012430085ff026e206404387d4812f017c6b480731a9207d403d8087806a083a03dc0e5002a36440018d55009218042ff87d5010e2064245848f026e365428f928c80e700546c880031aaa012401b810300e6366403d851f0a5201bc6ca8d43251a039424581f5010f18042ff860680f7000c6aa8103006e012430085ff123e20643ea81731a7602246ae407380060ae46aa405f887a000c6aa80ef0bf2017c6a4807b1b32149c039407b802a36440018d5500f634ec03985291b2a021c27984852b0d021e001955f1aa901ce00180731aa901ee0018d55020600dc02486010bfe068c41588170fa6247c0438d4300df00546c880031aaa147c29494f51b29017e00a8d910a3617e4077843d002a36440018d55034620ac44c805f1b2a561c238883509164a3428f91c31ab9017e2ff85fd0a52104a00ac5ff002a01bc6cb843905160fc402f8d4880df005401d80031aaa01242ff85fd086e0fc423c8d3b00f6360c0b98d6901de01bc3a18d9d0ece366c11590e680df357400a85ff0e5213cc21b83f100de352423c8d3b02e635a42c5808f8006355407785ff0bfa147c42091c31b2a17dc29f8d9880f717fc00a843707e211e469d807b02e635a203dc15b0bfe005439484f300f628746cd407b81de17fc00a843707e211e469d806f1a921ca4279803b0006355402485fd00f61d0c8738229044a0b246bb407b81de056c0018d551aba01ec4069631060e49a203dc0490fce085c1ba406f8bfe005421b83f100bf11e401c4015886e0052023c0031aaa18042fe815503ee2fc46c197831ae9005600a8d6901de01bc6a4803b112e011c6cb80031aaa0124032821700be35dc11382290442360c6cd8d6f0eda0cb488d405f8006355402488970076019410b80471b2e01bc6a48155111e017c6a18363089a366cbd282251aea35bc1588ada80bf011c6cb806f1a92055444887f7111a226401d807b1b2a017c07d89c31a7501ee2ff85fd011d01be01d8897008e365c446881700f601ba047c48f082101ee00a80ef1ad101be0018d55123e147ca6c8815009201946ae96311f860c1c1ad84f3032e360a023c03b111a225c00a8d691aba205c0018d55009218042ff8209020e506428f85290fa636646ca8085011602246a18d3b093e03cc9d780d90326363c3d48d75056244046bb8d9b01da08a4032403982f234ea00ac88d0076011c00a8d9709f200e46a44015886e22443fb8897111a00ec0018d55009218042ff801501ba03f407a80f900ca35dc6a18d3b04a2089c11094f3010e35d46c18d6f04c61f4c03d81031a9100560ac8437111a226401d80031aaa017c6ca81151b320054ab7405f912e22540018d55009217f4222920b042e019407280f11a8635dc5bf805f018208d46cd8d751b0608046b74047912e20540018d55008e4f646a44047911a00ec01cc0031aaa012430085ff02d634ec6ae8089020e1f4a00ac0031aaa012430085ff031235746a1810700dd000e0018d4902de00e2001c0391aba000c6c8803b0c0217fc082808f0302350c023808b0fa61f5444688010516365c12784f3002a33ac222953b1b2900560018d910bfe00ec01c8d5d020a023c0c08d43008e180404587d3111a0a2c6cb8015114617f428f854705823652047c0391aba04140018d910bfa4d7c28f808f11360b046ca85471b2e13e49fe828a811f00e46ae81050006364401d86010bfe223c1458d970a8e365402682668073000c6c8803b0c0217fc6b48039012e35240478d99031e350c6ae804701c2) (ReplayFast.packedGroup 6 0x742df802b1ef205e470e92110112039c01a80251e76041c831804918ce5f2c9e794212f76544c0d185230aca00b4415947120be208c23b83ed02ca058c3e9859f048e0bcc0f681cb037100b683180251e76147c294806520c100ae0128f3b1f7e00b40bc8f791c3a039cbdd81a30a3e20b4a2791c1005500b67df80ef02aa00740128f3b0092367c05e8f7920c200b42c6944f0b1610b4226905f20ce00ec0218fed034a413c11582bb098201ccaa8903320ba0d2470e88af055e4032016cfbf004a3cec7bc851f041220640bc91c11c3a02244cf93b308e2165c165402b94a6417a00ecfbf20ca17dc01585131f7e419401580251e7601247bc81791c3a00d407397bb0346277ca89851f105e20c4830801d0fd605540128f3b0092367c44e802d20ce08ac4b8904f034a3fb200ec0251e7600cc28b812f20be10ec8339101276a0072019c02d087e419a016c0251e765674880801c8057009425d90631f7e009479d804504123de2012c05d295200947df802b00663b9401697d71ef100b601280ef1f7d00ae0128fbf005a41942fb84f300ba012c0128fbf00f2418c0a790c11732163498d8449089a418482f9067009a00ec0a18f7900560d541d78229043e3a2c81992e3201901e60128fbf0ac213cc02e804b005a419432697cb29525a740329061086614941e588c5119622644588415081e0f5c07784c7099606542388641080a112c8334065a51a445c38893c5294e139202ec0251f7e0174831802d20ca17d428f843d2f66232441780251f7e00b4135906480bb01742a390610a3e13cc02580251f7e00b4832826b1ef220ac4168899101a550c7e1905f0a2e3b9202ec0251f7e00b483285f70a3e151c8308431009600947df802d20ca09ac41a882b08e22264aa1956920be0f5cb05404b80ba3b9424580251f7e00b4832804b00663de40bf810501de123424894f720c23a2c279928d01e65a745cc931a809700cc28f80251f7e012c0329062809700b483285470095017602e8513004a3efc83180332952147c032c0ef087a281a02ec033021a00b48328d9f22261c7402e94a92f961cec3b9953d0a9a012a02ec48b005a41944c0804b891a4182019c0251f7e00b42fb9064804b05bc012802d00663de48318ee50a3e10f483285f32f66231c8e088cb020a34740b984f32d3a34dc70e813f0e7603aca4e8047299611c44af91ff0c1a42a2019d35f1ef20094831802d20ca06043078e8b02de3b9401b85f3087a0394248937d02e6200c4048e1d0fd622cc49f82170996098c16b9721206500967bc804b0a8e418428f802d20ca10c401281811d160394a9d93eb00fa200482f83d7238205cc2878e1d27c6582a012c02d20ca012c2a39061091a10c4026853d0a92147c0a58d9f0fea033c937802502261c74772803700ba5e8c00480f100f2417caa188a300f6283c019806480f700dc6cf94450eca1074032407988921424a31859480bb4194830848d20ba0cbc1c689850a2201e425380f500ba023a03cc7bb15820eec54d405d894e035436384a50cf6117466b8d7904e2417c23c81d28097052c0a192d91ef205cc70e810d1dca052c6cf81810c1e3a2c06f805d26fa200c025904f02a61d943ad875880bb00b4832848b09262604830404b901e00dc080835900661fac2168a5f023d00b601681851422012a019d04f043a089c115822300ce403481990671fda00cc82f404b809601740758e1c8097012c70e805d82e600b2025c07920c63de4016814b030a012c830854f087a043ca2681011dca01ec01c847920be017403387ec80f700d4279969d00ba53d403395871d161f9c2388d7a80973de401a8079209e418c0168185009a10cc03d8f3723161fa43fb881111b6532c131804b24de3b94b4e951f2c623fb4183860b294656d4833900d0c3a192a025d063086600d4026807b231620447bc802d1f86012a03dcf79011201e4016818524de019c02c4079805a052c0c28d9f00f64034043807920b9021e0c2958d200501ee4f8871d0de21baca87823124d623fc0e8802b21b501e603c8e8b1ef2022c0168185010e183c6cf89f10e3a1bc40a5950f054201ec05c8803142249bc0e890631dca419c22087f0811f05cc70e408781c64e84819407b805a06146cf89f10e3a052c10f90670ec6555a03cd0110059016682f969d27e900b6016921100b2063c508405980b241847bc80971d1501660a78079088a16342798f791f7e03bc4ce85131dc900b67df8079005a3de446f905d010e418407781a310561ffc02c8e8b0116272493a9535053240cc806823b28f64c4a02cc49f031e4ebc4f3402d810e418403c8fbf01de00b4831843d011e127c0c794f5275e56dc82f969d1c3a01ec02c86e6811f00b4831843d1f7e01e4077860f295201ea016cfbf010e418403c80ef1ef2068c41587ff005a3a2c9be848b130100b6222818f2a0e00b4a8c4087810e413c0478f7901363b947df8037029e013407794ad034647b4415882f0ffe1264833844d047210c4a9d804f05763a2c07b9032813701e4a5440979f7e123c17f408f80f252a483184331f7e0134077807b010f3efc0778f79034620ac3ff8087031e54ec745408780f251da03dcee5006e3efc831807b2d3a51c4033d04f0446019a03dcfbf006e51c48278fbf03522a2cb17406780ce))) (q (ReplayFast.packedGroup 6 0xb6555802d154212fc557402d8b66017c552806100c601940338aa308ba178ca4a9577026248b455983b7005a29fc5408aaf15121c2455681b725f9019e5528aab155259c446b893d0b762accb998aae80cb2aa455a8aab0b762accb87872f1511018e0308aa515521344555805f156221ec3828063156a02b495d8723253e2acc45a892309fa207c8de406395622aac55784b9154611742f19577005a04c491683b7155a29fc5409705151101865528aa909a22aac02f8aa70ac6170455780611562162c382872700c62a242dd8ab32e6616649258ac3155a22fc492853680c72ac45538aab156a17bc3e787b480c32abc5558aa9154e17040308ab50e5a4ac4031406180c22a8c22e8aab15522a9c2e0856309a20de4361813114fe1a4c0328ab30e125ccc93296cb127224cc45c91790a024234262810508b6463a032c7890d42266c50983870d15018625c8aaa80bf2abc02f8aa5156a2a5c0308aa915125ddc4a287df2e6616c45594061956a2aac03080638b762aca030ca970e1233a4544405f95562a9402f85bb0b662aa45599733126645e449c8709152e1e0426880cb154611742f19577005a2ab4b9f8a8880bf16ec5558aa70ac62a5c4ad8ab30e121a3cb99893b127224cc42688fd1172218c8bc936100be29fc52482470b662aa42e091c5233e244c139973b0cd6130c51e80db039e0c5a02fcab30e125ccc49c88b90dc20fac25c8aa308ba1a94059848880bb24e44a392a080b322d445c908b12724a8202ac7c70029014639684d7253e24cc3c9865f0cc649f2027c5630e5a171485f8877117e19acacc404d8e6e14e2025c2e5017501261da93990029011e60a828119450116378846880871e04254403d87ce31e201dc5bb011900d637d816c8067004ca39402da656459c119842100261afc25782bd041a1d048d680772a0100ae3bf8260805301441034025868e218200ec73b10f9005601d801520c6009479d801d1dca040c01980291d164844015856302e63de470e8137103220748e08805293a12ccab9402b804a3cec00e8ee50206047c00a9063004a3cec01a852920c2147c01985f320ca10f400e8ee5006e01246cf8811231600ac82789b1043a089c1158fed201a40cc83381bb0c5e21740308605092e0aa4345402b804a3cec024801d1dca00dc00a9063087a20448c580350a52418428f8033242201140048229043600b48334029802a418c01980290be64192014c033002a418c00e8ee5004a3cec01485690ada4f5a014c033002a00ac8309211031203d47bc8029091605cc70e8043007a00cc00a9063003a3b940128f3b0096040c01b804901121fb402383d7126900a607a8015004a3cec00e8ee52d8e4ebc01480851c3a016402180470097085c0338157009d011e0818037009242ac9de404381ea5d22015c033002a484424f80f52b1e0624b6392091c3a4d747bc8095004a3cec00e8ee5020601246cf803d0cca1a2c241958709e6180c306802b0fd900f600a801d1dca417cb4e8479007100ce00a9063007a4184219801d1dca00cc01a80251e76040c286403d802a00747728033006a5a7427980251e76561c23884851c3a212c7bc4035804a3cec00e93d71dc900ce00a9063004a3cec00e8ee502060124019952f004a3cec00e8ee5020600cc08f8815119a005483180630af600d47df81b50e86085c1af92cf209d00d601980251e760074aaf8ee48067005483180251e7614a4830851f003a5a742b38065192100560128f3b003a3b940818033023e00f483280251e76010c55585f71f7e011c0ac801d1dca202c4088817123e147c29685c70b9241842228593006a0054542913d150d010e0128f3b007a41947bc8033003a3b9408180431f7e056408f93d7036a202c408851f0a5a1ffc40b9061088a164c01a904f07a20d2482e900d030e097c3f28e8a808f05640128f3b007a4194019801d1dca0c1ca18852b1016204428f852d102e4184a6c84450b2600d4827846f069200b2021c10301de17dca7b403d806600747728f79007a3efc077899c807b00cc2b08f79004a3cec00e8ee50206047c0da880b0ffe208c021818903163a2c82e808b007a0ee493c40439ef216fc55580251e7600747728103023e202c41193d7033e05cc2fd8e1d11c200e4044915508ea244c0b2403d81ca53ba019c4f3004a3cec00e8ee5009200cc03f8081085a1124222844d20be4184833803d123e147c2c5803b00863de40b98e1d1262089410f8fed116e4032021cfbf20ce418482f80251e76007477280370092011c80688b71fda08940218354808f00dc024821f231900f683380251e760074772803710322074406803b11062764541900d1fda413c0dd803d060e031a022c173008d00ee07780eb011e3efa019c4f3004a3cec00e8ee5020600cc0ac8ceb0b2a147c09b881d006a00546c54035804a3cec00e8ee5006e012402a876d0012419c078843f063500560128f3b003a3b9401b8049209e47b400a800901e2089c8c58139087e017c82f403389e63de47df801d1dca03bc0128f3b020600cc28f814080673efc07780251e761d5c79e80251e763efc00e8ee501de413c260905d06924034b9d830700de47b2016d101201900ae4f19066803b05bc0bc801d0a26484400e851b20be387423c8e1d1f7e4f3c7bc401d9f7e) (q (ReplayFast.packedGroup 6 0x133c386851f0ac64c942c58939029202ac05692150e6a05c402183b70dda36bc001950d0ac60324643851f0b16031c06240c98d8a1af45bb40c78dea1cf43d6973519ea171c6d640c58f86178401640ad87324c9449c893322f21dec17881490e1a147c60080ad0e42157c60287850d7a031c06286630d2a244cba18bd4818f0e649928933217645e4178837f1242240c3398b3515de244c5fb85b317aa12cc6848be2818b0edc3e18a930bd217845f18f4717ed02b61cc932512720bc43bd84cf0e1a1bb448c8bf70cc2199c2d9894f17aa30142598a9302762f8a055c1290e1a0e64992893911724d8408d86e1099e0c743bd82f111ba230428f858b0ac61c9c8d8919b2bba1364aa286710cc2000c21d8361070218040be81751a7e35ac04490d6814b115c850893b12665dfc290407d80360ca2035c01b13d632a2024c01b0091017e00d8c7c8097006c002403d80361f34025402b85ca02b200dc0e300364c8c00d803d005616ec00b82da805700ac269403d8036319c00b80aa803716ec00d80e480770b9401e401b80d6032403e801b09e612fc13e401b8036017c064806b0076518439f81e280bf01f403580c90036017cb30407d80d6032400d805f00fa006c3e280c680fb12fc651405f807612fc02f83b100fa327a02fc4bf09a220e446b894b0b8a517c3a4873918f20edc3d081e9008d006e01580c9014a171403584f300be2e4425f80dd0035029627980a5018a00b2064c0ab09e601ac01d8c7508362f0c27997cb191e115426885b5192a1aac0ef8c11001616140648d0112925dda064c5fd2cbe3232035cc45019e313c064806b007631043bf8c07048e312434986ab00ee018461e85e517722664b2f83bb19d2252462386d510a62414b1c845111a22cea067c0c900561f140638b80819301ac279857880d700ac5c0803b188201ac62780c909e603fc1d6807d189501ae17d871d075a1cfc0354023853a008a064c03b188200ac0ef8b808037006c64b40a1820a5cbc08f405b917e23048aa8947122619ac494401b8036016a01dc5b5007632042dd8c4508aa323c050971d192902860bb803b8b7600ec01580a1170100ee2dc80d90b76147c063803b0f8a09e491e88d712960324635971718e1032691e88d7129612fc651872d009e5c2c00f8651080e1a9cb24403b81b216ec38e80c9007648f4469869b298e283201dc5bb0a3e00ec62440c985b631aa063c3b1219102de1e392be815700ac5c5405b8e72016a052c02b172902869828b8a812f02dcae0407b981201e659e83b9177501962ab8c8a805700ac2dd801b00c202ac074405b8d360354ac384808057018401582ab0056006c03d8065019e00ae2dc80a500ca006c0158af918d60e5c6a98bbc80570294032801b00562bfc64783970d560f92015c065014a00ac03c85c509a21c3417881eb00b6325a03cc079072e1714268870d05e2354c0f58bc500b7016c00d830717fd01e6386801b01bd00ae0528065003600ac57f8af90e1a037a015c59706ca029403282f106f2016c00d8307048e0e5c03c870d09a200ac62b8c8f08ae1a4c54e8097191a13d4598402b8036165c1b2807909a2091c06381eb014200ac36e80c90d6e04b43498bc681932cf427a8c5880f3091c6358c510d2601e40508c6909ea2cfa052c5b919460a9c183801b00b601940528c6117fe32740648c7109a21c345848693048e0bc43c0845505b9019602d870f00360c1c0758b09183616d41d68b692c9a16ec6458bcd022201945a78c4f19461dfc177870d09a20914357869908aa21643f7958726063272075c05b0e1e006c18380e501d62bfc60883ad16d259342dd85b9191e2f0c42c8b45188a2c3cac38245077e115498182c681d70c1c02d80e50e1e006c2e280eb075a2da4b2685bb0b72044442c870d09a2561c9818b7517f22ee425f8bc681d7305425f82c281cb0364b7040e380362bfc2dd8af5097e2c0a070c5e51819036606c85b5097e321206fcce915dd0376358872b229a044206cc5b50b4903563288639294644d2067c39726aa16d46a98bc0814b006c584839718e213443bf870d192a016c183967111aa234c42689951612194427a8ca3226a02945a74011802218d2064c6a70d522c3464e40c78776562484f88e480b716ec02d8c4b141a324202dc06100b6031600d80ab0b7603a201ac0350155030e26b87270bfa4a2c4d640c189722b9205ed48b1691016e05e97550b6a1d0c15b82930b8a016c2dc827a817b5d542da80610e0e1d0c18385b9075a0444be5964d2b6a02f42e2805a817b1d0c5a189750be21d2a05dd5b520dd02e657982d1166d01ee2da8afc80b71c8c3838cfd2b6a00ac185807b0cd6016a04bc6b7012d02b633a800881470b9435980088133033404c409d8b4606ca04dc73113b9025e12384570efa516cb5e91a1128a359a01ec03d0011025600b8b7c811f005c5c4408d8d0618c4a0a8290810f1b1489740858e3a0c7c37f407faf72536203ed5b50e0a1c8c2e2802b09a233f4176929f06b243fc45a962080f71c1c391877d0b8a1344a4c86cb0dc61b9433440798d1225248ca40778ba21b74096406fab520032033cb4f00ce2cbc39791370d6e2cf45a285c90b8a2d048528b4280cf5d145a4406589e60442031c3c700c32abc061802c80bf1c8c26892f71071) (ReplayFast.packedGroup 6 0x1bc437b86fd162e032407887090ef634b460181cd176213449a9800f003a325c2ac876f10fe1d741564053a11645e4078870909e61dec017964b00a634b460181cd176213449a9960d0391014eae08301114e0f0c3c49195192e1b040469131134e0814029822f02ba421cb90814319790236647808b990a59c462d408588c230543c380f10e121e44499908b019200540428259005e570404b83c3114e08dc18085df08d6022c2d98120811703c464787090f2224cc8459195192e1b04345868d01161cbc4b08c5a8117059c5f6408589e600b40458081010a084c1db932711ca2cca045d469214a03a2042cc8f0102021435c892918f102165b0914316b902061d4812a80f718b402585b315bd01362d98164805f13cc0164021804205ac39b87bd0d86314c010816b18f200840b584b918e90086042808d009a01ec0b58737117a4bfc8d38f8d004200bc0fd90172026158c29483b91e4e0184a54818f1d923da40458e72805f0234010840d0e6e1ef43618bba8043021439b88bd234e3e34040808d009a01ec3de86c3097200bc80a907b03f6158c0108bd6805f1cdc45e807b02d61ef4361802e8103021439b88bd234e3e34046804d00f605ac3de86c3005e008462d840d20f640542b181fb17cd00be8d39509085610a4017808127d2084416240858e6e018414b816b0f7a1b0c0008561011a316c04d8c8480431cdcb92871300f605ac3de86830cee22f48d387851f1a15bc0a6808500120a6c01040858e261dbcb92823f224a0b9418c92c703ce142c0428294811b013439b87bd0d86469c64b84b918b101368d38c8d00f605ac39b87bd0d861a9c97f85bf117a469c061810101f6000420680f520d2013431e8d0b11e244ac454890f0caa037404686d10cc61254150929920290236361867705360a7c80a8e9308fe023207ac16b0e6e1ef43618677234e10ac0ac842881871cdc3de86c301d205ac39b87bd0d8616dc63380c30c7a03e407a804d0ac2026c2d98d2481eb05ac2db8c67018618f407a40f98c7a33bc07ac0010099030e39b87bd0d864bfc3c28c570e121dec685862111d61f7c25b96f105da34942d3946280f705ac39b87bd0d8622f48d3816d000201ec07c8b6d16b21a3c0bb8d0b11d645543ef84b516a65b4ca258b650b56319a03dc07b097205b203dc737117a030c59b816b02da00043de86c30d4e4bfc8d3878516b603d4595871d02161dcc03d856f029b494c83440f5800205dc39885fd01ea1a3c39b878505e215dc38584ab12761bb426788ef16ae2d5430f85e10e26168428140c382d605b400087370f7a1b0c353868325fe16fc45e814d2dbe12e407a8b570d1e05dc061890d0da259cc57240c381ea1f7c061896b072a3b6c59541778c7a01320a6c14d25fd05b639b88bd169105ae97f85e700c1015e02b81c51dc105a6268872d0ac61d1a0b3d14317c102c60588ae882cb31240888a35189d058e08e800882b71c8c3be84cf2cce57741a189168077047401d856b0381028600b80488117022c05041598cb20fe41f7415790aa5cca0a9c10917110546aa4835280a3173c02840598e1201642804125a1421c2c39a81fc818745543ef81f880831ebc063402582ae1cf439b8721004a32440208703155600d4b3c8771191a315c0a98c8e8083031c012c02501861bdc544862d006a0104afa81510219030e0129673151101060ab862d006a2f6a012c061004a1cdc1e3811d008100ae08e81c0804b030c3db87ad005616fc37b933b0b6e16bc03086f72672055c39e87370e4259e41c6839306de0e543a685a9004a24e409988c111ba04942b586d3230a2e22092cb9105de1c2c3768c8680571eb43db85bf0186055c39e87370e7e1c8437b858b26724cec092802b006a59e41c6839306de268c1ca874d0f22009449c8933026623048bc91610cf2319482b96d3089d04963db87370e7e162c3d6862d262a0dbc4ff88ad20ad030e09287b70dee0e3439b80c3015904960308737078e425c08e91470249030e39e80ff021a055c1d280eb0e0e0bbc030862d006a031407b877f0185055e39e87370e7e1bdc0ab8c7718f61c0c0ac8afb02b62d0492b8395249e24e446e83a502be58ac63c415b8e7e056439b82990075056637b83a9016f02dc03041578e7e017a01dc11d0075055638485cb06e50016002876e824b04940d841538d5a51d20a8cb2f17762f047f98aee829f03dc25c80c6829b16cc1f040558332018200dc01b00a9052e00d81e08257006c0954075803601d209ac01b0269042600d81088293006c4374147803625e20a2c01b0bb1050600d8544827f006c9cc41398036093209bc01b08c904c600d89a0825f006cb98412d80365aea092c01b2431047e00d91ba823b006c3e8411b80361f1a08ac01b13f9044e00d8b068223006c626410f80362802086c01b1795041e00d8b4c8203006c69840ff8036326a07ec01b183103ee00d8cf081f3006c5b840f78036317a07ac01b16bd03ce00d8ca881e3006c65040ed80362c9a075c01b1725039600d85bc81c7006c59040df80362c6a06ec01b1645036600d8c6e81ab006c58f40058036018406a80050f9903562d980e8819f0c0c01840c980361f32063c01b1925031600d8c88815b006c65240ab85e21dec4a3894512321f7c1ab4003af9604a417883990ef6)))) (q (q (ReplayFast.packedGroup 6 0x3240308023007a02841db804b01a6183c08985b301920de418382d905ae031c079811501b2050409b810d018a1cbca4882f30b8a4dd426189470fc2230c43480050032017c34e83ff0bf617940f281f307e9012e2d983790192028402580ed01ba035457780df0f32038a025c14b0d26091c06380f301b203dc03b80c4804700040118b090002008c1db81d705e62f32011c6ab076e1e9400b868f076e2bbca4889450fbe512c57c401990e60542002c5c9214e458426195488003018403a814f076e01841e4804b003e01d40008017000a319c62b8c810e121a3c2689485289624ec429849115fe0a945a24005897230245dd8af72df23142000c0170bc21cdc1e482e500ea1c7400c85b3035e0004b21800512ae18f44f2802318a21c249d286af16a1008e347809d2c4e484c48680230fbe319c93d8c4480970b9400f806100ea00ac08e800901422b9425c930880871c24b9988bb26c100d600b801c80671cb42e7870b144d00be6458c0f16d62f02001c003029200ec45680430be21dc401987c9003e00bc3fe8171027604f425c801c8067052400188ad008617c401d801f005e1e4449991792cd6012c0af96d30279000e45696610006052401d80430be201643b0971522b648e40af813d1266137c019908b0ee217148ca803480b316dc00140438b5e000e33c8149008622b402c862d025204d4992893321761dac001815f2cd651e495687c880b3052401d85f1008622b400f802f0f2224cc85d812900b21dac0af873f2cd6179c3e492ad0259016633c81490252000c3b5404380b2010cb308679115a017485285df1922046c0af858b0b92447a02ec1492cc204f4648888102aa007202cc0430cf2016469b813d096616cc3b040598086598408d88ad0cf2193423385df228a020c0af4043acc219e40a485f111025c3c69b403b8e060e8201acb8d178a0d7464c402f829204241cc876a805300a498a8029005e2d0c1098062805f007c5a7801d020e2ca4014909715d60e743558b2f0e5e163c5a24029803e00741db810700ce25143ef802912d62ca2014c1070d1e005ca258b3e803f007c01d807f07524c3c12c91470d8a007c843806103b659ac453802902865a22014d30f023a096400f801d00fe221c0ec92632bea497cb2340258602033a00fc061003e00a4012803500b9009600e83c700520164443967304ba59e401286c5261e010c42788a72bea047406694a30de200c40178774805301ec36280612bea229c1e286f104ba5a34014407b80f6007c0314081856244047da407f803e57f4030803500c702f45a2405d96a2007202cc01f003a01ecafe8b50807700ec172401f80b201841e3862d006a007400f96792ce6097408e805d20ea179cb4793ff110e19dc3418393061a0cf4b2a405d80ba31d45c58c5715fe32042e680a480bb12e46298bbb15ee31540928b8280b300740308035029d008608697331779007e00f80630041007e00f803bace6018200fc05d003a016400082990056007c00482d1094629ec01d836f290e2bba02ec29900ba01ec00e801f00120304251407b806a018202ec2fb074602da02cc27500c1014e25c80f680231bdc008404d8e0a02ea023c13502a5010e1e28086805f1c7caf0402d8b8209da00fc02502710076030801d005e007c030804700a6327c02e8ca301e21c0c26f8043009a48e43c6802d048201bc624404d809a24e449988dd21165c9c02c828317f633bc8b8803316de269cae0894d226101660788703009a1714a4c91950cbe325c0198be10da6158402c4043809a2ebc2e280431266422ca4c91951742325c019c5e50065010e07892dd0085017664f87231a6a300a023c05300c2011c1d280f1193e1c0cade8b4919462f1c52381c2808f014c64f8283008e0ad2029c01f00a6328c26f873b1522323c023c04d01e2011c2db8f1b1891014e00f857f0e26014c39d8779019202a2029c01f00a603249004059809a03c42e291590f1a24cc8459195192e4c7c62d4053803e01842bf873b0192262c11f87bf16e61fec2f28336803f007c030402d805a03c200fc01f003b012c00e8c6b0b6e067200fcc790192323c0268597050e03c426b8053163a1b7c89d9233246a22fc3808c9f1946285400f86a70c29014e00e81c318d5010e00e80431745013664285af005d010e2db8b9c805f0074635402d8b6e2c4a00ec4f3005a00bc6428c8f008600740788709050a328a021c04b005e00741bc80f1191e1c24279877b190a316c5e3827d09a259c417988d311ae4bc449e8c971c4a2c0c02183990a660422021d32501e100be01784e7191e4e9c021402f991e31e40178ca30096010e62d84b30b663122017cc8f0ac6133c00e80f10e121e842e48c2b0e5a0164064805d118203bc29a802f18b6177c6d9804300fd00be2b185c9099e1cb402c870900ba230429a8103185603bc8a180ab2b3500760788c8f0e1213cc00e8395005a30540178ca300a6321412482430bb6316c63c96110099014e078802f1946049c647402f81e2323c60a84f3005a012c3168c5b190a170c78986972ce62c0a00ec061005e01ec00e402f803a00bc0788c8f0e121e4449991790096022a00ec0f10e1203243c88015127224cc0428c15003a032404080f1191e1c241d481170145007664780530b7e02c4143964b2b82) (q (ReplayFast.packedGroup 6 0x5600a807705bd005601a84b50b5e01c401a800524f624cc845801509ce006401093a700c100865dd977718110066852806717750056002803524f624cc84586ab0b5e018400a8a350e5a071c89c94e30045005601a8061000a1c246298bbf2c46291c5a04005826216cc2db80c5002a017c00280f3018e5c5c4a291551292214c4a5872d0d56045408780d9009e00b44898169028e130c203867308a233140a292e1020e0b4c0f882a2802b031c00a800501e6171401d4015806e0014079803900c2008406280c701924dd408688d7002a009c00c90710bca051a00ac00501e6005401380d90f56077c0754039807200ee01080c48073001407986ab00721e8c397810c8073031c4a29155006e00140798027007a036485c8147023e034401a4037800a03cc01b83b7212e047a01bc0c700c20084062800501e617149ba80c911ae009c06c945f028e00d42f2806f1b6a41c49fb83cc804316cc8528092800b00140a740158042007c0a08015004300840638027897e0112010c0270042017a013c0d9015a031c0798723004e251c46e91bd0e4a18f407f932b00a5009e4f98965018a429407b402181e65f2c05680d90ace147c382811d0b925c5c2c58947128a36bc46088dd0fbe056c01040158b6e00ea009c4710192015402d8013004e3e1c0648efb002a11c408280bf1fb605cc7178089007252740ab87f306f6479a009c0c908e2004c013c17902de02d2009c56100b603242d985b7004e3bec01b8c6318ca01641a68013020a31a439583730dae1c2c262959b0e8d00de0648efb0ac2016c3668055002a16cc013868f0e12512c0ab8373097224f439587e10bf613142618037069a31cc62a8013190500de0cf8037020a0dec0bf8057231a566c05980af042e0e74582825715f5016e0648055002a16cc2db8c8b18e2016426887092e66492c22e893911c222e402d85610bf614040cf811902fe02cc24381ad258201aa02dc5b3191616dc6389733126645e4846845b08b219ac92588eb0d1e5b2c03f8059004e032402d816f017e3f6a02dc0c9210215b463f8a09140a11c477d927f020a12149578e2f098a327404f87f711161f5c3f5956903de19043114055819211c40be81750169009e02a851f004d01562d985b7191628d46324027810603242db847100aa162c3a1802680ab420412d856302e605bc7178efb00723e1a013c0830b6e19fc2b0802718e20afc396805b0a321d1c8c2819f0266035c0008054804f130c2628083019216dc33f805908ba1a3c38496a52e66492c0218a09127224cc45f890d117245e4370859f07d619ac01386c7285e02cc09540278ac229842528757080e416429880db0e6a009a041c5b718c631fcb87872f177d016625c80830b2e0d9402c8c608107165c1b2807f18a23184b87872f177501fe34791591e2631c203dc91318a5002603d801f019201fc172812b024600242e2815700c200a4168865680f701ec03fc06f097e00d203dc01f0256171402cc687008b16dc01a402f805e2e2201dc06100ea016201ac01d006a018403a8c24806b313c00e8061022201fc1db8035262a425c01d8085187e1c24bba89332116011403d80671771011601a807f0f4203241db90970106570437b86f102224c5401d8085187e1c24bba893911ba24ec47e825d0d1e0b3c843925d27ba15c431e95df008a4a4cbe587610f8225340aa87a7134e32c2042c11100fe0edc01a9315212e00ec04185af00f60b3c042863d0715021612e9097262a4f74ae082592e2218dc33b867b004a4b3406692612a15020e03f87a10c2d01fe03f8c3f002e044434785af188a310c5c08bb90e16238a03dc7a1019200d400492f9226201ea03fc07f0b7e044438480350106310c12483952a962ee2041c1110e12171494e8bd280ff055c088407b8222310c0d58c3c806b2ee46038111006a2dac5c040359772301c1dd8111006a30fc384929d003900ee5c08305022100ae03d804100fe04fc030802902360074015803d05ca058c01d81ad05a21b3412485db0b922bea03fc13f2c9a018203dc01f027d00ee00f87cf007600f4051812b0382171436640778b660074039c00501d101c616d8c6680cf1aac39781c700c1018e031801f0af9018e031806700e25f2c227807702c22f6495c85d7126645e449c88c104d21c9c2e090e922c24994323864500e501de2eb893d0fc224cc8bc893911ba230465d87031442334466a82690e4e135c2e090e90dda14d432386450bf614dc039407189725f2a033c06300c204bcb3597cb00ce12e42eb893b11de46dc0b0859917bd019e00f814080c7018403a8c5d0972324202ec0e71c35011e1cc804680b303dc25a8110807756a401d801c807f00a4030403b803e598402c803b00ba00fc94e8bc880bb00fc02c803b00e10166006813080975834030403f876e425a00cc0010091001603a8060800301840008005003200fc02c80c900950166064802905ca1a3c1db81ad00120b445779491128a1f7ca2580170245012e17280b9001100fe00c800500020edc03083c30192028460d8bb5007e302a011cc11181628d46064019800a018400c83c301f90066000803c800b000401180c9007a001400482b301e60de40508061029e04c4b119651037a179420380c701b20314027805e800b008c09883790002) (ReplayFast.packedGroup 5 0x12e40038003000a302400580751836171497a80e10025002e00287090e1602546054007800e12e400d80050d1e001c3c98061004200640058b8305e2009c011800b00f1009e385966b18a607745dd40238042002c5c182f10036001434780070f2624cc85d917900c20064bb8837f167a19ccb35807a800f002c62b801500c2006400580050b2e018c39b80210a32006c3478c670f1e3c2449985bf217659b400340218042008c57f80050016006400d80170042008c62b868f048e00046338a311e1224ec2df868928163232011c0230016008400d8017000a28c449d84b915ee091c628884d00c200642cb80630e6e0c1c347966d2cd616fc6298d2704e6010cb9d92648047002c00d8005146212e449990bb167a2ecc5db402181ae000a00dc379000a011c00b801b0016314425c8c6680370de400280470736000c34784d1289624cc8bc801b0196035c57f401b801600141bc80470736000c06b8af68033002c002805918ae00148b980050042002e030807506f2001434780c900160124183801b00465ccc00c893b12662c24035812b109a45e4123802718fe010c93291c504e65cea013c0d300061794b2840238b2e01d406480a10006001403e8c710cda014400985e518c5006e030807501920de400580a10036319a005c0030016236400dc06100ea3254002868f289624cc84597771785002e03080150016006403a801b0b7e0014b9989391172134438480030d4a02cc064845d09120fac02684fd194e158412d83ff012207ca00dc0052e6624e445c870900061a9405980750026179463f86e107d65a2a00cc0050e12018403a80032d4a171467480130bca2efa005c0750006001400585c500261794631976d01ae146200ac5b70005002eb7e800380e6000a003cb4517662f0a001c015006a001400c82df0046001416f800b002a00d40018afd0d0e171457f4003802e0b7c00380030d56005401a80050d1e009c047870b0035009e002868708aa5c742e28c74803732044a78c728007000c00b8061000a0b7c00580350192262c90080a114de12fc843802d2262024a003c2df0016005401a800505ce0e7434385c51715000e00b800505be1aac0058019023a029c97e883700060dbc4998f7721161e8c003802b0035001e08e800702ea05ec0be90571f763b7c02e85f52fad008602c8c9480170b7c0108015000a009c01780050042009c01a86870b8a2e2c5e1800b0f3900b65c58bc309aa2d12013c0050032005401a8017004731943368686804356a40258005002a0b7c010870b171200245c54021800a005401a8021178200245e14021948e00fa00cc4f301ca))) (q (ReplayFast.packedGroup 3 0x1c0048c8b000a0054632870913510026003800900c2320403a8d72801316cc00140078012001c60880090006002c2db97ca8017000c2db800918ce00340308011000a146439d800b0012000c3bd84d12e6645cc49c89332116004c2df8bc3253a45c41db802904ba5704b2688a7013201a401882ed001e01b42aa92f1083e3162009d2b10e5e2f0a008c00d03be005c00497ca801b000c0058011001a00140048c75008200cc5c54011800a002c004801718ea5a94633400b803e3254004c003000a0184005801f00de002402c80992262269c06986c72b82229c1e1845d045e5c840cd8cc300221794040400b80c2) (q (ReplayFast.packedGroup 1 0x7c0038003000a1a3c64586ab17821cbc1738b890e164a544ba80992b821bc4b0c80248003000498a400b801201bc0014009800616cc004800700ca) (ReplayFast.packedGroup 0 0xe80030b66002400580610002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41176 : (runProg 6 (evenMask 217) (s41176,get4 s41176 0) p41176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h12 h15 h32 h40 h64 h77 h78 h91 h96 h110 h112 h114 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u104 := (R u40 Z2030 40)
  have u46 := (R u110 Z2348 110)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s41176 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3384,Z7575,(R u1 Z7 1)⟩,⟨Z941,(R (R Z4463 u32 32) u96 96),Z941,Z941⟩,⟨(R u114 Z1752 114),(R Z5500 u91 91),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6805 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z173 68),Z3596,(R Z7847 u64 64),(R u68 Z173 68)⟩,⟨Z1116,(R (R (R Z4924 u15 15) u32 32) u96 96),Z1116,Z1116⟩,⟨(R u110 Z1959 110),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u117 Z2744 117),Z6980,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z387,Z3803,Z387,Z387⟩,⟨(R u121 Z1279 121),(R (R Z5122 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2159 u46 46),Z5759,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2946,(R Z7174 u77 77),Z2946,Z2946⟩⟩,⟨⟨Z736,(R Z4176 u120 120),Z736,Z736⟩,⟨Z1472,(R (R Z5340 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2272,(R Z6492 u64 64),Z2272,Z2272⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7380 u77 77),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3430,Z7635,(R u65 Z26 65)⟩,⟨(R u4 Z982 4),Z4513,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1808,(R Z5528 u120 120),Z1808,Z1808⟩,⟨Z2635,Z6861,Z2635,Z2635⟩⟩,⟨⟨Z251,Z3649,Z251,Z251⟩,⟨Z1146,(R (R (R Z4979 u15 15) u32 32) u96 96),Z1146,Z1146⟩,⟨Z2022,(R (R (R Z5648 u32 32) u96 96) u120 120),Z2022,Z2022⟩,⟨(R u117 Z2787 117),Z7051,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z465 u14 14),Z3854,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1316,Z5170,Z1316,Z1316⟩,⟨Z2191,(R Z5813 u120 120),Z2191,Z2191⟩,⟨Z2999,Z7220,Z2999,Z2999⟩⟩,⟨⟨(R (R (R (R Z779 u12 12) u14 14) u15 15) u32 32),Z4303,(R (R (R (R Z779 u12 12) u14 14) u15 15) u32 32),(R (R (R (R Z779 u12 12) u14 14) u15 15) u32 32)⟩,⟨(R (R Z1523 u14 14) u32 32),(R Z5369 u120 120),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨(R Z2318 u46 46),(R Z6597 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3211,(R Z7422 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3495,(R Z7672 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1018,(R Z4574 u120 120),Z1018,Z1018⟩,⟨(R u4 Z1838 4),(R (R Z5589 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2673,Z6896,Z2673,Z2673⟩⟩,⟨⟨(R Z307 u15 15),Z3719,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1175,(R Z5011 u15 15),Z1175,Z1175⟩,⟨(R u40 Z2046 40),Z5679,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u117 Z2845 117),Z7087,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z541,Z3880,Z541,Z541⟩,⟨Z1343,(R (R Z5238 u32 32) u96 96),Z1343,Z1343⟩,⟨Z2221,(R Z6028 u64 64),Z2221,Z2221⟩,⟨(R u121 Z3039 121),Z7269,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4406 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R (R Z5435 u32 32) u91 91) u96 96),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2402,Z6724,Z2402,Z2402⟩,⟨Z3261,Z7453,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3564,(R Z7753 u64 64),(R u4 Z154 4)⟩,⟨Z1070,(R (R Z4660 u112 112) u120 120),Z1070,Z1070⟩,⟨(R u117 Z1905 117),(R (R Z5607 u32 32) u96 96),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2722 53),Z6937,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3759,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1211,(R (R Z5037 u15 15) u112 112),Z1211,Z1211⟩,⟨(R u121 Z2115 121),(R Z5721 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2922 57),Z7132,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z619,(R Z4078 u15 15),Z619,Z619⟩,⟨Z1409,(R Z5281 u120 120),Z1409,Z1409⟩,⟨Z2242,(R (R Z6289 u64 64) u77 77),Z2242,Z2242⟩,⟨Z3092,(R Z7308 u77 77),Z3092,Z3092⟩⟩,⟨⟨Z901,(R (R Z4440 u32 32) u96 96),Z901,Z901⟩,⟨(R u65 Z1694 65),(R (R Z5460 u91 91) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2443,Z6752,Z2443,Z2443⟩,⟨Z3337,Z7502,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3390,(R Z7587 u64 64),(R u1 Z11 1)⟩,⟨Z950,(R (R Z4467 u32 32) u96 96),Z950,Z950⟩,⟨Z1770,(R (R Z5510 u32 32) u96 96),Z1770,Z1770⟩,⟨(R u114 Z2601 114),Z6819,(R u114 Z2601 114),(R u114 Z2601 114)⟩⟩,⟨⟨(R u1 Z180 1),Z3613,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1121,(R (R (R (R Z4953 u15 15) u32 32) u91 91) u96 96),Z1121,Z1121⟩,⟨(R Z1973 u104 104),(R (R Z5630 u32 32) u96 96),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2751 117),(R Z6991 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z401 1),Z3823,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1289,(R (R Z5126 u32 32) u96 96),Z1289,Z1289⟩,⟨Z2164,Z5781,Z2164,Z2164⟩,⟨(R u57 Z2952 57),(R Z7185 u77 77),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z740,(R (R Z4204 u32 32) u96 96),Z740,Z740⟩,⟨Z1478,(R (R Z5344 u32 32) u96 96),Z1478,Z1478⟩,⟨Z2284,Z6528,Z2284,Z2284⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7397 u64 64) u77 77),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3446,Z7644,(R u65 Z30 65)⟩,⟨(R u4 Z989 4),(R Z4526 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1816,(R Z5552 u112 112),Z1816,Z1816⟩,⟨Z2646,Z6875,Z2646,Z2646⟩⟩,⟨⟨(R u78 Z263 78),Z3686,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1156,(R (R (R Z4983 u15 15) u32 32) u96 96),Z1156,Z1156⟩,⟨(R Z2026 u104 104),(R (R Z5652 u32 32) u96 96),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u53 Z2807 53),(R Z7066 u77 77),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z476,Z3861,Z476,Z476⟩,⟨Z1325,(R (R Z5195 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2198,(R Z5822 u112 112),Z2198,Z2198⟩,⟨(R u57 Z3003 57),Z7227,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R (R Z784 u12 12) u14 14) u32 32),(R Z4330 u91 91),(R (R (R Z784 u12 12) u14 14) u32 32),(R (R (R Z784 u12 12) u14 14) u32 32)⟩,⟨(R u78 Z1534 78),(R Z5386 u120 120),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2347 u77 77),(R Z6649 u64 64),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R Z3235 u64 64),Z7426,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3506,(R Z7687 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4594 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1859 68),(R (R (R Z5594 u32 32) u96 96) u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2689 u50 50),Z6902,(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨Z316,Z3727,Z316,Z316⟩,⟨Z1179,(R (R Z5017 u15 15) u120 120),Z1179,Z1179⟩,⟨(R u40 Z2053 40),(R Z5691 u112 112),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R Z2857 u120 120),(R Z7106 u64 64),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u68 Z574 68),Z3884,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1349,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1349,Z1349⟩,⟨Z2225,Z6129,Z2225,Z2225⟩,⟨(R Z3074 u64 64),(R Z7277 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z864,(R (R Z4422 u32 32) u96 96),Z864,Z864⟩,⟨Z1599,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1599,Z1599⟩,⟨Z2407,Z6733,Z2407,Z2407⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z7460 u64 64),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3575,(R Z7781 u64 64),(R u68 Z161 68)⟩,⟨Z1088,(R Z4668 u112 112),Z1088,Z1088⟩,⟨(R u117 Z1913 117),(R (R Z5612 u32 32) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2727 53),Z6947,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3784,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5053 u15 15) u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u121 Z2123 121),Z5730,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2929 57),(R Z7144 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4104 u15 15),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1435,Z5289,Z1435,Z1435⟩,⟨Z2247,Z6309,Z2247,Z2247⟩,⟨Z3096,(R (R Z7331 u64 64) u77 77),Z3096,Z3096⟩⟩,⟨⟨Z911,(R (R (R Z4444 u32 32) u96 96) u112 112),Z911,Z911⟩,⟨(R Z1706 u113 113),(R Z5473 u91 91),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2447,(R Z6763 u64 64),Z2447,Z2447⟩,⟨Z3352,Z7520,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3417,Z7603,(R u1 Z15 1)⟩,⟨(R Z967 u91 91),(R Z4486 u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1788,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1788,Z1788⟩,⟨(R u114 (R Z2607 u113 113) 114),Z6826,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩⟩,⟨⟨(R u65 Z207 65),Z3635,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1125,(R (R Z4961 u15 15) u91 91),Z1125,Z1125⟩,⟨(R u40 Z1986 40),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨(R u53 Z2756 53),(R Z7015 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3829,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1300,Z5133,Z1300,Z1300⟩,⟨(R u110 Z2174 110),Z5793,(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u121 (R u114 Z2974 114) 121),Z7193,(R u121 (R u114 Z2974 114) 121),(R u121 (R u114 Z2974 114) 121)⟩⟩,⟨⟨Z750,(R Z4240 u120 120),Z750,Z750⟩,⟨(R Z1498 u77 77),(R (R Z5349 u32 32) u96 96),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2292,Z6537,Z2292,Z2292⟩,⟨(R (R Z3181 u46 46) u64 64),Z7409,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3472,Z7650,(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),(R Z4539 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u40 (R u4 Z1825 4) 40),Z5563,(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨Z2658,(R Z6883 u64 64),Z2658,Z2658⟩⟩,⟨⟨Z270,Z3692,Z270,Z270⟩,⟨Z1161,(R (R (R Z4988 u15 15) u32 32) u96 96),Z1161,Z1161⟩,⟨(R u40 Z2031 40),Z5660,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u53 Z2817 53),Z7073,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z490,Z3868,Z490,Z490⟩,⟨Z1330,(R (R Z5215 u91 91) u112 112),Z1330,Z1330⟩,⟨Z2210,(R (R Z5848 u112 112) u120 120),Z2210,Z2210⟩,⟨(R u57 Z3013 57),(R Z7237 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z811,(R (R Z4355 u91 91) u120 120),Z811,Z811⟩,⟨(R u78 Z1545 78),(R Z5414 u120 120),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u110 Z2382 110),(R Z6688 u64 64),(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨Z3245,Z7432,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3538,Z7703,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1056 117),Z4611,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1871,(R (R Z5598 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u114 Z2694 114),Z6915,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z323,Z3735,Z323,Z323⟩,⟨Z1186,(R (R Z5022 u15 15) u112 112),Z1186,Z1186⟩,⟨(R u57 Z2089 57),Z5708,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2881 u64 64),Z7110,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z3959 u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1363,Z5247,Z1363,Z1363⟩,⟨Z2234,(R Z6168 u64 64),Z2234,Z2234⟩,⟨Z3083,(R Z7291 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z885,(R (R Z4428 u32 32) u96 96),Z885,Z885⟩,⟨(R Z1603 u96 96),(R Z5445 u91 91),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2415,Z6737,Z2415,Z2415⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),Z7472,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3583,(R Z7795 u64 64),(R u68 Z165 68)⟩,⟨Z1098,Z4704,Z1098,Z1098⟩,⟨Z1924,(R (R Z5616 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u53 Z2732 53),Z6969,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u40 (R u4 Z353 4) 40),Z3791,(R u40 (R u4 Z353 4) 40),(R u40 (R u4 Z353 4) 40)⟩,⟨(R u57 Z1242 57),(R Z5090 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2131,(R Z5736 u112 112),Z2131,Z2131⟩,⟨(R u121 Z2934 121),(R Z7151 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4138 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z5296 u112 112),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2256,(R Z6400 u64 64),Z2256,Z2256⟩,⟨Z3100,(R Z7341 u77 77),Z3100,Z3100⟩⟩,⟨⟨Z922,(R (R (R Z4454 u32 32) u96 96) u120 120),Z922,Z922⟩,⟨(R Z1735 u50 50),(R Z5479 u91 91),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R Z2451 u112 112),(R (R Z6778 u64 64) u77 77),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3359,(R Z7545 u64 64),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3424,(R Z7631 u64 64),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),Z4502,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1799,(R (R Z5519 u32 32) u96 96),Z1799,Z1799⟩,⟨(R u114 (R Z2611 u113 113) 114),Z6837,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨(R Z225 u77 77),Z3642,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1129,(R Z4967 u15 15),Z1129,Z1129⟩,⟨Z2016,(R (R Z5644 u32 32) u96 96),Z2016,Z2016⟩,⟨(R u53 Z2763 53),(R Z7035 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z440,Z3837,Z440,Z440⟩,⟨Z1311,(R Z5141 u112 112),Z1311,Z1311⟩,⟨Z2178,(R (R Z5798 u112 112) u120 120),Z2178,Z2178⟩,⟨(R u121 Z2979 121),Z7204,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z754 u77 77),Z4266,(R Z754 u77 77),(R Z754 u77 77)⟩,⟨Z1507,Z5354,Z1507,Z1507⟩,⟨Z2308,Z6557,Z2308,Z2308⟩,⟨(R u110 Z3200 110),Z7414,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3488,Z7665,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),Z4548,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1833 4),(R Z5571 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2663 u113 113),Z6889,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R Z302 u15 15),Z3710,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1167,(R Z4997 u15 15),Z1167,Z1167⟩,⟨(R u40 Z2038 40),Z5675,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u53 Z2821 53),Z7080,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z517 u12 12),Z3876,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1338,(R Z5228 u112 112),Z1338,Z1338⟩,⟨Z2216,Z5914,Z2216,Z2216⟩,⟨(R u121 Z3027 121),Z7255,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z833,Z4374,Z833,Z833⟩,⟨Z1564,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1564,Z1564⟩,⟨(R u110 (R u78 Z2393 78) 110),Z6716,(R u110 (R u78 Z2393 78) 110),(R u110 (R u78 Z2393 78) 110)⟩,⟨Z3257,Z7442,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3546,(R Z7731 u64 64),(R u4 Z146 4)⟩,⟨(R u117 Z1064 117),(R Z4636 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1888 53),(R (R Z5603 u32 32) u96 96),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u114 Z2706 114),(R Z6929 u77 77),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨Z330,Z3741,Z330,Z330⟩,⟨Z1198,(R (R Z5029 u15 15) u112 112),Z1198,Z1198⟩,⟨(R u57 Z2097 57),Z5714,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2918 57),(R Z7117 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4070 u15 15) u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1394,(R Z5261 u112 112),Z1394,Z1394⟩,⟨Z2238,Z6224,Z2238,Z2238⟩,⟨Z3087,(R Z7296 u77 77),Z3087,Z3087⟩⟩,⟨⟨(R Z890 u50 50),(R (R Z4434 u32 32) u96 96),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u1 Z1663 1),(R Z5455 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2439,Z6746,Z2439,Z2439⟩,⟨Z3323,Z7486,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3591,(R Z7817 u64 64),(R u68 Z169 68)⟩,⟨Z1107,(R Z4719 u120 120),Z1107,Z1107⟩,⟨(R u40 Z1937 40),(R (R (R Z5621 u32 32) u96 96) u120 120),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u117 Z2739 117),Z6974,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3797,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1254 57),(R (R Z5117 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2151,(R Z5749 u120 120),Z2151,Z2151⟩,⟨(R u121 Z2940 121),Z7170,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z4162 u112 112),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1447,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1447,Z1447⟩,⟨(R Z2267 u12 12),Z6455,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3104,(R (R Z7361 u64 64) u77 77),Z3104,Z3104⟩⟩,⟨⟨Z932,(R (R Z4459 u32 32) u96 96),Z932,Z932⟩,⟨(R u114 Z1741 114),(R Z5486 u91 91),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u40 Z2472 40),Z6785,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3376,(R Z7565 u64 64),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3385,Z7576,(R u1 Z8 1)⟩,⟨Z942,(R (R Z4464 u32 32) u96 96),Z942,Z942⟩,⟨(R u114 Z1755 114),(R (R Z5505 u91 91) u120 120),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u114 Z2598 114),Z6806,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u68 Z174 68),Z3599,(R Z7848 u64 64),(R u68 Z174 68)⟩,⟨Z1117,(R (R (R Z4939 u15 15) u32 32) u96 96),Z1117,Z1117⟩,⟨(R u110 Z1967 110),(R (R Z5627 u32 32) u96 96),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u117 Z2745 117),(R Z6981 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3805,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2161 u46 46),(R (R Z5770 u112 112) u120 120),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2947 57),(R Z7176 u77 77),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z737,Z4179,Z737,Z737⟩,⟨Z1473,(R (R Z5341 u32 32) u96 96),Z1473,Z1473⟩,⟨Z2276,Z6493,Z2276,Z2276⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7382 u64 64) u77 77),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3441,Z7641,(R u65 Z27 65)⟩,⟨(R u4 Z984 4),Z4518,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1813,(R Z5535 u112 112),Z1813,Z1813⟩,⟨Z2636,(R Z6862 u64 64),Z2636,Z2636⟩⟩,⟨⟨(R Z254 u14 14),Z3651,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1151,(R (R (R Z4980 u15 15) u32 32) u96 96),Z1151,Z1151⟩,⟨Z2023,(R (R (R Z5649 u32 32) u96 96) u120 120),Z2023,Z2023⟩,⟨(R u117 Z2788 117),(R Z7052 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z466 u12 12) u14 14),Z3858,(R (R Z466 u12 12) u14 14),(R (R Z466 u12 12) u14 14)⟩,⟨Z1317,(R Z5176 u112 112),Z1317,Z1317⟩,⟨Z2193,(R Z5818 u112 112),Z2193,Z2193⟩,⟨(R u57 Z3000 57),Z7224,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R (R Z780 u12 12) u14 14) u15 15),(R (R (R Z4318 u32 32) u91 91) u96 96),(R (R (R Z780 u12 12) u14 14) u15 15),(R (R (R Z780 u12 12) u14 14) u15 15)⟩,⟨Z1531,(R Z5378 u120 120),Z1531,Z1531⟩,⟨(R Z2319 u46 46),(R Z6600 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3232 u64 64),Z7423,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3498,Z7679,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,(R Z4576 u120 120),Z1023,Z1023⟩,⟨(R u68 Z1848 68),(R (R Z5590 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2675,Z6898,Z2675,Z2675⟩⟩,⟨⟨Z310,Z3722,Z310,Z310⟩,⟨Z1176,(R Z5012 u15 15),Z1176,Z1176⟩,⟨(R u40 Z2047 40),(R Z5683 u120 120),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u117 Z2846 117),Z7093,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z543 u91 91),Z3881,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1344,(R (R Z5239 u32 32) u96 96),Z1344,Z1344⟩,⟨Z2222,Z6061,Z2222,Z2222⟩,⟨Z3052,Z7270,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z851 65),(R Z4407 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1593,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1593,Z1593⟩,⟨Z2403,(R Z6730 u64 64),Z2403,Z2403⟩,⟨Z3263,Z7454,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3566,(R Z7762 u64 64),(R u4 Z157 4)⟩,⟨Z1076,(R Z4662 u112 112),Z1076,Z1076⟩,⟨(R u117 Z1907 117),(R (R Z5608 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2724 53),Z6939,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3760,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1229 u96 96),(R (R (R Z5038 u15 15) u112 112) u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2117 121),Z5722,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2926 57),Z7135,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4080 u15 15),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R (R Z1415 u12 12) u32 32),Z5283,(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨Z2243,(R (R Z6292 u64 64) u77 77),Z2243,Z2243⟩,⟨Z3093,(R (R Z7319 u64 64) u77 77),Z3093,Z3093⟩⟩,⟨⟨(R u114 Z903 114),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u65 Z1698 65),(R Z5461 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2444,Z6757,Z2444,Z2444⟩,⟨Z3339,Z7503,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3412,Z7595,(R u1 Z12 1)⟩,⟨Z956,(R (R Z4468 u32 32) u96 96),Z956,Z956⟩,⟨Z1773,(R (R Z5511 u32 32) u96 96),Z1773,Z1773⟩,⟨(R u114 Z2602 114),Z6821,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u1 Z186 1),Z3620,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1122,(R (R Z4954 u15 15) u91 91),Z1122,Z1122⟩,⟨Z1977,(R (R Z5631 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7000 u64 64),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3826,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1291,Z5127,Z1291,Z1291⟩,⟨(R u110 Z2167 110),(R Z5789 u112 112),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u57 Z2953 57),(R Z7186 u77 77),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z741,Z4206,Z741,Z741⟩,⟨Z1495,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1495,Z1495⟩,⟨(R Z2289 u112 112),(R Z6529 u64 64),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3158,Z7399,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3469,Z7645,(R u65 Z31 65)⟩,⟨(R u4 Z990 4),(R Z4528 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1817,(R Z5555 u120 120),Z1817,Z1817⟩,⟨Z2647,Z6876,Z2647,Z2647⟩⟩,⟨⟨Z264,Z3689,Z264,Z264⟩,⟨Z1157,(R (R (R (R Z4984 u15 15) u32 32) u96 96) u112 112),Z1157,Z1157⟩,⟨(R Z2027 u104 104),(R Z5656 u112 112),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u53 Z2808 53),(R (R Z7067 u64 64) u77 77),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z478 78),Z3862,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1326,Z5197,Z1326,Z1326⟩,⟨Z2204,(R Z5833 u120 120),Z2204,Z2204⟩,⟨(R u57 Z3010 57),Z7228,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z785 78),(R Z4333 u91 91),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1535,Z5387,Z1535,Z1535⟩,⟨(R u110 Z2379 110),(R Z6652 u64 64),(R u110 Z2379 110),(R u110 Z2379 110)⟩,⟨Z3237,Z7427,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3528,Z7692,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1041 53),(R Z4596 u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1860 68),(R (R Z5595 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2690 u50 50),Z6905,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨Z317,Z3729,Z317,Z317⟩,⟨Z1180,(R Z5018 u15 15),Z1180,Z1180⟩,⟨(R u40 Z2055 40),(R Z5692 u112 112),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u40 Z2869 40),Z7107,(R u40 Z2869 40),(R u40 Z2869 40)⟩⟩,⟨⟨(R u68 Z577 68),Z3885,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1350,(R (R Z5244 u32 32) u96 96),Z1350,Z1350⟩,⟨Z2228,Z6132,Z2228,Z2228⟩,⟨(R Z3075 u64 64),Z7284,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z865,(R (R Z4423 u32 32) u96 96),Z865,Z865⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R (R Z5441 u32 32) u91 91) u96 96),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2409,Z6734,Z2409,Z2409⟩,⟨(R (R Z3313 u96 96) u112 112),Z7466,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3577,Z7788,(R u68 Z162 68)⟩,⟨Z1090,(R Z4695 u120 120),Z1090,Z1090⟩,⟨(R u117 Z1914 117),(R (R (R Z5613 u32 32) u96 96) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2728 53),(R Z6958 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u40 (R u4 Z347 4) 40),Z3786,(R u40 (R u4 Z347 4) 40),(R u40 (R u4 Z347 4) 40)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5060 u32 32) u96 96),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u121 Z2125 121),Z5731,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2930 121),Z7145,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4107 u15 15) u120 120),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1436,Z5290,Z1436,Z1436⟩,⟨Z2248,Z6329,Z2248,Z2248⟩,⟨Z3097,(R Z7332 u77 77),Z3097,Z3097⟩⟩,⟨⟨Z917,(R (R Z4450 u32 32) u96 96),Z917,Z917⟩,⟨Z1712,(R Z5476 u91 91),Z1712,Z1712⟩,⟨(R Z2448 u112 112),(R Z6767 u77 77),(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3353,Z7529,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3418,(R Z7604 u64 64),(R u1 Z17 1)⟩,⟨(R Z968 u91 91),(R Z4498 u120 120),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1789,(R (R Z5516 u32 32) u96 96),Z1789,Z1789⟩,⟨(R u114 (R Z2608 u113 113) 114),Z6827,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩⟩,⟨⟨(R u65 Z208 65),Z3637,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1126,(R (R Z4963 u15 15) u91 91),Z1126,Z1126⟩,⟨Z1995,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1995,Z1995⟩,⟨(R u53 Z2757 53),(R Z7021 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3830,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1302,(R Z5134 u120 120),Z1302,Z1302⟩,⟨(R u110 Z2175 110),Z5794,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u121 Z2975 121),Z7199,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z751,Z4248,Z751,Z751⟩,⟨(R Z1499 u77 77),(R (R Z5350 u32 32) u96 96),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R Z2293 u112 112),Z6540,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7410 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3473,(R Z7651 u64 64),Z35⟩,⟨(R u68 Z1006 68),(R Z4540 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1827 4),Z5564,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2659,Z6884,Z2659,Z2659⟩⟩,⟨⟨(R u78 Z274 78),Z3696,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1163,(R (R (R Z4989 u15 15) u32 32) u96 96),Z1163,Z1163⟩,⟨(R u40 Z2032 40),Z5662,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u53 Z2818 53),Z7074,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z493,Z3873,Z493,Z493⟩,⟨Z1335,(R (R Z5218 u91 91) u120 120),Z1335,Z1335⟩,⟨Z2211,(R (R Z5849 u112 112) u120 120),Z2211,Z2211⟩,⟨(R u57 Z3014 57),Z7246,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4359 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u78 Z1546 78),Z5417,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u110 (R u78 Z2383 78) 110),(R Z6705 u64 64),(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,⟨Z3246,(R Z7433 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3540,(R Z7704 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1058 117),(R Z4622 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1874 53),(R (R Z5599 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u114 Z2695 114),(R Z6916 u64 64),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨Z327,Z3737,Z327,Z327⟩,⟨Z1189,(R (R Z5025 u15 15) u120 120),Z1189,Z1189⟩,⟨(R u57 Z2091 57),(R Z5710 u112 112),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2914 57),Z7113,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z586 68),Z3963,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1364,(R Z5251 u112 112),Z1364,Z1364⟩,⟨Z2235,Z6185,Z2235,Z2235⟩,⟨Z3084,(R Z7292 u64 64),Z3084,Z3084⟩⟩,⟨⟨(R Z887 u50 50),(R (R Z4429 u32 32) u96 96),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5447 u91 91) u112 112),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2418,Z6740,Z2418,Z2418⟩,⟨Z3317,(R Z7473 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3585,(R Z7796 u64 64),(R u68 Z166 68)⟩,⟨Z1100,(R Z4714 u120 120),Z1100,Z1100⟩,⟨(R u40 Z1925 40),(R (R Z5617 u32 32) u96 96),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u53 Z2735 53),(R Z6970 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3792,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1248 57),(R (R Z5102 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,(R Z5737 u112 112),Z2136,Z2136⟩,⟨(R u121 Z2935 121),(R Z7157 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R Z4140 u32 32) u96 96),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R Z1444 u91 91),(R Z5297 u112 112),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2259,Z6405,Z2259,Z2259⟩,⟨Z3101,(R (R Z7342 u64 64) u77 77),Z3101,Z3101⟩⟩,⟨⟨Z924,(R (R (R Z4455 u32 32) u96 96) u120 120),Z924,Z924⟩,⟨(R Z1736 u50 50),(R (R Z5481 u91 91) u112 112),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u40 Z2459 40),Z6781,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3372,(R Z7551 u64 64),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3425,(R Z7632 u64 64),(R u65 Z22 65)⟩,⟨(R u4 Z976 4),Z4505,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1802,(R (R Z5520 u32 32) u96 96),Z1802,Z1802⟩,⟨Z2613,(R Z6838 u64 64),Z2613,Z2613⟩⟩,⟨⟨Z228,Z3644,Z228,Z228⟩,⟨Z1134,(R Z4968 u15 15),Z1134,Z1134⟩,⟨Z2018,(R (R Z5645 u32 32) u96 96),Z2018,Z2018⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z7036 u64 64),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨Z450,Z3839,Z450,Z450⟩,⟨Z1312,Z5146,Z1312,Z1312⟩,⟨(R u110 Z2180 110),(R Z5800 u112 112),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u121 (R u114 Z2980 114) 121),Z7212,(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨(R Z755 u77 77),Z4268,(R Z755 u77 77),(R Z755 u77 77)⟩,⟨Z1509,(R Z5356 u112 112),Z1509,Z1509⟩,⟨Z2310,Z6561,Z2310,Z2310⟩,⟨(R u110 Z3203 110),Z7416,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3489,(R Z7666 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),Z4554,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1834 4),(R Z5583 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2665 u113 113),Z6890,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R Z303 u15 15),Z3713,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1169,(R Z4999 u15 15),Z1169,Z1169⟩,⟨(R u40 Z2040 40),(R Z5676 u120 120),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u53 Z2822 53),(R Z7081 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z526,Z3877,Z526,Z526⟩,⟨Z1339,(R (R Z5235 u32 32) u96 96),Z1339,Z1339⟩,⟨Z2217,Z5989,Z2217,Z2217⟩,⟨(R u121 Z3028 121),(R Z7256 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4378,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1566,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1566,Z1566⟩,⟨(R u110 (R u78 Z2394 78) 110),Z6718,(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,⟨Z3258,(R Z7443 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3547,(R Z7732 u64 64),(R u4 Z147 4)⟩,⟨(R u117 Z1065 117),(R Z4656 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1891 53),(R (R (R Z5604 u32 32) u96 96) u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u114 Z2707 114),(R (R Z6931 u64 64) u77 77),(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨Z332,Z3756,Z332,Z332⟩,⟨(R Z1203 u32 32),(R Z5031 u15 15),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2100 57),Z5715,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2919 57),Z7123,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4071 u15 15) u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1396,Z5263,Z1396,Z1396⟩,⟨Z2239,(R Z6232 u64 64),Z2239,Z2239⟩,⟨Z3088,(R Z7304 u77 77),Z3088,Z3088⟩⟩,⟨⟨Z895,(R (R Z4436 u32 32) u96 96),Z895,Z895⟩,⟨(R u1 Z1672 1),(R Z5456 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2440,(R Z6747 u64 64),Z2440,Z2440⟩,⟨Z3325,(R Z7487 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3593,(R Z7826 u64 64),(R u68 Z170 68)⟩,⟨Z1108,(R Z4720 u120 120),Z1108,Z1108⟩,⟨(R Z1949 u46 46),(R (R Z5622 u32 32) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2740 117),Z6975,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3799,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1268 121),(R (R Z5118 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2156,Z5752,Z2156,Z2156⟩,⟨(R u121 Z2941 121),(R Z7171 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z4171,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1450,(R (R Z5323 u91 91) u120 120),Z1450,Z1450⟩,⟨(R Z2268 u12 12),Z6456,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7368 u77 77),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z935,(R (R Z4460 u32 32) u96 96),Z935,Z935⟩,⟨(R u114 Z1744 114),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6791,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3378,(R Z7566 u64 64),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3386,(R Z7577 u64 64),(R u1 Z9 1)⟩,⟨Z944,(R (R Z4465 u32 32) u96 96),Z944,Z944⟩,⟨Z1760,(R Z5507 u91 91),Z1760,Z1760⟩,⟨(R u114 Z2599 114),Z6811,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨Z175,Z3603,(R Z7852 u64 64),Z175⟩,⟨Z1118,(R Z4941 u15 15),Z1118,Z1118⟩,⟨(R u110 Z1968 110),(R (R (R Z5628 u32 32) u96 96) u120 120),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u117 Z2749 117),Z6989,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3806,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1282 u91 91),(R (R Z5124 u32 32) u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2162 u46 46),(R Z5772 u112 112),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2949 57),(R Z7177 u77 77),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z738,Z4187,Z738,Z738⟩,⟨Z1474,(R (R Z5342 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2278,Z6501,Z2278,Z2278⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7390 u77 77),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3443,(R Z7642 u64 64),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),Z4520,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1814,(R Z5538 u120 120),Z1814,Z1814⟩,⟨Z2639,Z6864,Z2639,Z2639⟩⟩,⟨⟨(R u78 Z256 78),Z3675,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1153,(R (R (R Z4981 u15 15) u32 32) u96 96),Z1153,Z1153⟩,⟨(R Z2024 u104 104),(R (R Z5650 u32 32) u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u117 Z2789 117),(R Z7053 u77 77),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3859,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1319,(R Z5189 u120 120),Z1319,Z1319⟩,⟨Z2194,(R (R Z5819 u112 112) u120 120),Z2194,Z2194⟩,⟨(R u57 Z3001 57),Z7225,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R (R (R Z781 u12 12) u14 14) u15 15) u32 32),(R (R (R Z4320 u32 32) u91 91) u96 96),(R (R (R (R Z781 u12 12) u14 14) u15 15) u32 32),(R (R (R (R Z781 u12 12) u14 14) u15 15) u32 32)⟩,⟨(R u78 Z1532 78),Z5379,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2320 u46 46),(R Z6625 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3233 u64 64),Z7424,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3500,(R Z7681 u64 64),Z88⟩,⟨(R u53 Z1027 53),Z4579,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1853 68),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2683,Z6899,Z2683,Z2683⟩⟩,⟨⟨Z311,Z3725,Z311,Z311⟩,⟨Z1177,(R (R Z5014 u15 15) u112 112),Z1177,Z1177⟩,⟨(R u40 Z2050 40),Z5684,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u117 Z2847 117),Z7095,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z544 u91 91),Z3882,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1346,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1346,Z1346⟩,⟨Z2223,(R Z6097 u64 64),Z2223,Z2223⟩,⟨Z3072,(R Z7271 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z854 65),Z4411,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1594,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1594,Z1594⟩,⟨Z2404,Z6731,Z2404,Z2404⟩,⟨Z3291,Z7456,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u12 12),Z3572,(R Z7767 u64 64),(R (R u4 Z158 4) u12 12)⟩,⟨Z1078,(R Z4663 u112 112),Z1078,Z1078⟩,⟨(R u117 Z1909 117),(R (R Z5609 u32 32) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2725 53),Z6944,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u40 (R u4 Z341 4) 40),Z3762,(R u40 (R u4 Z341 4) 40),(R u40 (R u4 Z341 4) 40)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5041 u15 15) u112 112),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u121 Z2119 121),Z5724,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2927 57),(R Z7136 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4090 u15 15),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R (R Z1419 u12 12) u32 32),(R Z5285 u112 112),(R (R Z1419 u12 12) u32 32),(R (R Z1419 u12 12) u32 32)⟩,⟨Z2244,Z6301,Z2244,Z2244⟩,⟨Z3094,(R Z7320 u77 77),Z3094,Z3094⟩⟩,⟨⟨(R u114 Z905 114),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u65 Z1700 65),(R (R Z5466 u91 91) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2445,Z6761,Z2445,Z2445⟩,⟨Z3341,Z7510,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3413,(R Z7596 u64 64),(R u1 Z13 1)⟩,⟨(R Z964 u91 91),Z4470,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1782,(R (R Z5512 u32 32) u96 96),Z1782,Z1782⟩,⟨(R u114 Z2605 114),Z6822,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u1 Z193 1),Z3632,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1123,(R (R Z4955 u15 15) u91 91),Z1123,Z1123⟩,⟨(R u40 Z1982 40),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨Z2753,Z7007,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z415 65),Z3827,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1294,Z5129,Z1294,Z1294⟩,⟨(R u110 Z2169 110),Z5791,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u57 Z2956 57),(R (R Z7187 u64 64) u77 77),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z748,Z4212,Z748,Z748⟩,⟨(R Z1496 u77 77),(R (R Z5347 u32 32) u96 96),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R Z2290 u112 112),(R Z6532 u64 64),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7402,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3470,Z7647,(R u65 Z32 65)⟩,⟨(R u68 Z999 68),Z4536,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1818,Z5557,Z1818,Z1818⟩,⟨Z2648,(R Z6877 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R u78 Z268 78),Z3690,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1158,(R (R (R Z4986 u15 15) u32 32) u96 96),Z1158,Z1158⟩,⟨(R Z2028 u104 104),Z5658,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u53 Z2809 53),Z7070,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z479 78),Z3863,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1328,(R Z5204 u120 120),Z1328,Z1328⟩,⟨Z2207,(R Z5834 u120 120),Z2207,Z2207⟩,⟨(R u57 Z3011 57),Z7230,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z786 78),(R (R Z4342 u91 91) u112 112),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u78 Z1536 78),(R Z5390 u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u110 Z2380 110),Z6677,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3243,Z7429,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3531,Z7695,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1043 53),(R Z4606 u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1864 68),(R (R Z5596 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2691,Z6910,Z2691,Z2691⟩⟩,⟨⟨Z321,Z3732,Z321,Z321⟩,⟨Z1181,(R Z5019 u15 15),Z1181,Z1181⟩,⟨Z2083,Z5701,Z2083,Z2083⟩,⟨(R u40 Z2875 40),Z7108,(R u40 Z2875 40),(R u40 Z2875 40)⟩⟩,⟨⟨(R u68 Z580 68),Z3886,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1353,(R (R Z5245 u32 32) u96 96),Z1353,Z1353⟩,⟨Z2230,Z6140,Z2230,Z2230⟩,⟨Z3076,(R Z7286 u64 64),Z3076,Z3076⟩⟩,⟨⟨Z869,(R (R Z4424 u32 32) u96 96),Z869,Z869⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R (R Z5442 u32 32) u91 91) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2412,Z6735,Z2412,Z2412⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7467 u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3579,(R Z7790 u64 64),(R u68 Z163 68)⟩,⟨Z1093,(R Z4696 u120 120),Z1093,Z1093⟩,⟨(R u117 Z1917 117),(R (R Z5614 u32 32) u96 96),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2729 53),Z6959,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3787,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1235,(R (R Z5075 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u121 Z2126 121),(R Z5733 u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2931 121),Z7147,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4108 u15 15) u120 120),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5293 u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2253,(R Z6348 u64 64),Z2253,Z2253⟩,⟨Z3098,(R Z7333 u77 77),Z3098,Z3098⟩⟩,⟨⟨Z919,(R (R Z4452 u32 32) u96 96),Z919,Z919⟩,⟨Z1717,(R (R Z5477 u91 91) u120 120),Z1717,Z1717⟩,⟨(R Z2449 u112 112),(R Z6776 u77 77),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3355,(R Z7530 u64 64),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3420,(R Z7617 u64 64),(R u1 Z18 1)⟩,⟨(R Z969 u91 91),(R Z4499 u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1790,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1790,Z1790⟩,⟨(R u114 (R Z2609 u113 113) 114),(R Z6828 u64 64),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R u65 Z213 65),Z3639,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1127,(R (R Z4965 u15 15) u91 91),Z1127,Z1127⟩,⟨Z2003,(R (R (R Z5637 u32 32) u96 96) u112 112),Z2003,Z2003⟩,⟨(R u53 Z2761 53),Z7028,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3833,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1305,Z5135,Z1305,Z1305⟩,⟨Z2176,Z5795,Z2176,Z2176⟩,⟨(R u121 Z2976 121),Z7200,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z752 u77 77),(R (R Z4262 u32 32) u96 96),(R Z752 u77 77),(R Z752 u77 77)⟩,⟨Z1500,(R (R Z5351 u32 32) u96 96),Z1500,Z1500⟩,⟨(R Z2294 u112 112),Z6541,(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨(R Z3183 u46 46),Z7411,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3475,(R Z7659 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),Z4542,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1828 4),(R (R Z5568 u112 112) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2660 u113 113),(R Z6885 u77 77),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨Z277,Z3707,Z277,Z277⟩,⟨Z1164,(R (R (R Z4990 u15 15) u32 32) u96 96),Z1164,Z1164⟩,⟨(R u40 Z2033 40),(R Z5665 u112 112),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u53 Z2819 53),Z7077,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),Z3874,(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1336,(R Z5219 u91 91),Z1336,Z1336⟩,⟨Z2212,(R Z5870 u120 120),Z2212,Z2212⟩,⟨(R u57 Z3015 57),(R Z7247 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4370 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1548 u96 96),(R (R (R Z5418 u32 32) u91 91) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u110 (R u78 Z2384 78) 110),(R Z6708 u64 64),(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨Z3247,Z7435,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3543,Z7710,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4624 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1879 53),(R (R Z5600 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u114 Z2696 114),(R Z6920 u77 77),(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨Z328,Z3738,Z328,Z328⟩,⟨Z1192,(R Z5026 u15 15),Z1192,Z1192⟩,⟨(R u57 Z2093 57),Z5712,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2916 57),Z7115,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4056 u15 15),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1365,Z5258,Z1365,Z1365⟩,⟨Z2236,Z6193,Z2236,Z2236⟩,⟨Z3085,(R Z7294 u77 77),Z3085,Z3085⟩⟩,⟨⟨(R Z888 u50 50),(R (R Z4430 u32 32) u96 96),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R Z1605 u91 91),(R Z5451 u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2426 u15 15),Z6743,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3319,Z7481,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3586,Z7801,(R u68 Z167 68)⟩,⟨Z1104,(R Z4716 u120 120),Z1104,Z1104⟩,⟨(R u40 Z1928 40),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u53 Z2736 53),Z6971,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3793,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1250 57),(R (R Z5115 u32 32) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2140,Z5744,Z2140,Z2140⟩,⟨(R u121 Z2937 121),Z7165,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z4142,(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5303 u120 120),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R Z2264 u12 12),Z6409,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3102,(R Z7351 u77 77),Z3102,Z3102⟩⟩,⟨⟨Z926,(R (R (R Z4456 u32 32) u96 96) u120 120),Z926,Z926⟩,⟨(R Z1738 u50 50),(R (R Z5484 u91 91) u120 120),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2461,Z6782,Z2461,Z2461⟩,⟨Z3373,Z7559,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3427,Z7633,(R u65 Z24 65)⟩,⟨(R u4 Z978 4),Z4506,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1803,Z5521,Z1803,Z1803⟩,⟨Z2623,(R Z6847 u64 64),Z2623,Z2623⟩⟩,⟨⟨(R Z249 u14 14),Z3645,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1135,(R (R Z4972 u15 15) u112 112),Z1135,Z1135⟩,⟨Z2020,(R (R Z5646 u32 32) u96 96),Z2020,Z2020⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7041,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),Z3840,(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨Z1313,(R Z5153 u120 120),Z1313,Z1313⟩,⟨Z2186,(R Z5801 u112 112),Z2186,Z2186⟩,⟨(R u121 (R u114 Z2981 114) 121),(R Z7214 u64 64),(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R Z757 u77 77),Z4274,(R Z757 u77 77),(R Z757 u77 77)⟩,⟨Z1518,(R Z5359 u120 120),Z1518,Z1518⟩,⟨Z2313,(R Z6565 u64 64),Z2313,Z2313⟩,⟨(R u110 Z3204 110),Z7420,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3491,Z7670,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),Z4570,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u40 (R u4 Z1836 4) 40),(R (R Z5587 u32 32) u96 96),(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨Z2666,Z6892,Z2666,Z2666⟩⟩,⟨⟨Z304,Z3716,Z304,Z304⟩,⟨Z1172,(R Z5001 u15 15),Z1172,Z1172⟩,⟨(R u40 Z2042 40),Z5677,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u117 Z2843 117),Z7083,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z532,Z3878,Z532,Z532⟩,⟨Z1340,(R (R Z5236 u32 32) u96 96),Z1340,Z1340⟩,⟨Z2219,Z5992,Z2219,Z2219⟩,⟨(R u121 Z3036 121),Z7262,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4382,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1568,(R (R (R Z5433 u32 32) u91 91) u96 96),Z1568,Z1568⟩,⟨(R (R u110 Z2395 110) u112 112),Z6719,(R (R u110 Z2395 110) u112 112),(R (R u110 Z2395 110) u112 112)⟩,⟨Z3259,Z7451,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3548,(R Z7740 u64 64),(R u4 Z150 4)⟩,⟨(R u117 Z1067 117),(R (R Z4658 u112 112) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1900 117),(R (R Z5605 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2717 u120 120),Z6934,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨Z334,Z3757,Z334,Z334⟩,⟨(R Z1208 u32 32),(R (R Z5032 u15 15) u120 120),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2102 57),Z5717,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2920 57),Z7126,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z595,(R (R (R Z4072 u15 15) u32 32) u96 96),Z595,Z595⟩,⟨Z1398,(R Z5264 u120 120),Z1398,Z1398⟩,⟨Z2240,(R Z6253 u77 77),Z2240,Z2240⟩,⟨Z3090,(R Z7305 u77 77),Z3090,Z3090⟩⟩,⟨⟨(R u114 Z897 114),(R (R Z4437 u32 32) u96 96),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u65 Z1689 65),(R (R Z5457 u91 91) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2441,(R Z6748 u77 77),Z2441,Z2441⟩,⟨Z3327,(R Z7488 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3594,(R Z7831 u64 64),(R u68 Z171 68)⟩,⟨Z1113,Z4727,Z1113,Z1113⟩,⟨(R u110 Z1955 110),(R (R Z5623 u32 32) u96 96),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u117 Z2741 117),Z6977,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3800,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1270 121),(R (R Z5119 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2157 u46 46),(R Z5757 u120 120),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2944 121),(R Z7172 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z4174 u120 120),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1455,(R (R Z5327 u32 32) u96 96),Z1455,Z1455⟩,⟨Z2270,(R Z6489 u64 64),Z2270,Z2270⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7369 u64 64) u77 77),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z938,(R (R Z4461 u32 32) u96 96),Z938,Z938⟩,⟨(R u114 Z1746 114),(R (R Z5492 u91 91) u112 112),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6792 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3380,Z7567,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3388,Z7586,(R u1 Z10 1)⟩,⟨Z947,(R (R Z4466 u32 32) u96 96),Z947,Z947⟩,⟨Z1765,(R (R Z5509 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u114 Z2600 114),Z6818,(R u114 Z2600 114),(R u114 Z2600 114)⟩⟩,⟨⟨(R u1 Z176 1),Z3606,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1120,(R Z4951 u15 15),Z1120,Z1120⟩,⟨(R u110 Z1970 110),(R (R Z5629 u32 32) u96 96),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u117 Z2750 117),Z6990,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3809,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,(R (R Z5125 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u110 Z2163 110),(R Z5773 u112 112),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u57 Z2950 57),(R Z7181 u77 77),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z739,(R (R Z4202 u32 32) u96 96),Z739,Z739⟩,⟨Z1475,(R (R Z5343 u32 32) u96 96),Z1475,Z1475⟩,⟨Z2282,Z6513,Z2282,Z2282⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7396 u64 64) u77 77),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3445,Z7643,(R u65 Z29 65)⟩,⟨(R u4 Z987 4),Z4522,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1815,(R Z5544 u112 112),Z1815,Z1815⟩,⟨Z2645,(R Z6868 u64 64),Z2645,Z2645⟩⟩,⟨⟨(R u78 Z262 78),Z3683,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1155,(R (R (R Z4982 u15 15) u32 32) u96 96),Z1155,Z1155⟩,⟨(R Z2025 u104 104),(R (R Z5651 u32 32) u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2806,(R Z7056 u77 77),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z473 78),Z3860,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1322,Z5192,Z1322,Z1322⟩,⟨Z2196,(R Z5821 u112 112),Z2196,Z2196⟩,⟨(R u57 Z3002 57),(R Z7226 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R (R Z783 u12 12) u15 15) u32 32),(R Z4322 u91 91),(R (R (R Z783 u12 12) u15 15) u32 32),(R (R (R Z783 u12 12) u15 15) u32 32)⟩,⟨Z1533,Z5382,Z1533,Z1533⟩,⟨(R u110 Z2322 110),(R Z6628 u64 64),(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨(R Z3234 u64 64),Z7425,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3505,(R Z7686 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),Z4590,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1854 68),(R (R Z5593 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2684,(R Z6900 u64 64),Z2684,Z2684⟩⟩,⟨⟨Z315,Z3726,Z315,Z315⟩,⟨Z1178,(R Z5016 u15 15),Z1178,Z1178⟩,⟨(R u40 Z2052 40),Z5685,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u117 Z2848 117),Z7105,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z545 u91 91),Z3883,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1347,(R (R Z5242 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2224,(R Z6100 u64 64),Z2224,Z2224⟩,⟨(R Z3073 u64 64),Z7275,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z859 u113 113),(R (R Z4421 u32 32) u96 96),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1595,(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),Z1595,Z1595⟩,⟨Z2406,(R Z6732 u77 77),Z2406,Z2406⟩,⟨(R (R Z3311 u112 112) u120 120),Z7459,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3574,(R Z7768 u64 64),(R u68 Z160 68)⟩,⟨Z1087,(R Z4666 u112 112),Z1087,Z1087⟩,⟨(R u117 Z1911 117),(R (R (R Z5610 u32 32) u96 96) u112 112),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2726 53),(R Z6945 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3763,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5052 u15 15) u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u121 Z2121 121),(R Z5725 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2928 57),Z7143,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4094 u15 15) u112 112),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R (R Z1420 u12 12) u32 32),(R Z5288 u120 120),(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨Z2245,Z6305,Z2245,Z2245⟩,⟨Z3095,(R Z7330 u77 77),Z3095,Z3095⟩⟩,⟨⟨(R u114 Z908 114),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u65 Z1703 65),(R (R Z5469 u91 91) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2446,Z6762,Z2446,Z2446⟩,⟨Z3351,(R Z7511 u64 64),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3415,Z7602,(R u1 Z14 1)⟩,⟨Z966,Z4478,Z966,Z966⟩,⟨Z1787,(R (R Z5513 u32 32) u96 96),Z1787,Z1787⟩,⟨(R u114 Z2606 114),Z6824,(R u114 Z2606 114),(R u114 Z2606 114)⟩⟩,⟨⟨(R u65 Z202 65),Z3633,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1124,(R (R (R Z4959 u15 15) u91 91) u112 112),Z1124,Z1124⟩,⟨(R u40 Z1984 40),(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u53 Z2755 53),(R Z7008 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3828,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1299,(R Z5131 u112 112),Z1299,Z1299⟩,⟨(R u110 Z2173 110),(R Z5792 u120 120),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u121 Z2973 121),Z7190,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z749,Z4236,Z749,Z749⟩,⟨(R Z1497 u77 77),(R (R (R Z5348 u32 32) u96 96) u120 120),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R Z2291 u112 112),Z6533,(R Z2291 u112 112),(R Z2291 u112 112)⟩,⟨(R Z3180 u64 64),Z7408,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3471,Z7649,(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),(R Z4538 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1822 4),(R Z5559 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2649,(R Z6882 u64 64),Z2649,Z2649⟩⟩,⟨⟨(R u78 Z269 78),Z3691,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1160,(R (R (R (R Z4987 u15 15) u32 32) u96 96) u120 120),Z1160,Z1160⟩,⟨Z2029,(R Z5659 u120 120),Z2029,Z2029⟩,⟨(R u53 Z2810 53),Z7071,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z485 78),Z3866,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1329,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1329,Z1329⟩,⟨Z2209,Z5837,Z2209,Z2209⟩,⟨(R u57 Z3012 57),Z7235,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z4354 u91 91) u120 120),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u78 Z1543 78),(R (R Z5399 u112 112) u120 120),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u110 (R u78 Z2381 78) 110),(R Z6685 u64 64),(R u110 (R u78 Z2381 78) 110),(R u110 (R u78 Z2381 78) 110)⟩,⟨Z3244,Z7431,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3536,(R Z7696 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1053 117),(R Z4608 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1865 u104 104),(R (R Z5597 u32 32) u96 96),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2692 u50 50),Z6914,(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨Z322,Z3733,Z322,Z322⟩,⟨Z1182,(R Z5021 u15 15),Z1182,Z1182⟩,⟨(R u57 Z2086 57),(R Z5704 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u40 Z2878 40),Z7109,(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨(R u68 Z581 68),(R Z3915 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1358,(R (R Z5246 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2233,Z6164,Z2233,Z2233⟩,⟨(R Z3077 u64 64),Z7290,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z875,(R (R Z4426 u32 32) u96 96),Z875,Z875⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5443 u91 91),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2413,Z6736,Z2413,Z2413⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),Z7469,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3581,Z7794,(R u68 Z164 68)⟩,⟨Z1094,Z4699,Z1094,Z1094⟩,⟨Z1919,(R (R Z5615 u32 32) u96 96),Z1919,Z1919⟩,⟨(R u53 Z2731 53),Z6964,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u40 (R u4 Z352 4) 40),Z3789,(R u40 (R u4 Z352 4) 40),(R u40 (R u4 Z352 4) 40)⟩,⟨(R u57 Z1239 57),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),(R (R Z5734 u112 112) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2933 121),Z7150,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z4116 u15 15),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z5294 u112 112) u120 120),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2254,Z6361,Z2254,Z2254⟩,⟨Z3099,(R Z7338 u77 77),Z3099,Z3099⟩⟩,⟨⟨Z921,(R (R (R Z4453 u32 32) u96 96) u120 120),Z921,Z921⟩,⟨Z1734,(R Z5478 u91 91),Z1734,Z1734⟩,⟨(R Z2450 u112 112),(R Z6777 u77 77),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3357,Z7537,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3422,(R Z7626 u64 64),(R u65 Z20 65)⟩,⟨Z970,(R Z4500 u120 120),Z970,Z970⟩,⟨Z1797,(R (R Z5518 u32 32) u96 96),Z1797,Z1797⟩,⟨(R u114 (R Z2610 u113 113) 114),Z6836,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨(R u65 Z214 65),Z3641,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1128,(R (R (R Z4966 u15 15) u32 32) u96 96),Z1128,Z1128⟩,⟨Z2014,(R (R (R Z5643 u32 32) u96 96) u120 120),Z2014,Z2014⟩,⟨(R u53 Z2762 53),(R Z7030 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z436 u77 77),Z3835,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1310,Z5136,Z1310,Z1310⟩,⟨Z2177,(R Z5797 u112 112),Z2177,Z2177⟩,⟨(R u121 (R u114 Z2977 114) 121),(R Z7201 u64 64),(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨(R Z753 u77 77),(R (R Z4264 u32 32) u96 96),(R Z753 u77 77),(R Z753 u77 77)⟩,⟨Z1505,Z5352,Z1505,Z1505⟩,⟨Z2295,Z6549,Z2295,Z2295⟩,⟨Z3197,Z7412,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3485,Z7662,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),Z4543,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u40 (R u4 Z1831 4) 40),(R Z5570 u112 112),(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨(R Z2661 u113 113),Z6886,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨Z281,Z3708,Z281,Z281⟩,⟨Z1165,(R Z4991 u15 15),Z1165,Z1165⟩,⟨(R u40 Z2036 40),Z5669,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u53 Z2820 53),Z7079,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z3875,(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1337,(R (R Z5222 u32 32) u96 96),Z1337,Z1337⟩,⟨Z2213,(R Z5871 u120 120),Z2213,Z2213⟩,⟨(R u121 Z3026 121),Z7254,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4372 u32 32) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1553,(R (R Z5424 u91 91) u112 112),Z1553,Z1553⟩,⟨(R u110 (R u78 Z2392 78) 110),Z6714,(R u110 (R u78 Z2392 78) 110),(R u110 (R u78 Z2392 78) 110)⟩,⟨Z3256,Z7441,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3545,(R Z7726 u64 64),(R u4 Z144 4)⟩,⟨(R u117 Z1062 117),(R Z4634 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1885 53),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2700,(R Z6925 u77 77),Z2700,Z2700⟩⟩,⟨⟨Z329,Z3739,Z329,Z329⟩,⟨Z1195,(R Z5028 u15 15),Z1195,Z1195⟩,⟨(R u57 Z2095 57),(R Z5713 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2917 57),Z7116,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4069 u15 15) u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1367,Z5260,Z1367,Z1367⟩,⟨Z2237,Z6196,Z2237,Z2237⟩,⟨Z3086,(R Z7295 u77 77),Z3086,Z3086⟩⟩,⟨⟨(R Z889 u50 50),(R (R Z4432 u32 32) u96 96),(R Z889 u50 50),(R Z889 u50 50)⟩,⟨Z1659,(R Z5454 u91 91),Z1659,Z1659⟩,⟨Z2438,Z6745,Z2438,Z2438⟩,⟨Z3321,(R Z7482 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3589,(R Z7816 u64 64),(R u68 Z168 68)⟩,⟨Z1105,(R Z4718 u120 120),Z1105,Z1105⟩,⟨Z1931,(R (R Z5620 u32 32) u96 96),Z1931,Z1931⟩,⟨(R u117 Z2737 117),Z6972,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3795,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1251 57),(R (R Z5116 u32 32) u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2145,(R Z5748 u120 120),Z2145,Z2145⟩,⟨(R u121 Z2938 121),(R Z7166 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4143,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1446 u96 96),Z5304,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2266 u12 12),Z6453,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3103,(R (R Z7352 u64 64) u77 77),Z3103,Z3103⟩⟩,⟨⟨Z928,(R (R Z4458 u32 32) u96 96),Z928,Z928⟩,⟨Z1740,(R Z5485 u91 91),Z1740,Z1740⟩,⟨(R u40 Z2463 40),Z6784,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3375,(R Z7560 u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3428,Z7634,(R u65 Z25 65)⟩,⟨(R u4 Z980 4),Z4508,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1805,(R Z5525 u112 112),Z1805,Z1805⟩,⟨Z2634,(R Z6855 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R Z250 u14 14),Z3647,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1137,(R (R Z4975 u15 15) u120 120),Z1137,Z1137⟩,⟨Z2021,(R (R (R Z5647 u32 32) u96 96) u120 120),Z2021,Z2021⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7046,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z3841,(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1315,Z5155,Z1315,Z1315⟩,⟨Z2189,(R Z5812 u120 120),Z2189,Z2189⟩,⟨(R u121 Z2982 121),Z7216,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z758,(R Z4298 u120 120),Z758,Z758⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5366 u112 112),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R Z2316 u46 46),(R Z6568 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3206,Z7421,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3493,Z7671,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),Z4572,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u40 (R u4 Z1837 4) 40),(R (R Z5588 u32 32) u96 96),(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,⟨Z2671,Z6893,Z2671,Z2671⟩⟩,⟨⟨(R Z306 u15 15),Z3718,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1174,(R (R Z5008 u15 15) u120 120),Z1174,Z1174⟩,⟨(R u40 Z2044 40),Z5678,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u117 Z2844 117),Z7084,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z540 u91 91),Z3879,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1342,(R (R Z5237 u32 32) u96 96),Z1342,Z1342⟩,⟨Z2220,Z6009,Z2220,Z2220⟩,⟨(R u121 Z3037 121),(R Z7264 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4386,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1571,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1571,Z1571⟩,⟨Z2401,Z6720,Z2401,Z2401⟩,⟨Z3260,(R Z7452 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3550,(R Z7747 u64 64),(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),(R (R Z4659 u112 112) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1903 117),(R (R Z5606 u32 32) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2721 53),Z6935,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3758,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1209,(R Z5035 u15 15),Z1209,Z1209⟩,⟨(R u121 Z2112 121),(R Z5718 u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2921 57),(R Z7127 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z618,(R Z4074 u15 15),Z618,Z618⟩,⟨Z1403,Z5266,Z1403,Z1403⟩,⟨Z2241,(R Z6256 u77 77),Z2241,Z2241⟩,⟨Z3091,(R (R Z7306 u64 64) u77 77),Z3091,Z3091⟩⟩,⟨⟨(R u114 Z899 114),(R (R Z4438 u32 32) u96 96),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u65 Z1692 65),(R Z5459 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2442,Z6749,Z2442,Z2442⟩,⟨Z3331,Z7501,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3595,(R Z7832 u64 64),(R u68 Z172 68)⟩,⟨Z1114,(R (R (R Z4908 u15 15) u32 32) u96 96),Z1114,Z1114⟩,⟨Z1957,(R (R Z5624 u32 32) u96 96),Z1957,Z1957⟩,⟨(R u117 Z2743 117),Z6979,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z384 u104 104),Z3801,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R u121 Z1271 121),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2158 u46 46),Z5758,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 (R Z2945 u113 113) 121),(R Z7173 u77 77),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R u78 (R Z699 u77 77) 78),(R Z4175 u120 120),(R u78 (R Z699 u77 77) 78),(R u78 (R Z699 u77 77) 78)⟩,⟨Z1469,(R Z5336 u120 120),Z1469,Z1469⟩,⟨Z2271,(R Z6491 u64 64),Z2271,Z2271⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7376 u64 64) u77 77),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z940,(R (R Z4462 u32 32) u96 96),Z940,Z940⟩,⟨(R u114 Z1750 114),(R (R Z5493 u91 91) u112 112),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6803,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3382,Z7568,Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41176 ok41176)
