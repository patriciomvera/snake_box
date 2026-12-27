import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s30167 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3211591) (lf 90119) (lf 90119)) (node (lf 11879653543) (lf 123156845821996) (lf 11879653543) (lf 11879653543)) (node (lf 44535388921869) (lf 1022420479572934678) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389501005) (lf 140752253534230) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403045515) (lf 3252619) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994343) (lf 927853678659469364) (lf 34637904994343) (lf 34637904994343)) (node (lf 8265082710607389065360) (lf 1022420481317765168) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 811059) (lf 1044956070567280672) (lf 811059) (lf 811059))) (node (node (lf 1243022086335823890) (lf 13825531982) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 1515577) (lf 9371873833230728282170) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 140754334384208) (lf 139103322218715) (lf 139103322218715)) (node (lf 2072827) (lf 990906279579484216) (lf 2072827) (lf 2072827))) (node (node (lf 1269911) (lf 117653515976732) (lf 1269911) (lf 1269911)) (node (lf 55530505150531) (lf 1008918473428697164) (lf 55530505150531) (lf 55530505150531)) (node (lf 107598678076771388835266596) (lf 6124994650483552600078) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3293455))) (node (node (node (lf 1335435) (lf 3375445) (lf 1335435) (lf 1335435)) (node (lf 3959775243) (lf 112161863598126) (lf 3959775243) (lf 3959775243)) (node (lf 8707854109071898132676) (lf 1022424877887946778) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927727) (lf 1153022670011826202) (lf 7449927727) (lf 7449927727))) (node (node (lf 918828891447050372) (lf 3539327) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015105904807) (lf 1035951066443415604) (lf 105015105904807) (lf 105015105904807)) (node (lf 7852433477) (lf 140752723574840) (lf 7852433477) (lf 7852433477)) (node (lf 1859763) (lf 990896382632509476) (lf 1859763) (lf 1859763))) (node (node (lf 2214797335) (lf 17046757502) (lf 2214797335) (lf 2214797335)) (node (lf 105016045559963) (lf 138552156323916) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114554583) (lf 1152999579327774732) (lf 17114554583) (lf 17114554583)) (node (lf 139104127525053) (lf 1153035866433257532) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 123156108083344) (lf 15435874332) (lf 123156108083344) (lf 123156108083344)) (node (lf 98530627489893313900199942) (lf 8855419057754612645974) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243941) (lf 7674638246268285353998) (lf 62129454243941) (lf 62129454243941)) (lf 3244315))) (node (node (node (lf 1630343) (lf 3318163) (lf 1630343) (lf 1630343)) (node (lf 33538393350157) (lf 1144009971320127534) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027448463) (lf 1022435873407041568) (lf 14027448463) (lf 14027448463)) (node (lf 62129856716849) (lf 6936714450018637217824) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957263) (lf 94566925893676) (lf 5435957263) (lf 5435957263)) (node (lf 11216124826914660876304) (lf 15033172022) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16577650887) (lf 1044938474623098940) (lf 16577650887) (lf 16577650887)) (node (lf 7986798647) (lf 1153024869840420902) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 1135026961791287386) (lf 1269787) (lf 1269787)) (node (lf 33538661785629) (lf 16107044948) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101305041) (lf 7674584201973245181964) (lf 15101305041) (lf 15101305041)) (node (lf 17249067261) (lf 8560226106682844512324) (lf 17249067261) (lf 17249067261))) (node (node (lf 10773348927599102173218) (lf 117653516222492) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 5436416069) (lf 1022418279878557708) (lf 5436416069) (lf 5436416069)) (node (lf 909421) (lf 990910674807488526) (lf 909421) (lf 909421)) (lf 3440941))) (node (node (node (lf 1646725) (lf 3309929) (lf 1646725) (lf 1646725)) (node (lf 103915728511117) (lf 126450682740788) (lf 103915728511117) (lf 103915728511117)) (node (lf 62128917192721) (lf 140752723410980) (lf 62128917192721) (lf 62128917192721)) (node (lf 132506789224625) (lf 8560136014899087638560) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14027202705) (lf 425991) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 1135039055815114806) (lf 12550824099) (lf 12550824099)) (node (lf 15101272217) (lf 138003474841668) (lf 15101272217) (lf 15101272217)) (node (lf 16443449529) (lf 7674737344151785357360) (lf 16443449529) (lf 16443449529))) (node (node (lf 2214830093) (lf 963865983540641820) (lf 2214830093) (lf 2214830093)) (node (lf 69823216672815) (lf 126458870415456) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709622460577) (lf 8560136003903971360780) (lf 123709622460577) (lf 123709622460577)) (lf 3383707)) (node (node (lf 8486285992611741450374) (lf 138546787418140) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 1022413881966198798) (lf 1663051) (lf 1663051)) (node (lf 2056431) (lf 990888685111476246) (lf 2056431) (lf 2056431)) (lf 3309881)))) (node (node (node (node (lf 155659) (lf 3375437) (lf 155659) (lf 155659)) (node (lf 12416524453) (lf 138550008840236) (lf 12416524453) (lf 12416524453)) (node (lf 12249124496039062568972) (lf 124809334931478) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175177933) (lf 7674566195271317061658) (lf 16175177933) (lf 16175177933))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637770711055) (lf 1135020364117164084) (lf 34637770711055) (lf 34637770711055)) (node (lf 8855446076609772716176) (lf 1044959919931719728) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2056437) (lf 6789194542823244169252) (lf 2056437) (lf 2056437))) (node (node (lf 1237015) (lf 14362001415) (lf 1237015) (lf 1237015)) (node (lf 1405154423445192728) (lf 9371909862027747311674) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 123160135155916) (lf 140754334449752) (lf 123160135155916) (lf 123160135155916)) (node (lf 2072701) (lf 140752253812792) (lf 2072701) (lf 2072701))) (node (node (lf 12819030159) (lf 131948911968284) (lf 12819030159) (lf 12819030159)) (node (lf 11953868503918762827842) (lf 8486466157483194499150) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 108203214782563847118798886) (lf 6125012664882062114830) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227925))) (node (node (node (lf 1597603) (lf 3424599) (lf 1597603) (lf 1597603)) (node (lf 11611234443) (lf 119858445107246) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 1044959918455324698) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194343) (lf 990896381961420826) (lf 16175194343) (lf 16175194343))) (node (node (lf 9961448974183116652550) (lf 1089564) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959783715651750) (lf 1144040757645852724) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106488855) (lf 882808887701962812) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566565) (lf 1044956070835716132) (lf 8389566565) (lf 8389566565))) (node (node (lf 466969) (lf 1144026464464650316) (lf 466969) (lf 466969)) (node (lf 9224227824150620029098) (lf 119860592590926) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2089179) (lf 6493947545257412608012) (lf 2089179) (lf 2089179)) (node (lf 9445872513899808129212) (lf 140752253845564) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11476967587) (lf 927853678659469340) (lf 11476967587) (lf 11476967587)) (node (lf 127008023044291) (lf 1035947767908565082) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243881) (lf 1153022669206519822) (lf 62129454243881) (lf 62129454243881)) (lf 3244321))) (node (node (node (lf 335889) (lf 3490145) (lf 335889) (lf 335889)) (node (lf 90673421238059478307651596) (lf 9371927869829187059758) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040714439) (lf 140754333990944) (lf 16040714439) (lf 16040714439)) (node (lf 13577312605488510992432) (lf 6936768493214165762080) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288604689) (lf 927836090164428844) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849681) (lf 17046683702) (lf 132503030849681) (lf 132503030849681)) (node (lf 1777753) (lf 140750105829436) (lf 1777753) (lf 1777753)) (node (lf 2023639) (lf 1153035864956862502) (lf 2023639) (lf 2023639))) (node (node (lf 10404224881745549475850) (lf 1135033558995271782) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 11658900734476825231388) (lf 14362116182) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 17248821465) (lf 6936768482219049484300) (lf 17248821465) (lf 17248821465)) (node (lf 17249050849) (lf 1153049061109858372) (lf 17249050849) (lf 17249050849))) (node (node (lf 94569074278532) (lf 126450682986524) (lf 94569074278532) (lf 94569074278532)) (node (lf 7047094345) (lf 1130511268005314572) (lf 7047094345) (lf 7047094345)) (node (lf 909387) (lf 1153006177068728342) (lf 909387) (lf 909387)) (lf 3178801))) (node (node (node (lf 1384601) (lf 3457387) (lf 1384601) (lf 1384601)) (node (lf 130304812884133) (lf 1144016568389681204) (lf 130304812884133) (lf 130304812884133)) (node (lf 101553901350691461164236816) (lf 1022420480646676518) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8892402629997261095088) (lf 7305793446681575456800) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 221203) (lf 6711312391) (lf 221203) (lf 221203)) (node (lf 4094107701) (lf 12482936890) (lf 4094107701) (lf 4094107701)) (node (lf 1558312547387064346) (lf 1022431477910601798) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 15638143161) (lf 1153035865627951152) (lf 15638143161) (lf 15638143161))) (node (node (lf 10478020867438799962124) (lf 1080959575597105180) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 17114325167) (lf 15435874404) (lf 17114325167) (lf 17114325167)) (node (lf 1859683) (lf 990899679556829196) (lf 1859683) (lf 1859683)) (lf 3260681)) (node (node (lf 1384489) (lf 95669054717996) (lf 1384489) (lf 1384489)) (node (lf 6107521091) (lf 1022425976594284558) (lf 6107521091) (lf 6107521091)) (node (lf 1859755) (lf 7010609507207108591638) (lf 1859755) (lf 1859755)) (lf 3473723)))) (node (node (node (node (lf 548883) (lf 3490125) (lf 548883) (lf 548883)) (node (lf 15637881001) (lf 95663149187118) (lf 15637881001) (lf 15637881001)) (node (lf 121509793849485) (lf 1022405086678351898) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906480301) (lf 6936714446720102334490) (lf 15906480301) (lf 15906480301))) (node (node (lf 9887797112474236461066) (lf 3473789) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 97318524510375) (lf 131948912214068) (lf 97318524510375) (lf 97318524510375)) (node (lf 6107619411) (lf 846777891659677752) (lf 6107619411) (lf 6107619411)) (node (lf 2056439) (lf 1153018272636338212) (lf 2056439) (lf 2056439))) (node (node (lf 10256777027746147745798) (lf 14630838362) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638710399003) (lf 113263388508236) (lf 34638710399003) (lf 34638710399003)) (node (lf 138553499295948) (lf 140753059471464) (lf 138553499295948) (lf 138553499295948)) (node (lf 1711436586065690684) (lf 7674701321951836094524) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 855771900466610318) (lf 1080966172666970140) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 918844288368394372) (lf 9372081009808703979598) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608413863) (lf 6493974567954688507918) (lf 128108608413863) (lf 128108608413863)) (lf 3162391))) (node (node (node (lf 1613957) (lf 3277145) (lf 1613957) (lf 1613957)) (node (lf 12550758563) (lf 131953073193006) (lf 12550758563) (lf 12550758563)) (node (lf 12322920481182758551622) (lf 1022413883174158368) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17114718439) (lf 1153035864151556122) (lf 17114718439) (lf 17114718439))) (node (node (lf 11745222795) (lf 113258757996572) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 927843783054671926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564384979) (lf 1130512370738184252) (lf 14564384979) (lf 14564384979)) (node (lf 7852564533) (lf 990888686185218086) (lf 7852564533) (lf 7852564533))) (node (node (lf 5973155865) (lf 1135020364721520718) (lf 5973155865) (lf 5973155865)) (node (lf 9224227823600260169882) (lf 131955220676686) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1144037465285902542) (lf 6493974566855176880140) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 14093884496544902529086) (lf 1153035866567475262) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013887651) (lf 1035940071326973980) (lf 12013887651) (lf 12013887651)) (node (lf 8486466154191170060422) (lf 124807724097604) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282160193960214593576) (lf 1153024868229808142) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3195173))) (node (node (node (lf 9740205152083657228294) (lf 3457381) (lf 9740205152083657228294) (lf 9740205152083657228294)) (node (lf 103915728511147) (lf 8855473078959908634670) (lf 103915728511147) (lf 103915728511147)) (node (lf 53331750412365) (lf 846766896543399972) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192074417) (lf 990888685782564896) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805715087) (lf 1135001673023848492) (lf 10805715087) (lf 10805715087)) (node (lf 1080961229026328744) (lf 131948912214070) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 103971162662587912732344344) (lf 1022435875420307518) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17249001689) (lf 8560118009296671146032) (lf 17249001689) (lf 17249001689))) (node (node (lf 12550627467) (lf 11543085084) (lf 12550627467) (lf 12550627467)) (node (lf 16912982202) (lf 139652339056726) (lf 16912982202) (lf 16912982202)) (node (lf 17248821409) (lf 990888684440387596) (lf 17248821409) (lf 17248821409)) (node (lf 3162371) (lf 140752253927494) (lf 3162371) (lf 3162371))) (node (node (lf 30239724199971) (lf 1035945568885194780) (lf 30239724199971) (lf 30239724199971)) (node (lf 14564270279) (lf 124809334849548) (lf 14564270279) (lf 14564270279)) (node (lf 614443) (lf 990879889018322966) (lf 614443) (lf 614443)) (lf 3309873))) (node (node (node (lf 1138699) (lf 3375473) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486564) (lf 14362001460) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132506252353743) (lf 1022431475763118118) (lf 132506252353743) (lf 132506252353743)) (node (lf 974965) (lf 7674737335355692335136) (lf 974965) (lf 974965))) (node (node (lf 12013723795) (lf 138547525812278) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 12483067962) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832853203) (lf 140752723689542) (lf 14832853203) (lf 14832853203)) (node (lf 1108019664322756792) (lf 1153049059767681072) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1319067) (lf 123151745187868) (lf 1319067) (lf 1319067)) (node (lf 13356277955) (lf 131956831289446) (lf 13356277955) (lf 13356277955)) (node (lf 811043) (lf 990906276626694156) (lf 811043) (lf 811043)) (lf 3195149)) (node (node (lf 7046766631) (lf 11543167020) (lf 7046766631) (lf 7046766631)) (node (lf 13758980235) (lf 140752723230734) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023323630321834) (lf 990896381692985366) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 1204357) (lf 1204357)) (node (lf 3154468899) (lf 1080959575597170734) (lf 3154468899) (lf 3154468899)) (node (lf 121510062301325) (lf 1022418280818081818) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584211023) (lf 990888685379911706) (lf 7584211023) (lf 7584211023))) (node (node (lf 112711552868493) (lf 3408255) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403519221927) (lf 1080983764853276724) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698569875) (lf 1022431476971077688) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 7674692301558441803812) (lf 2056419) (lf 2056419))) (node (node (lf 14429642899) (lf 15435874311) (lf 14429642899) (lf 14429642899)) (node (lf 94905178115550791936065562) (lf 123158993305676) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1843415) (lf 6493893502061884063756) (lf 1843415) (lf 1843415)) (node (lf 141304224653533) (lf 990899682778054716) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1297054836503805968) (lf 14362001436) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1630279) (lf 1144034160575987796) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 1153009475066789902) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3293463))) (node (node (node (lf 581639) (lf 3440987) (lf 581639) (lf 581639)) (node (lf 33538393350187) (lf 8265060175009817395246) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912858300559) (lf 1022421579755667488) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718383) (lf 140752253567002) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187857) (lf 9060515868) (lf 1187857) (lf 1187857)) (node (lf 62125695672361) (lf 13825065014) (lf 62125695672361) (lf 62125695672361)) (node (lf 14564384919) (lf 1022435875286089788) (lf 14564384919) (lf 14564384919)) (node (lf 8523800679) (lf 990893084231794726) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416458905) (lf 126452763508820) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860085) (lf 14630469716) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585320401054597152) (lf 990879888347234316) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 17249067247) (lf 990900782826569796) (lf 17249067247) (lf 17249067247))) (node (node (lf 55528894308389) (lf 1008919572671741980) (lf 55528894308389) (lf 55528894308389)) (node (lf 4899528773) (lf 1022405085738827788) (lf 4899528773) (lf 4899528773)) (node (lf 15638257833) (lf 990900779202691086) (lf 15638257833) (lf 15638257833)) (lf 3211559))) (node (node (node (lf 1646727) (lf 3457383) (lf 1646727) (lf 1646727)) (node (lf 103915460059277) (lf 442420) (lf 103915460059277) (lf 103915460059277)) (node (lf 62127843434513) (lf 1022431475628900388) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419347121) (lf 990893083829141536) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 11879456909) (lf 963865986829303854) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 1144034160575987766) (lf 1466419) (lf 1466419)) (node (lf 15101272279) (lf 1022425980218163268) (lf 15101272279) (lf 15101272279)) (node (lf 17248985321) (lf 990896383437815856) (lf 17248985321) (lf 17248985321))) (node (node (lf 18143888236557) (lf 1080958476085461020) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 131956025983066) (lf 1564735) (lf 1564735)) (node (lf 141302345474257) (lf 7010609501709550452748) (lf 141302345474257) (lf 141302345474257)) (node (lf 3416479) (lf 140752254009424) (lf 3416479) (lf 3416479))) (node (node (lf 88859811120682653817520134) (lf 1080987063388209180) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638012101) (lf 1022399588314824718) (lf 15638012101) (lf 15638012101)) (node (lf 2056429) (lf 990882088041611286) (lf 2056429) (lf 2056429)) (lf 3522871))) (node (node (node (lf 9597722763) (lf 3359091) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 15435874356) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132505178579089) (lf 140752723427366) (lf 132505178579089) (lf 132505178579089)) (node (lf 974947) (lf 7969930276531855818784) (lf 974947) (lf 974947))) (node (node (lf 945853788618670227) (lf 918836587491065914) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 34638307680279) (lf 139650460008506) (lf 34638307680279) (lf 34638307680279)) (node (lf 14698569883) (lf 124809335406672) (lf 14698569883) (lf 14698569883)) (node (lf 1024123) (lf 990895284463042616) (lf 1024123) (lf 1024123))) (node (node (lf 12819112079) (lf 139646432870428) (lf 12819112079) (lf 12819112079)) (node (lf 14161600707) (lf 139654083887216) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 1044956069225103372) (lf 57731139018789) (lf 57731139018789)) (lf 3162383)) (node (node (lf 3825606697) (lf 113261241024556) (lf 3825606697) (lf 3825606697)) (node (lf 14698504387) (lf 1022407285433204758) (lf 14698504387) (lf 14698504387)) (node (lf 7584194605) (lf 990906277297782806) (lf 7584194605) (lf 7584194605)) (lf 3260741))))) (node (node (node (node (node (lf 155655) (lf 3227975) (lf 155655) (lf 155655)) (node (lf 12416524455) (lf 11543543852) (lf 12416524455) (lf 12416524455)) (node (lf 44535388872717) (lf 1022424877619511318) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389500973) (lf 1153049058022850582) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476787339) (lf 3449251) (lf 11476787339) (lf 11476787339)) (node (lf 26941189316623) (lf 981896874993221684) (lf 26941189316623) (lf 26941189316623)) (node (lf 8855378520966094717072) (lf 1022424879364341808) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 679987) (lf 140752253616160) (lf 679987) (lf 679987))) (node (node (lf 1243039678521868306) (lf 1089620) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 31339772813353) (lf 1144016568389894202) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103053766861) (lf 124809335472216) (lf 139103053766861) (lf 139103053766861)) (node (lf 2089211) (lf 1153035866164822072) (lf 2089211) (lf 2089211))) (node (node (lf 12819062927) (lf 119852807667740) (lf 12819062927) (lf 12819062927)) (node (lf 46734412161093) (lf 1135019264605716556) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 7305586271203111387150) (lf 1892455) (lf 1892455)) (lf 3326223))) (node (node (node (lf 1597579) (lf 3424597) (lf 1597579) (lf 1597579)) (node (lf 11745468587) (lf 113261375242286) (lf 11745468587) (lf 11745468587)) (node (lf 8117504253868195217548) (lf 1022431474957811738) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735119) (lf 7010609509406131847194) (lf 8523735119) (lf 8523735119))) (node (node (lf 918828891648401540) (lf 8925904924) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 96218744414351) (lf 1080987063388209204) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308436063486623812) (lf 140754334187576) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1728691) (lf 990906278237306916) (lf 1728691) (lf 1728691))) (node (node (lf 3825410071) (lf 112159112200268) (lf 3825410071) (lf 3825410071)) (node (lf 103916399648939) (lf 139651667968076) (lf 103916399648939) (lf 103916399648939)) (node (lf 1794263) (lf 990874390789013516) (lf 1794263) (lf 1794263)) (node (lf 9445872513900345131228) (lf 990910677894496316) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1335331) (lf 16107044892) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 9298140915524447191126) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 990888684574605326) (lf 57731273498697) (lf 57731273498697)) (lf 3522845))) (node (node (node (lf 139271) (lf 3375457) (lf 139271) (lf 139271)) (node (lf 33538124849165) (lf 8043744282121173909550) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405666967695) (lf 124809335013408) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722695761) (lf 990882088712699936) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2214731789) (lf 11543085063) (lf 2214731789) (lf 2214731789)) (node (lf 97318524526761) (lf 819254) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430036119) (lf 1044959920737026108) (lf 14430036119) (lf 14430036119)) (node (lf 7986667575) (lf 7674701309857208188966) (lf 7986667575) (lf 7986667575))) (node (node (lf 32437539397651) (lf 126452763508836) (lf 32437539397651) (lf 32437539397651)) (node (lf 68723570810925) (lf 16912449620) (lf 68723570810925) (lf 68723570810925)) (node (lf 17248821469) (lf 1153011673955860492) (lf 17248821469) (lf 17248821469)) (node (lf 17249067249) (lf 1153035866970128452) (lf 17249067249) (lf 17249067249))) (node (node (lf 774711505958748292) (lf 119852807913500) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5973286981) (lf 846753702403866636) (lf 5973286981) (lf 5973286981)) (node (lf 893027) (lf 1153040261392826382) (lf 893027) (lf 893027)) (lf 3457325))) (node (node (node (lf 1253521) (lf 3342697) (lf 1253521) (lf 1253521)) (node (lf 130304812916909) (lf 131948911968308) (lf 130304812916909) (lf 130304812916909)) (node (lf 101553310987325458780586000) (lf 140754334023716) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303419117745) (lf 1153024869437767712) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7674638256168252850316) (lf 1105972) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12550824083) (lf 1144052852273938486) (lf 12550824083) (lf 12550824083)) (node (lf 1008925627905540248) (lf 1044959921273897028) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17248887001) (lf 1153030368069730352) (lf 17248887001) (lf 17248887001))) (node (node (lf 4093911069) (lf 981880382318559260) (lf 4093911069) (lf 4093911069)) (node (lf 12819325103) (lf 131956428636256) (lf 12819325103) (lf 12819325103)) (node (lf 141302345441441) (lf 1153024868095590412) (lf 141302345441441) (lf 141302345441441)) (lf 3178761)) (node (node (lf 1035920284480454790) (lf 1135033558256893980) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302231115) (lf 1022418280012775438) (lf 5302231115) (lf 5302231115)) (node (lf 1958091) (lf 1153018271696814102) (lf 1958091) (lf 1958091)) (lf 3359035)))) (node (node (node (node (lf 286731) (lf 3391821) (lf 286731) (lf 286731)) (node (lf 15637749925) (lf 139649520484396) (lf 15637749925) (lf 15637749925)) (node (lf 121510062301387) (lf 1044959918186889238) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175177901) (lf 990879889286758426) (lf 16175177901) (lf 16175177901))) (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169894) (lf 1144027563506122804) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728595) (lf 140749300326448) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 6936768495413189017636) (lf 2007267) (lf 2007267))) (node (node (lf 47832447000599) (lf 14362402902) (lf 47832447000599) (lf 47832447000599)) (node (lf 1405154423310975000) (lf 9371927876426256826426) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 138553499295962) (lf 127558584336488) (lf 138553499295962) (lf 138553499295962)) (node (lf 1711436586065756268) (lf 1153049060304551992) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1237135) (lf 139646432886812) (lf 1237135) (lf 1237135)) (node (lf 11953940561512800755778) (lf 8855401038958056620110) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 108203214782563297027211302) (lf 7010456380421731205134) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3277077))) (node (node (node (lf 7158066364012550996100) (lf 3178841) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 123156980039726) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898083468) (lf 140752723329050) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114734831) (lf 1153025968546758682) (lf 17114734831) (lf 17114734831))) (node (node (lf 9961593089371192508422) (lf 229383) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8781442908838841073806) (lf 1135039055815114804) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 65426780905495) (lf 1022424880169648188) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389566549) (lf 140752253648932) (lf 8389566549) (lf 8389566549))) (node (node (lf 729113) (lf 963883579015348302) (lf 729113) (lf 729113)) (node (lf 9224227824150620029082) (lf 123159127523406) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1761487) (lf 6936669403027247153164) (lf 1761487) (lf 1761487)) (node (lf 9335178535360133824700) (lf 1153049060572987452) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12013838499) (lf 112155823800348) (lf 12013838499) (lf 12013838499)) (node (lf 127008023109831) (lf 9372081016405773746266) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454227529) (lf 7010609502809062080526) (lf 62129454227529) (lf 62129454227529)) (lf 3277089))) (node (node (node (lf 598033) (lf 3514795) (lf 598033) (lf 598033)) (node (lf 90673421238057828838834188) (lf 8855446057362144362542) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893165199) (lf 1022408385884373028) (lf 13893165199) (lf 13893165199)) (node (lf 13577312605488510795824) (lf 7231916398394055458848) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5436088337) (lf 94566926155820) (lf 5436088337) (lf 5436088337)) (node (lf 132503030833321) (lf 963883575726948406) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332287348821) (lf 140754334220348) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783975) (lf 1153049059096592422) (lf 17114783975) (lf 17114783975))) (node (node (lf 10404368996933625331722) (lf 1144052852743716988) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 139100906021037) (lf 126458199326806) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101272225) (lf 7231916387398939181068) (lf 15101272225) (lf 15101272225)) (node (lf 141304224686305) (lf 8560226107782356140102) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 94569275629700) (lf 131948912214044) (lf 94569275629700) (lf 94569275629700)) (node (lf 7047159881) (lf 1022425976460066828) (lf 7047159881) (lf 7047159881)) (node (lf 909355) (lf 6789122477532624715798) (lf 909355) (lf 909355)) (lf 3211569))) (node (node (node (lf 1646745) (lf 3506539) (lf 1646745) (lf 1646745)) (node (lf 130303739076749) (lf 13690830900) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573325) (lf 1130507971215212582) (lf 123709085573325) (lf 123709085573325)) (node (lf 9445818464107209818288) (lf 7674728328156437577760) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 679955) (lf 1105974) (lf 679955) (lf 679955)) (node (lf 3825639461) (lf 117660227125306) (lf 3825639461) (lf 3825639461)) (node (lf 1558312547386998810) (lf 1022435875957178438) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 1153056760913527000) (lf 990910677089189936) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10805797015) (lf 426012) (lf 10805797015) (lf 10805797015)) (node (lf 139650796044462) (lf 16107044964) (lf 139650796044462) (lf 139650796044462)) (node (lf 827491) (lf 1153029266142167052) (lf 827491) (lf 827491)) (lf 3293449)) (node (node (lf 2751782949) (lf 11543150636) (lf 2751782949) (lf 2751782949)) (node (lf 13893214411) (lf 1022431474152505358) (lf 13893214411) (lf 13893214411)) (node (lf 2056395) (lf 990895282181341206) (lf 2056395) (lf 2056395)) (lf 3506491)))) (node (node (node (node (lf 548899) (lf 3359055) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 1144009971319865390) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 1022407285701640218) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 7010510430214329516058) (lf 1957999) (lf 1957999))) (node (node (lf 9887797121270329483274) (lf 3506557) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 97318524510351) (lf 139646433132596) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430134467) (lf 1022420481854636088) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 7674674287159932289060) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546404981246148614) (lf 15033171975) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124558541550665770) (lf 13690896460) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101288655) (lf 140754334580840) (lf 15101288655) (lf 15101288655)) (node (lf 14020088513050675347516) (lf 990896384243122236) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1318945) (lf 13690830876) (lf 1318945) (lf 1318945)) (node (lf 109964384813188) (lf 981902372551442516) (lf 109964384813188) (lf 109964384813188)) (node (lf 131407143297191) (lf 6936696425724523053070) (lf 131407143297191) (lf 131407143297191)) (lf 3211543))) (node (node (node (lf 122887) (lf 3342681) (lf 122887) (lf 122887)) (node (lf 12550758539) (lf 138550143057966) (lf 12550758539) (lf 12550758539)) (node (lf 12322920481182758551566) (lf 1022418281220735008) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16040911055) (lf 990910675612794906) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706443) (lf 5637373959) (lf 13892706443) (lf 13892706443)) (node (lf 1450033) (lf 963872580610506806) (lf 1450033) (lf 1450033)) (node (lf 119311441748119) (lf 936852083230507068) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852433461) (lf 8560081975002093977638) (lf 7852433461) (lf 7852433461))) (node (node (lf 10805780631) (lf 1135020364855738446) (lf 10805780631) (lf 10805780631)) (node (lf 1548349) (lf 138552290541646) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 6936696424625011425292) (lf 1843297) (lf 1843297)) (node (lf 1720444884832141374) (lf 990910678028714046) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 8338730055520019054755) (lf 1080976068271767580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489772093574) (lf 1022395190134030348) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175145191) (lf 7674701296663068655630) (lf 16175145191) (lf 16175145191)) (lf 3260709))) (node (node (node (lf 1187975) (lf 3506533) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 9298194936729743179822) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843434573) (lf 1022420480512458788) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419363537) (lf 1153018272367902752) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11879456911) (lf 1144008872278605868) (lf 11879456911) (lf 11879456911)) (node (lf 1080961229026328720) (lf 981902372551442486) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12691760790363645214744) (lf 124809335259198) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17249001657) (lf 1153022671488221232) (lf 17249001657) (lf 17249001657))) (node (node (lf 14698373275) (lf 918828887084204060) (lf 14698373275) (lf 14698373275)) (node (lf 138551150198956) (lf 123159932829786) (lf 138551150198956) (lf 138551150198956)) (node (lf 123709890961617) (lf 1153018271025725452) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195139) (lf 1153049061244076102) (lf 3195139) (lf 3195139))) (node (node (lf 56628540203047) (lf 1080981565829988380) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012103) (lf 1044959917515800588) (lf 15638012103) (lf 15638012103)) (node (lf 109412288176133264657432618) (lf 1153009475603660822) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375413))) (node (node (node (lf 1006739467) (lf 3408241) (lf 1006739467) (lf 1006739467)) (node (lf 8707655931444491223180) (lf 14630469684) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132505178595473) (lf 1022435873809694758) (lf 132505178595473) (lf 132505178595473)) (node (lf 958563) (lf 7969885240535582031904) (lf 958563) (lf 958563))) (node (node (lf 14161207443) (lf 139647037456438) (lf 14161207443) (lf 14161207443)) (node (lf 34638441930791) (lf 126456320278586) (lf 34638441930791) (lf 34638441930791)) (node (lf 14832853147) (lf 140754334302278) (lf 14832853147) (lf 14832853147)) (node (lf 1153056760108089528) (lf 7010609525898806263864) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 10805764239) (lf 6711312412) (lf 10805764239) (lf 10805764239)) (node (lf 13624713411) (lf 138553901154406) (lf 13624713411) (lf 13624713411)) (node (lf 1892579) (lf 1153035863212032012) (lf 1892579) (lf 1892579)) (lf 3244301)) (node (node (lf 3288670245) (lf 102266124582956) (lf 3288670245) (lf 3288670245)) (node (lf 13893198019) (lf 140754333843470) (lf 13893198019) (lf 13893198019)) (node (lf 7584194661) (lf 990899680227917846) (lf 7584194661) (lf 7584194661)) (lf 3547567)))) (node (node (node (node (lf 1138823) (lf 3178833) (lf 1138823) (lf 1138823)) (node (lf 3959808043) (lf 1135002771930923054) (lf 3959808043) (lf 3959808043)) (node (lf 130306155323533) (lf 846761398985261082) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584210991) (lf 1153018271965249562) (lf 7584210991) (lf 7584210991))) (node (node (lf 774698310208405636) (lf 3441023) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015240155279) (lf 1135026961187029044) (lf 105015240155279) (lf 105015240155279)) (node (lf 981902380672499858) (lf 1022435875017654328) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056403) (lf 7969840206738331500580) (lf 2056403) (lf 2056403))) (node (node (lf 963853893275631750) (lf 15436144742) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124557991190806554) (lf 13691027532) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843407) (lf 7010402336126691033100) (lf 1843407) (lf 1843407)) (node (lf 141304224653501) (lf 1153029269363392572) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10625756950164750401552) (lf 14630469660) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 47834058006599) (lf 123152013983828) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076843046387410583718) (lf 1153011674090078222) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3326231))) (node (node (node (lf 1171591) (lf 3473755) (lf 1171591) (lf 1171591)) (node (lf 26941055131661) (lf 8265069182209072152622) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448519) (lf 1022424878290599968) (lf 14027448519) (lf 14027448519)) (node (lf 16040714415) (lf 1153049058291286042) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140973581) (lf 126452897726492) (lf 1140973581) (lf 1140973581)) (node (lf 11215841098488869093392) (lf 688182) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441649815) (lf 120958896332860) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800663) (lf 8560118003799113007142) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563942553) (lf 138547391594580) (lf 14563942553) (lf 14563942553)) (node (lf 33539064438813) (lf 15033172052) (lf 33539064438813) (lf 33539064438813)) (node (lf 193520556769312) (lf 8560009903114404757516) (lf 193520556769312) (lf 193520556769312)) (node (lf 17249067199) (lf 8560181070686570725444) (lf 17249067199) (lf 17249067199))) (node (node (lf 55528894341157) (lf 113256409186332) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416071) (lf 1022407284762116108) (lf 5436416071) (lf 5436416071)) (node (lf 16175145161) (lf 1153030365788028942) (lf 16175145161) (lf 16175145161)) (lf 3227943))) (node (node (node (lf 1187973) (lf 3178857) (lf 1187973) (lf 1187973)) (node (lf 103915728511141) (lf 113254932594740) (lf 103915728511141) (lf 103915728511141)) (node (lf 62127843418185) (lf 1022435873675477028) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057660081) (lf 7010609512704666730528) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14026940557) (lf 1135002772535476270) (lf 14026940557) (lf 14026940557)) (node (lf 3691421747) (lf 126450683117622) (lf 3691421747) (lf 3691421747)) (node (lf 14564384969) (lf 1022431477776384068) (lf 14564384969) (lf 14564384969)) (node (lf 17248985305) (lf 1153025970023153712) (lf 17248985305) (lf 17248985305))) (node (node (lf 33537319477275) (lf 11677319196) (lf 33537319477275) (lf 33537319477275)) (node (lf 34638576148527) (lf 138553095848026) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709890896033) (lf 7674692288364302270476) (lf 123709890896033) (lf 123709890896033)) (node (lf 3449251) (lf 1153049061915164752) (lf 3449251) (lf 3449251))) (node (node (lf 88859811120685952419553286) (lf 1135030259721961500) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564335817) (lf 1022405085873045518) (lf 14564335817) (lf 14564335817)) (node (lf 1941707) (lf 7305658333195195957270) (lf 1941707) (lf 1941707)) (lf 3178809))) (node (node (node (lf 10403029131) (lf 3391859) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 16107044916) (lf 1433647) (lf 1433647)) (node (lf 132506252353737) (lf 140754334040102) (lf 132506252353737) (lf 132506252353737)) (node (lf 974931) (lf 990906277968871456) (lf 974931) (lf 974931))) (node (node (lf 3557007379) (lf 102263507550266) (lf 3557007379) (lf 3557007379)) (node (lf 34638307581975) (lf 7600977394952135344186) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698504347) (lf 138003474939984) (lf 14698504347) (lf 14698504347)) (node (lf 1040507) (lf 1153024871048380472) (lf 1040507) (lf 1040507))) (node (node (lf 1319055) (lf 102258474139676) (lf 1319055) (lf 1319055)) (node (lf 14161633475) (lf 139654889193596) (lf 14161633475) (lf 14161633475)) (node (lf 59930162274341) (lf 140752253452300) (lf 59930162274341) (lf 59930162274341)) (lf 3211535)) (node (node (lf 7046832169) (lf 11543412780) (lf 7046832169) (lf 7046832169)) (node (lf 14698504331) (lf 1022408384944848918) (lf 14698504331) (lf 14698504331)) (node (lf 8389501029) (lf 1153035863883120662) (lf 8389501029) (lf 8389501029)) (lf 3293509))))) (node (node (node (node (node (lf 286727) (lf 3260743) (lf 286727) (lf 286727)) (node (lf 15637749927) (lf 126455380754476) (lf 15637749927) (lf 15637749927)) (node (lf 12249124497688531386436) (lf 1022425977131155478) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315497005) (lf 6493974574551758274586) (lf 7315497005) (lf 7315497005))) (node (node (lf 11476885643) (lf 3187075) (lf 11476885643) (lf 11476885643)) (node (lf 61026184060967) (lf 1008918473160097844) (lf 61026184060967) (lf 61026184060967)) (node (lf 8855446076609906966672) (lf 1022431476434206768) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 111830139851395718072385586) (lf 1153049058693939232) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1243039680132481042) (lf 688135) (lf 1243039680132481042) (lf 1243039680132481042)) (node (lf 11511025036863824265240) (lf 8043744288718243676218) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 139103322218701) (lf 1044959922616074328) (lf 139103322218701) (lf 139103322218701)) (node (lf 2056411) (lf 990910677626060856) (lf 2056411) (lf 2056411))) (node (node (lf 1269903) (lf 123151745204252) (lf 1269903) (lf 1269903)) (node (lf 55531042054213) (lf 1144027563506171982) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 7674521152677973508110) (lf 57731273252903) (lf 57731273252903)) (lf 3178773))) (node (node (node (lf 1335443) (lf 3473749) (lf 1335443) (lf 1335443)) (node (lf 11611234467) (lf 11677630510) (lf 11611234467) (lf 11611234467)) (node (lf 8707800064226900869260) (lf 1022435873004388378) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735087) (lf 990895282449776666) (lf 8523735087) (lf 8523735087))) (node (node (lf 1171471) (lf 3489890311) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 1135030259721961524) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 855787289937690684) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 1153035864822644772) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5972893719) (lf 1035940073407561804) (lf 5972893719) (lf 5972893719)) (node (lf 103916399648923) (lf 13825114190) (lf 103916399648923) (lf 103916399648923)) (node (lf 17114554575) (lf 1153003977374351372) (lf 17114554575) (lf 17114554575)) (node (lf 9445872513900345131196) (lf 1153040264479834172) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2617548835) (lf 16912449564) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 1035945568885309526) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498665) (lf 1153018271159943182) (lf 57731273498665) (lf 57731273498665)) (lf 3178785))) (node (node (node (lf 204807) (lf 3408225) (lf 204807) (lf 204807)) (node (lf 90671650296583557193433100) (lf 8265123225404600696878) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893198023) (lf 1044959918857977888) (lf 13893198023) (lf 13893198023)) (node (lf 62129454063665) (lf 990883188224344096) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473613) (lf 11543830572) (lf 3288473613) (lf 3288473613)) (node (lf 97318524526737) (lf 16107044918) (lf 97318524526737) (lf 97318524526737)) (node (lf 16577650839) (lf 140750105632828) (lf 16577650839) (lf 16577650839)) (node (lf 2089207) (lf 990896382766727206) (lf 2089207) (lf 2089207))) (node (node (lf 50031738724379) (lf 126452897726564) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570810909) (lf 17046683732) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101304993) (lf 7010510422517748121612) (lf 15101304993) (lf 15101304993)) (node (lf 17249067233) (lf 990910678431367236) (lf 17249067233) (lf 17249067233))) (node (node (lf 774711505958748292) (lf 123151745450012) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7047028805) (lf 1022420478901846028) (lf 7047028805) (lf 7047028805)) (node (lf 893003) (lf 140752253468686) (lf 893003) (lf 893003)) (lf 3457327))) (node (node (node (lf 1384593) (lf 3359083) (lf 1384593) (lf 1384593)) (node (lf 130304007577741) (lf 12482723892) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901283135817486237712) (lf 1022413883576811558) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9445818464107210014928) (lf 990896382364074016) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1204243) (lf 5637570567) (lf 1204243) (lf 1204243)) (node (lf 102266595197074) (lf 112162668904506) (lf 102266595197074) (lf 102266595197074)) (node (lf 1794139) (lf 140752723673156) (lf 1794139) (lf 1794139)) (node (lf 17248886969) (lf 990906279042613296) (lf 17248886969) (lf 17248886969))) (node (node (lf 33537319477261) (lf 1008901980485435420) (lf 33537319477261) (lf 33537319477261)) (node (lf 140200551866543) (lf 138553498501216) (lf 140200551866543) (lf 140200551866543)) (node (lf 141302345375905) (lf 990896381021896716) (lf 141302345375905) (lf 141302345375905)) (lf 3211529)) (node (node (lf 1035923583082487942) (lf 1144040757645852700) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6107537483) (lf 846754801915494414) (lf 6107537483) (lf 6107537483)) (node (lf 1958059) (lf 6936804516513626652694) (lf 1958059) (lf 1958059)) (lf 3391803)))) (node (node (node (node (lf 548875) (lf 3440973) (lf 548875) (lf 548875)) (node (lf 12416589993) (lf 9298122878036193493036) (lf 12416589993) (lf 12416589993)) (node (lf 114912724082829) (lf 140752723296278) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484301) (lf 8560009910810986151962) (lf 16980484301) (lf 16980484301))) (node (node (lf 42334217805837) (lf 3416479) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943850287122137102) (lf 123151745450036) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5839167571) (lf 140752723509296) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 990888686051000356) (lf 2007251) (lf 2007251))) (node (node (lf 47832446984211) (lf 14630821978) (lf 47832446984211) (lf 47832446984211)) (node (lf 12416516248) (lf 1144016568390025274) (lf 12416516248) (lf 12416516248)) (node (lf 1135030266232520908) (lf 17181728988) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 14020088513050675347516) (lf 7231979464182001549372) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1564823) (lf 12482723868) (lf 1564823) (lf 1564823)) (node (lf 11953940565910847266882) (lf 1008919572940324942) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 131407277777095) (lf 990876589946519566) (lf 131407277777095) (lf 131407277777095)) (lf 3293461))) (node (node (node (lf 1155205) (lf 3211609) (lf 1155205) (lf 1155205)) (node (lf 12550791339) (lf 11677761582) (lf 12550791339) (lf 12550791339)) (node (lf 1695823) (lf 1022407286104293408) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 990900780007997466) (lf 16175194319) (lf 16175194319))) (node (node (lf 81605370723237347941498886) (lf 1105948) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959783715651726) (lf 1144046255204073524) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12618104419557713788998) (lf 891816086956720188) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8389566517) (lf 1153049058962374692) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825475609) (lf 1080977169192976462) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150619963546) (lf 13825245262) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2089175) (lf 990876589812301836) (lf 2089175) (lf 2089175)) (node (lf 2089087) (lf 990906279982137406) (lf 2089087) (lf 2089087))) (node (node (lf 11476983971) (lf 1008918473160097820) (lf 11476983971) (lf 11476983971)) (node (lf 7896134315035445444742) (lf 9298194964217533874272) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454227497) (lf 7674692289463813898254) (lf 62129454227497) (lf 62129454227497)) (lf 3326241))) (node (node (node (lf 335897) (lf 3375461) (lf 335897) (lf 335897)) (node (lf 90673421238059478307602444) (lf 9298167915131978907694) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8781587041621250719886) (lf 1022413883442593828) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 141303419363561) (lf 7305703374689027883040) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5436219409) (lf 981879285692973100) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833297) (lf 1035941170838618166) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287348809) (lf 1022424880303865918) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781975) (lf 6936804530807277813808) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627475) (lf 1144052852877934716) (lf 12550627475) (lf 12550627475)) (node (lf 12685099180) (lf 131955757547606) (lf 12685099180) (lf 12685099180)) (node (lf 17248821457) (lf 7305703363693911605260) (lf 17248821457) (lf 17248821457)) (node (lf 17248952545) (lf 1153035867104346182) (lf 17248952545) (lf 17248952545))) (node (node (lf 1368103) (lf 139646433132572) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 1022431474018287628) (lf 13490512069) (lf 13490512069)) (node (lf 811083) (lf 7305631311597431685142) (lf 811083) (lf 811083)) (lf 3244337))) (node (node (node (lf 1646761) (lf 3539307) (lf 1646761) (lf 1646761)) (node (lf 130304812884109) (lf 13825065012) (lf 130304812884109) (lf 130304812884109)) (node (lf 132505178595533) (lf 1022424878693253158) (lf 132505178595533) (lf 132505178595533)) (node (lf 9445818464106941382832) (lf 990899680899006496) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1812127763) (lf 113258757996598) (lf 1812127763) (lf 1812127763)) (node (lf 64325255864357) (lf 119859250413626) (lf 64325255864357) (lf 64325255864357)) (node (lf 12765696388194831515674) (lf 124809335324742) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1153056760913526968) (lf 1153040263674527792) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10805797007) (lf 112155286732828) (lf 10805797007) (lf 10805797007)) (node (lf 1597507) (lf 16912449636) (lf 1597507) (lf 1597507)) (node (lf 843875) (lf 990900779068473356) (lf 843875) (lf 843875)) (lf 3326217)) (node (node (lf 3288670247) (lf 963864884029063212) (lf 3288670247) (lf 3288670247)) (node (lf 13758980291) (lf 124809334865934) (lf 13758980291) (lf 13758980291)) (node (lf 2056363) (lf 1153024868766679062) (lf 2056363) (lf 2056363)) (lf 3522875)))) (node (node (node (node (lf 9518817198302440800262) (lf 3408207) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 3154485291) (lf 11677384750) (lf 3154485291) (lf 3154485291)) (node (lf 114912724033677) (lf 1022408385213284378) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211047) (lf 1153012774407028762) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887797121271134814221) (lf 3359103) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 105015240155303) (lf 1135024762163740724) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134419) (lf 1022424879901212728) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 990893084097576996) (lf 2023635) (lf 2023635))) (node (node (lf 10256777044238889312262) (lf 1089636) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 94905178124558541550665754) (lf 117661435084876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843419) (lf 5903597691702104670220) (lf 1843419) (lf 1843419)) (node (lf 141304224719069) (lf 1153025970828460092) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 53328528777241) (lf 13825064988) (lf 53328528777241) (lf 53328528777241)) (node (lf 112163408068740) (lf 1080981565829988436) (lf 112163408068740) (lf 112163408068740)) (node (lf 135805189808295) (lf 7674566188674247294990) (lf 135805189808295) (lf 135805189808295)) (lf 3227927))) (node (node (node (lf 188423) (lf 3359067) (lf 188423) (lf 188423)) (node (lf 6862972516324592599178) (lf 139649654702126) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12322920480632667160590) (lf 846764697520144416) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16040911023) (lf 1153040262198132762) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892968591) (lf 9060384796) (lf 13892968591) (lf 13892968591)) (node (lf 62125695688749) (lf 1080966172666970166) (lf 62125695688749) (lf 62125695688749)) (node (lf 14564384967) (lf 1022431477239513148) (lf 14564384967) (lf 14564384967)) (node (lf 2072821) (lf 1153018272770555942) (lf 2072821) (lf 2072821))) (node (node (lf 12416393367) (lf 119855693643860) (lf 12416393367) (lf 12416393367)) (node (lf 33539064504365) (lf 139651802185806) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332287299617) (lf 7010483400919983849484) (lf 53332287299617) (lf 53332287299617)) (node (lf 1720444884832075838) (lf 140752253861950) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1351717) (lf 1144026463994478620) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 1022399588180606988) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404873) (lf 990896381156114446) (lf 132506789404873) (lf 132506789404873)) (lf 3309861))) (node (node (node (lf 1253511) (lf 3408231) (lf 1253511) (lf 1253511)) (node (lf 103915460059301) (lf 9372080992216517935150) (lf 103915460059301) (lf 103915460059301)) (node (lf 62127843434569) (lf 1022424878559035428) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419363505) (lf 6936804522011184791584) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14026940559) (lf 95666571755566) (lf 14026940559) (lf 14026940559)) (node (lf 1080961229026295952) (lf 1035945568885194806) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12691792317210438467608) (lf 1044959920871243838) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577798361) (lf 990895283926171696) (lf 16577798361) (lf 16577798361))) (node (node (lf 981886983751221386) (lf 94563637493788) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 138551150198956) (lf 14630551642) (lf 138551150198956) (lf 138551150198956)) (node (lf 141302345474265) (lf 6936804511016068513804) (lf 141302345474265) (lf 141302345474265)) (node (lf 3260675) (lf 8560262142076933308496) (lf 3260675) (lf 3260675))) (node (node (lf 88858040197222780681601030) (lf 123152013983772) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399365) (lf 140752723214348) (lf 14027399365) (lf 14027399365)) (node (lf 1958125) (lf 6789140491931134230550) (lf 1958125) (lf 1958125)) (lf 3424567))) (node (node (node (lf 1812045835) (lf 3457393) (lf 1812045835) (lf 1812045835)) (node (lf 8707709976289488486540) (lf 15033172020) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132505178579145) (lf 124809335062566) (lf 132505178579145) (lf 132505178579145)) (node (lf 958547) (lf 990900780410650656) (lf 958547) (lf 958547))) (node (node (lf 12013756563) (lf 12483338298) (lf 12013756563) (lf 12013756563)) (node (lf 34638441930775) (lf 131953878499386) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510733439131) (lf 1022435876628267088) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153055660596461752) (lf 7674692312553558081592) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 12819112087) (lf 126450682724380) (lf 12819112087) (lf 12819112087)) (node (lf 14161584323) (lf 139653412798566) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 990910674673270796) (lf 1859779) (lf 1859779)) (lf 3260685)) (node (node (lf 3825541157) (lf 8855274919476792344620) (lf 3825541157) (lf 3825541157)) (node (lf 14698537163) (lf 1022401787874983958) (lf 14698537163) (lf 14698537163)) (node (lf 8389533805) (lf 1153029266813255702) (lf 8389533805) (lf 8389533805)) (lf 3178821)))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 1335431) (lf 1335431)) (node (lf 3154468875) (lf 102266258800686) (lf 3154468875) (lf 3154468875)) (node (lf 121509793800333) (lf 1022420479841370138) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735143) (lf 6936804518712649908250) (lf 8523735143) (lf 8523735143))) (node (node (lf 918813498284261508) (lf 3473791) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131404458762415) (lf 1144034160575987764) (lf 131404458762415) (lf 131404458762415)) (node (lf 5704933445) (lf 124809335210040) (lf 5704933445) (lf 5704933445)) (node (lf 2056371) (lf 990895283120865316) (lf 2056371) (lf 2056371))) (node (node (lf 1253401) (lf 16107044871) (lf 1253401) (lf 1253401)) (node (lf 105016045559987) (lf 126457528238156) (lf 105016045559987) (lf 105016045559987)) (node (lf 2089185) (lf 7674485122781442850828) (lf 2089185) (lf 2089185)) (node (lf 141304224522429) (lf 1153030368875036732) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1297089471455625232) (lf 15033171996) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 56630151012419) (lf 1144040757645852756) (lf 56630151012419) (lf 56630151012419)) (node (lf 9076870067985174806694) (lf 990883187016384526) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162395))) (node (node (node (lf 1237127) (lf 3490139) (lf 1237127) (lf 1237127)) (node (lf 33538393350181) (lf 8855364992568851546158) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912858267791) (lf 1022425977802244128) (lf 114912858267791) (lf 114912858267791)) (node (lf 9372026984762097385646) (lf 6493992592248802672672) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2214731791) (lf 138547525812252) (lf 2214731791) (lf 2214731791)) (node (lf 91882494582086001678942224) (lf 14362001462) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134471) (lf 124809335242812) (lf 14430134471) (lf 14430134471)) (node (lf 8523800631) (lf 7010609516003201613862) (lf 8523800631) (lf 8523800631))) (node (node (lf 14564139161) (lf 139646903238740) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860077) (lf 819284) (lf 68723570860077) (lf 68723570860077)) (node (lf 193520556703776) (lf 1153009474932572172) (lf 193520556703776) (lf 193520556703776)) (node (lf 17114718399) (lf 7969930296323065118788) (lf 17114718399) (lf 17114718399))) (node (node (lf 10773132750418941878306) (lf 1035941170838618140) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 5973286983) (lf 1022408384273760268) (lf 5973286983) (lf 5973286983)) (node (lf 16175145129) (lf 990906276760911886) (lf 16175145129) (lf 16175145129)) (lf 3260711))) (node (node (node (lf 1253509) (lf 3211625) (lf 1253509) (lf 1253509)) (node (lf 97318390243469) (lf 119852807667764) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192781) (lf 124809335046180) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419314385) (lf 7969840204539308245024) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11879587985) (lf 1135002772669693998) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 131948912345142) (lf 3959857203) (lf 3959857203)) (node (lf 14564384921) (lf 1022435875822960708) (lf 14564384921) (lf 14564384921)) (node (lf 17248985273) (lf 990899681972748336) (lf 17248985273) (lf 17248985273))) (node (node (lf 1946378253) (lf 918829986595848220) (lf 1946378253) (lf 1946378253)) (node (lf 69823216705591) (lf 139652607492186) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345474209) (lf 7969840193544191967244) (lf 141302345474209) (lf 141302345474209)) (node (lf 3514795) (lf 1044956074325377112) (lf 3514795) (lf 3514795))) (node (node (lf 127005338427555) (lf 126450683117596) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638077641) (lf 1022407284896333838) (lf 15638077641) (lf 15638077641)) (node (lf 1941675) (lf 7674593214670058078230) (lf 1941675) (lf 1941675)) (lf 3227961))) (node (node (node (lf 11476770955) (lf 3424627) (lf 11476770955) (lf 11476770955)) (node (lf 26941189349415) (lf 16912449588) (lf 26941189349415) (lf 26941189349415)) (node (lf 132506252353681) (lf 1022418282294476848) (lf 132506252353681) (lf 132506252353681)) (node (lf 974899) (lf 1153035864554209312) (lf 974899) (lf 974899))) (node (node (lf 5704491033) (lf 1135009369605242938) (lf 5704491033) (lf 5704491033)) (node (lf 93696104730989123407855654) (lf 7896134307331279798330) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224362949183415074970) (lf 1044959922079203408) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1007707) (lf 7674701319752812838968) (lf 1007707) (lf 1007707))) (node (node (lf 1564833) (lf 442396) (lf 1564833) (lf 1564833)) (node (lf 8338874188302428700867) (lf 927853680135880780) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280644) (lf 1153049057351761932) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244303)) (node (node (lf 7046897705) (lf 117659287601196) (lf 7046897705) (lf 7046897705)) (node (lf 8043708269824413548682) (lf 1022418280549646358) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693645) (lf 990910675344359446) (lf 7315693645) (lf 7315693645)) (lf 3342661))))) (node (node (node (node (node (lf 548871) (lf 3342663) (lf 548871) (lf 548871)) (node (lf 11879653541) (lf 131952938975276) (lf 11879653541) (lf 11879653541)) (node (lf 12249124497688531386380) (lf 1022431474689376278) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16980517101) (lf 6936696432321592819738) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624369291) (lf 3219847) (lf 13624369291) (lf 13624369291)) (node (lf 34637904994319) (lf 1008919572671742004) (lf 34637904994319) (lf 34637904994319)) (node (lf 8855446076609906933904) (lf 124809335144496) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2023669) (lf 8560036937906308562980) (lf 2023669) (lf 2023669))) (node (node (lf 1243039680132513816) (lf 1106004) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 11511025036863824265240) (lf 8855401027962940342330) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1135030266232520908) (lf 140752723837016) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2056379) (lf 1044956072177893432) (lf 2056379) (lf 2056379))) (node (node (lf 1564827) (lf 126450682740764) (lf 1564827) (lf 1564827)) (node (lf 55531042086981) (lf 8043744299713359953998) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 1153003977508569102) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195157))) (node (node (node (lf 1597587) (lf 3490133) (lf 1597587) (lf 1597587)) (node (lf 12550774955) (lf 117659421818926) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898132620) (lf 124809334964250) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449731119) (lf 1153024869035114522) (lf 7449731119) (lf 7449731119))) (node (node (lf 43433863553039) (lf 9060122652) (lf 43433863553039) (lf 43433863553039)) (node (lf 7010555477762724118670) (lf 1135033558256894004) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 65426915254343) (lf 1022421581634715708) (lf 65426915254343) (lf 65426915254343)) (node (lf 2007157) (lf 990910676283883556) (lf 2007157) (lf 2007157))) (node (node (lf 270361) (lf 1135019265209892940) (lf 270361) (lf 270361)) (node (lf 103916399583387) (lf 117661569302606) (lf 103916399583387) (lf 103916399583387)) (node (lf 1794255) (lf 5903651734897633214476) (lf 1794255) (lf 1794255)) (node (lf 9445872513900345000124) (lf 1044956072446328892) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11208532131) (lf 17046683676) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 9372081014206750490710) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243913) (lf 7674674275065304383502) (lf 62129454243913) (lf 62129454243913)) (lf 3211553))) (node (node (node (lf 204817) (lf 3440993) (lf 204817) (lf 204817)) (node (lf 90673421238059478307651620) (lf 9298140893534214635566) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893197967) (lf 140752723378208) (lf 13893197967) (lf 13893197967)) (node (lf 13577312605488510992464) (lf 6789194540624220913696) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957261) (lf 918828890909671468) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849709) (lf 16912449590) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076770979996205891734) (lf 140752723607612) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023655) (lf 990906278371524646) (lf 2023655) (lf 2023655))) (node (node (lf 50031738707979) (lf 1135033558861054054) (lf 50031738707979) (lf 50031738707979)) (node (lf 68723570745373) (lf 119861129461846) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101272273) (lf 990883186882166796) (lf 15101272273) (lf 15101272273)) (node (lf 17249050865) (lf 8560262135479863541828) (lf 17249050865) (lf 17249050865))) (node (node (lf 92370051022980) (lf 6711574556) (lf 92370051022980) (lf 92370051022980)) (node (lf 5973352521) (lf 1022424876948422668) (lf 5973352521) (lf 5973352521)) (node (lf 892971) (lf 1153049057485979662) (lf 892971) (lf 892971)) (lf 3522863))) (node (node (node (lf 1646737) (lf 3391851) (lf 1646737) (lf 1646737)) (node (lf 103915460010125) (lf 1080966172666970164) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553901350691461298454544) (lf 846767996055027750) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9445818464107210014896) (lf 1153025968949411872) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 188435) (lf 123151745187847) (lf 188435) (lf 188435)) (node (lf 33538930286629) (lf 113262180548666) (lf 33538930286629) (lf 33538930286629)) (node (lf 1558312547387064394) (lf 140754334285892) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 17248755897) (lf 8560226095687728234544) (lf 17248755897) (lf 17248755897))) (node (node (lf 4093878285) (lf 1035923578652311580) (lf 4093878285) (lf 4093878285)) (node (lf 17114325179) (lf 139653010145376) (lf 17114325179) (lf 17114325179)) (node (lf 9445746396616225063072) (lf 1153025967607234572) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3227913)) (node (node (lf 1035923583015338118) (lf 1135039055815114780) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107553867) (lf 1022424877082640398) (lf 6107553867) (lf 6107553867)) (node (lf 1859787) (lf 7674674279463350894614) (lf 1859787) (lf 1859787)) (lf 3440955)))) (node (node (node (node (lf 286739) (lf 3457357) (lf 286739) (lf 286739)) (node (lf 15637815465) (lf 11677368366) (lf 15637815465) (lf 15637815465)) (node (lf 121509793849541) (lf 140754333909014) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980484269) (lf 1153009475872096282) (lf 16980484269) (lf 16980484269))) (node (node (lf 9887652997286160605194) (lf 3441021) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 91277957943849737030778894) (lf 6711574580) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6107603027) (lf 140754334122032) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 8560081973902582349860) (lf 2007219) (lf 2007219))) (node (node (lf 10256632912558071889926) (lf 14630469639) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34638710399019) (lf 9298239979323086733370) (lf 34638710399019) (lf 34638710399019)) (node (lf 138553297944780) (lf 17181925596) (lf 138553297944780) (lf 138553297944780)) (node (lf 1711436586065756220) (lf 7305766440476973973564) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1564815) (lf 102261292744732) (lf 1564815) (lf 1564815)) (node (lf 918844288368394372) (lf 8855446074954330406990) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407277777063) (lf 1153006176531857422) (lf 131407277777063) (lf 131407277777063)) (lf 3326229))) (node (node (node (lf 1351813) (lf 3227993) (lf 1351813) (lf 1351813)) (node (lf 11745452171) (lf 126455514972206) (lf 11745452171) (lf 11745452171)) (node (lf 44535523106831) (lf 1022408385615937568) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194287) (lf 990906277566218266) (lf 16175194287) (lf 16175194287))) (node (node (lf 9961593105863934074886) (lf 112159246352412) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 8781505959783715618958) (lf 12482723894) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12618104419007622332438) (lf 1022425979681292348) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7852564565) (lf 6789194543922755797030) (lf 7852564565) (lf 7852564565))) (node (node (lf 5972959257) (lf 1080977169327194190) (lf 5972959257) (lf 5972959257)) (node (lf 9224218816401005428890) (lf 126457662455886) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2089167) (lf 1153006176397639692) (lf 2089167) (lf 2089167)) (node (lf 1720444884832141422) (lf 8560226103384309628990) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12013854883) (lf 112156897542172) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 138001326563388) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282128667113555558440) (lf 990895281644470286) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3178789))) (node (node (node (lf 598041) (lf 3424613) (lf 598041) (lf 598041)) (node (lf 97318390292645) (lf 9371954891426951331886) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 1022418281489170468) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 7674638256163890004000) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9731956877) (lf 1080958476085460999) (lf 9731956877) (lf 9731956877)) (node (lf 797232803100295312) (lf 1135020364117164086) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53332287348761) (lf 1022431477373730878) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249001705) (lf 990893084902883376) (lf 17249001705) (lf 17249001705))) (node (node (lf 14698111123) (lf 94561490010140) (lf 14698111123) (lf 14698111123)) (node (lf 138551150198956) (lf 138552827412566) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101206689) (lf 7674638245168773726220) (lf 15101206689) (lf 15101206689)) (node (lf 1157564759124345056) (lf 990910678565584966) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 30239724216359) (lf 117654455762972) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027399367) (lf 1022435872064864268) (lf 14027399367) (lf 14027399367)) (node (lf 811051) (lf 7969714098252183502870) (lf 811051) (lf 811051)) (lf 3260721))) (node (node (node (lf 7379454317793767374980) (lf 3285391) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 6936768500368374268044) (lf 688180) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858316945) (lf 1022425978204897318) (lf 114912858316945) (lf 114912858316945)) (node (lf 9445818463007429755056) (lf 1153029267484344352) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10403111059) (lf 119855827861558) (lf 10403111059) (lf 10403111059)) (node (lf 4094074917) (lf 123157785346106) (lf 4094074917) (lf 4094074917)) (node (lf 12765696388194831515674) (lf 1044959921408114758) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1153056760913395896) (lf 140752253747248) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 12819112091) (lf 5637570588) (lf 12819112091) (lf 12819112091)) (node (lf 4765294659) (lf 17046683748) (lf 4765294659) (lf 4765294659)) (node (lf 811075) (lf 1153030365653811212) (lf 811075) (lf 811075)) (lf 3178765)) (node (node (lf 3825541159) (lf 1080958476085526572) (lf 3825541159) (lf 3825541159)) (node (lf 14698520779) (lf 1044959917650018318) (lf 14698520779) (lf 14698520779)) (node (lf 1663147) (lf 7674701301061115166742) (lf 1663147) (lf 1663147)) (lf 3244349)))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 1138821) (lf 1138821)) (node (lf 3959791659) (lf 981880382318624814) (lf 3959791659) (lf 3959791659)) (node (lf 130306960662733) (lf 1022413882771505178) (lf 130306960662733) (lf 130306960662733)) (node (lf 8523751535) (lf 6936768489915630878746) (lf 8523751535) (lf 8523751535))) (node (node (lf 112711552835723) (lf 3383707) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524477583) (lf 1144031961552699444) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698569923) (lf 1022425979412856888) (lf 14698569923) (lf 14698569923)) (node (lf 2023603) (lf 8560118002699601379364) (lf 2023603) (lf 2023603))) (node (node (lf 14429659287) (lf 819207) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124558541550600218) (lf 119860458373196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101255887) (lf 6124958620587021942796) (lf 15101255887) (lf 15101255887)) (node (lf 141304224719037) (lf 7674728343549600366652) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 53328528777233) (lf 688156) (lf 53328528777233) (lf 53328528777233)) (node (lf 112163609419908) (lf 1144031961552699476) (lf 112163609419908) (lf 112163609419908)) (node (lf 9076870068535266394310) (lf 990879888481452046) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277079))) (node (node (node (lf 319495) (lf 3391835) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 7600977388355065577518) (lf 1417261) (lf 1417261)) (node (lf 114912858300615) (lf 1022420480244023328) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718415) (lf 1044956070164627482) (lf 17114718415) (lf 17114718415))) (node (node (lf 7600842263877932630150) (lf 117656804573212) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62125695688745) (lf 13690830902) (lf 62125695688745) (lf 62125695688745)) (node (lf 16577667287) (lf 972880880249536572) (lf 16577667287) (lf 16577667287)) (node (lf 2023543) (lf 7674674288259443916838) (lf 2023543) (lf 2023543))) (node (node (lf 14563877015) (lf 6711574535) (lf 14563877015) (lf 14563877015)) (node (lf 33539064504349) (lf 14362001492) (lf 33539064504349) (lf 33539064504349)) (node (lf 193520556769360) (lf 7674566187574735667212) (lf 193520556769360) (lf 193520556769360)) (node (lf 14093884496544902529086) (lf 7674737355146901635140) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 55528894275619) (lf 963883575726948380) (lf 55528894275619) (lf 55528894275619)) (node (lf 1646665) (lf 1022401787203895308) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 1153029266276384782) (lf 15638257865) (lf 15638257865)) (lf 3162407))) (node (node (node (lf 1384583) (lf 3424615) (lf 1384583) (lf 1384583)) (node (lf 95119232770189) (lf 102258474139700) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192783) (lf 1130511269615927332) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507191877809) (lf 7969822190140798730272) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805715085) (lf 11678048302) (lf 10805715085) (lf 10805715085)) (node (lf 1080961228892078224) (lf 1135024762163740726) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12691792317210304249880) (lf 140754334236734) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16577667257) (lf 1153024870511509552) (lf 16577667257) (lf 16577667257))) (node (node (lf 2214830107) (lf 1035922479140667420) (lf 2214830107) (lf 2214830107)) (node (lf 16912982188) (lf 126458467762266) (lf 16912982188) (lf 16912982188)) (node (lf 123709890961569) (lf 990893082486964236) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326211) (lf 1044956073788506192) (lf 3326211) (lf 3326211))) (node (node (lf 88859811084653856798556166) (lf 1035951066443415580) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270277) (lf 140754333827084) (lf 14564270277) (lf 14564270277)) (node (lf 1941731) (lf 6936714444521079078934) (lf 1941731) (lf 1941731)) (lf 3473719))) (node (node (node (lf 1812062219) (lf 3482023) (lf 1812062219) (lf 1812062219)) (node (lf 8707709974640019669132) (lf 819252) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132506252353741) (lf 1044959919260631078) (lf 132506252353741) (lf 132506252353741)) (node (lf 958515) (lf 1153030366995988512) (lf 958515) (lf 958515))) (node (node (lf 14161240211) (lf 12483354682) (lf 14161240211) (lf 14161240211)) (node (lf 31339772698647) (lf 138550948364346) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698569931) (lf 120960238510160) (lf 14698569931) (lf 14698569931)) (node (lf 2056315) (lf 7969840217733447778360) (lf 2056315) (lf 2056315))) (node (node (lf 1319063) (lf 131948911951900) (lf 1319063) (lf 1319063)) (node (lf 13624729795) (lf 138554572243056) (lf 13624729795) (lf 13624729795)) (node (lf 1859747) (lf 1153040261258608652) (lf 1859747) (lf 1859747)) (lf 3326221)) (node (node (lf 7046766629) (lf 112161729380396) (lf 7046766629) (lf 7046766629)) (node (lf 13893197963) (lf 1022405086409916438) (lf 13893197963) (lf 13893197963)) (node (lf 7584194637) (lf 1153030366324899862) (lf 7584194637) (lf 7584194637)) (lf 3195205)))) (node (node (node (node (lf 1204363) (lf 3342673) (lf 1204363) (lf 1204363)) (node (lf 3959775267) (lf 7600896323561772761134) (lf 3959775267) (lf 3959775267)) (node (lf 130306960629901) (lf 1022421579353014298) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449927759) (lf 990893083426488346) (lf 7449927759) (lf 7449927759))) (node (node (lf 7527046280383705464964) (lf 3506559) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403519221903) (lf 123152013983796) (lf 131403519221903) (lf 131403519221903)) (node (lf 5973385285) (lf 1044959920468590648) (lf 5973385285) (lf 5973385285)) (node (lf 1859795) (lf 1153024869706203172) (lf 1859795) (lf 1859795))) (node (node (lf 204823) (lf 16912539772) (lf 204823) (lf 204823)) (node (lf 105016045559979) (lf 131955086458956) (lf 105016045559979) (lf 105016045559979)) (node (lf 14698602703) (lf 990869992742436876) (lf 14698602703) (lf 14698602703)) (node (lf 139104664395965) (lf 8560226102284798001212) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10625756950164750401552) (lf 819228) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 56630687948871) (lf 1144046255204073556) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 1153012773601722382) (lf 1908841) (lf 1908841)) (lf 3195163))) (node (node (node (lf 1368199) (lf 3539291) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 9371873826633658515502) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 1022431475360464928) (lf 16040730831) (lf 16040730831)) (node (lf 1974385) (lf 6789140497428692369440) (lf 1974385) (lf 1974385))) (node (node (lf 3288473615) (lf 139647037456412) (lf 3288473615) (lf 3288473615)) (node (lf 11216124826914795094032) (lf 14630469686) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134423) (lf 138003474776124) (lf 14430134423) (lf 14430134423)) (node (lf 7986798679) (lf 990895283255083046) (lf 7986798679) (lf 7986798679))) (node (node (lf 972878685320454294) (lf 1135024762902249558) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 68723570860061) (lf 15435874388) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101305049) (lf 6936714439023520940044) (lf 15101305049) (lf 15101305049)) (node (lf 9445881521099734106302) (lf 990906280384790596) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10773348923201055662114) (lf 1080977167783411740) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 7047028807) (lf 1022413881831981068) (lf 7047028807) (lf 7047028807)) (node (lf 1080992019110232232) (lf 1153035863346249742) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3375405))) (node (node (node (lf 1384581) (lf 3228009) (lf 1384581) (lf 1384581)) (node (lf 130304007577765) (lf 123151745204276) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192777) (lf 1044959919126413348) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419314353) (lf 990895282852429856) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14027071633) (lf 1089588) (lf 14027071633) (lf 14027071633)) (node (lf 3959873587) (lf 1135033558256894006) (lf 3959873587) (lf 3959873587)) (node (lf 15101272265) (lf 124809335308356) (lf 15101272265) (lf 15101272265)) (node (lf 16443580633) (lf 1153029268558086192) (lf 16443580633) (lf 16443580633))) (node (node (lf 4093878299) (lf 927837185984806940) (lf 4093878299) (lf 4093878299)) (node (lf 69823216705583) (lf 15033204832) (lf 69823216705583) (lf 69823216705583)) (node (lf 141302345441489) (lf 990895281510252556) (lf 141302345441489) (lf 141302345441489)) (node (lf 3547567) (lf 140753059414120) (lf 3547567) (lf 3547567))) (node (node (lf 783718705347707014) (lf 131948912345116) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638143177) (lf 1022408384407977998) (lf 15638143177) (lf 15638143177)) (node (lf 1958115) (lf 990883187553255446) (lf 1958115) (lf 1958115)) (lf 3277113))) (node (node (node (lf 13624254603) (lf 3506547) (lf 13624254603) (lf 13624254603)) (node (lf 26941189349391) (lf 17046683700) (lf 26941189349391) (lf 26941189349391)) (node (lf 8855446076609906966728) (lf 846773493613166640) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 811091) (lf 990910676015448096) (lf 811091) (lf 811091))) (node (node (lf 5704687645) (lf 13691297868) (lf 5704687645) (lf 5704687645)) (node (lf 93696104730988573316399126) (lf 8855364999165921312826) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709890977997) (lf 140752723771472) (lf 123709890977997) (lf 123709890977997)) (node (lf 1007675) (lf 990896383974686776) (lf 1007675) (lf 1007675))) (node (node (lf 10403111055) (lf 113254932594716) (lf 10403111055) (lf 10403111055)) (node (lf 1613893) (lf 8486466156383682871372) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 5903633721598635327502) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260687)) (node (node (lf 11342766245) (lf 119858310889516) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 846759199962005526) (lf 1679437) (lf 1679437)) (node (lf 7315693613) (lf 1044956069896192022) (lf 7315693613) (lf 7315693613)) (lf 3162439))))))
set_option maxRecDepth 524288 in
private def p30167 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x286a462d08b21221a6434885e10d12199c33286ed211a083407088c51a2601bc7da80410b3231ac4a448c5918a344e01780311a26318c2bc8ce6918b038434486910dda42344624c6b9a2631ec2c28cf2918b178434c86911f6a1664106806f0e061bdc383892111ee246c30e86b918d60b1c83688c506b2085c19e88eb1f1a3f92635c70312421c1c47b88d706be0dac47581d318d5424634885e10d1216ec332908f87b61baa845d0770e0e332c8458b6ca11b1a4434486eb027a1bb2845ca7706722bc2687c53f1a1d42262999080a10f1dc44438792a10b141c68750838e0a1c0c29850819a1e1c14285507b83a61c0c383836b20f541fe02881bf20fb1ec43b2507b83ca31aa83cc55b034141de38383508ed3135c0288769106141d63b38881103941ce3759071841a41be09e830ca0db17b42f08fb500de41ae01d82b0a0d303540375067913a41448065065827a01ba41ec6bb092213a441e884b0fd6227c18b85cb0e6d418e2368530a0c30b1c82fc62f055941767b586ab0b8a1c2a277c31720b213ba82dc2e305c24042813c7030c72409a82cc7ed0fe620fa82bc7030d9618c439f4829910620a281fc61908a6174c81f8430a0ab03840374f958dfe05147ca50538fe61fb2828c87710b13f9637f835d1fc9413e1d585968e631bec398867d062541367c78888a0971244273480b9016412644688449027225c4094fed8ada3fb2823c6b90c3a1cba806c39f0b0d2126424900ca08b18140468f8aa047058c732486788da113241bc83710ce408a3cec8850f39410e3d590418ed2014224bc7070bde08c411984968fbb22043ee503f90ce223440a47e190821f8281ec6090cc91d863b0872ea077185c3974fe790d2174a3acc75911152256229864a8ec31bf444a88990ec21d6444488371fce17143884ffb8dfa0f943008ffaa07308b42f85037912e20d2806c6fd09d613a42e4900c8e6b1bec39a50358c461cd27c1c7071f0540ce35e873290931be444a88990ec21d64444883720651d763ae88489f9f01447e7830aa06713ac27485c50cea1c2a814c6170d7a1cba169c60320521cba168c2d300ca0b42818c60b06ad40be31286fb0d7a0d8439843f78c5a17c21f9c3f707e600aa816c6fb0d721874398458b8ada162a815c3eb1ffd40a63e38710a04f0d9439f50258ae615dc0f0502389ce19fc2e948658ec221942e950218e26407e2e98889112e219280ec75d1079406e30090198df64054385901791121d8441a88951efd40561f386230df619c433a872f090a139a809c88d106d40461f883ed005512162428836a01f0d2c30782709fe33fc444d500d8cf61cba805c5750aee00aa804c6bb0e5d401e448880f90ee203a394c5050c1a1ca2802c5f908a60f8c04684068c931924801c88b111a21ca800c49910e13ffe3088fba9ffb0f9437d8ffb91321d6441b88950ec22224385867509cd3fe630b8e678df61cc26b3ce6702c2359a7fbc1af03cd3fd605a822d06c60ab27ecc22d05591f1e7ec88948ebf1d7c3e34ff3869639aa7f8c88310ad3fbe10d828a9fdb0e7c2c54feb81b20b527ebc7371fae0a2a7f4c5d3107621dc4344f879f0e1cda7f3c6fd09ce19d43874fe585be0c4a7f1c5c70ba2192c13f84329fc3086c16f831a8e5f1bec3974fdf89ce3f762038835112e20227edc8351fb3225c44447c590ee1f127ebc7c510ee22727eac1df0c6a078a7e9c03f03be18d47ce4fd1861201447e7c7df0ed321bc3b44fcd86e20eba14cc03f0b1e0a640f04fcb805e07fc0d381c69f9303740d04fc7807e080414a81de813700b4130809a9f8b1e1c7e1c8870f4d39e606181989ce712c425b86a49ce339c473983bb1cf13f0607b84f9093539c61de83c71ce13ebe2c883d31f5d3efe2b985930be107160d381c49f7b15d41c84e6b840207fc1384e699cd20eec1dc8e6a9cd339c41e08e68888b11141bb83ac9ecb11147b24fbb8e0e089c2f84fb9827a0f7c7da4fb78c660fac2f84faf807e3eba7dac03f040601ba7d9c1f906093ec6111861107de17c27d7c1e300520ec27d6c4c1097a1a927d5c3cf0876121a7d4c65d09113e9e02083d300dd3e9674286451cf93e8e13082d69f433e7c04e861104e13e7e016809a8f63221c3d84f9d83fe00fc0d381e29f370034000805107421d8c3ffc8850ffd3e663b088890e253e5e37c87e30fd61d843ae8889107a13a427586750b8a1c4a7cac3190d0613b27c9c0d9013910260dd8341081120361ee806e8f831f0438988890ec21f8c43c83130b9e1a123e0c5c30b8e1a14189875b90fa220c3f34409870e1abc046856b0b02213c3ad87c1101a092c2e884089f23018c2714f8f912e1f8a7c6cf770e613dee7bd8536890b1d6444c447f88fe019c2424f8b88a20f8c203424b8c0a092a7c4c6fb06be189410d87351f0f3ddc18b4f85899614da7c1c32b065a1a3c2ee872a9f031e54440877c9eff1bec31183e70e5e19ec2734f7d87ae1baa7bdc49910853de637d87330e6a19c42e0870c9eef22643f2c88d0fc9092e046824a9eeb0b741894f7388a214da7b8c6fb106a20dc3b087591112226438585c10e5d3dbe2e98899111a219a7b6c2e103c53dae37e8f69891e139a7b3c371079a0e4a24cc8971129125e27e8497093200aa7b2c37707693d8e1f1839f08613d86031806905ad) (ReplayFast.packedGroup 6 0x18a42cc469b906a225c42185368bdb1b2426c86ea89c3215c4418816823b0474016802f118a16cc2cf908b0e0a1c0c37b85ed0bc21c1c270844f0cc209cc34d846d0e261d9c3bc88d28ecf17ec38287791192406446647138ad625044a588fd128e234449882170d7218742ff83e7106e223440a8855113210cc2c48737014a0a240e682ab11b51a6e2d9856b0e0a1c0c37b87070ece17f434d8941129623f44a388d107ca085c30e85d310d221dc41d8f6912751a6e2fe859f0ad61c1438186f70e0e1aa434d87128ef300b401787788f5b21dc4284779991e318c11f8bd68ecf24a449288f9124e231c35c861d067a0b4a270c11d005a00c42f5842509c11c4e47d88cb124624f449c8935067a085c30e83e520411a6e35485fb005a00bc018856b0dee0e1c2be8bc918ae213c441888f0e26090c17788c089c300b401888ff1a02339c2018bd689af2b2450a835f155d119e440876700a10e4640f819b0fe21eb21a7c46720ea014208ec4e10d121a4484888c50b7a178408e866b21160e4446c8c6b0b6618fc6808c4909ae1ba434d806f09ba04dc4178cf30776303c01a8ca3025a340406585e10cd60d3c11b82c70ef200a40d183931256318c0fa82eb00a241f40de492b99ce303c6518d010bd63f2c12e8c7b17ae109417b8403156d23ce4278883111d0d3e383834e905f032c38383b100520dc467383c10ef20b1c1a7c34f10b2332a3bccc0f006a328c09681e118f60bdc0f78fd08d37328c0968d01019603640698bd717e601cc01980ab0ef222143d290890339135e68086890d2231ac62480cb0dde34241e3812f0a6a119c40e881b11022214417877909ae1354252869b07620dc424f8ce68d3733cc01c84a9181e04d403780d901a62f5c5f98073015513863448691212223142de85e1023a19ac845839111b231ac2d9863f085a340462480cb09c21bbc68483c7025e14d434d83b311e633cc069803900de04d44958c0e8d37340468483c7085a1a6c34884a509aa20bc440881d08d2344c47984c701a63e4e09a806e9a270ffc1d78fcd0046339c2018f9317ad138627084dd00de034c25a88f289c310b43828703076623cc069806f09c214c266bc19d20da1352635cf8d11da1bba495c0e70952135408888ef90561e46442879091db04e468948d98bc217ec2f5803b0082113446c86e911da23cc477487b911a21ec34248f39a0233cc2178bf291df1a6c01e80410d22131c4958d09095233ca476c03d181d23662f5803b0bc20104226803d0e0a1c0c46c8c0f11da0bdc65148ed807e31ea46cc8ef11da4064479447d885e12a4495411d918a424423e811c90b321644f9833913d5216619e834314c90476348868910b21bbc33085b30b7a18fc6478d0911b201bc08e8139026a312460780c9006a335c13d8c6b03c63f2c0148c63072607cc67383c320c701443b388810f9a0afa7e1c19b1a1f343c3ca4cd78e061c1c0f2836b18f6335c670c2fb0502285246ccd09191e1a6c34885ed0bc200f401d803f0082303c5f98c7b055633cc263828309522362658c94d0206286e4168787910e1e1a23ec47d143525361e184d69293424c3b2491f8f52067a42cc6610b6616f431f86e910b2014c05c80db08fa03542399083123e12d4679491f8072328c6478bd717e607e4039891f04f60a0c0f28c7a923f0afc05487818fa221043c048598dd219842de85470e0a421423688590bc200ec2f6803f055600f46518c8f181e2fcc63d82f70506235246ec0e702212166382870300de13742984391918a16cc2de859f2116424438287030dee1a442f685e10d12216433583910dde247c46e8949143601bc26e90631299286e23c894d8e0a42123b8cfc30ee1252627088f188fa01ba46ec56b007600fc4a689490556187435c88dd11e2074c83d85888723247c1c849339436419c52a491f8e061c1c49f8b7a8fab220c3ea4391918a1ba42f088590cd616cc2de908b2122426484e891f00aa04d44998c6b03c600a4658870508e211b41c8850719c132c64998c6b03c600a45b9869b0d220ebc2638b4f0e0e0d3c57b8a09166629f41cf8335196142762f088590cd611cc06a847d00a6231437485b30b7a424466b85ed0bc224cc15581e300520ebc38287030d361a440c684c70a61426646288590b6616f484c830c923f247c037509b8d6221f6441887d0d0942662f6870700aa24cc63581e3034e0d4413850978f4a42364428778a103066c836c82f1a1f22043d44c6b8bda1784155818f055124ce381870718d5216646285b30b7a167c84590910e061a4438386890cc2343c37790811266018c09a893f10b20b1c635c36b19ad2166383893f059e21645b9493f98d62bda42cccd7053615ac37b869b0d2217ac2f0893f20da21645a7493f8d72187449f84c6a0f73fc439b506d8d721874226893f87321cdc7f8858690b31ae430e8737113a21dc42c900d166524ce2de85b30d221a2437790810cc2167c2b586f70d3617ac2f0907b059241b40378fa706b20a6c01e8949098e113430e86b9126624fa83dc5bd0b6642043838af7123e42345b98ac706be41ea84ad0510fd142063818b7a9a1f343c840506786b62b8a499c73720ce24ca849c8870ee133865a18b21070e3382846c06f059228ca7c6c13b1a2703740374c6b86ba2b1a50dc35d06be)) (q (ReplayFast.packedGroup 6 0x1baa857ce7d1cee10bc6cc480190021fdc1c550ad840a077a855c1af03bd42a680984e6a14f0d1438650a587121fc402850a387a20f4c37550a1845a0ac284fd01d0d0942761c387fca1331ad47f183df0ddd424610885bea1173d84844c20d0619421615682af0456078a841c7d10ec941f60f88466a0f708b419448fb837623ea7e9c5fd1fa51ff63fe8f6aa0eb22648098f6a91bb404c3ac88dca0db1d4c3bd5067822641863c88756a0bb1834391504f8afa412e251882710a54126300870aa07f18342818722a06b3f6c387503388a2221a812c6011fee40867ed870aa01f206441d500d8c1a1c927fec75d0a6d3fde2488ff587ca139a7f9c1f91fa13f9e10381ca9fc71ad43764fe1841e16fa7efc0ff15a13f5e1f384e68ffb128c3fe88389fab1d943e882c09fa70e1c2be4fcd84360c6a7e0c48d102f205c41484ac9f7b08544314faf86e20ec27d1c7510ead3dae1f28f6a91f71ac447d4ca38072328a277c6ff09dd3e861f1903e9f2b189c7f14f638df63f5a5e4c6fd1fbd1f0637c87c092570b145e442d38df20b4a476c3e51f2920f637f883c91bb1be482e41c5805e0712465c02d1f41225e35f900c911b17d47fe48878c3e3d8a2c4c56d0b111cde37d87368ecf1c1c3b3485782c6215a442c6ff1195220e01a88dc91030834476487f8df6223243cc6c9125521de37e904a90eb04d4186486f8c1e3fca436c35b1fc121ae37d903290bf12c47e0484b81b23e8a18bc6ff062d15f62b5857c8b0f15b42c34113806a044a088c0350221045601a8114821f00d408740a9806602a2056c033015902ae01980aa815f00cc05741d7806e075a0ecc03703b1075601b81d483b700dc0ed43a380720e8a1d2c03907490e8601c83a0874f00e41d347338df61cca3b6c8970ed91d5643787548ff321bc3fc47bd90de1ef23d9c86f0f651dd643787748f9f21bc3e7477f90de1dfa402c86f1009200e440885e8f7722043dd479591021e523c4c8810f111fce44088028fb31fcc3ec47a38fe61e8a413c84b104d2046425881090c721dc7f3482390ee21d23fec88310451fc63f887fc90c31fc443148338fe220ca40fc7f1103d201e3f888069083210443047d190821f423dac8410f691d4e44387528fef221c3fb479f910e1e7a3a8c8850ea11ede44287b68d0b21fc342476d90f21a122e9c86d0ba51dae43585d280a31db402847658ed601423b1c76500a11d5e3b18050802b1d5c00a47558eaa00523a9c75300293e1e1af86250df6051410d8f868fdb1fb43f988a11ccd3e6637d903486271bfc189431b8dfe0c6a18ac6ff06290c6637f83188e171be438547118df21c42275c6fd09d5139e37e84e689d31bf427444ed8dfa13b22bfc56b0afd16062b58580881318142044a538082294a239c60b08e5236e38188da8c571c0c31546f78ae61bda492c60912490476380811c9eeb088c8304f6d807e3fda14cc20105313da60ff8fd29ecf00fc7ea409b81b2026a7b2c0411f993b2e113900e9c0f18ec7fa47298e021ca2696c623201134ae0208f64888b01042224d13840a3eba0efc03f03bd078601f81e083c700fc0f141e7807e079a1d8c04107610ed602083b4875f01041d743ad80820eb21d9c04107651cfe381873e83cb00fc0f24d09807e3db2198c707066113f638284fc8e4f1c0439340a1805a028204ec02d013906ce2bb81b286fb15d41be40b7807602da2cec5730b39046e01e811a813f00b404f40a3805a028a2cdc5730b3516662b985988b2f15cc2cb41c3805e070a0e5c02f0395071e01781c6839300bc0e4438f80620e3a1cac03107290e4e0188392872f00c41cb43298e0e0ca2195c70706550cb6383832c865f1c1c197472b8e021caa392c7010e491c8e3808722803b00bc00e4d01807e4092679c0311f79339e0188f669963090411e8d428ea31d4400a4ca3819a0eec1a74c7b9d9619147644c6396ee28cc15a8a0886f30ec42ba83790d492f5e35280f917ad315e2f4823304621a94624c493092a00aa607ce631e4214d47924bd78bd22f5a42ac12b10a92f5e2f380892015162630e85889793088c06a80db05563e741394a5386ee0eba4a5c68b0d261baa4a4c03b007e0aaa123c5ff0376091a4a3c6c90c5a15cc2d9904e8e6f188435c8736928315dc2f481c704e524f61f18451086511ce16684729277386c0ac8d528deb189430e8a528de71bcc34386f4927335940b08e64926b04ec0d0493182ae0584696492b89ba131a494c6eb20de1bb200ec057003a071a493c1710acd2496316846d0cd511ce31684730cd520de3f687f3106d1f8e37c87e2924715b431086c11245222e824888a9247074c2c448fd82523f4247dc56b109a1f4c2bf82f10b3e0c0437648f98d5217ec386c6f90e1923262b988c891b71b1431548d98566199a3e1c8770f85234e74f82eb1df523461f38f6a919b0574608470f8df21c3a465c21b1ee923262d986c70ded231e12885f0918b223c0e682b30515230669e815d1c1d11c631684710cd5223e2d986290ccd223624884e8903321dc40c486990ae34cc0ae8e0690af055c0b08d2a8fc73e643f14855893e32c2428c2e50d49213e37f821b06b60c4a41bc8a1205920d63e287e88eb71d6c342482f83d631da3bcc94900a11d9e149829b06611c4e0288949012918ae315873e8def) (ReplayFast.packedGroup 6 0x164e01c8dbb0986165401b8d9f007236ec6898dc711d2370c343806b00da046c012859303c51a1e4748dc3007236ec01b8d9f1a26371c34391fb02351a1e2ca80391b76009c01283b10b2700e46dd80371b3e164c3438ce723de36dc6cd849f0af224da474c0391b7600dc6cf8d131b8e165467386e11b6e36a47e58d9b05d615e44744595806e367c01c8dbb17e62fc48fa813709760f4408d802701e216541d851f5a3ea00e42618dbaa3eb00dc6cf80391b7647d48fc51fd8f5206728fcc0371b3e00e46dd8d1323f247ee09a86f2a3f3046c68980250de647de10181e2a3eb16442ca86eaa3e703647cf51f18402083c2cd51ef838e3f2c1058598a3db0b841188328a15b16748568596946f117422b8a369c2338440ae8d3ea3d7184413b51e981b2038421246d38da61b743524b0f81be2c3a8f3c0d7084d479606e89348afb0e1c2be51e38d7a399a0e5c20903954726464888f23be08048e451e18d6a44428efc6290b6619928eec187065d431e35d8491218d225e80e889f1a5919be85c872e8cdb12448ed44f98cde175433644f18ada225a24bc6a309e213e424b8330a3b71c2c7ed8fd6a3b30b6c361876ca33307dc8cc51d78d6a1d0481f51d59122208c323491f88ce247a8e9c3e3086147462cf8646a39f01ec1964fb78ae63eda8e6c499208d472e06282bb011e424c3e551c981c20b3a8e3c7ad107515f62be840510a720444294f7d872e0f647be51c58416072a8e1c3d9072d1d2e3a590b0a3830e7c696889d237f206421851bd9fae46ee80e88930e2146e630b85f708ba191a8dbc6950de146d635683390e194006800872ea367400432350ab8d561c2a2dcc5b92156167236ac6df0daa1a928d8c28903a903ce05e819881e303cc07886a4a35f0fac31d91848f07201c3c151ada34a1d5a873c5d50bc61092215d0e70b7d108e21585db0845107e20f84110be10e46065839108c546ae1708231065d46a63f0878ca34f16140eb51a58f22043a8d1c0c70ead46862ee85ef084d467e0b08102a33b03a40ab81028f37201c3cd519b80c6027215ec7650fa20af28ccc037034a460c0eb87b70f5e1d5c2d581be8eef0e243f88776a2cb01cc8b280a8a32f01b4035830ca32b03842445193883212228c8c0db090d445e0349116a31f043c00781d4a31b04e40d0518b87a60eca8c4c0670341461e2ea85e3084d461630890f8a307169c2d0907ea3031e44441517f80da0194243517d81ba0b5403481a09f47035c49a46498bea1922146c3bf08cd087603682d484330f24322828b051a086410e80c11f4545ee206841b0be145e60fa8035024641028bbc6c70d4903d607a807b064a05523c4c7890ef945d607a86a4a2e7039c08151718356071a8b7c1ff03bd45b6080916b8012023a8b4c4bb0235459e25284e2a2cb4574049516380f602728b0c7b70f5d076617b81a503b1457e03980ab01224576849877aa2b704048908110a2b3088c0e147a181da052c08887950f41455e25a83aca2ab1bfc8aa873190c61fa444e8730a2ab19e43408f779cce3ddc1895153840e071a324c6490e15454610481c2a29f04848a180ed0efa1e54088514d94fa282419a8af6a29702d41b5475b8eb622128a4c67d0625451e076810ea28b02fc05e8e4ea28701dc0555141819603046c8513f878e33f289ec765108216c289dc491091a2e62775ce511dd614d47724faf879a3eba89cc1a5037944de12e81c2a26b0bbc62c8c5b185a315429a816310a944ce1778c5ea2630cec4b549f393e60cd419b895093e727cc1a0898ca25f0d144a8512d963e1144598512b8f8e438a894c2270659449e347832ea24b1f1c388512381ae028a890c7870f25447e06780a2910f1894733481385b61b02404c451208a221c4098808a23b07dc820511b8bfa43da88cc7750f15445e03182d4a22b410441884d2a2271ad437551118c1e0d2c392510f8d761cca886c6010e21442e44f88930e6a1ccc2e091098ce21c2a883c60f0e4942fe26490be9ec71af456246338c4a3d8a1d5c6330d9a0eac2cb510583761ac42bf51038e66172c33e831aa2030ce44424aff9f322bfa87fc6ab0e1d43f61118274a1f7088c15650f9844617c287bc3870b0143d61f38627086943ce19286a4a1e30fcc2f850ef8f9a1f7418550ed8e161f1c399473786c21cda62bcc57065d43ae2e684e6a1d301e401550e78d8e1672548c6ad0d562a42528c62514a120f60a2883ca14f1ab48534a3d8c4a28f27b8c6ad1ee22122872c6bd11b91b062b686c110f93ef63138fbca1c70d14356870e8b87170c38547ef8fde1e2408050e18eda222286fd04303314376233877ca1b717bc13a4b958922123c5ca50d99f2e0c52587c0d708492aae86c8aab066e2c3a86cc345067e299a86bc20303c909a613485f0a1ab1e1c3b150d385ba0c62868c63b0be1433e1138328a19b22643ac870aa19717ec354870aa19301f47cf48dd891e2372863cf7109ce17142e4870b0f8e1cba860c6b310f9237635588dd1ee2139c44c90c0a18b2114421875909321c2c2e0872ea187126427390c18b921cba85fc59f0dd542f601082e4a177407427450b98f8e1c3285bc6350b2d42d60d581c2a1670dc41d648258bfa132c357848d070e128c202880f104942c6282905c8b6f18c436583d107be165a26fc4df0b6e))) (q (q (ReplayFast.packedGroup 6 0x14cc1a586930d16183c91987232162140437580eb188d03ee330909081d7341c0938575072a367c11b80eb01f631545dd849f129a030c4168161212645ac42a438182ae06de074885481f73f74075c0fb1b3e15d41ca916319ca127c0758b3915d2265c0a28c1281f7177c2b980672436488484840eb824e0f0c24f894d244e03ac5898905167a20c40dc81b701f60e048208755017201c404e40eb893e271c459896f1356270c2bd81b901d53f762ba8395230615d41ca922b138e22cc4b789ab138606e42fe8ce501d70f9409383c3129a215441880e901d6410427680c301963f72919c749003148c667c922f8c8a321a916c0190e92183c34580190a8a1c8a915c16117a948a64c98997070e267a913ca6f14ee0e1c5355225a11a02a290cd1a50f493f5600c874900321a2c30787230d261a2c29f86ee9f130f5490e4d9f8aee480248ac43d075d24362bc8c3a91ff302c63b8c9f05ee25f247ac1210221238605b836b032120860648fd48fcf1a4c34f85730aea131c360c43b075d168e2b9857703c515a662180fd99f214d468140198c1e47ec2d1871d1b3e3e2447a92190c1e168c38e8d9f1f120d2c90e80fd005a22a448a80190a0623fc481838719c903f607e89970c1e17a447a919323f6168c38e8d9f0d161a4c7c4921d121a1bbc07e8569041e09cc2de89a311c201a44b5899f0d620d2c4c682dd0dfe22b42b989a10666488c2718993207e025c4cd900b091e20844be86c10fce20e418c8bfd8ba213b2410c69f0d42050408c80f88ad325ac4cf86b10696263416e86ff115a15cc4d084c9243a179c2b4868b0c1e16fc03784dd132e266435f848d10fa1db441c882109460e1c4c9903f133623444ca846d124a098421240fd8c1e47ec2d1871d1b3e3e2447a921d121a03f46238bfd14dd464e2bb8c198416071a5fec57302c2055c5fe8c190b7e082c827cc6105d6328260cc5df0aee16f433581c704c231841758bc097fb15dc47085bd0cc2071c4a08419013a01ec60c82eb182523862f485730b7e3f848c9820b04e503f634585a30e3a1a4c30791fb1b3e3e2447a921d121a1bbc264859f01fe29dc35780fd09ba29c424688e114d617f41c3904e91c315cc53c86bf0696299437f85690d1640fc539814509d220e443e82df14b103f607f8a7711c603f434586930dde17a403784e303d216f4105820f14f609cc8c9922314d6025c8058ce5070a311c3b2c4a511c2065c3b2904102321f843cb830b11062ff2911c45d070e336a486c90d2337238c45680ff120d243610886e900de243463d8996a307127c6724c7b99ca127c6834917893e3102486cc4702c2055c90a8bd51856106403d919a91eb183c2d1871d1b3e3e248fd86930bbe17a42b9868b046e1bb4375922300da015c02f81e904060834104920f243a48148c98c4718c233946888579122e2dac5b4899f032a065c8c181a518f6319200cc8f50032005c0aa890d028a30440b08bb6a447168c38e921f8d261a2c4944d9f8b461c74307805b1b3e487c6235221859a19aa90fc5a30e3a019c90e8ce523f6168c38e857700ca071c307921b18c2016c6cf9215243e25ac4cf82eb0af232843748d10a43f168c38e815702c230ac5ea84f30132142290ec5750725486e02d806501b603844a05219a11e0f7c90a484190821d9290bc5730aea12d41d8520785060af27c4cf89240d229e849808e9147228c453806ea42b341c67f8535188d484e209921187aa0e3a907c2cb0422199a2d1c68b0c1e1c8c3a385a2a3eb317c1758c9e9f13016c02e81a08b47168c016805b00ba068490788a88b471a2c30787230e8247ec1a585a2939315cc4e589c90b42271a48ec57312ee25d42d08972923347d44b7483787aa036c20a84888b4747bc2b985a314fe2dbc4d38b7516f21684685920f0dca099c2d3cc9d05d631722d1d1ef0ae6168c4d089a3106e267a2d1d1ef0ae6169c5b8891d16d6246468585a30b4a3e228d9c7e506293e2611b8c43032a065c7ea8c8704c2483248cc91d23de08dc371920f04ce09846218d0318ba321c0ca81970a6a07cc7ea8cf9076e0f0c06d8489082a337a2d3d1ef0ae6169c5788af3106f17cc2d08d0b0dc6185c6218d030a6a46cc82345a7a3de177c2f485a70dca1b8c6db85ab241e099c1308c5d190e310c6818c9d0a6a33e406d83dd090e01bc220820517da0aac63a828305d6283a2d5c57300b2015c2df45a79a16483c1998573046e09842d5891714ee2da42d385a91886321c0ca819708ce1f3415d835f106e22122d5c5a10b5616b46219211028215cc48c8195032e119c3e68f890576321a908c5e70d3e15cc27e8b57028a309a8f7d1ef0d261a2c6cf9211034236dc37852119b3e24d2907cc43241b05845e8520b93ae16844ec51efa3de04e402d81a0a413036c8c951fd88ce47f2841d0830575481609e806f041a4812903c6930d1647bc49a86eea40b0824139520381b61202847c6930d160f7484750a38d261a2c85152018412071a8ffc49f151947ee4ce91f994ea03fc59d51f598660bac61651ef9b3e46328b4c2c70ccd328e2178ca29b8708441864dbb80f6402a6dbc5731b5301ac03485be9b3f019406e80d71281366e03281a097e720fc8298314926f0f7433088e981c2121a2c9c0350b26361a343c5d50bba0ab22cac13722d1) (ReplayFast.packedGroup 6 0x48492752a7879e10f41d64a1ba08220c426a44d38206286c26952a58d8e165a951c1390619437686e9142a457036c91540f18db61b4407852a182ae066a94fc3d1027612d42a584e2a53b057403a80c70ef249fa94dc28d0efa450a8cfc2eb061509e6175896e84df09bc2ee8278870701cc0b0804b21261e1c0488383233d4a663cd83a4a52f04ec89a52958b06078a949c59103c54a46279850aa51f057493e528d81ae4a2e20e809ca43348640cc528982023f167e28198a50f035c7cf528586e20f341c75283882a1202940c3d709c549fe0638403012149f603a8090a4f70eec1d04fc382423f0c0885279842201ba93bc12303fa043c18492278fc21e6247fc11f11fe489a93ac203061949ce03980bb0155236e3a188daa4e301e4067809ca4df082c7d3526180f6232a146c0390519497e0d582e4802f005c00d806ea2db424c8b64107a352041a927c03521bd0dce1b9838ea2af0f6c21d9156a48700240485233883a0e3a911c03906de42927d4c3dd0ab23ea28cec1272339488603e807f0be136ee1ed81371b75482e1ec8392a3ff0a2405441c583fe07124f0c42f0155263e4c78973067227828fec36f0b0a0e8a8f7c60b2441453e0678f9ea26b00b406b806e9f2310e422185f098e70f6c2af848898d30a4c14f85f0982b12a4088424d81d20bac0804245848a171c1264b9b80ce01941c98029038d270e0928035079644724b8c0671f2123fe8908102914703248fe480d83361d967e281028e130f3422590b288c30384406434980ee02a200cc60f0032228c00f83490bd215dc927809d00ca0364921434991460394230860f0d16006439287470e921cac3848c1506921b943738d9f0ec91fbe2548c0a8ecb17a413b841d08321d9490581930ae649cc639913524591d960c9897124e649bc89a80ff18a648b42bc8b9a869303bc00f85e90fde15cc2bb8237249e107420c87651926270c1a486e311fe25c60b18cab197248b48ff48ff992649844b84349992608dc6348163123a0d2464f47658d161a4c2bb825d038e3f2c8c9806d00d207a437891ef09c623fc093914f0eca29d28a7c16301fe330c6408cb50c8a2d0260ac6930d3e17a435085770d1603e460a82711b3e071c8c9806d00d21bc46ddc4b909c5325e1068874982b486c927841d246625aa47fc57311fe267c92f89a29147183c00c868b0e561c943a38461182a140c45185e90fde493c00e80972015228e2f487ef0bbe09c413b80d9083a025c805805900ae00fc02a926705aa228c1b181549147036490d9233114530562ba839508c2183c34580190e4a1d1c3a485e90fde1a4c8a79223182a49d46cf924f0de236ec90d80eb24e2325c1748caea4eb17a43f782771b76486c9389273139249bc4cf8387132549be65582ef18a9488e2f487ef0ae61b948c9924f04e2324c6dd8fe124360f744b6897712e225bc9118972982b1a4c2bb868b182a367c0e386f100da01a429184e2a4db02048054c158bd215cc2bb823704e209dc4e18c14a4bf16844d04c1581b2027403c916324de486c64986e7041a21d49398c1508fe497a60ac573085a49b460a5273a266330a937c0d922c649ba938c91d12da25bc4b9838719c549be90d896aa41724747ea8970a29f183c34580190e4a1d24284872a98e7482c4ea4c15982a2fec5ef8c73095202f48a7526d8b0a2682935cc250a6a308a934cc9312d536ee7ee8dbaa4cf00ec02982b105a94996577926386ba2b02930d22d069248de64c8535193548ce12e85730aee324c10686e503c648ca649d237189e0bbc649523384ba08dc345869324be48cc035806d07b60c34378525fa46e064c63482ef1826313c07486e72269493605e8beaa3df0edc9198c4a88c3183c34580190e4a1d1c3a484610bd21fbc8f744618c1e1a2c00c85e90e5615d4926827708c2460c61d4461a49a30b400c860f0d161c942f487ef0e921d1c138827701b211846228579186e0bbc53b4461985a30dc2b986e51fc21b8c6db820f1f4e30cc1db83dd188230f417381f5187e04c401c830b14f629d43ef846120814936926919318894936926825d1862006461b860f0d161c943a3872b0aee367c61981c700da0ba49198a7b24bb191461f524d8032183c2f4924ca4b7127c4e452598256310292bc2e90252040292ac11f244f039c0874349a46e0d2407288e32015312e9138ce3078233f2417cc4b105e317a83fc2ef227131a66618c53195631a465a8c4b244e049c2bc8037034a032c83f5253a0821e2c08152518f4e0662927c5e904ee49369228274a30346043ab47ef805e00b413b4349824e48dc3f78348a48f17a4923524b8186492603a808ea48f15dc92152458aee454a921c1c704e146260359188a483033405f8beaa47f0444603523d87ae0e4a91dc575230548e60bd82b0a46f0ba41758c52a46b035c0d052338ab24822916ccb50a6a32e2915c4190139312e0fb81f11895489e1e483c519b5486e0b181571839485e2ba8394a40f030c0658bcca2db1e1c8b65183883a0e528b5c16302c22f127eec01b00a602727eaccfd0a6a3412735c03700662f7a632c079016d270e73581e293571914903482d905a32240f68c76905b07ec0f88c6481d70f4490b4019803203ac2a480eb00321a2c307853f0e4515ee61d8157184103ae9168fd50032)) (q (ReplayFast.packedGroup 6 0x4f063118e669f1f0b7c1ae92f10e1a3e3c9e053c784460aaa9e2c61723c54f0e127825f0be1128e2b5838709454f0697888f09f1f22242e58f8f1fc94efe31d90f8a77717549dd53bd8bea1c2a9ddd18708520f542434b8f8c2e188c5c753b9807a00ec0c853b7842e478a9dac2a91f3a09c29d9c33f0f81433630b90cc97fb2ff418d53b18dfe085c995c3e326554ebe3118e671132404c46842f985f221f29d6c87f2757121480453a98c2e40229d3d2d502a943ae37e872f113643ac44c53358676085c2fc9334a71718349c54f7786be189410d8f76a74b189439753a39072139a9a6c3e726994e866878114a73f179413a539d889e10ca9cdc60b04e54e66311872e8b1718742c553979126438a9cac21b06314e4e19f870e950f17cc4314a85950a2a8c2298a86a1ef4ba498f866a93ab26b41c389d49aef35d438e8d76909b17f442690f6a72340747b5538f81ae46329c6c15311d94e2e281872aa1d721f480990eaa71318b4236866893b7276c86589d4a70f12147eb53858c5e40e29c1cf25093e3c6a9c0c0730176024a8e7c62f239d0876033821ca6ff1c0c31c8fb0a6fb3a0c0b08d7aa6f7408446844ef828a13ba9aec7e526b94d7e9af8330a6f30c9c2f8537787d610929bac3d5072d4dce39d8190a6e34b549a04d2782ce349a9b7c3a921594db61a590cea6d70d9483d53698c62165a87cc60f003243e29b3c3d7072d1a6e228869b1ed54276247909ca6cb014c0155363901e10129b0c56d0c3e0f9c43147c185be1aac3e0535f844e0d5a99ad33506314d762e7868106251f0624687c0a6b70d5c19651b78af20e2a346c68d236d4d661e48466a6ab4d54732535782ba34e29aac3211cbd4d4e0a9832ca6a308b41b1832ca69f1a3c34b86f0a69b189c43147c18d861f0299bc145266d4d2e01f80410b394d262f782728f7b07543de879690a3009c0148850a68f114c9634827a0a213c2342c49f1cfd128e25188270d094d1603d8154a6870e4c2115323828a4c8a9a0c0f702a94cfe97a93229c3f055c70f533d9ed209c299dc6310d96166299cc3d7071d4cde2479326970717dc2f98b82a66b1a044315333811a1814124533180d2018c167532f81b2027a996cd5f02c2397a995c60510c54ca60b38e5ea64f0f9c27648958c322252992c365045a0cb2991c48f07ca13b2990d08d25d521363b6884ca63f0364051531d8baa178c210531b80a2207c23153199ca2055c70c4841879221021d4c041075200aa98bc0db25814c5610782d6a62718d40ee81b3238a1662988c37b0d494c3e07082d686f70dec24d530d8d460c9427e530b8846109c0189010a6130b1c70348ed845a0d8c19845d387ca174c4319053107623b2854d009092242a444c5307a03a13aa982c07b01414c0e305866a8faf0bf414587c50fad15fe2fd86a90afd4c061f78ffea5ff089c13852fd842a091a97dc5fd0ad606ec10a834110ca1efc12552df8c5e088c163860b05523f2c13848c5918a23228e7c2230c1617c28a9c3d3075942e630891eb22a609d203ec0a100fa473a478d0b91ccd11ee23d88f0a20346d4826910098af1c1c62b50cd8bea43321c1c12707052036093880c89a704ac26952238772488a933c05724cd491e2eb92468b731a5c2dc437980820de27d0c5f71f412f261f28bc8a3c71af48f152a987964b7a7e1c0ed1f854a8609092a081e704b407951c18c4647023fec48f0ff94276357909c9283175c4a0424d82520932907c0c12551278606089e0a3fb0f148fe4c15824a305283fc1eb20fd469e305920ea2bf02ec8af513183e2469a897c33522610d0e1a1912e89bf1b1c26f52ef81b24bba95ec3f1257936ee2a38dbaa5270f641c7524b840a4a4a919c3d7246544e60f59138a44b056492544f18c3e13c289bc207226d45160609144a28303348a045898d721622441c11f110521be113886e90db1bfc436485f86ea217a425c20d10951f2605f82bf244a1f22858c7492161453e03c914e8b2700cc2c94c65819e3192859c3d724390f361e690b2823b176408e4f69834e3da27b2c3cd1ec9478e1ae87ed1fc9433686691e2a5f3051427552f78e8e478297ad05906314bce2428e66a5e317042e38f76a0cb083483252ef840e097416b52ed840e070a975c3c7019a1d5a974c0db01454b9e1e7843b07654b96366859aa5c701b403581df004a046a970c035024a119a0dfc1f10af206940df47f3885e03043b9876f0fe642341d0800d01594b7e0fe813108cd4b7606c92c0a5b7036c20c9162a5b31f3c3d552d781be24d2230c20f08c14b5604380850be14b4e06f8488a2af0dc48ab516f834e45ba968c37124254b3e22092cd81aa1202965c62d07d618242f852c98c720da439f52c787c61012801d0030c9542c635a90b0a1c3429c16d90e08d2b1a3434a86ee855f0f3c1d742a7855e179415352c591421cd295dd2bb0841160644887ad0b014b0e19b8314a58301ec7cf52bf8bea46d295ec0970452022295dc6111f3e108a95cc17109f945d624c8d2c91ff039c47f5173823e45ca766c2eb1d99210642085ae81ef03dc8ba52b580e64ad295bc5650341366e0348d9aa56b02ec048425784ae17c2009c013037d49ee1b7927aa5670f1482052b1834a0752957d17b01394ab61e09040a5570f4403752a980ee2782927c1590196) (ReplayFast.packedGroup 6 0x3112a5cc3ff072931e663c8d10a96f01ac90e45818bf61aa42c090caa96b0f141e58cdca96715cc2bb91f6a96315e424f8c5aa95f2f1c24f8bce98f331e42c28cf0a95b528447654ab8e3a0d5aa54c3811851529e106930ea94b3444672857918c1528e4868c44a94305340a8900aa8832be4a208b7aa93f0e04615549d8bd21a848ee836a81f715cc1ee80faa93715cc8cb9090a9332be41ad8ac8a92f037c8c64c6b8dca084434985730d1642446359492919b058446654958aee4bb2a49c5df0bae19a4372866aa9232f1465584031969523e5dc8c31047e30b29b2c5770aea016c9b24c17850630ba0f0c20503c1304e6098c17047e2edaa46c1f503f23132a45c6930d161bc432e86eea91310541c754878ae615d425d83b0921b24346165485a45a30da215c20b125e0f7c215522fa45e342aa41cc61191a08fc5ea54818d261a7c35086990d1605d40b78bd6a8ff15cca3ec06700ca16faa22c5730aea5112a3dca35056a282aa3cc645191951de2bb825b25d948c69188d0aa4bb311492e8c30a8eb158c49a547398ba15e466f54718bce175c2ba83d528df109c1ca477998762f1c61080c3024e1de2936c0ef24d951b634985730d160814a35c6ef28d30f7c2df4e9d85d20bac74e546787b6121a937c62f24dd51964d39405a80a2d12a31c5dd0bca199aa30c0c3024e05840cc545f87ca0f9c588506987b641a2a2ec5f520314f8e51482b513fd4d7e9af832aa0c30f1483045bd8b7616f40374675a7c6404c3ac8ff50cea4122433c62d008200ec1f58866a3830f8c8e0545b9ae60574718505d8d6a4172a2cc3e72151515e2d992a4a73b0d148a9526f8c160b1c7ba866b014a4e72497c02f24dd24b6497892d0055515683680aaa8a70d4413b49039206241c03752c3813a028c3059220a55701049554f238c1e1caa251c6af09453c6616e92c28c433c6424f8f228517188414551278c1e0d2c11391270e5547368e68888a8a30f9c479900f08692ff60b08d5889db1ab4812431b892213b45fe831b11324f22993c491264d24ae4958480a89f0f3c1d84fed8d7e3fb2860c48f2181434e0a290d2950f15ac543501f8ad617ec80f88f88fc71f8c18c4fa981b63ea29ccd3991111454e2fa870c906b0cf430182170fd6224c0a2870d0cee0c622ccc59d0b320ddc8a9428b86b6213c0e988350515513610581c284630b841188330a897488404d4fed8c3e3fb2337c6b90cdd429e30090a69f9b01ec01547ed8d0619ec1af87ed1f9951261f7849a800b00140de54478a522ce2a22c3d3075d4f4e2b593d290a717f44298fd2a887102c3325441867e269aa1fc6650cce0384240543d8bde1082a1dcedf0af23a42a1bc35f286d50e68178abea86f0d845575399893240ba861d03721851216468848527314f4e2ff8fbc943f188c3128a1ea58f0f8c9e94849828a2122429c853258d50d61138274a867151427e51498e6a1ccc2e59148a7ef086c9a647318df6188c1f18730a00f17cc1c3900727ed50c635d88dca85f1af49c3542d8c2e1cd27c2c4572156222c7c251cb81c2120a2d6c5ad2395401e8039346a857132c776542981d24a2609392889f1f1af47c75427884a14427edcfdb27ed4e163049384a5e74bcc43f4a3f87ce507a30dc6190c3628fa412c45107c62092a12cf6b238e446aa11c3d107614086300867b0ce240847fa4ffb9ff6442c399901d0cf63fd2a10c0dd05ad49e61ee9278a83f188c8544bc98c0a02345e4541d88ae17d429b888b0e15506e22782b30cd5506616d86b310f52ac6010802502a90eae1d58ab0956708040d6829103bd0eae1d58ab2a31f1e543dd918ea82f01cc054541584c24b7227ac6a501ee13d40aa541387fe4a12a08c6b50e45503e1eb80310076034c832540d9dda127c76f50d5825603a486a540b8f160412a04d305263e448c98c540781b20b5aa02c0ff14fd500e32a9220a803182447686a120b64e1281ec46d0c5a40f2868c22d21a14ffe1bb83fc91e712447eb457f8afe23cc86547d18fa20aea9fec51516b91de63bc9224a7d718249f553fb81ce494a9c2c70727094e4e3559392a36f0f148db4fb18e0a3ec2994c16126511fce1dd87f281e7056c07953f98d764f0288dc6af2235162e35c858aa7ef1aac82450f98e0243e27e9c6af1fa52e0e2fa8b82a20b17fc88253f58ac647929f9c1ab2401086630d8218a35b00dc8d650e18d5a43829f8c3e5080d4fbe3048666a7db0cdc53f536987b61202365c6cb26d14fae23b866aa7d306b40f353e7867225aa405c80b0a6d4b1e1c392c6a7cb018c24052c788a24b1a9f1c8450a6d191e30c84570c8d4f868298318909f0b7c427515b81ce456a9efc21b062522562fb889497fb1f948098bfca47305f491c51698c1618bc8b453dd88ae192a9edc45d0bee192a995c62326554f6638285730c6a3ec28e9c45123a54f5e96c8198a1e318b4878445988b210c2961c14525854f4e2b585fd27a54f562f18428a7a71bfc312821b10c52df622b845d16f92a0622e8a80a77f1c049df5075a0ea399a9c3d387278127be9e989ef066e25629e9c335067625da9e8cf8106914f369e689a4a79f0f2c23353cd828a2d6a9e5c2230c5e0b1c15444eda0a622843f5901d0922399c2e484eca1ab43540824ffd913e115c7fe53c98b96399a9e2c2172789)))) (q (q (q (ReplayFast.packedGroup 6 0x464c00e81c91f96099c641806d19c608dc6368bc7018a00dc924877308ce0a34a7a8cd9122a2f5a2b2c0fb192a15dc2b28c3b01be1b041758c55038e464c03492b729991b062b28c3b192e2f1c36080fb192a04a40c28be702de3334a6c87888d8302ec3bc45658aca02f4360456581f63254094856503311f3e2b981e903fa07e46718c830cc20f742df456581f632543d487ab0f9e0afc62a80fb192a491464181f9025215cc2bb8575232607247e581c719c608dc636806d051a0aec66c8283075e10f45f342bf8f521f740b2c12903ea467a07dccdf0aca320c4ba8c3b0192487c09380fb02ca0afc2f485d725b62f1ca71916d1b3e315413982ef19560d5c951c71d19c925d60b280df12e915960b280e10aca487c4ba8c3aa43f03ec0b28161178e325e96d8cde8acb03ec15f87870aee15945e3802d00f644dca0a8c5519560bbc9518c3b024e040407280e7201600f4601456581f6159406180bb18761de60b68be68acb03ec15f90930aca023c03986c1830a2f9a2b2c165046e159207dc2bf2126308407d8bc702ba1de43608c828ef30314a7192488d83521c61080fb178e059415f9093244a08dca718c830acb083407082d70cc6339207dc77902ca487c6cf8c550d8215940f981f7190603ec67146c182ca325c3748ce329ea1b0264bc0db005a3374a5a8c97077a338c09a8cd904223e9a3bcc0370ef1487e0b280db12eb46342ad8cde8acb059461080e9057e1e1c61d857b024e04046cf8c5505de32ac2b28c83041a03ec4258663243d159661d812718420324233877d0aca2f9c1a482830ef352cc6364565805a1a7c35085770aea00ec03c802b031603e20b2c2bf0f621a7c35085770aea336c2b294b318da00dc1bc8165190607b44ba8c3b024e53a4666949705062f9c01d94f70ef200b403c94c700551de6a7b8975296631b40b28c8303da00dc2b28bc729c61de2a7bc165190652cc6368037057e1ec41bc81ed12ea30ec0938cdb0aca53a466694970506060c5f3549799b6525c2b29062a9d307b401b828120c6525ea4b8ce492eb25d40b28c83296631b415f87b106f2424c06b80d1178e2f9ca718073011e05740b88c20a9c715dc11b823f22a231520b2c165290d25d609c81a10e97151466f416592ea2f9c3a58bc700e60afc3d894b318da0de401b856519b6424c093816502c2315495a81eb08ce1ea43be80ab08a2066a3a5c97517ce083415f87b1296631b41bc80370aca177c2f485770d1644dc06c8c5503d6538c130884b282a0b3c610827b056201dc3a58c3b024e119c3be80a88e9704e40d0912306c61d2c1a954e38aee44dc62a820d296631b415f87b10f0e32ac177907f046e47cc03d8c2101d2057c080811f10ea300aa70c0e929c525d615f87870076367c62a92a31876049c4ba802d00f2402c07294e719560bbc0b1810092eb52cc63682bf0f620de46cf8c5503d6159401b92a31876049c23387a9178e058473c437999b615dc06680c1018e320c5f38bc729ce44dca748cab18aa08dc83f42bfa96631b401b82bf1806047c4ba86c10ec60de4a7b8cda86f30afc60180e706f21e4c1ed83cf29c23372a7bc0cd0196320ca43cc3b254708349514379857e300c3c980e70d261a8434c85730d16521c66e87e706f2538660a8cd8a90f0afc6018793027a220c252854709c51b062b98575076e159464b86e919c60efc3608cd8992f0edc34986a10d3215cc3458cdd077a1f9ca7045658aca336a3e5c0bb282d15961e38c4b0dd2337215fd487026a31b415f82812112320a15fcc6d0f96325c64181ed0aca336c0668ce5057e525e32286e519c515966728c6d192e320c0f680370dca338ca7a85650ec6032405f94f68acb049c61d8565292d53e606580c129ef30ec0b98be692eb07c44ba8ce2a9b700dc0f8876292eb1b94672478997ce536ca0b8789020105d6a678c6d0ae605d492281d318aa0bac4ba54f199ca53c418086930d164fd437854f181ba05d413d820f19ca197c16a5487831a33320bac3010d2615cc345924529e20bdc6018175076e53d4a7b8ce31fc21bbc330948719b60eec66c417582ea30ec92294f105e6333462a82eb025207bc01b8a0f05362f9c05e8fcea9ef15cc1db94f529ca338aa7ac3b7296a0efca79d48719b105d6922817529e304a40f78c55034a0bac0ea87b70fb60c12a77c2eb02520c120bac2f705e6300c0ba8ccca9db098416854eb84ce453aa74c07923e5539e03c809aa9cb083c32f85bea9c7049c0804165a8ee5254655823702ca023aa70c37919b1537e0f782f703a9537615894cf0559536ea6d80e71805536e0c080e9184128761ae8a1ca9b315cc2bb827b0512079c63654d796aa06ec4ff53d7825a03249eb82baa9ab02f40648be0a8db1a4c345946d0dd9534e0ab90dea62b327c1798c768c93197c98a46158c2a1922a68c5e70bae47a421280170135533e2b98577295b08040f1506ba95a00fc2ef85e906c641aca56c6a129595336349868b0dd9532e2f486a129930cc41a854c7831203e298ad47f26293f2609d85571f9153162b98577298708140f154c18f4a0662605cbfb18161614602457f8b4215fa812c6a9204951eea3d8b78a97f04e41868065231952eea5d8c3ca27f44fc1e583c919e944fe89f8d04a42715d490954bd82723f22a5dcc2f0b0a) (ReplayFast.packedGroup 6 0x15cc4e88975139d256660487dd1f851de60018ce708fa15ec040877902ae309a3bcc69f0d261004263877912b125d62d28a1a92b333e42ef85d702c632f4a0a8669245e2d32467d2d90575206e06480c3177d1fbe01c803718dd1de63ee8cec872304b464d438f819649321bcc42f07210d3e68287ef19dd0206001837901020d3c2ae8778869f0e3ca5b834e871f15d4033838e88fb11f4001434f8aa20682040c379069e000c2ba8bdb24160202389c57329c902067c48c45187e0f244ba8bb9018e1c4c0408129025630cca078c408103206c6168789185e00dc62281f7006215d43b1909301023044a5c928e81031e24617803b0aee15d4040926d00562fdc07291ad05f6060c61c4713987e25d45dc80c7188a0f2440d8c2d03ee00ec01885df0bd2175c92e8669291e09cc467895924da2fdc3898167188652ac61b4713823e15d4a5c871292b32ee44668958935730e46168789185e039434f85e90d422fdc07c82fb282a469461b83290f0a1ebc177907f02020cec52b4975a4e21074621481b9b3e1a4c34590b30de10de61a78379188d0e3e1c785e70bae037c8f3437982f62fc21a7c0030aea0d3c1bc920b2166206c2a8894a9037000c3bcd18924391d2e08f915a86f315cc2168f65187a10bc40d434f86f2000c3a5834f19ce30f21a7c0031f1215d4001920b014a177c2f38ce7089a33bc1a780d70bbe175c2b994b7137a26ec2d089bf0ef219921a7c0a519ce33bc2f385df089a245406080330aea25d41c783d719d604ac1e48573137a26ec2d085a5231214cc1a74975979624541e485e70bbe029422680c1006615cc1ff92b5216626f44dd877319d616940958466922b339c674474b86f2029400180310d26177c2f385d70ae61a2c1cc874b103611f47c4844d19fa42cc4de89bb116216844df86650de21d3433491891101235608f93fa8fbf15cc3ef481b9f1230fa3efc6611fc11f7668184a918111de63a681a08e970de42f383990bbe0294227844d13290de600183790e961de491d8c428ef323345dc474b86f21d2c3bc47cf9a2251e467f4779800602943bc85e70bd2022401886930d3e1a8434c868b0a8a05dc07c8bd726ca1f2602a81a08ef351c490e474b800615cc3a58f650a563eba3a5c0030e960de400180d70ef2152c49a47959f02220a3bcc77901ae485c1ff87cf01820eec0bb94b7034214cc231881d10361e54846920f13c230945fa800918291de62bd85750ef21f3c1c7806b0f911f3e2bd841d19f11f2691a878d8aa233fa3bcc573085a3d94217874ba42e107467646c185ea49da2bdc57507aa52222b2c56125ad100601e80ef0f190de60018f8902e2000c85980a50006177c2f3837919ce11321bccc3f18820de400186930d3e15cc3458f65187a10bc200878d01de131c5fb84a9171211f4a5d94b30de111f62ba920a88032ee40b38c37188613cc62385430e3a142a1bccc3f188202942ef85e7007a01041888bf7089a11f461e408fa2ba023a188c6930d3e00f402084c6857b0bec46a4285807643a213ec663232906f6139835682eb0a1c3e4413388321442089c7470a1503ee18882fb12f5007620c92e8801f15cc2ba944e800703ec0078003003a15ec61d8cdf02c632ac27992a30a1503ee66f854319c900763a5801d190605f466680fb178e035c2ef85e90ae615dc0d080690266078c6018c6d0552338207dc00f000605740b08c21187605bc07d800f000600740ae8c2102c230ec0898c6d190632542ef85e9199a0aa414082f31429044e2ef85e90ae615dc0b7816d055a079a00ec00f000603ec64a85730aee00745e38161022630ea00ec0fb192a15cc2bb801d022753c4a568c6c803b003c0018c3b0af6058ca0a8caa801f03ec64a81f903ea320c9228c548007007466d80fb192a04a40018c0301ce044c5e3817502021e2c00787b306f105d607d8c950aee0bac1748c551956099c0e441138006300c0738035003a336c07d8c9502522ec42ef85d70aee031c007810105d60ba462a92451f96464c0e48c8318da338c6258669046e006417b86450e262b7415e8ae108020a1413e901e801f039c01a8cdb01f6325409485730aea1e143c5879120820edc62583bb19b20ec4252811305ee53146364003803a336c07d8c95025200f42b287790fbe1e2ca7c800317ce00cc3b187b10d823154175824d02023084072800f037a1e345e3823f190605d4183478d8aee15d40168fcc8d83007466d94f90aca000c5f380fb248a320c0198c95025215dc7e59193039231b467182371355000e00e8cdb29f21de43c58565007a03ec64a81290aee1e34641800318aa00bc9368c2101d204041748fcb232607246558c6d19c608dc13394db178e424c36040038ef21e2c3c68c83003a336ca7c8565007a03ec64a812905d609340808c210006003c9368763005a1ec45e3823f03791e3607d8c95248a3154126817f18411de600e8cdb0f661de41bcc0cd01820de46418be718da1e2610082971a011de600e8cdb0aca03ec64a8129208200dc63680fb192a3f2c62a82eb114915961db83c7077653cc66e401d8aca308407480fb192a04a400e81010f1a1f843e780fb192a04a418546c180ea0314047401d8aca308407d8c950f9e04a4349869f0d421a642b985770aea1a2c17582e918aa32ac0179245038e)) (q (ReplayFast.packedGroup 6 0x5401685df0bd248e4998402d80aa1a84016869f0032025c285900b029e03e2021c01501f61a7c3508043050a453c07c80190a8a4a42021d24117c20304642401581f600bc34f86a1008e005461f80c117b603e41424015805e011c60880ed01f60e3c0178c1101f615dc1428bdb017e01dc61891370fbe30b4a678779000600bc61e836f188a010c0248c2f2976069400a8753100e1ee48fe80a703ad011e0178047187e0e9407d404781f600bc0238577018203345ed8c31050a44dc0c189aa874b4b6c621438f803e48ac6214285805a15dc2ba828481f703ec1c780c501762f84017817b18610e3e1d2838f0536003c01780b900060dfc2b987df08d2533c2688bf718823114a5d8c3d09522e946cf890c89a31f7c4a5820d0bbe17a4331923905a911a61d287df071e1f7214dc6930d3e0a6c26343a581f602ec063802f187e05ec5f5438f81f6031c1c78cff018e00bc61f80c527ea32121c7c0b9071e24d41ed838f01f6031405d802f01722f6c6188441090e198c623438f81f60e3c2a380c7005e30fc2b18cfe871f03ec063802f0d261a7c1c784c70a2e0abc234438f81f600bc1c7876709a215641d2854f17ed15662a78c4089a3000c1bf85e70bae10a42ad8559188d0e9629980c5017600bc023804b000615cc2a78bdb186230f43ef878906de12a4a5d83a516fe2e943ff8387105613423b3c0fb018e00bc234c78d187d0e3e07d80bb018e15cc2ba800f076a112c5f5429b879e1f9a07dc02f177203ec0bd8bb281f700bc5dc80b9018202fc5e68bbf0a9e06843ef86930d1604e409d86f0805f03ec061829b176a012c90380bd176611a43c48bbd0fbe2f4c3b38bcb0b0a00bc001836f007602e42b9814709522f3c1ed9065248a2f045dd82eb05ee29820a3d299110500be0018573005e051c4a1429b81f6030c05e818b1765051e2bc8bba81f711a40658147071e539c3c48cb518e20a6c3d7818b01f51ebe2bb913718b241fc11b92dc81f7032c0a38c0708d20e3c3c48c7129ce32d42f486a118460cbc0ad818f01f6333a14dc0cb028e15dc234913718b20e3c3c48c71007600b403c900b01ca539c02380b90bd21a843d787b30f16207c603881b199e0a6c0c180b70a5e0cbc8a5481f996a100490d82ef0201206e02382fb2349051e23494cf017a051c40d877917d2000c23487df17de15dc89b8bdd0af2012c02486930d162f7c2c287dd0b5e1bac42e86630f62529c11b81be903702f40a3877917d2000c23487df17de15dc89b8bdd0af200b405c857307b636ec5ec94cf17be16144a2906517c60bdc56d457b808e012c2bd477988760aba3b3c43d055d051e0c2814686371af416f831a828f00ec0168079201611a43c487df0aee44dc02180b90d421de422080b704f61d9c40d82af0316039400185e70d3e15cc5fa8bf917f63014605922b034a0dbc8988af309fa051c3dc42af8ae615d4157481b88d201e405c8441016e0a6c13d803b005a402c07287890fbe15dc89b8047009231dc6148c5f19aa055c6888663103604043c2878b0f6e1ecc9589139262a08dca53481b8aee44dc62f82ef23ea212c6614147800615cc0d285790ea6051c5d447df87ba1f7a2bdc57b02211ef61b783a08ef315dc234913700f200ec016900b01ca48ac2348789008e012405c8c5d18ea069422080b704f60a6c66982fb0b031ef4087457b8f2e20141d044698192032ca6a881b190a01e49158c86872b1e4408a428d8cba121a0cfc0c3233a44644e740fd87764102018c3bf2081000e00190b3000615d49058030812b15dc4169137105d0206a59882c806300c43ee8d9f296620ba018c0310ef233ac04a8081000603f49098cf5019634142ba8127051a1ea41ca841d033e2f3a04ac00319ce000c90e800301fa484c89f803112ea2f3c3ee89bd08d20ffc0408193242a33d4065857700da049c3b181612126025411b81c318b6090ca55922c88d3485c0014031800603f490980811376020401887dd000603f4909913f0ef226f448a812f0aea1d8c8498395000603f490980810a6a04bc1ff841d179a05842bd92b5030a2faa231c7632126273a018c0030aea52e400180fd242602044dd80fd0006484c89f87dd122a1de401889bd010204bc2ba805108ce207c41988610f52067c8c18081025e000c9098573179a2f2c234842f0c7e19145d98bd5177e150c069820d05ae1e2416a84d5046e00645de827b073e46642d785811759067e0408161033d00c64de8081025e000c90980310aea48741ca8059083a481c3b180512126207c2318ce9179a273c611816101224ad47cd8beb095249b460349cf82b249f24ded4b30fdd25660ab8958937702e41c7920700f24a2a48ac00319ce020400180fd242633f40658fd5025e44fc677803912ea2f4c48a891e92eb000c91d80fc92b303a4929491582c202023eec6930d161bc23bccce7000515ee0408161000603f490980c324d6245403a8575051a1dcca5c809081fb000c7c480fc86f315cc1bc447d8ee202521bcd48b0b7d03f600185750bae03f42f3946e81fb0204001857b01fa032c67c40fd88fa342c3bc80030d3e339c04081270af611f489f80fd0d26340c676803906f2309c20084c70fba25d21bcc00319ce33b42bd8cf90ef2485c1ff8081024e11f489f80fd12b20de40c58bec92eb) (ReplayFast.packedGroup 6 0xb3e44f942d205a2dc47cc8b2f00cf0d2c383862d07d611b481e8925041e0b3c03380d323d23ebc226921d25960c8c7d649bb89ca14cc2848707285a40b4116892d16e226ec80592ca937724b48168f99165d24b611684e50a6614243838573125a4b2c30489bb0e8e3e644358ace925b50b429984e50c6a1b1c9a58573045a1c1c7cc87330d76142c38f8721069617c428483f11f360fb47db86a5192a24b424a8b8a88eb227c8168af3285a3e64399886b0d762ad41d5c5b3075510de23a8436937718d44a185b3119211d4447903d13762acc7df509b913e50b4435853309ca142c4d58ac48cfb227c3f59103113e1cd218bc81b062e19f49e444378c0e1c0435a8747135610dc3c64f819f0249ca840d221013d10de21b91c88def083c10086f6a0ff0f7424450779fee051497a4faf87d647a40698faf089941ae17b83a4a0d317d489293a8a0cf099c1ab506587aa120a831c2090619416e36292c89a1f0d8468750558d060c6281cc7c3048940d635d93869f67048c17a80ad244e3eca80fc0ed029140460f281e700da00a41d7500f8d7e0e7c30f83e70922205c218405b80b641a2805c05b20d53fc602d94a09fb7016ca404c6b80b631aa2dec05b0b793f4e02d92aa9f9b016ca004fc380b643c27dcc05b26dd0ea602d83a888f7016c23d4fb580b64192230c05b08c13e9e02d9204892f016c24b4c5780b6315a624c05b1891250602d894097af016c5eb4f8d80b63e32440c05b11013e6e02d905a87e7016c1f94f9380b640427c4c05b20153e1602d8fb49eef016c7dc4d4180b63e9a015c05b005501be02d806e99c718946714d0f83a6343a160c12321de0b02120c241047a350279dd16f1d8136766b1823f1d3d021e04383fc9a1f3fb47f893f89a03079486b82050de5207681a84e888cb016c1ed9054815b048c087409380e602ec3b9877d103a024c05682b508c903f601c80fc99df1bf48604c03980645ba674c12d17790e9607683a4802707dc0094ce5a962000a37cc6f9203d338e35d92f299c31bf49fb4cdf8d564dea66ed25b00050e8601c83a097bf114c5ef4cdb8e0e43421bcc3dd06f116662f1859899b31ab49ce47ed8c4a1fb262ac11f18a92fe60748bf88f7b0ee43de4cd582ae53821d8c3d10761333e05e83488c37185c30d4ccd8dfe4cd2655c6f921c1325e2f193ba992b08ac98944598c321162642c6fb2655320e37e934c98ef00fc9334c6f8bee4d1a636c05b07be083c7c64c5f83f2228a62ac0e702010dd61ba920a987b097496e40fd819603f261dc403139d0d0e1a18347068a27aa61cc7590fca0b748da85c7062530be9cc9048985b17442e786fd091e43049d14c298d6a1caa612c3871e7d30867b591c71fa5302e7fb900f20653016163914e98073e742d9916903892fe60af925697ef0324a694bf5a10213525f9c429084e0f5406a848697e3016c93c4bef85aa0b5c13d823722c90e861df911c86870d0c4b5400d8efe2014055800d074121d6101887497d70f04065812d0ec52f9e05d87568b0f4ba404e8265244113862c384e108612f8e05a863b06c6428213ec3db04f9273e06189ce97c30f041e48f3a97bf0f8c30c843097bb07bc17b8bd98612489c08a4bd3850e0a0c7624bcf9b4636741408db49797016c34e905b20712f1e0b08d629783008c0138154977b056473c4bbb87860e225dac16324ad2ece09281109763016c0379065041e1bb25d6c05b01c2118483286ec8b2b016c01e8f928977030421780ae876312ec2ca8027076116d617a925488eb182431484750b6a19925d4c5ef08492e9615a92fc97131ab49de4b7f9dae354c1218e9095bb1c8c307834c8517086c1454adb83a63fb22e9c6fd0ba513be1af821b09dd29860ae8e1a94af0bbc1758d54920703fc48149e185ba3dda4d5c6070d6a26aa4ddd443287d10de31485b3111e1b1c464945723be09443758fbf0aa610dc205943e93571d1c39249758d5643324a1c62928ad245616d886091bf3f6c7b547c78f8e4ef246ac1bb28491e36303878c915315543a7405b80b6237a030c03511a9017e36385b30dd50176354904880b7017402d805f00c2240c07f88a8921b0f9485448cf806a419a3d7c7af085121862b5909a90bb12448de48338bea1c4240fce3f05de395240dcbf309d1201e2fa8f848fcf4d5c70546858d0a39b23d7c3eb090d023e03980bb011e505a3c6c74728211de63a494108ecf00fc01d85ef0bc60ac22fec36f00a2201c8b383a0802715e400991b68ab303542ac457d919e06722adc14d05c623b22acc3cf087a120a28bc6450792418a268c06900ca4ada234cf6721f6077a1d2c121243103ee6878198814f1c0483b404384a64322016c5fd0af90056021802f002a2fdc07d80b900060dfc2f385d7014e301c0608bd924e2453c210802d0341029e021802f002a2fdc07d80a70832448c1c7c0190a21029e00a8c08808700bc00a8bf701f6000c1bf85e70bae153c60380c117b249c4210855d1819005600a80430a9e005405c8935008602e40538015034201ac03483790fb9053e2ad918c814f0054021854f01724632021c0fb0086000c1bf85e70bae10849388cf901822fb2021c01501f602e42f3869f0086448c8b180190a2250cc2874043802a1514021404784c20d5a021c0150172068402194cf01f6))) (q (q (ReplayFast.packedGroup 6 0x14d47ae4d838066360a71dc23f1c75479e05f80c51a29373e095811f1b9d471e055908d2981046e38180f181e2046a018c039006146fe50082b5145546f606d8488a3771e1c5f54a1586b20bcc1538a14a36b1cd451a4007824e46744ac878b000e1fe41c44fc5824e055c7e2919ca35b00d43ab91a58f22138c2528882a243220c8909172a33f04ec9405199827603440d045e18e0617842ec87010e9e1b8c334519586ba0d7c50b5183982230cc61b82e902be25aa8b6c3c125393b3e2eb85e708491e0e217920f0f061ef23b9c0c70eae119c846877324e611440484ebb84ba4cba746ce8d1d9e3ace0f98e949d1b07d40fc8e8c9d5f3acc75781fb03da3aea757ceb31d5e07c47684eb383de07f40fc8eb2a2cf069c7e35165a2f6027a84bc199212e02a28adc1371fa51e6e0fe9358874f12a460a879b074d15ee1b7857a860b047c17a85b5244e0c125eec6450ba218ca37ac48f0de921564f9896a80170a0c005470b82462f72008c9711269002642a849f00120044385514b82fa1cfa89fcda5085e3b8a89cc1b318913676690842f1add32c67748d731b7e3cc4a2d8b7096ff2dfc6588d9c94c326b44dc8992931343a44c3c5230a1126165308d52930704e46e1497f93323fdc4cd49678a5a26624b2c0db2585258e4ca89a3133a26644cb88071349257e4bf8985131226044c1898708ae403a4aec96312ca25744af89611816259a892c3d5091136b605e8daca237046c0c85119a016336a33ec6c70cf93ffe7c98ffe97e304e406f8bf097971a845e546f987ce186437c510f8c6a43e202dc03b00b5049607683c70249442e2f385df08994426217920f0f060e8a881c41d22c5120e06d83d525050a361ee828c87b3130c0c8437381c219841ee84828533069c14c803f07b207149e18f9306e543c625490ef81ce134a874c13b09c508d611a85f0a1c3114c5e450d18d760b746169058909b15ac0dd884c9ef7132c7bd93a89d433a841758efea07b18ec81e50cd8d5e1acc4b95059828a0c6482c887e904f167c41350c1891e415285ece6502ae38a285dc1af03c542861ad898aa0ef086c83b4ad58d7a1ae435d8ad4a13b034c037509b842e41da11ac1b1046a007c1724ccd8436478a320c08d0bf2085c1f29323028a20ec41f880f0f86414c20393330c82333282ac2db0d7a43aa825c03f040a01ba81ec0b5210921d6153887503213ebe5688899208d3e8678d93751e41317e0968c5e9f332274a164317828a0cdc983831690d7203c809875d10d5396e7bd942c835706ac0e44d5b81ee1a9485e81549a6b403428442418482356a5fecbfd1a6a059c72d4bfd82c62ff2525ca4b08a628ea4dcc45d08a226fa4d6c9d9135a114c4dc4f6386c2256a121c2431c7715e45014e2b9c3638c43228e3a9ab73a6411f8d5a992b185c4864c399b7e1f2c6b94b71850e023a57fc145275923ee2ff88fa95c301b403484e295bf15e41e2913c95af245441c4ad18fca404c0a292f909d2174482a4acf8d5a0ce47c749e1866e2782435c3e50bee117443584ea959b33bc41c4ab58a7a222c3884ab3873e46fc41d4a518d6a1d048064a3da32e45fc2438a1d80c60c32408c2e3029a0caa202c81108091a061c3904b2235174e2e98681267d18ae362862b20ae51ac3764a198c0246ec7fb47c78f8e4ea2430c2dd10c126ee30e861714a123be91092ae824b049426a88ef176524b6063928e90d714f40ac93f0903b15b41cf8fa08fd70ce461c4777a20a283a39ad437143a2852385d27f08061dda37bcb1f056a288237ad0bb059d19c69c882ce8b9319c433d881c8b03308485f909c8a2f07ec28b400b83da463c3be80a90012002c2c0411585ea04522e0c35f110d139e35e82cf203a1bec24784e70b921734733941911310b3e44f8733113e50b488582cf1ec511d61e7843d259910de25a8530859f227c39a8475059e227c311873310d61aec21b4475859e227c816886b15bd0eae40c926e859f0b3c3c64317828a0c5a167c47507561c7439085c1059e1b1c314867c859f0b3c44f902d167d19f635a85b3111e477c9a58fe30dd60f6c09e8bac8b83227c16785c0875711d444f942d13560eaa2e0d42d10d62b4218bc89f0fd60c54341831688eb227ca16889308ea19f437a8f990e661cd433885c10e1610dc57046f5913e443a33ec89f10d511d644f886b113e1cd444f88930b8211d4884873288eb227c8168ade859f14cc27282cf0a1510de56b8947159d0b3e21b82cf135510de44f942d075721ac562431f8d8e16cc44786f712510b3e18f842d11260ccc87f82cf0282227c81687eb22921ccc39a886b0d7610dc1d5853309ca14244338fcd0a12182423a86f50e3e1c7403344758a12182430985730a1640ac38e91c8886f1894a16902d16e22ad44968a18863f224c19990ff113e50b43f5831f086e452457f4437a05a50b45b8892d14790c7e449833321fe227c81687eb09ca45247cc873310d61aec18f83ab159a139429985090e3a24b421b43ab87562bca18fc5330a150b3e29984e50a16227c84d8893066643fc272867d08ea26ec29985090e0e1c7c38e8721059e2acc7db831f064e38aa559c89f2136224c19990ff0cfa11d44dd942d156628f67cc8a3d0e692ace84d84e50cfa11d42998509113e224c19990ff13761c7c38e8721086e) (ReplayFast.packedGroup 6 0xbdc005437b9156437a137c5490e8235842a480f10e8225c449a84c90a5e3bd2078c63f01e209bc13090b30a921cec4b88ae10dce0dec39d854907b6464463984190882168c5f68c7519a632741448a1486f700642f386a11d5201ec9488e9286ef05844d4426f81e21524570873b0032177c2f485d70c7e532c4a0825b18ee3fc4a2940f18a9203c2136c0351509098e07e827f123d046e01c80351b9903c64b886d10db603c408d825904da458c38180f70e7226b42f89301064a4c4208dc70301e21b6c36880f70dc618fc39d87390236088c297818504c643ec158937f230a31dc7c9837b0df1098e381822315c2061487d82b104c64b542f8837709f60ff401481e282371ce436d86d101e22b844b8863f05aa09bc297861115c225c43819467088e046c21244478c221c0c42f86a5064a26b2137c52f12e203c449a86e703021d043718b830c7e31cc57082d50e761324223852904dd111e2db8b8d0d9509be2888f4b03ca257c49c8d231d72231a08dc0f709f634dc1bd8c4c81e31ce438180f10e7625c408d82590e0609b42f889350dc6098457087411cda09bc15490bb1d5109be91c819081e304dc078411b8e72349c3a089710c7e046c308826f088e142a463cabb15722afc66f8ac689ef00941bd444787de1494a33842484df09bc211411b8e82144408d425584c6231a128cc811d2e3a240fb8ed08237349c38186e30dce1b4436d87410e7625c431f8c7304aa2b8426489351d521a8c27b826304a20b542f8811b1cda14a46eb84469cdb16dc77344479a56111c4988e6c823704dc08d44479d6e257c22382b09cdb34e472c8e7b1c1639b473a8129007245b227bcd3709fa3c7a12acae112e2096c12a8c4d09ee24d478fcf4b12623c7a7a5d2271cf5349e3a083d726ce0e4c1f6863f1a4e3586294850a9a4f25c46ff88698a5e519a42bc85710d2057c6934bb782c605846b0457f934a267c2bf89a0919b23345dc816102ae2eda79bc5f3134a26344b5910112b5348e0b08d2288fb11f473c4bd397a62f3a075c0eb22153c7e4cf899b1332269481289928ceb266c4ce89a50cea264a78bc337068a2bda540ca9b16d22a045368a7114e61aa43364e8f812e026495d4de59bca3a3a77ace0d133a26544d2899f0d525072766c2f51fa10ece4d493190c8a0eca761c12d1f9d3ade10090ba9d534d7c1a842778bae17a413b495f8c7e257a5c6d33b075a00a40ef4b8184a609942f8495f935237744af4b7d96fa2e345be845317013a662eb85e904e93a4e95d809c9d1f3a040b18f269d17176c86d4e618baa4e7a706ce0d02c64cb2706d3291a7134ee73081671a7526e674081571c6d0dde2db8376935b1c0c07b8529274d26a631f89ad1372115c4d443b3926234ec0ae8e0c84d30f441d9425584aa09a21bbc70326761b2c1bb8fbe9bff18442134df382c2347a6f2c64526311be60d786a4867b085c19e86f8866b216419a8a0894bf3b34745426b88ae297a12bc26b04ad34de2ed93488af33a6478f85791e2d33f6536845714e917ce2fa85f316d92da65b48b49165a403c5aa4cb5824e437a13fc3c5077e3cda047c23b04fe023a54dca9b1a6e0bac74c4aa785d63c0254dc2e91a6d2a262fa91d51b052a065448aa71536403c54a4959824e2562173c57319262a0462c8cb519320b9c67e4d838d5a454a69bce9305de3bd2626c1c722e23a3a5dfcc4d177d34767a583b91e812a1601c8d82950318fc5428457150132268bf930e99033a5c6f24c4d819234725dfcd1d019a031469b426f87b61eba121c00304de2efc6408c89048631326f3c45708ba2c425f0c3bb17c1375e6eb81f503fa3aa26eecddd1dfa37bc17b8ec29bbb37cc6f382f31bb937ce17a82fb1d6d37666f98dff0af2376275cc2f505f63ae291dc2f5074948e62978c64a46b21441d7522f8bba50f2916c077238d21462ba8850a44f39443228e809b0300d46c040fd8196066c3d487ab08ce03f45f04ddb806a376a6d0c0c91b4136b60658daca43f18e4842521998d20b42783cf071b41481e09093a10331456618e86a49c7f07cc0fc8e3e9e0f03349034e9783f607cc0fc8e411d2d229e0398e79212e1e9c15a88a69d2b02e42448d1c9bcb39046f24e8f8aee1a92720cfcb1d5d37960fa81fd1d1d08f611e8a0286ef0ddc1d642e785ce29dc2d08a789bb700e401b8dda9b0300dc0198d809baf3a540fb8f069aff00d46bf4dd5807e08040374db39b6637541778de4903f207c17482eb1c8136ce17482eb1bad369e0c084c69b0b08ac8ac4d7f806635fa08acda71b6604546c24dcb8252049c08f8dcaa42f032c774509d80764272909ce1b1aa630ec76f5145807e01ba773c4450d95393e297874e860f0bdc1834d959b2a3d6c1df8f4c9b2b0f241dd8f529a9f36948af8d529a3b347406180cb1a9d347669880c71c9d346668c8d91017634c268acd1d1b2a031c0608d149b2b34dc05d8d949a3b030c06580bd1a393b8677380311dc1450601d80cf00dd36868a291411b41346606180bd1a311ebe3d784888bb317642f58426820f07e40834dcf8c6a4d2a525c9f713fe28644fe430b824e373a083c129020e0c2a51cc453165528de31f8a37149628e2903c0bf1b291bde37b89f708a627e237bc63f056a1bdc2298a2288b7116c22f8b18a40b049c0cc51f59eae)) (q (ReplayFast.packedGroup 6 0x37be5b38a0115de4f145604ddda002192a26bcddd09ae37ba4abc9571405347e68f815d1b192ea65d48a849bdf37746f783091df9216642c914c9d131ad43924e7d9706394a736ce9d0609379606080cd1b49302e6058de49b8f155c7d1485f90be3a02453ce83114e3bba6b9c0c5018e3ba25e3cbc71cc529865308b2e95bb2b741a84d6182c2349268cce6d1a31229e4538e009a3b114c4ca4c719c7205746bd4c0b9bf63b2417b8f0294c3058469d40118a3a0042434d19324d11c0e09e84e2802318fc008897110d10cd642c833514f901fe8bf892880b317942ea925f04e5004602c801100fe061c82b83df0c7e2b842df450782c2354a1bbc15105c200aa131c01901ed016603f8011030e1b14964852904c601ec362807f0e7e177c381897100b23e7c35a911126810b5e032926080b318fc5708feb00b1098e131801100fe061c362873f259214a431f90e707ae138c09e91171fc60162131c01104c61b1403f81870e7e175496485290c7e2b847f58a6084c71b1403f8011030e1cfc2f185d50a5e14a4131863f15c225c453082d70a0e0dda530c5092822016250acc0b15c9258e73e81611ae50dde7418d7b06ee3d62131c171002103f607e891f04c634723edd057243d1cf63228f428023147400846758846183421383ed0725004631f897110d200420d6c1ad03bd18ae15f8eaa8b3319146e3458582ae058c71344f78c2209642f842258b0a3bc2008cae120de004202cc50b19310046362807f15c218fc964897105aa31c43818a6100b2004491c85290a5e08941ac873d06ce13dc7cf90c90042488420f860d06a6070c3ed44f780fe2b8463887030c2213dc528941104b2107a27bc07f0c7e142c1a88d6112c50896362873f032204dc27183d72132142c98e405980b2298429785290cea142c1128a5106ce0d32112c07f1d12132482b84f680b32984308852f0a5219d403f8ae10c7e1b14964897105aa3a2402c84c90a16294438f862b0e7a089450a842504e645bc2cc84f6844b1b1403f861118e21c0c264840f079a17c411290ad09ef230427b462b8c221b1439f85e521ce0f5c7d3862a8ceb18fc362807f259225c457082d51d12325c39f83671bfe417433a4dff884637fc1f6920b19313a26362919f21ce452a60bc68b0d421a7c5eb4bdb982e2f6a736c0c923cd230671888c09c9f05740af8d629c93184413a4e3182ae05846974e2b9c06378c3228dfa8b0b3ad42c28ee29b4317549ea4cfd9b423c1a3edcf37180e33f44f988d289ef113427b430982460c243ed879124a937967748ec91e0637ec6f28dbe9c170bac1824a859dca2a1405f8dbc9bcb02fc091800a9baf1ad48834a3994722c626e6c0571761298628e8a609b671ad43934a618a5201fc2978a610a9600426b0ce831e52056c71c4a85950a3b9269dcd531afa19146b94d278a521432453c1211af6229c6e24cd383f2437a64ccf591dde19147af4c8184c24c7a63bd43b1de131ce1ed848885af0b5c16a863921f131c631f857328d21f3a530c5090c7e11fc7ac8bcf14c12a9e5538ea29263034c5d847e792621f9a603ce2f02ae39ea5e9c015180e51b46388c3f184641ac64c48fd9cfa055c718445b88b623f25e7ce8302ae38e25dbce2b02ae2cba5d4ca3704af2f4c5e782571db12e369ad83529707055c70d4b699ae205747174b2f9f4a394a52fca5f1c92059c698407f8a5e01fa4abc5a112ad2a166fc8f011d8e36f4540c12307f9297e0b081631a91027e03d809e942b17745d446758c7e19d24d6d0b30b6d0cf62118023072501fe19e85490e8201fc948835712e24b040b8863f1c1a258a463c8c70bea2b1a489c913123d0ece1568687175102261f88088867b15243a086e30e7601fc1d9833d229e35844b889350c7e519c8d0935b0ceb0d4c42b8962867b35844b889350c7e2b8416b9467099214a40c8813722b6138c365896307ae26e427d922f26b60cf21d9c07f0a9225c431f8ae105ae1d0437180a30a2224d431f946709920ecc29485110cea24c47a5495f850e3cba42fc1611af11be637c8e508e732edc69d46f982c235422dbc5d70bce108219ecb690b422bcc5028b2f16e60cf45ab44fba63219144dc44f79342266c4ca900f133111364ce84571329111e2f494dc84df254415a895a84af0a24758407f80fe1d143a0863f1c9d03c60af8e0a80ff03c439d863f04de01fc37386d10db61d1457080590e72111c04c89350e821b8c381896305de095c3658e6d22b6461491c9372888f061422385e90b46491c1588fea888f184438189ad01ee47b47ff42578be618fc4b1809928ce24d4308870305de095c91c818b04464dfc20f90bd088e4bbc14b88c71bba3ae46d98cfc888f088c9da4257813224d431f946715c213246b0825685df486c8c142578c7e1c0c12b82531fd60ac4a678eb703c646147d884f70d49095e7a5863f12c637942f987032436095c2948a8084af071c8b8825700520094a2486a485cf297c17782e91d11016602c805509c501fe3a2897115c21b8c137893522c649c403f86cb22b64dca03fc26f0e8a25c404e8023284601fc938863f18e61d0439c844d12c609bc3a28971013a01fc938863f18e6008ca118739089a1d043718b830042458c288893515c21b9c07887030992071c173922104ca14a46f28a8087fb) (q (ReplayFast.packedGroup 6 0x1e943cb8121087a03242bd8e2b006a1b242f08f5b0e7a458c3dec51100ca1ad4494473d883a3d2495681f903e63c2c7568267039517860fd8645006241047a683c50e7a1074942457b824234ec5308e78887b005c3b884dd09b612942bd8dd30c7e2cbc90485e11a62381444187930f2e424c3bf8805135a02e468c8e9528ce104c216843d1c961ef472649ada51e0ffc639847f01aa10b48a18d908bc3383c69e80c51a7a3a14441811f03f61e4c3cb91ad0062424c1e28e77251e504c737457b8ee218fc26d80171752482425285e10172030c0648d1928ce12246928d29085a10f420980ed1a9a15ec6a545e1802e18fc26d8ba9241238c425289ad07fe17824d6cb71135a04845f3c199175b1e943d387912126490c0884ba9976e2ea40649216975338ac2528eb8971b04840cc49ad9b92049c4d64b719a4a231c69749ad939e257e8499250918f048407688a781f604423cdc883210e4a3a34ec0ed11e908d634e82348ee3005c3a5c71d0a1618fc290874e8daf110407146758cea108a368c1791fb50dde0a683768d9b1bf49b0467d8c0e19f22afc03317cd07ae0fa94ee83b307ac0ec44478bbe111a13ec55f04f918ae1ed8bac89c3187c27044638186118a28bc0cd0a2d165e3668fb889ef0efc2fe42e58f22220a03fd22109ed005e03f80170dce1ba464c407f802e18fc37086e90dae1b9c295807e802f0b947d1852d0b2e0b9400b86d10e96136c26e9141179e3a0c64c8f090ee2049c105862b03311d2e26480170b2e2f3c295874a8f0300e40198db8857f3c0c75282bf24091dc606480cb1dc9165e36882e51f46005c37184fb097214ac70c8771031e11342cb477189f614ac29684c90e9712cc36ac3591c7d1b4631f82e507b614ac8c845e18a5611fa172c52b0da20b9400b874b0da2468436a85e105ca005c6ff818f1719178636882e5002e1d2c36a82e50da2005c1ff85e1234237fc0be8b8c8dab0b9436886d48e973d6463889a88dab19d4211845a8da30b9400b852b0c7e1b54071847f07fe178668c8e391d063c246bd928f0ee233a2172c52b05c9135e55385e085cb135c8cc82e48b2f37e47968f571e020c2607686c085cb135c0bb84d7126a1b44032874b0c7e1b543718017096a0c24172879b16d2347c217815d1ad90c262cb89a91e5a3b946fc8f571e0207ec17a83088b2f46848c382ad0b2e3aa23a5c17d09ad1b561ed869b81be121a191c3230be117863a58df889af1b5400b85230a5a14ac0c7863f01c61b6c25c84b5096e00ec264874f0bc21c6c371869b17e626b47398f9b09ae0d3234dc7e71326265c4ce899b0d36265226bc7e70c7e2fcc8d091871a6e165c7ce82a91d5e113426b46d5802e12cc1ac87e7099214b42958e3e8bb314b43a744b38972064200bc185002d09fe7528f031e62382c6fd40178a46005a057c0bf015e1e0415d42638e0e054419383251fe244e436a40e59af637140728e00802f14ac00b416f9b2e374469c80e59f02220a00bc18101ca137400b84a504c605bc0d08fa3017209fa22dca391eb109fe22d8e011b8a3bbc6bd83ff1d61098e07286c9002e12c40c3826301ea09fc3808fe32822175c36a427f9e6a380478482f5118d098e9be8cfd114d0946774913f1a9d045676d8de305ea3b4a077c5912021039600b863f08fe4174a3380df09b646440c3835726fa35ec6e28eef1e6a08dc5b84017830a005a071c0d528cd00fe380834b007d005e0b88523030e005a01fc26302a900f67208250802f12dc29586db1aa2136c3718017007a03bc259803f1b42055403d8e97135233ec9188d5a807f26b46f793450bb1005e37184db096a354467e8dcb04da12c476380171b4637bc01f8fdd19e6312c92e920d105a437a00bcd5109b61b8c763852d09ba12d431f84a517824ce400b8e5f00f64c140328155004a11a41538ba8802f09b46e58cfd01c63a5c4d48f4b03321e943c8811519f6005c0aa80e5247e03da00bc1990f5601c400b909703d2437c770827f12bd3b1e25889ad1bde176407a85e11ce5176619e85d9268137be38390f29aa314ac6a84da18e0e0c947f886a49aa318fc252946700a61b6c6dd852d096a061c6d1863f08fe0ffc1ed919122fe368437c8d509b471c1c1928ff11ce536861ff8da317821b4437183db1b4224e46f982871d8e46d26d0cec71d52165c91e8da09bc318fca3d8def0e6a396a6d1cd391b2e3ac46e84d519aa237846d192b5210e220a758ceb111053b1e15390b7210a3d9c6d0802907253ae644187911d6f1e949024eb18f261e5c849877f27020ad43e5473d9e921cf476f4e3f889a38fa6efc2f505e6377a6a2c2831a893aa60f2825712b5397e36d9163135a1d3c38080f71c8f01ec960834b02a938fe4ce8e5b134d38f67848eef1c023cd471c8eab01d20bac7d944f789ee3e7a33ac3d70cea4d9a22dc5931e6a3d647848eef1c020bd40fc845a9c6f02f40648da29c5f38fc71e81f51c8d386670c8e2e9af3049c08142e58ac64fd449a85651f4602e43cd82e51a3d1e6e70c8b6885cb00cc8a1877d16d205746ab815d02521e6c6bc40f185ca058c07842e59cbe055c71241b1a4be0b940d882709c3338643228e369bcf27dc4fe8ff713fd28e66f38a389d474b747064d719ae239ea74bc6f910be19147a58d7182c235c227dc4fb180d) (ReplayFast.packedGroup 6 0x9ec14e86b51ce61c6c19e86e709620adc6f7834c856f0adc8f287e7076726a426b42b7840e42d214ec6b523ca087482e8c8126fa26a415b40e58a4600041d9809b06960984284871d0e421c7c7e484b70e02016426d84dd043a03942599371178248f487340e580020ecc25b809b0e3a1c7c1a584b501ca136c31f820f06d60a742df43b381361c0438f8e730e3a00047e484b7097212c431f8f6109b608741a6837b9bde0c740c84353947235c219ec2bf23e6512c011923d26390c8e9328b66857f0afc21342c5a56a45743e5421d807624c2072d0731fc5026e295809a816f0fc405b40b1814e45641a8409b80b2000431f809b19021444296874f23ca0b1204dc059000218fc07280d3126a0874058852d0136148c285874f058b3d649be844c843b034c10e8c65016e178419e40e58c7e176402c8001094a17841628323096a12e40724323a82a3e8c25942c5800201642f083ff0c7e0c8c1b1835304c20b0c16289351af6371468a8bee8647000402c85e107fe18fc8be94ed1eb235ec6e2937d22be10bc25a8f50857f0fb49a1429d853a0a542ce40e59b8a3d447ac842f01c90aee0b08d9c85731c0436484dd0d6a03dc5d8801b02a903d636484dd0c55016631f800107b614ac47440178bea400c4194001802e1d2c00086930ae615dc34580170c7e01643e783db241203d400c85651a222f54623816112ae1bb48a8948284c71a4c34594b30dd903d600b800100b21f3c1ed863f2412159425c9291002a12944668c2b188e231c606405980021a4c34f868b0c7e16ac131801900b236841a640598002098c00c863f002e36dc1ef947f0dd212e40d080590a121224051851f1472308c5e68bd302b230fa02cc001002e098c25c80190c7e0f7ca3f8db7034200542d5806f03d2412c2ef842b21661ba46e580591d9e453c6468c4707fa03d202cc3df0b561a4c34c92090dae305a000c0010dc60162128c2eb1d21016602c817104a10ade61c87951bf509fe7698de3060a3b6a128c251000218fc02c813b28fa0682128c00100b2005c1ef8989002e0164000813b04c606840688fa30aca1c8438086e90b061b7c25283ff09720ae429584b51ce609fc91e840f06da0944a2d8985056e363c6e48eb11a5d09463808251057608dc2268cb085770aec191834c857718d42c78995237e115c60542b982fa01620a3c3bb028d0ade0ae8d6f1a420a861dd910884ff439c1d985b884c7178400b405989720162102c735293246d20d7cb2515ce2ca45958b35035b051437a411b8776437a07ac127133a0dec22f82be80b3000436f86c9002e046c02c84b10a4637bc03d850b01ea1c0427a4059802e261c0d6844f00021ba400b811b0dbe1b8c364863f099212941ff8417040a12c429685230a56061c9488def22fe1c0407b8e7326e2055401082b71a32372c25280590a0e06ba02ccf6706660a9c02c8de0840b038c1ef84dd08de412c20b86df0d9200ec2f0805b08861c04291820b04c64dc20d7c2a1033106b600b8987002e046c00086df0d9212c429192911bde2f04380872126e2482c873411b802e261c31f800107be005c15c920904fe1b7c37486e309ba1294291850b0e0212d42958e730af610746e588fd035a394c6e9811b1cd238bc0669180835b372c5c180c9057606441fe8205035a06bc7b3841e857703248a0914f18ca07a4102823704f6376c15d857d0f9a117c23342b9800209fc37188c084ff005c4c3801700021ba437184dd05721064296852b04fd166673787831ced15ee1058267216909fe37486e307be132413f86d5032109fe8a0818f03d2082c226827e85730ffc6e584a50af6394c69e80c5057115ee2bd8de31aa6386c06188c68af703242bd8599033115ee0648dc91a4a15ec947459985ca1e92150c7a50f4e1e4484982a1256a2eb46c342a1910634920d6c2a103590ff60ab8dc91c42363c1fe8e14857334f4707879b1ba50ade7298d3d1ba63ac46cc40938e3a1442000c0010aca005c00086c90ee2137404985110d6a06840328928812712e4000877101263e8c69d40938ee2000425a8d951c5646642528d7301263ba489f8ee31b4a0036441800d0f2d024e3b88d73000212d46ca8e2b023e00d48cc83ff094a166439e8f5b1ea610bc0498467056e0ae43f993808e7b1dc46b9811f094a19140fd8f4d00621e5c44145998b3236fa2f0c5230a15000625c80008af7424c21ec7a728c1000600b877109b618fc2528001165e374c90485e1082600d469e8e851ca639bc08f888303f603148304001887a005c31f87710bc2104c26d920909ba1294000857b024200d46a98ef11dbe220c06183c50f2e44748d68e9103e23f2c75a457b89b6137425280c902420ffc31f92090af635f40b08be68af7032431f9209082607ec2bd8121006a220c0b08797256635aa2f0c6c90f7a31ca2bdc63f2412104c0fd80c90242220c8d68791078a1e9473c8d6a8003049c6928de3018618fc7018d6103f600043d58e7880031dfc0188df7000211fc23a842d24e6361a000c77507fe104c0488df500024aca21ec7711c56048401a84a511061e5c3c8857b087a3ba477880cb07921d5c88e81f11d223ad413381c4887b15ec3b88e2b094a220c3c887a5024210f45df8a6103363ba422b845d030a353a2bdc7711c56129400b88830f22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a0a36fc9ef13ea0d0453346d98d761af44c046cf8db21b3c35246db955625dc4f3833913211b5e06d91628dab2b5439746a7a3ea3a0233ac0bd238d19c635586a90d5a2a3a337d40323e518ae0ee82aa8bff3ccc79685351cc9178e5af8b3b070e2c622bdc57b14f6407444f93a88bb727ec501838713ed17666e88e75095239fa2dcc6ff10c116ae30b93ac8b1f27cc89789ea8afb0cdc536457b94e63fdc53544f7a8fa41fa27acaeb09962ba226bc35d12f90d0e1a189a514120d0453e44b780d64f9223cc1f715bd11be0fd904088bf445c844445ba11a157a226c0bd2459110e312890c884f40548634421a03a0b3a18dc93f06362b1a1fbc6bd15790deea188a6e867b0d7452c42c98c160fda15cc5db0bc619aa145cd231ba10a066f98d9684c7351c0b08e4483cf38a40ae8d64835b06b40f3421d83f607cc0f68e8683cf079c14082871a2d079e6a28d1a835b05740d68281050e36220d6cd8b0506384a072c6532639026e0fc8eb2810f0efc1e28f388077148c072803b0136006c029808700323e7c26d921d0bce175c38e8509084a014c2bb805703861b242ef85d709b614b42959465090e06b4374866709b64874a528262835b177c2f485730d161bb4330894911ae246c4888907120223ac1b086b9275d026e291809a81eb2d045b58387163d026e04d80e5810e1e3419e409b810e136c01d921d0bbe179c2eb868b09ba1b2438e8509067a026c07240878a46021a04dd1e91761021e01d850b1a1a1b9c64e85730aee12941a8900b03ce31d425c870b1811016682992c48077016426e86c909b600ec04387470d6a087407a91e50e0e12c425c837b1ce5021e291803b01ea016426e86c909b614b428591e506ae0b2c13082cd084242746ea88c9096214ac043809b0db60ae204dc05909b6137401d852d23ca142c25a894306ae0984210946501364df445a409b8666110c226408786660c8405887e70d4e22fc04d88bc8077148c02c80f5051647941a582d10d921c1c35a84dd09b600040d682c90e3a1c6c4d182b9007642748a792190fce368424980b522fe19d404342b98e0e0ae2164c70709ba1b2426d821d057312cc1928e728517148c296805909ba00043a7835704c2096c28591e521123c24755937d05d625da0d6c36305a103d6296852309b6137402c81ad069a108447b83510e8e1c043c686b5059a0b2c07a8fc90d92087415c84b306b224a4328825507c222b44718317122103d602c81ad06a2181c3a386c90d6a0acc26e84db0666248457c8bb101ea0b248ef8a3516ea0a2c564442185960b34037441786ba2b1202cc52d0a46016419e84dd0d92519420b84270f1a14242108b250f1a14241a586fb0666188c3038747111e1ad455d8b39120e29bc4fd8b3f167a0f9c07282db0ada17fc47d88650c5e08545124427884e2aec59c8b251686381c2108a2516260d847fd442786662ce41d98b42882f519402c833d09ba1b2419984270f1a1ad43a3834b0a12108420b86fb14da2ae45948b2d13f21acc16d86bd091e15ac3b688fa882f181c3a3888f082e2b045a98a7516c21af446882db0ada2b3220bc6070e8e223c35a841712222d5c55f8a7313fe2d5407282db11f618bc24c87371451105e37d83e711a220ec80e82cf06b2116c20b836113e24f4c561445b8c5e4e143b380e4884f519402c833d084e116c22f8ac116562c645b28e070d5630bc515445f867a0164a32842708b60ccc22689471c0e117c35590ff111212642378b17157e30bc514446f91be411c58e445f958e2d6c5908a3306c219c222dc421089b2ae459990e51651109ea32833d0666109c221c44316b62d5c8e690fe8887234441c901d112643fc5638b7314fa1af42b682db19dd10ae409898a884f12d44a140e58e8e181c072440b881619aa210c9250dc618249c441af91f217ec670889080b30cf426e833328ca0d44303878d0e8e01645748523111e2cfc35c8997120e142459c8f87144a18bc0724059867a0d44a3280590a46181c3a3888f16c21ae4577878d0a122d4c492848f1656498c9c340598a460cf41a8878d0e8e5194284892500b2265457381af07fb0d7455c40598f1a1d1c36486b50c0e137426d834d07fa1084488805909f2518c376841908f23e9a02cc7470c0e16f423c809900b247ba210c62311a20f9c41d901d10320b3c1ac835f24de105e4ad840f81fe283a1feca6501fe26321d9d015202e1c3a1a9c4991efd06b62918001035a2de219ec001056f2d044d180ff14f506b65a08af516b2268c5b18ac506ba06b214ec2df05ba2972072d3ef0cd611e42de409b916222e445d86230bf619ba02cd0e70bca2e6c139400181ca016400084db09ba026c19e863f0ae63f84a3b82b70dce1c748f28c8106a603ac3c4882f085a12d43f7829c86a7000c1bf8cf916fa26a490694a2867b000c1bf86930bce175c345842123d2534438e8dcc856f33fc001837f0d2615cc345863f09b6137410e8fe101d652945be429d800632746218ced1a1604b401784f684c71f7c2b9868b04c603d40208c7912890396295852d01ca026c02c8001053a098412d867508b61b9c8f284b9094a0d4c1d9429d81361c0425b80e509720164000863f094a3d8416884db04f60a7438d833d1902026c31f8001094a016425c84b701ca1c047b084db05a2) (ReplayFast.packedGroup 6 0x44ec9f68b99170a2e7c4c8814507ce18bc4d5867d1076206c1a68b9d10320d6430f926e8427084c2e782130d761234320857d0c4629ec53989ab266e0f9c9c3834d10760d641d5464181fe084e59b8a6f066e0b7459286230dfe2d0459c862f0cfa20f482c8b3f06b2171c109433d867a501230dcb9701fe2a5a19ec5150e9242c419e85d3966e173e07f8a70867b0cf42c785cf14de27ac539864114d5173e07f85d2867b15f435a91070666173c539833d1079173e35a91070666185c16e85d30c3615ac2e7905916a9186e359848d05ba1aec37f887b10fa226441c8e67132221b22e9cb39107a0d7455d457d8afa2c945368b2921a22c9a257cb2514da27e45888409165912b635a892a815341b4054440f8a2a103c51a8a230c4621fa207c515081e42c45a2821b27da2c8c5ae81450f824cfa207d0b1081e14542568333066e29b42578a7106be1aec24693f9270e227458b92c716a912be4d58b40895b12b4321835f04361aec9fc883d13c222643f28fe514b9103e85885150c361d2420793ed095e290407f8a12895f086c59185f716ba2d140a285d2881f12bc2078a24895f1ad430d835f095e0ccc19d910713ee27ec4ff882913f912be1af821b095a190c35d93f9095e22642fb935d0e6112b62568b2690ff28a45118975144d213e10d835f22a920a635d90748c5708ac315471192662dec9e68b4f1466338c5ad44598a3647ea14ed1fb0a360a721fbc48d08b10a768fd851d05390c6e5148abf16ae074c4d6884e853b0c6c8fd851507ee0a745bd871115ed084e1cf856d09223f5ca288a5710760294109905113120ac2388cb5b169e2ccc366c89713210a7628a829d10522bb45758a3f15cd0a7614e86cd16a20cfc59a88f3203a224c47c8b6e8d9b4ff414ec33f053a051438886cd15791c4619f8145107a21fc1ac835d1076407440c8835157227c431183e70e9a49ba14ec51516522d1c43693f911321d643f2833f053a0c4c2e3871090db0d7455f43f787ee21b457b47e389221aec9c3839f09221f8c7fa486d87ee47ec28a88f114aa2e9c5c88bab1322051441f905310da2b8a478c8f1169e1aec5998991203a227c2e08a3291e32e8c52386bb14c2170222acfed051243d21fbd1fb0a2a0fdc22a882996162c2458088f3203a224ca2088f9161911561fb8aeb07ee287c28a88f087ef14541fb8b51067e11540a28f97146a05149ca87c185ba29fa22ac33f0f822b621fbc33f0a2a1154593862310520fdc19f8f87144d20a65218ccd15a51156414919508a920a619f875b8e6a20f2366c2df06ba4362321cb47144e2cdc1f3848f09dd16a64f08f8714e512be58b8f87144112b635d8b291f0e288a22cc6ff05ba1acc3ad443596b62dcc21a8b32863747ec28e831a88ab2afc9d98b38886b0e7c30f86bf0ada12441f38991107620e440c9051105210d4218845909e212b4257864308aa16a49708ce10d9a1df411080a892eb4eac4c847e39076514482882891fd9105e20b883c863747ec18d851516a22d3c3f18ba1160e2e2c19f83b28fc717d43f18b0520322bf23f1c33f0fc60ecc5c98ad306ba25d23f1c33f15962e1c1ae86bd028a1f8a338cf8f15790c6e8fd831b16f651045bc8b350bea145442e8b5c863747ec338831b15ed077631a81dd0b390c6e28a93cd06362d6a530c89920262926599899116b519c68fd86710a2a2bd430b88f1a01222648098ae711e62bb23f1c5f50c2e3fe447888990cee46ca338c7e3067e19c47c747e3867e2ae469688990eb219c49c99153168106be2b581ae8f832e643e08a488e1b0d9c46d4683892229847eb44e98e1a222481b814509d613a42e886830fc51f061ad87c094cf1b0c6554a61a03a4e5a52bc3e71fd223ca51cc6070d6a1d1c4d591c900cd1d9e805855b06c64e148f687671f2527d60a987072016156c1b191cf04620fe21fdc3eb22310fe61fd83f913e928ae0a9850302fa4c624fac767005516ee35690c6805b1abc01642b9858e006438091cf0c5e181c35a874700be45a42dd82b893df0e7c27049ada12a3fb24d4c14520b2172c9d64991828a4c9a4c5cc031a6d24ae56e8db28b7716ec4954989839a3fb24c0c6c305be21f24bbc35101e1255e90d8c36929318bc1639302928f398c0ab8e26928b46fc5b1493f80423d9c15648578fce1c7442b49359276394a498c34b225124a61a58f228bc7178c001492180f600fc960470f8e1e3ca248dc0bf150105d60fc81749223388c0ae8d58920328e45b143099e4e3c4c7128ef9061237aa47dcd5502ba387247bca392259238e001837f1d9d237e24b84fc91af39641758e4289db2d342768b76919b2c845ad8ff7169d231e5a184cb169d22fe40f8535153520164308457100922f60358063090d22b652b8d3e911f4c3ca538865841e1bc2430cb4109962d32276cb1f14f613b45ac482f969e2bac19c8a70902724142658908900b2c942658b268fe701d403b8d2082eb01dc0ba4089845e02223e6c46d24211ef61e583c71ead1e6e614874e8f2b3aec12e802125d91dd6331874e8ee303645c09080815b0bd4056476d84ba3f9a174c2e925111d2e070874a8e7b036c39e92e88e6f1cdc6e0474b8b0e2e0439ed0c922f51cde6de85351b2d1a46254800c88fb030c23e46898d121a44378410785d2127c083470f82c6)) (q (ReplayFast.packedGroup 6 0x2432124c49113d228845e48ff7089e20ec33287ad0b3e1ddc51642158e8e19f4303824913ee2c7410a892b0c4a1aec733889d20a22adc49181d30b3e23643194249892226ac19987470c0e3fdc41d901d0f860b3c1b089f10c0a02345e4821528360922125c9ab0a4e103c1a686070e8e18b487b83330cfa29cc58b89ff16ae0234a6b824b14522f8c0e28d428497085412587bf093240b41b08abe881f26ac19986bb25ee02d41d5875b15ca3fdc80e8735059d0eae57685a9145102d600c862d0e021d1c23992c3016a4efc163898b278d0cee22c94050a4e0cec1a1840f08420d0c27688cd15ee282441f93cd05ba0eaa276c6bb0d5a292c863860315da21b4876442186860d5c299850d09da10845398a1914d513b6299850d16b62c844668a09011a40746af82cf06b201f2210c6bb0d5a292c8638603162e43b4046835900fa357a057c283015d0cee22c9405048a149c19d842108873c5c532833f14f91086207829d853a105e5ad8af7068f0b744d4429d8d76438c3568889218e12645768733053a0d6405a8f748677149c984833b068e0d145398a6b0886283a19dc5270676103e5398a6b143229f219dd3090a4e0cea1a3cb5b119a1cc4210433b86762d6c590844314650cee41987c110f9091e1a385f8848b501422c8527048a2d1c58a8b4d048e40a455e4247913a2264435889e848b149ca0284590af6091412389f306762bd45ac8a070d062c7a19dc617081e2bfc19d4247846e091c57a8b59066e105a123c6bb0c2e4ea4207889d113e278457f88230eba243c58b91b927b611740fd85370a7a1334267819721050916a0284ed0a4e15ec358824716b2281c58f83411fee02341f2883b0f861bdc5188e07056609140dd8b6a8def1bec31292fb16d5091e22c86172752227444c87c31046404c6f383410dee4f6c58b90a90ba2091c58d46f78566381c44b46b188b214cc35a834b0a123c8a341c2dd213513b6293940509da2d1c5a78b15169a2234810903a89db149ca02857b09da4ea444c90130eb233644664679867a2ba2128c2511da502ce05992bc8bb703fc5a240a18d062dea031c83d01421e3441e89ad0142116410991fb0a2a24cc0318a0c88a71bec5358b1516362adc35d849115ae23ca204c6b113e1018e28a8063028242c42578a4302d223c441d880f0bb629520b4c409162d03d6248848f166d018e37d85150d6a42c4a0884af0bba018c5898a6b162a2c5c58d8ab711a2123c35d8ad680c712bc07a91232812018c974835906c6301c37b8a1681eb1f9c0be854f06622da434b84531efa03d2050c459107a084c8fd89ad0a2a24cc50685050e421c7c0508169063e29540a08515081223c480e889f095e188c36a4169a3f6151441e82130e3e1c8418f91fb0a0a1454460806321ee0d641b1861315aa12bc7338899202605a458988d1162d05a6204867902d110264ff8a7308122ce233cc6230c0a0d6433c8ad520ea28920b4c9f913fa27a450286230fc5028638f85050a2a24cc5068333014205049828a3511e220fc3d18a13032605a4523808d14ab2c4c07f8a6a948f27ac07f89fa942714542828a4314262832521ca7b148303fc5a04a3594e6287e07f8b389427185c2a0896314264eb459384531629284e5948453162d176e80285db18dd126e4f8836113d102862a280a106c6018c46040a18e0e0b4450980630142028c9748359063a008c00f8a1709362edca3e947f22ed285e5a68b5916622e5481a4a1385a2225c49a4a0d94fe282c5b781bb16ba42c45919425168923c6a2f84ea912f23c4312889693db387c72c49ada3f61d2441e49919cb205846ab4933a3c224cc1a58543030e3c8c347936c9267150c893489792664f8c15a889692672d344998b58931335540b08e5492eb1f9c19089389267243458f46b18d7a1bf44f589fd13ee280c16d84910ad61ac484f8ff492572c8c1b08ab691e328d45188a27145232545104897941627f448689f690671ab487190c7106521fe5ac887b90f62d3243ec87d205e28a243ed439142d21ee54890c6907b116430d483391121264414cabd205e289a413c6c312291a0e1a28a7e8c3747ec28e868316f61a0c5a7861b0d0628fc599467b958e24545b64679842a0f9c37e86790cf619fc7b793c08cf30f9c37e8fd7270e20ec33c8fbc8e6328cc1b08ac6868f0d141a389ec8d07186c341861b0e622c9c1d9881b868a29c2398ca3f218e1ab45364455873e115230dd1fb0e62186c9fe91fa8c37186c8fd47c191321d643e0881a8c3714545a3861b0a2a29cc8958d2c9037443454147c1a14e2c5a2ddc5bb0d072cd453f868316a116ee1d98a6d0b762c9a398c51516b5190e31a92a48c83438c4198a988c37145459440638142028c8a7801f00c6446a2fcca95068228322e7c6350559103e57a8aed192a2b92109d1fb0a36084a19eca2513c229ba07acb1f01ea0cf4503433b93fe0cec9db8abe881310245aa429d94e627845144213a3f61474109829d160603fc534429d84260a748fd840f15d642c42e7941f15cd173e1f383e515f515f62fc82b5042a0922207c51515d9084e8fd851d053a084c8fd433d811a35a2109c40f067a145410943ab842e4f82109c7490426186c10983ab15262ab45458a9d0c5e26ac33e9337069a2aa441d882722d10eae10982dd01fe) (ReplayFast.packedGroup 6 0x2c4c05a8b4113560ae41a6405f8286017c479901d113e03fc6968b4480bf018c0a1801700fa017c50f86b50152181c3a392f7063e40fc07f81948153054c05483ef0a064e2c893930d271a0b4452083ef0a064e2c986938d02a6449c07f890713f6289446f82b5145502a629988f702d203fc58980a913f505a6498835901fe2d1472d8b4080bf1ad426484cb168a2ce40b4874725ee017c81f819593f62cfc4048b1282d3054c31184cb10c220149d4889d101e1f0c411816916260fbc281938b224e0ccc986938d021905a61f190450bee4f6c20389fb0566022c307834b2869051673f81611ae9050e03e8a6d014303fc592406380c614748fd40638142050c24889ad002e018c8fd8729042614544998a0d002e26ac229840921c2290a0a1c9ad002e018c8fd8729042614544998168814326b400b806323f61ca4109807d126612ba00bc01714e2005c53e8145002e02842948a7311e640744498142828b01f45368017828a2d3c1a2807d0c3624240508b27042a2d1c00b8b4d11b60d9c1b48b4915d606bc5134017868a1ab430c85f508ae507466f801715122ad41e581fb032e065488a415b8436434a0a2c15b00fa186c0a280a104320d4478b8af705ba087c5bb88db0e8614a40c393cd1c4d087e30d861908ae14a45ad8a49279a10d41f38ad1107e2054439905308620c641cc85c723a21b2a10cc52916b623cc41d8839206e2064421852916b60f9c24886fd06ce236c5bb861908ae10c429b84a70cf5085629480a082b7051405090e301fe222481b88f3288d051603e8b3300fa02848718889206e14a4594849110ee17142e68a67157102860508a71014229f4050807d14fe29b469688990eb2050e8658a7681531144405904480b3188c02c835d23c64bc418a85d10442087c3258143086210cc1ce80bf015101661af805927bd02d69d4889f0eba22744118819101e188c8dc8c6f17be24f444a8f73208a0f1401c81fb017e133c84140a181423c5c05a8b51169e2bac3568670816b01f405085db016a1aec8718889093234b439983fd15cd02860a28363045a01f430d80a1271a054c9a982150d1e1a5c9ad833302b627d410c80b50d5a438c3e3888922ea2cc210cc5330e9e2cd45bd8b7516f21ab430f8457283a42fc54440a1814208645a38b4f103616ea10cc219166628fc5ad42198d5a438c863888922ea2ca2050c0a116b908563638dcf0c6a0d8c2ad822d20161c1c299938d02a6125c170935b07f2461428884fc82b72d445a78b4b239a438a050c0a10b762dea0a2c07d028a02d48718889093203fc5a286bb1a5a1cbc3128a22828b2d445a7912b1051042e3988b7a81eb465c378407d8a5e01f2059c9f30b1e2992046d3e316b101f6a02807d011a02cc29380f502160d345758b4714e226ac19a8145042a2d3a085c34d1356042c4f58a7314ca29f441a901d1091042e1a184170d5a431c50f40f58a4e18241f59119147203d45a38a7110662d3a07ac6bb0c120fac88c8a39068603d44f58a7d0216283a07ac0b50d76438c3568889218e12649d28a28816701f4046940508b2056c2998527016603d45a38a7115d62d3c4178145042b17247b8415b8c5a0fac38087471356006412a892481eb03d45398a6514fa0cfc4d48677218d03d678b829c816711b4433862d07d64bdc81580031fe2238c1bf80b30132142c749408d811a50145a68527168e185c5388b3701ea1acc82a8abc82171894169408d811a1164a02852700fa042c30683eb02b6446410a8b5914f62bd436f8346842b185c9d4821514e62bfc5324215913227cc07f8ae915a22ce20adca432752227444f87c30eba08544f58a73141e16ac122857d02b60862122c159043314ec2658a6e842b4ea444e87c301fe27ec1a0810d944a27ec5d28b3c821714cc3a7834306ae042c5ad8b770b560504086814526a22bda086c2d118c63b5a085d06910fd023622c94050a4e01f404683eb277e1aec085867901fe29cc53d86bb07d64efc30b8aff14ca03fc33c410b87d64efc00c87010c22089c7dd8fb70c261b5444e889b113e1f1482887d50eba290c35d810b14e6283c53c8a5914de42a40e9836112462f747bd410b8d7603fc59c8905144a2aec59f90a905b6074c1b0892305fe0bf4086810b06060fa42c58219095214da046c459280a1aec293808d042a2d6c5bb84910b56430c0ad8843118e14ea10ac34506f629ca046c4590a661d3ca0286bb0a4e01f410a83511996331c8d783ab0922430c444808d0e222bda10ac6110d760fac383822722323edc4dd872f11321d640468a7d016b03fc5a1408da0d221ec320407da80a1bec22c82450a4e085405a807d0d6a181c3a389ab168e29c458a89fd12160c7c199834d07ca02345a5861d048e289c80583630ab6381c66d83f3056608c40a08b4909d606ec81c883a848f0f9497d8b4880fb02d429382470a6614345a78b4714e22c544fe83570d5a3fec300808d06b213a46af807d15d502d6293824913564bdc05a8b47162a0ccc5758a2707ca05143f684ee8493149c5a78b4714e22c5440d86ad0c0240843b084e90c4a2bac9848a26842b1164a0282450a4e18b437d86bb0676181c3a389ab0666103c1a6824b09220854124900b1c0e336c15983e110ee20ec41c84090f86108458d8ab7122a29aa210d3330b96))) (q (q (ReplayFast.packedGroup 6 0x1074208802b201641ec11686a3083e18d415a80d925de4b7416182450d921b8c6d48d41098d0ad6116907b054e34247e582d6848b03fc120cb2516822cec59e84570af100ae8f6874f00560b447f580191f7621bc107863d047f0ea4972402b8e9e06b40b891ed005600649b692ff01323eec119c6a322de08ac31e8203886e1b8c972402b82e24b040e4805305ce00ac624894506fa22fc25a82451ded06b622f82131f3e4db49f992fe832b20448f680170a3214ac5fe819520f606bc10181ad040e45c2115c6c90de204fc49784c684070a9c7e581ac835f1a8c36486e7232e131c0208ce71f262f2c212811911d20a9a0cac01705c214643a78195035e0b440eec227217106be38081af003208520d7c1c9035b207c0b088ac832b005c17085190e9e1c0429584a50dce1b9422f873914be34640ca8127063645ac1e5821519ae4544a3d8535093628f4120419583f6364c6998e5d06160a1c3e583cb08b5055617080170a321d3c38e881123da14ac9a8832d12620cac2f7823305a21a8c0aa885727721074632802b07b20df20aac32d002e4d4411991ed102217942cb93e906561464a5f8d9b02f64a1c8b881af115a38440d6823f13d1022600b85190a120b843a787150e321c74295808902aa0cdc5748ae715f22bb455786b30c4643020aac185002e0b8428c86c90e9e1c040ca807b02aa03dca3284470e6a329a0cacab1030a005c28c817105c21b243a787010a562ff40ca8989040a0c8c2238d5b26e212c4346863529860a9c49b8c19036322fc1224195802e14640b88bfd030a0b84364874f0e02081422381950c6a077208cc2031ecd022600b85190a120b843a787150e321c74295808910ae10642088119066e0c545738af508ae2bba08cc2e1002e14643a788570e0214ac0d881190456319208cc29d12ae005c36484a5096606443788119097e0ad4367925f103e09140968dad117e08d61e38cd68363255c17080170a321d3c42b86c90e021b940d8822b032221d408b90888457453c88781dd81fe2ce45a28b3f1f5e2ba2092c535024906c62958c6508be064408c8117098612fc18682030b3618f435281b10469022600b852b0a320b840c9831f02ee05ec00b85192312366ca5f850905c21b243a787150e321c74380852b01123e8c20886f103ba08aca10910f0b7d08ae153822b04464cf487d422b854e035c94390c9127d077600b85191f4605dca5f852b094a077426380ef040a37a4779870b1d79077600b8419083a05ec25284bd040a388c6d58f0d1e221e0c7874089a312366c05a94bf0a121b2419a808904564794a1086f1044647ac0ee917117ad077625e8c4903ba16fa115d4bf066a02248c48d9b016a1b24153822b10a22f5c85d85cf0bde0e4c5878487084908ae0d782a711f6122c624822b034e0ab413a88ad1c22184c11f82ed141627c482a89fe866b0814488431f866e2b9c57c8af515da017c577431b82c2357218cc58d0c790c560b1815f1c110b86296801685a701ec1948154857323dc48042b59536497c352921b187d0a7670e81571ca9092e86b91390da509261e384d4848f0f4c91a424585d63a6a10fc50b043337ac75f870b1df10856113860f1cc23a2c2f84197a772065a021c0d90086107a109c065143906be6a4815d1c2d065e1a8835726be08c435082e31ffd06569b881850c22422c343415b98e2419c71e414382e23992086c17102fa24c205ac0530f9101f631790f9058e181c3c687470815018e30683fa80bf115c29e88451086404c1a94017802e174a02cc3951055005e0318143002e016402f819514e60f9c479883b1072206482887d50d6a1d0436292c9141e189c03e8a7b08ae004421886ef07320e7c1808a790c62415c2ce835906ce29640e68a650d860b7c17e407d8d8a1d049648a0f015229e456d8a5880bf01640318143002e01f40ca86b50e821b14964805f14a20ccc05a83672222236c50f88f310761f0c07f810d168102d636287412592287c479883f20a603fc512815b15d1017e36287410d6a14cc05a83672222236c39f905711ee184c02f849107ce23cc5598196816b1b143a092c90d6a14cc05a88f7035e1bf424888f3107620e441f905120a6085426486eb0b3e13c4109905706b23c64557882715e108564799037108620fc829883b101e0f9c80785390426415c1ac81871e322b9457a85f7080e00440ac8e3484272bcc58e8a2f066e0b7483b41af95da2d6458b8a290dfe0cdc30c83e3043620745ab905716aa0d6454387e9110902d636287412592236c4d580a906b20ccc0d788f3107e414c78c80b515e506be18d8aec832f2c7450284511791065629480598286016453f8623032a5164539419580b229fc0a18063002e29bc35d84cb02d229ec3c680a90a0629e4535839f1f8240ca0b4c4571ef502d650a8aec81531d1c314867c80bf2c5c4ff880916ad016602f814300b203fc5a28b390d9a2ba202cc0ff00b2005c02f806302862d1457486bb13c202a4281878d16823ff469640a995d2018c0a186bb067a14cc00b807d162602a405a897126d22d0430389ab0e8e18bc1a682c70cd5016600b86b500be018c0a1807d0992132c40984f5168a0b7419b86bb067a2784054850327161e341a68861100a34b49ec889d11322cfc40c88230fca016455d40a98a66) (ReplayFast.packedGroup 6 0xb84015803f048a005c295817102f605dc0be874f0e3652fc35a86c900761bc406b834d0252099c124c089040a3a8206bc701297e366c00b9127284203e406b88ed045a0a9c2e790ba81af366ca10823123121a6c05a81df04ae2a145188a372616035c8649135250e0cc46db92210d460c6443c40f9892a0b8c07c4235997e32f46ad42339df239b46f5415d9abe0574712417f964a2c4c5a28b3920362d0a0a2c4231f263a3a094c20503cd03d63de83c91eb902be111823304e5014e76c8db51dfe37c448d8ec4807f091401f802b002e03c401d824500a600ac01f87e705c2005c29586c90e9e1ad406d9191051a03d2043c0031886309c1c08d02810b1e0404286e51372021c0578127114502be6cb80af1c8902163c089ed010a365c722868511ae0a0c5084085847e317c1dc83bd1e8900fe01582e1048a051400b82e1048a00ec3a7871b0d921ad43808053005604a41a6803f0032021403d92d50a562ac400b86c908fe325c07082731832084c3784129802e00ec36486b5094a0d2c98b888f12ea1be40c08129232e084c2958486825304a44c881f902de0a2a005c28b0502002c131416f85ea2f62029c02b00a603c4029824500560b840a2c29d1c190166351849505a5014e029824505c2005c3a787170d9200ec0a18857002e014c02c82e1048a00ac3a787170d9200ec0a18d710a561d3c38d9197057e0ae2046c117061901660c3801705c2091402986c900761d3c38b8143005635c449c852b03020614015899100b2005c2528145051614d417a816f011a115c7ef4059802e12940948991028a0a2c12482f500b1050e130884b10ca501a029c02b00a6383412280170076014c0158245002e1be46b887e7094a05140a186e510be07ec3228b630a6a06140c08d7f06160b6414541439ae205141e386f90fce2efc4c8812903f205fc29a8187030a06040a18d7f046905fe00b84a502fd08d6766828a82ff35c40a283c702521f9c5df824919ae20ac11a879102fe220c145405380560bb402980f085db091400b803b048a014c01582ed0dca4c646038017094a13ec5b182e70d4e39fc0fd812b05ca06340c582d685cb0b9401a8dd085af42f460382e71cfe04ac0c884c305ad0bb6029802b048a4c644f681f90252301c00b84a523f20b9c176818f031a35fc17242eda63227b40fc82b5229e062c133821485cb39fc6e882d985ca4baa16bcc070f020b6215ad0bd263227b40fc8c07025212940c884c30f020ad416b82d98e6e0a1c16c82e78a6a055c71942d99cea39fc99084ba85af317c11a4053848a00ac1708053053b1d3c3cd809b8c1e18349824053802e1b2403d824500560b84252833300761d3c01f86b506420d2c490914f00a602e41098da1091614ac0c0829d01120b5c77585ff0e6e0a1c16c820f01362a9c29a82c285b30a9c5428a3108ae288a16bcb6715822d4c5958b8f202a4152161cf051d4e382c6fe42b5878e0eec7a7429d82524d5472c8e7b1ca239fc6e881f901ce0f1c136c2f5119d09ae1538257149a28ec52283b3149d08d60948cfd1cb239ec7288e7f1b2e07e41e38234848b146400b403f8e2e00fc1a64241806a410a11fc1571c5908566e888d71cb20c147324203842a080c7aa83c51e7908d60198a1a842b0f1c10a4233a1f63da41534129824e04ac09440b7a6ee02dc21241298252395a115d1971f0908561e083c91e8d083e8b78f691fb1080e1e183cb1e8107765608b6716a650bc595405f81fe017a0d8c4dd09b601ba0d6c0b3035906be5638abf15720ecc564410d94ea0c8c5b38b2b16a6043457741ad86d60cd20cad08920c6232a0aac535046902660978cd6811b296c1358a62805700ac17080170a56022653f8a6d14e6296453786bd090900ae00b82e10a321d3c38a87190e3a1c04295850900560d640c7818d030e05f442b841d083210440aa8363293a06540448341035a089c7dd92ff065e18f49f98099011906b64f88a0b13fe280427389fa811346ac17080170a321d3c42b852b035a0a74044822701323eec97f8233065d023635181dc8113372c67e81c905ce2a6c4a2808d28f606c421b86e304da2f8412084e7011106b636486e501fe241c12093f318ad06568d582d11f8e3fac1298043257a083c197863d05c608fa0aac01705c200ac1ac852b01fe2ba459c8b25168a04361f3831681133fcc173402b802e146428482e10d921d3c38a87190e3a1c042958089102200ac1a0810d02aa05040c2818102a206bc2088195201641ec11682d90d46107c3098635056a036496e82c3040606b426e84db120506b6263839901fe06b2101cb6116ce2cac5a98b3b0d72405424790ea835b2ce455d8b25168a2d0459f8b3d0d7a0f9c22b85a109c1017e59c8b25168a017c5a04195a3da1b243a781ad032a00649b680991f761a8c31e81dd07523b2c8f88fea83bb08ac7b48202832b27ec50589ff1402065437a41af85c2005c28c874f021a20448f6852b17fa0774805907b045a06bc6e5821521724bb464489f9140e280422b8a9a842b08b413d91ed0e023f641538a5f042a173c7b38fcb2986230c8bf8a9b0a2e1ce20eec1dd032b126c5054155802e0b8428c874f1262291a086c10d148d00ae17080170a321d3c38e80891022142438a87190e0214ac0aa8171030a06040a8819525b6)) (q (ReplayFast.packedGroup 6 0x644010808307e2025c1ba92010be209cc32b80b682b7005c005851902dd00fe00b8519001600fc29186c90d6a1bbc01d8d351b65014e116905e807f00fc0058017030212e40c684c500a6056c1a84053802e00fc0bb81810a32055201fc053007e002c00b851902ba0d440bf917d23ca05c4476868f0d2e1bba0bfc15d007e0d5c130801702cf146400588c125224df20aec053002e1464295803f001612940ae917d231205c40bd817d04f623a40b38ded1b623c84713888301824f420aec0170a32148c0058162827f47741944053802e146401f800b002e148c29586c90a1604fc06e91e5231205c40be86f30dde014c33085b30d1e339c1d78a5326be008c1a884431d26057209fc017001600fc0bf835700760b3416586f3027e3504029417f8a46058a01fc0170a3200fa0bac2a7040905be2f08bce82b71bbc347935e807f002c00b85230a1600fc0b8817702fa056c07a403f8016005c291850b1e123bbc0fc84a502de061c0c08f35007e38020b7c00b179d059e22191290685058e285870e82bf4b6c08941558bc203c2094c58502be383a089cbc702c6059c69e410b8a6a05846bb40f9a01a261c39340f59c72057c79440d7824609b2021c0431dd102be34380ae81632f6c61840a78a6a055c71a406b9c1e16646cc40538d921a5426340439dc6369476f87831c350106128827e8057130425e8246801700ac005801701f20104089804302e2383402980a7030a42243a3805506a20d5c0a68151064a0c9c7ba825b0431014e02080170a32010c0b881131c1a00ec0208017008605c40898e0d014e14ac291802b0016196432f86630caa1b243a3868d0fba369c1a892d519ce035c21193fe8087044c02080f9002e1464015800b0cbe1f9ca5e80530e8e010a029c02b0e8e005c28c804102261f9c005802b297a05dc8f280f90cbe4d3c9af84430611010e1a8803b269e4d7a020c0f9002e14ac28c85230056002c06c80f500a60834046918d03224b74a0a825300b21954291851925ba03648b180430cb2198c37386c90dba369c0208ce70b6e3a3c2f583ed0d4a0ddc9b840438a161c0400c804280a704a402980170a32002c0b891e500d603e429585230056196432f82e1008e1a249a787dd26be19bc96f876d0491014e035802b0016005c29580f501b203e432f82e10216060496e94151eea0b2c02980b102aa136c0d884dd1baa377c4754155a69e433c102410b8056002c32c865f0caa005c25986890fba512c07840f5980a3192035c0170a561464015800b0caa05548c491e502ee03d4380810b008615d42b9869f0d2601aa0aac0170a32148c015800b0caa142c380871d0216010c00c92dd05dd042e38080d9263e006496140f982fa03e40c381130fcd03e6005802b0cb2198c32a811301f2029ca258c8100060dfc2db40f98226061c0be80f081eb14642f040e58b220782058d0231e2501ae1d784c6801700ac3a380170a46002a029ce5902c63be2005c06b022600ac00b8519030206140c3817100a6346470686f912720d5c1a8832700760a2c30582730616083c13182fb0015014e00b86c900d6060429581130056014c37386e50dba465c10992c122c6182c0588707044e0914334862901ca3d946d38493072502c62218351268a125411a4053802e1464170811300d605c40c38185030214ac01584a51b960224058870700a60d5c193803b04ce091474682151d420b0c67e8155154d014e17080170a56022402980ff02fd014e1708113002e14ac0358181030e14640588089030a00ac25286090ece03d41078053043e0d1408540f5a5fe3a841a18e8d046502c622183511df206bc6f582f51e25021606d88ee80d7005c28c86c90a5605d4089802b035a0d5c01d860b00d605ec0be81771b364624a5f935f046211a49a786a10d46232432684c714a63eea035c01705c214640898175035a00ec1ab852b00561f9c133806b0316063426193191eea4d7c4a18f6d010a1b948cb821d02de194c0cb9202810b0ad432e934e80d7044c00b8519035a0d5c113823700761b2429587070056129413381e7063a0d8c0c780f926320c2c035824519fa301c10186e50dba465c109822b292603d46c0821d01623eb41728493047e0b9c1c98085085e286c6e042039d1a080a122c653053645ec4b2420386164c6400b84a5180e0b9417391f880d70c2c98c863f094a01ac0348055027e1b944dc81fb0432008c01092bd0726077c25b8d81119233f46038203075e0b94820913d047e0b9c3cb8dd919461a746c642198dba3e241258fad1285079e9dc819124e23f3463241ad802e14642529351235603c40be81771b3652fc89481df068608620bac3510886044c015863f002e3b5471289770a3205ec0be94bf1b5e3c4c0ba8ef882df03c4199931909660b5c13541298e8e00aa089c0170a32148c089802a81af1c1c9bc402b802e148c015403f824605ba015c245007e00ac170817102f605f43a78d9b0d6a035c7c1879b1e4617542ee860d28420ab489181ac81af0b84122802b007e005c295817102f605dc0be874f0e3652fc35a86c900761bc406b834d025209840f383230326017c044412985c209143a7802b007e005c295817102f605dc0be871b297e1ad4364803b0de2035c1a691891b3602d40948223015e173c6d491348253) (ReplayFast.packedGroup 6 0x240cb92150e3a021c023c511008e238a0cbc00923f5059e00189d5138904a62bb9150810f524c04386e50012002c2f486a10aee059c1978151032a08240e18019025106562f485d704e221520b3c71d025304a4285415d805e30fc0668c30810f4854004800b00060dfc63d89c48013021c004868b0d26059a043c0090a9a021a044cd0319ba342a043c00900060dfc2a0808700161a4c2eb85730d161bac847815d011250443ef8211212204d4050847112820abc1a1802b195e32e4600862121e1059e2a686ee82bb113c00586930bae15cc34586eb211e167c3ef8211212211c423b847b11760c4445b88b1115e1afc1cf83e309c102c645c88b5070e22ba043c0090a661504043402b8056000a004c0b10012050e3ee8131801621a204bc27700060dfc2f385d7084a524462989af12da06ec4a940958a2a143a004c533028a025404b80091295025e29980950dca057204ac5730aee04c40a191f7028a100404b8015027e025429981670a86252a0a8ccb919ba330a030c01500060dfc6618c53180218840fb8060828704c44a587450e9a1d2405885330bd21a84197814302a105fe62081b71821050e2ef869f0bd21a842b98577226e47dc0a182ab0552531c142415182fe17a4350832f0016000c1bf85730db626844c785a1294652a468241318bbe175c2b986e5032a10040a88c3d0cd604c484841518dca14cc0a841958a661b946238003293e341a0bfc003186e32e41c08c1c82df04fc00580032082247c4188c4102aa2532053c0a7291a07cc62741678016247c62140af815e0e446204163807200cc5f4414580060f041e18cf4828751941b58735028904fe0939258816304fc3a685330d261a2c058814302c61f7438983b70013150c004416380060dfc09f874d0d261a2c05881430a661b9462581630013002c0018d0319f200245e840b1827e1d242f485d702ce02c43ee8357232609ca058c533027e000c1bf8163010e059c5df800b0bbe17a42b985770aea1b9462591f7105a060428c851b030a0c2c04b80b1123e0ed415585d912c1059e001837f02c616dc09f874d0a66059c3ee947f22c6021a0b3c00306fe058c2db9271027e1d34299800b0bbe17a42b985770dca312c8fb882d055602c4918896882c7150c09f40b199fa02c47358127123d05760018d070786002c0018d0719fe00245ea413f827e14cca3b815082b730844cd4155922e000a0a8c00b00060dfc6838c7b188e31841e1812b12de22cc4e3802f03721da20a2c00b000633440db8c1e827f177c2eb866b0d261a2c375949b0ddd04ce001837f18f6520c4aa4131a1460edc005800306fe341c63d8cf121e23032094c5290e9d044e01d84e2821b099ca26410b88323ea207cc5e90d4205f4a6440f78266006400e40b78bd21a8439d94c8815f04c40978c32814f523463e40a192820d5a009c7b10fee004a04bc037006a2fea046c26722a1022634985df0ae61a2c37585670dde0f743ef86d727d64242041c43b090101f6a5294831405017e3c88bb280b3127c91140218e4240c200fc0df1f55006e010801b003e08a47e140558252251a029c3d5090100fe20c920280570ee41e18cea802f10fc34d400180020042005c03f0016005c2918519005601640b882132582020c35a808d0076005c364800b01061ad4375851900a614ac49b80590056005c03e803f04264b040c281711a2a017a029c01700b200fc03e800b0a4614640b8802b04264b0404186b5011a1b243758dc300aa05447f88def18920c941939197030a061c2958053090e0164015801700fa00fc10992c1030a05c468c805f81061ad438386c900161bac6e180551fe2148c28c808d064a3eb40c0852b0a5a12944b1805f05760284044405f9ce236646e990af001a39da029c05300bd023669a8e0c81070164015803f04264b040b8800b06ae044a03ec02b069a01640b8803f0016044c035c213258100c60f8803080b3016400b800b007e1464a5f88c080bf02a468081cb0365016600b8519007e4e3c00b8519007e002c02c803b0dc203e40aa4059802e14ac02c870702b61ad4364800b0dd600fc6e18211011a00ac10980a3201a453c0c8831d00be12f4245835920ba107400e85190a4614b425288fd00d6029c0ee405f8d9221e4a2286a480b3005c01585190016016435a834d01f1016601580170a320d540aa402b801601640158171030e005c291807d23c21464296852b0032183c744803b0d921ad4375870126e206140418651126e258c08680890216017a041cd67015e081203ec059002e00ac0b8816680b3005c364802b0a46002c02c870123c2006435a80f72689016601581850302061c0b8803f046e005c28c8523001612940418059282a099c2858dc51d063cd47008eef1d56220c71b828700f901661099163044e053403d86c90302061c29585190a4604fc8f68059032a1a3c3508055027a21e43758fff19ce142c0a2864f1179020e0158171002e1464291800b06a2058a03ec1f30fa21e62015c0170a3200fca5f80170a561464291852d007e002c0ad870123c2183c00c919704261b2435a8e89095a00ec3758211011a142401588c104b2025c20f88e10c6a4242015c6c90d6a14643078e8900761bac108808d1b86084c00c91e10e0214ac29680a900fa00ac1b588e110f2)))) (q (q (q (ReplayFast.packedGroup 6 0x4e3c3a788e31a4d00ae6438c7505062fb200cc5510009001e345869300321bbc00291930056000c1bf85b70016169c003402b8d261a7c345871d06a2368407c401993060012003c00312e625bc1c3896c800b001400c8007001649149344005803241c400240198032310c00c8005007615dc02c81c9046e06d401586e3007a001c2eb8c290016049c00188ab133e265c1c28c87010e208202cc00b000e00ac934403b800e0184015c007000a1ba400c8d9f0075006604080190832001c2f485d704ea001402c86e30aee0724121815100561d1c1a1402b805615dc00385e90bae020400c841904ea0724649800500b21b8c01e80c50016000c03e8973070a25ba02cc007005617a42eb80810032106413a86930aee1a2c376944d0bae17a413a8c9316fe27aa015c0070bd2175c0408019083209d400286e70dd200aa00cc0050016177c2eb857700d61b8c3348059036a072400c89a30016021e2b9857e80b3000c1bf8059000a01ac371803d1896175c2ef8669000e0574649807d801624744528c9f1d863112035c00700b2018600586930d1621a437640599b3e001437486e70f9e524c005804780060dfca5289de807717a42eb827100060dfc65e8c871a163174a39823c805f48c4007402b8252004a00ac0b10005001e00385730aea001400494230016000c6218ced005e00e41dc80150dce1b8c64e8d0b03fa04b486f4015800e3432008c00b00060dfc2db817e801f000c4e589df070e26ca004c4d90075001e004871d000a001c2a9803b089e0ccc264800b001e5194008874313b2277c4f38537111623e2007c00f0ae6411c4ee89d713a2278c29b86bb0d524312007c899113e1d643ae853713b50026349868b001e1bb48c9800f0016413c4b54007801e0024349868b000e1bb400285550e3a011a004c5d70bbe001c33480050d261a2c00786ed0aaa00ec00580090022268a004c6930d16003c00386ed0e3a175c2ef866911520012003c0050dc600ac0038015001206b2015c5df0bae15cc922820b0cd651a2003c00b001e001437180150ae615d4004803b2846001c0018c4719fe31846158ca103ea46ec1264015800a1b8c1ef85df0bae19ac6db80090225004e2f485d704e6000c1bf807c801f00242b98575000a00eca1186e90dce367c005800306fe52cc63c94a513b9002629f80058026050c0cb8005002602bc3ee868b0d261bbc004800306fe175c2b9802b0ad20de4a4583dd00ca07a427b87af07fe100400a829b001e33b402c8d0280571c74948400580261f7401583790416001400580031a06327462e849f04f100ae00280090016000c1bf8060800f058c3c487ee800b004c05787dd0d161a4c37780090016000c1bf85e90bae15cc0039193192600141bc948b0fbe042c0f484f704e20ffc043894f12e625bc4528c13070a118ca57400580d6004c3ee868b0d261bbc324868b0d26004c37787dd0cbe0acc8c98c930b3e02bc004800b046e00640448087028a00bc935802b01d204043c587870f6600140fa9236800b00143b140898ae62a7c5508a8d15462a94357861480d7051400987dd2326324c004815d014e01ac04488e702dd01ae6208c1102aa01aa044c15d001650a4935400780261f7434586930dde17a42eb871d000e0de43ef810b041606f2035c8e521a9001e345869300261bbc38e800900060dfc2f385d7284e1a2c34980130dde1c7400487dd0aee144405b83ff00d60434003406b8cbe1d3a003c00b0026021c0178145014e001c035408782aa2462003c0a7028a002c001926b0056001c24f8c9b049a46a40b2406b802602bc004800b1226021a030c5b70ad2059a015cc5b0a6a3162009c0a118860284005800306fe179c2eb8013085205fa009c0a1001204fc035808901ee100406d85d7002630a4372800b0d261a7c34c868b262e067c14d800f005617a435085d704e2018410687750cc60b54685813326d633944c740138dca004c046419f84123132046c00306fe179c2eb84290103002c0bf4013805e15dc06d8401282a023498b9163053608dc1ff800f137a00ac685800301021d8c0098c5c826727044e4834e81ef3434050c00b01ee1b9405080190e3a1d1c094813282a3000c5e28c531c76330a099c151133e265c4b58ce5226503de2eb80a101ee3a22050c08900124a42044c0a11a1a1b9403580890266310a044c00b0cc60222099c0a11a1a1b94017800b0006340c61383c3093e02044598958818b00bc61880c517710286035800b0d2617a435085d70d16028400c80f7065e1c944d586e5111e0544094819481ef0064004806b01ee002c34985770d161c748a886eb0fbe04ca0bfd22900050286004851107fe142c03580f70bd21a84050832f02fe216474c87df035e252a0bfc003186e32e460e8bc5093e067a050c0090a1601ac07b80a102fe06be294877482ff17a42eb8d9f03790286349868b0dd61f7c10880a0810f002c0bf800280d701ac2b4806b00060dfc2db80090bc501ae043800900d506b6279800306fe179c2eb92910a12006447191e9258101ae27992910a12006403588e2810f021c004800b032e485437281ad00060dfc2f385d70aee06bc89b9495084a0e3a0d7d4850bd21a84197814500060dfc2b98855003214444d0898f07fe528c0178fd524d616946728006835b) (ReplayFast.packedGroup 6 0x106420e8ee91dbe0f040d68e53025a032c04f81890eae3a44216913f0f6e082c0ff8c651d6a089413d818f031604540ed41ad9dc6019c0bb8de3024606640d68188833305ec89f409f9dc60dbc1e0803900ce07a4034806500da04b40658beb0eae1fdc3db91b71de2412c75a81a5031210b489f8c6504f6027a0c4c039078207a43ab87ff244601a403681af24f64c6c2fe942a813f019c0f494df03aa378c17981891db5019e76982110332019c032806d00d23e1475a8037036e394c04f8ee9019607a4093800b21bd027e0cc806d035e027c01f8eee813f3b4c10482110332007463b8edf00ce06dc7298ef100ca01b40348f851d6a06bc216809f09120ffc0d88ee306de20048fe41b19da6066400e8065035e06dc7298fab013f10b4104821118ee019c0328ef103d218fc492862d234e027c0d8911f1c3636948a1877d100616c200ec1af090620dc316801c80cf3bc40d783c9078a0efc7748edf1dc6120c41b837100cd066676981b71ca6019403680691f0a3ad401b82111de2354c0cc81bd031a061c0c78de31c3636940e183c907960f141df8ee91dda3b7c8ab8ee28387030c0f4806500da06bc3ab924f08c6423477483ff24e610b424041bd9ca604840c68de2833306dc7298d5304123a44032806d00d23e1475a81a5042207a476d81bd1b4a06640c58de2833307a4032806d00d23e1410882091d223ad40d281b71ca6354c76d81bd1b4a030c778812103323bb44e1879702ba06760c28e1a833304846a980c300da01a40d78507033a06620dec0c31d6a00dc7788073051247fc3be87bb2362075c17d8583044a378c1d88eed037304bc9e741b7835e366a0dac1af191e26140018eee83670f7482541b1818602f46a9911f1b4906be00d8eee835b05ec6f2419f80da07a41d6836d214906768d287a4832f0ce44c64195878e0eec1e08eed1dc63b7c22584b5079905fe0c58da4803b323c06d841501d5000e915801d241200fc305800282df039c8bc82eb2815059e9f389a482cb0d7c850416380ee039c3d287a7211a1e443ce87870692220c0a48c5522e61b0c1fb415f9f3a069c7b392a482bb03b417d810e808f01cc01980c3008e247a0aac287005d05463a091e0829f1e5c143877f0691050e4d58510827f063482b40af8016256a04bc9a71336025c4cb4087934e02bc4cd401b810e006c280808d8016266a043c51d003614140058143010e04fc28d8997091e023209fc9b5139a04fc4bc408d931a25f44ca86bd0119050e2a18142828b16044cf41438036002c28289a71326006c00591e1132e123c37e90cd12fa25ac4a8899f0d7a0b6c42640878016006c2828993134e146428d80870db20f9437e89a3132e25f44b58f6b05b630b441d8a87133d04fe05489e50d66123c37e8f6b085620e2099c15f00a904c64ca89991a1e2682046c35d270d006e2a0808c8007000c00d408580060212094c0030ee1044e001874a821b000c39e410b80060b2203fc00300fd041e00182548203000c7ff40f98006459207bc003053103c6001858681d7000c96140dd800640aa062c00326fd02de0019300816b000c7c840b1800631a2053c00323090256001917a8127000c2f8408d812a023404984ff1335024e28e808d134a023404a8093132e150c46e86b9014e18248ef89a0814f50c428d8519014d02be4d1945d1329029e4e9945d136d02867b1897c812f50c44cc4093934e02362998519107902263558996810f185c31189be8103256c1af898c80fb04840ce406b8c4a213a033c7cd09f101860ab9428802f153c00b40118246004202cc6350c55011e0198772807b1824033403b825e2fd2017c0bd212d00ae0938bf6803307e49eb40159d4603c2009c3bd074d00460f78306801f1abc340400781c20f6c7da4005801625aa001c007000a002c001837f001e15142a785b70029003e00380b50009001e0028013003200440038005001e037c00580031a0632f48c68c9d0fba1f7c0838c868033003c2a780048023001400880138aca003a008c011001e1f741bc8069000a037c83c4011800a003c06f814e801f00440078007000a1a4c3458557002600649fa8c6d0dd90066003800f000a155c00585e90bae15dc7d18d9b04ea070c00c809680270014a5e86e90bbe175c37386650f9e175c002800b0bd215dc7d18d9b04ea070c023400f801e1f740038130801f004c01586e5000a000c1bf85b7001615cc017888123121d340078d0b133e27242d08387136100ae6868013802600142ae800306fe179c2eb918d161e020200cc007000a002c2f486a10da20ca40ca401380261a4c34586eb000a462463540138a8a0012003c005002615940034013800e0014349868b0032004c37685631f46238c01d80050d261a2c37685631f46238c2b980090016177c2f3869f0bd251d48f28d9b01a24ae42d180eb055600ac4ae403b8ac6024a009c019000e1b9c6cf800500763e8c8f280128033001c00285df0bae15cc3718c6d0cd651a400c8d0c8077152c0024019800a155c6cd4007800a1a4c345800701be0064378894b02724ada00cc005000e1a4c3458bf10dde13441bc400780761a4c34580070de2252c00280dd0032463201dc5d7000e1a4c34586f1129600142ef8669007600be001837f0b6e175c2ef8669001600ba01dc55d0e3a)) (q (ReplayFast.packedGroup 6 0x24d2021c00d1ca600940214023801a394c0128de3024200746d2818500d21e9c0118d53126a39e2011c01d1b4a0034729805b1dd2063c0128de3030a386c076812100d21e4c0878115027a3b6c0ae8eb5032a032c01a8023019e3f4c7bb8ef10ec607dc0af8e9080d31e7c3c39093004a378c00e8da5001a394c02d8ee9030a386c07684c91cfa467466a86b300d2354c03a892d18761ff40a54069801a394c00e8da500b63ba40c28e1b019600946f1818f1db648ec769813d0046465c8a0405b801a394c0128de3003a3694011805b027a3b4c07380671db604542da87990f261e443f087870f4a07ac5da94611d223b5ca758d5280cf00740c78da4804b05fc00ec025003a386c03380230302378c073906f0105009600e8e1b001a394c00580bd004a12940c08eb91bc5009600e8e1b00ce00347298eef0016029401181af191e061c2798edb00d202746a9929112e2142404d8e470d6a2484208807f004a05343628f6702e9027609380730ce9020e76b800b001a394c05e82e91da5019e00e8e1b030e020c29684a5001a394c77780671dd24b6c6a980731db606046f18eed025e002c05e802f240e0d844d34083803a386c0068e531dde019c77492db1aa601cc776812f001619d4034c01d1c363bbc0c38edb09e6002c0528023035e10b429887db12b6415c14481e51d69019e0068e531dda01660d780478a6a47ea00ec141001a394c05e8e7d003a01063c387a7240900760068e53024e050473e844d001a394c0a08e7d017a48140238627085a0034729919d028239f40208de301d201dc0528c8b0f4a1e9c3ce90930292052c272848f00b244fc7748dbb281a00747eb8d531076273c9d8922480b306bc2618531079a04fc134940c808303a40068e53024e050473e804700ee02f401980a5191604240c8835900821e943d387ab211a1e443ce878701561a7401081490c4e1b0c0b182df00b2086c5fc87d6808300340208e5280b3129421681cf03a241043aa83b707360db41d68ee280af04f48cb84e2808f00347298ccf211a1e94020c141017a0102021cb8d1bc5010673e9204804304848a3400d82f605f46d28edb001a3ad41538289015d003600684a502ee378c0b88e1b01da05f40bd8da5006a008c0d78021008600a40d18059207a0ed477184a91dda01048744043801a12940d78043008e43a47764047801a05dc6f184a91dc606bc011817d02f60084343827b1b4a00d40f184691ece492c2e786671de208bc00f92871dd2354c6f287cb0efa4aa4769813924e9010e010827b001a05dc6f181711c3605ec6d2817d006a008c1db80431dda12a477183cf07a63ba47788de506921df495492e11da607dc08c8e911b0a0ab2021c17b004605c470d8da507b60f5c1e88ee91dbe3b8c1b792950541008601181df02e205f41188020808301dc1ed83d71dd23b7c907836f20d900860be8edb0046079482b8204801b05c470d817b1b4a01dc0bb8de301da05f476d800d1dda2ecc3cb877f00423ba46f2920f23fe0d240558ee31d6a09ec21680ef02e2386c0bb8de301da00347768bb30f2e1dfc0bd8da500423ba46f2817d1db601dc8ff8eb5069209ec77889c322de3a42010c1711c3600340108eec801b05dc6f1817102fa3b6c0bd8da5004604ec021800d01be0102006c13b004606bc0068fd3096a25c2006c17b1dd237940bb8de31b4a3b8c0cc83bb0019010e1ed83d707a2010a020d14500de3ad41538289057900860bb8de301da2ecc3c9878701be050426481af034246348c48ed3036a2fe48b98eef1dae50342099125238612dc31680210ccd008e0238edb0046386c033830103d206046f1804101ce082c3608ef0808f008c0c38e1a8047027c023802300ae019620c8eee80af015c0328ee9035e14d477684b515c101960d791fa808f008c1ff814100ce354c0db8e53126a04b44e790930f4e39e2011c05700ce019403681af00d2164c6d281b70106394c05e812d028207a4032806d1dd2046c0238023085a4372023ce531aa624d402340239ca6028c04e8023075a129407984c31bc503ce05e812d01da23d4120879701e645e476b82671d21046e1e092851dbd01a60348065035e046c0d08e528237015c0d784751dd249c46a981e90316378c0ca924e80af015c04fc1b71ca5015e0c48ee30072019c0f4812d02f2354c49d80c300ae046c774405780da015c032806903d2019c771809f0312386c0bc8d53127606c46d281af259d06c6061812d035e06f47748481036210b494d8ef0837b0eec02341b1835e16f424441799dde06c403681af191e000c2918ee923f614d40bc41b1813e06bc28441898302027c771806522c606240b88e528313354c6f181af0186061c0c480671bc60c0408a800b240d027e04f8eee83131294254817995c23bb204fcee30072019c0f4809f1aa6062472981771bc6048c0d88ee91ae60eec820875702e21e5c8468e1b241e03b46d280ad02f23b6a0d8c0670312394c0bb8de30246027c6a98ee308263b7c0b88e1b01da06c405d817b1b4906c61dc803903d206bc8208797182a044477684a515c1062604f8d5307fe3b8c01c806703d204b406181891dd2104c76f83b90a0e32d20c4cee300720eec23191a31c3642340c49273035b06146d24189830a44fa04fc3ff1dc600e4033830103d2) (ReplayFast.packedGroup 6 0x12c61a813b01be01a40f483c5077204046608cad0f7202ac49787b1192201ac628404b80a232cc02585531975012e02580591921012e65d856f0ad6012402b8bc300960ffc1c583c51982014465980c3011e00cc5ff80e7008a4a2423e82eb046e4714628404b81860144659803317fe039c02583b9195a11d45f283830879015e0288cb3011e0f6c02292db2412106401f8c1b085a015c02583b9195a11d42268be480af18b45d780c9017a31fc5f2865b087204a2025c08f00662ffc01a804519a6012c63f4051809200cc5ff8035008a15bc2b6856b07820e2c2018cbb178601446488dc7186a032c66286e3198207f442040518ade15ac02483c10716100c5e18cbb00a2371c61a40518232032c09e856f0ad601241e0838b08062f0c0198bff006a01142b6859f108207a40f881fb03ee319c63f8c5101b23f4c0af404b84fa3312024c7f70f4e028c61a804900960f040798cb280931fc40518c35021e32dc3fb87a70fea1e443ff803317fe00d402285710ade15b407387510092014402b811b17ca31fc0398bc301b202b46488007013632cc1e88cad085e0e8a056c03317fe07d40f785b518a2319c8b38ca48093028c61a87fb0f6a012406480c3019631fc5e18cb3000e324465d806b08321e54628405780662ffc44184a524aa1e3c01a804500a2046c63f80ad194a060c60d8cd525420c0c2998057192102b6069803317fe495407380ad05f6324463382971eee45bc66081f718a1046e0fc81fb192204663748cc0821f028c61a87f10f1e00cc5ff80e7093e002c6bc410180662ffc2b683c307820f141dc8cb719663304656813b01be06cc055892f18ce32440ec8c5081f7002c8b940a38fea00cc5ff80350ae215bc0b8817b18362f9407680a2806705dc2b8856f186a062c0c08be5183600cc05e807701d2055c3a88eb681e7023c90240a380ee1d42045c20d0115027600d8cba811f05840ab8bc318364b6c65d408b87aa03842ca406587860192035c5710ad60bac0e040658ade15ac24f838c809f080403f404d8402028a014c3d7013a30648e2820b005206a404f8e4925250116022812718690116022816b023e2ffa022c0451922048c0bb8bfe808b306c02285710ade04ac08f80e9196e2ffc026885b0ea201dc0b98be4809b1ba4660804f009a15b42b585ae80b31b9c662403784de268a000c001134a26544cb9007133d00064ca86191a3a0ffc31f86b501f60004391872b0ef21d0423f899d134e1bec03591d3073201944cd803719ee0162035c819023101962fb80650b3e191c43884990211019619986b507c617dc29189990d764704032806b0c862682035c26f12b624a4035898c80b30f8c30c85f7101e20644118863080e24f4047805880030004023c01b133900064cf853301f61ad44ca808b0e821c9400080470b3e214c4cb408b81f626541f186191a3a269c045898d01e6085c10d8221021e04041878f9881e71bec2fb80f2821f269c1f185f7131a01ac10b8221023204061f185f7101e208c20391b90b5a0162045c6fb0ad60f8c30c85f70232203c4118a870116101c02c834b04762542045c10112a20f8c30c88191046022c7ca895a820317dc08d897d0d7a40a4032889d0476203c7c540fb932a34742fb83ff0c7e183c4a8899f0ad6043c4d3810108fe046c09287190e423c8411c80fb12f90496080899d07fe18fc23f899f0baa265468e899710a630942cf85a1250a4a944d0411b990a046644e8109a05225f2080c01b02021ad43a48d1d133e0ffc4cb838702120e5c79f410989be26842d0851502b504063a4899f0d6a26541f18d1d0a8e04041ee84df0bda1bac4d089990d6e0422080c99f132e0ffc9ba863f2396040428a899a82030e1c2fb81011db9045626b898c821f1d04307863f021e03bc137800c81e703cc4cb410f81de0b42084c5a113dd041e3ac8d8281bb18dc06e403d8e020fac3168925007a041c1a64063858e088c9cd403d80c600f2080c38707ca3dac610883b0c8a4d8a07dc6bd00c903ce2b58387080a1daa045c823101e17dc203864b01160acc87e40ef8e82416a043c0871349001e8cd80068157466c5f840a5a3360402051d19b08c9027e8cd9296813b466c636409ba3363ed2041d19b08c101fe8cd8f8c80df466c4404069a33601ba033c1330e1d019630b8ddc80b73b0417b8efa80b318649ee40478d8a1d048894043934a110c0cb844312d500de41d889d1efd009641b862d2405008e1b7803903ee01443f891b708ba11e2010c03720f900762c684492315003600e8da5033a00746d280431dd2003472980471aa6030c010909300463bb40128de3024206bc0768159139e0ffc23a8ee301f63052021c0470042424c0118eed004a378c00e8da5001a394c0218e1b2426049425284a90e123b8a023c0231dda0034729804700b23ba2023c01d1b4a011c0118eed004a378c2548ee3035e019423a4047803a369493880231dda003472980251bc6010c70d812500ca3ba2021c01d035900860128de3003a36940068e530f26008434e819c80431e4c0338edb004a378c01082fb1d6a010c0118eed001a394c00e8da5035e323c2548ee30896319415182a500b6011c774405b812a11d2010c00d1ca600946f1801d1b4a00840ce40438f4e0034729801d1b4a354c0618043030a))) (q (q (ReplayFast.packedGroup 6 0x667958f21004237b408f8797002600c41d08ec11d3e069c0e34013819603040158e628023000c79080211bda039c08f8035003243a425281110f321e5c3f080291df6004c0088ec1009e003406681f920820eec94f8f1c805300846f6811f006a01bc374800d1e5603341e4846e802700846f6811f006a3bec4698013001a03340fc9041255a0f2478d80291e55006600c8e271e52011c35a92908033398c0ab80031e42032c0108ded01ce047c00c84a5114d0066731815700063c8406580211bda1c0c1d280211bda398c0ab8f2101963bec91d8f1505ee3b04030803311a5000e00185651cc5000e1ed8019005e00fc71380211bda332c79480031ac601d408f8049094a25c44af809107fe14444d58c72809b05f478a402f9c4e332c01780f4803305c400c84a5004237b4073811f02221e443d28e63009a51846b1404da5b63ca200cc04d0aca0062026d2d700cd0066731803f00420f6c6f680e7023e1c0c5c687651df600846f680e725122e3446980190f4a1e4492a82f71e750106020810280973cac6898ec080931a743c99093024201d44e787a107fe13942844047a52213cc69a4045804237b43748d1300b500e606580391e4100fe06180451ac500e606480c3017a00e476b8d631b6211ac02440399996032406180bd1dae358c6d8927118ca103420d80b0805f000c727402182ee398c0288055007200fc0178f25181e3ca40258047030206347138f15031604d409785931b6201dc0aa8ed7041a038404185951e560f3c02683490efa00840dc8ec103ee057c74f404d84f60a249718ec0808f398c0178f25025e00fc607853300a20604713818d03163c546d880770cea05542168ed7126e1bca017c18b0302389c09b8e6300a236c403b8127005e063478a815521123b5a017c0471e3a06047138db1026e0144017818d1e29011e09b803f0a6600e41e884e2805f01dc7318efb025a11340178155085e0a2476b8f21009a3b0201fc0510075009e77d81f5004d00ee0238f28804f009c74f40398076398c02a8117007100ee02b84b91e4a130c78e83bd1cc6129402a80510a56146401d8f29181e465c01f405789723c942618f1d077a398c09784a500aa01440c0818d0316389c78a8db10fe600ec0748155181e3b5c045938309a5015605e818b1b6100e677d84b91e4a130c78e83bd0072398c09784a500a200ec6698c0f1dae020c86f81fd1e5501460c0805480970f0c1de8f1b25a23c72024d11f046e01e40678ccb1d76094c1328e9f016a31941b9827b058e0a5c79590650ab23b0478d8f1d034a06fc8b09130808b332c06580c9017a3c8476b8db124e2453c308840d04a602d40588c6480333bec0968ccb11a603fc00c8f150b6a1e443d28b8d1cf202e406580c9017a358c7908ed71b62097403d829f052603e200cc27b025a006476082f703de463c3d48b8d017a060c6d8401984f6071414a8237003100ce0d381c522de3f1c11b827b0033006400640279df6332c0f781f903fa3b0476b80271e5500ae0bd8db0804b097ca264013840e01fa003c09d00662ffc0738007196e012c5d9879300a215b4009856f0ae200cc5ff80e7006a1d4c0248ca900a20f542418bc300e632ec5f284132599001e0388051008a30d4012800717ca015c656803317fe00d40718cc5030a19743318c1b198231fc1df81fb00550116003817b17c90096028800708822f92003c56f0ae200cc5ff80e7006a00945e180730ea61e4c3bd875100ae32b4028804500b2220c92a87cb073609ec2af81cf18ce45bc628811b03ea31fc0038c9080b300cc5ff80e7006a00945e180730176019202bc0510092455c6544025809232a402883d5175e105406d8071237a00940754027a416009c07b405180a2061402b405180ae32cc0198bff17ca039c02c8073178632ec0288cb719660124654803317fe10748819285195a01ac252853f12e101c62a48cc480af32cc0198bff183603b402b8be500ee016202bcc1b00ae01c403a8bc3019e01240478ca880af015c61a803317fe03b40248ca9006a01142b8856f0ea61e9c5de8bc3019e01e4047d28b1975015e0248ca900a232dc1eb8cb300662ffc01a80450ae215bc09d8057183603b40478bc3018e01d43a987510ede02645f280d100d207a43b183bb251e504c656409980662ffc0768058811f014465b8dc71975015e0248ca900a232dc1eb8057094a152c874405780662ffc07380350ae215bc44187930f2e1d4c0478099178601cc02b4099809232a40288cb707ae32cc0198bff006a011404f816d03d22f940609040811f0124654803317fe32cc0358cad06e20f249058cc080d715bc2b6814680af05b45f2405180a230d402b8cb280b303040248ca900662ffc01a80450ae215bc3a980650f2610b42178111195a12941e64057809232a40198bff006a039c02c84a50952015c6568be5079a0304216806500ee05c460d40658ae215bca2a405980662ffc0738049195200d42b8856f11061e4c3a9807119764a345e1807300ea2f940c28c1a80af0124654803317fe1294254870919590146659853501960f1c04c804b809232a40198bff0952339c65640498092012c0328cb6802710b4009843b1959012e024856f0ad6014465983db009630d42b0805707160ffc96981431975015e0288cb307b6) (ReplayFast.packedGroup 6 0x1d6495f896a8007006c00140218a5e008200dc7430a5e265428e899d003e268c4038996801300ac0048743003e006c4c6802d12d500ae0048743134d00260118009003e267c2fd86a90a5e26542968529133219b44cd40098c1608dc4c6802b12b6086c31f8165003e25f44d386bd205e1894567889d11421f1400488c503a62682015c11d0c5e008c163802b18064f1c0c793ca805b1fac44c8339229241347bc402b8c5e182c1118949010a018a000c001010d00a60008342804f00042f9402580021d3a00fc0011349005e0008167068644a44c640078002001a007c00106ad00369de8891104620642fa845723b63e5433f8c828007000400583510086000a004c35b05be086c3af87d9051e3fbc17e82ff017e07e41604001800a0004005801f001a269c00487471346267400789950a4626640b48996801f149c004c001001600344d3899b0e8e268c30b89970d66123c01340018016007c35a8025207e264c00689a7133a265c007899500020f8c22889a3135602a44d086b9002e266436480090dd6167c016899e801f007c35a8025207e265c4c9800d134e1bec4ce851f1332123435d84cb133e128c00782dd037626348f08950804b1ad44cd8025132600a43648145132d00a60128993001a269c4cd86fb133225fc24886bb107225f448a899e804b00944ca899b0d6a403401480a9007900a64cb848f0d6600344d389a30c2e009e82a897c804b266c01288d1132d009600f800d134e267441d901d0f5a414444f82cf1a5a266401289a1015204244d140258d920d6400689a70d6a1ae481d89a313560024375859f133e162488281cd12a24f2c8f08080801b00340128741001626344cd82dd0a5e03bc4ca895b0436009c014883b107e2064828905306260d6482b852d134211544cc40298a5e26544798966804f0ccc6eb80b2804b002c29291d7003e26744ca8993132e14844cc8825133d003600583670d8a236c3a081510019008e1a680b30005007e858801f0016264a00fc00b132e002c4cf801f00161ad43a48023222225ac46a89508047007c3a48005091e1ad437e8f6b0b0220e435b89150b7225ea010c0011345007e28a808c803b18e47ec4013802625f200dc115134d006605089a6802f1234819839f0996205a000c0011325004e4d3813112b5003681382d1006e0032008c6ff1301001e00d92908007000c003803f1cc5001e00180b9199605ec6d880c1017602fc7908d631dae153c00380112312005a008c10d01e2094c04a40078cae03ac20681128007007477d800700063c9400c84cb0026303c0088db10a6600846f680e7297a00340b8817d1766389c0a78f14803b000c00c9383000e3c9426580131e420f1c60780211bda039c180802701ae013200cc0211bda039c08f801900063c940108ded003e12a478e84a500263c841e3811f006a332c3c5904100463bec0b781ef03f207f474f8ec11dae3cac0d3859101ca00740128d2b0522024a011c0211bda00d408f80031e4a004c79083c70f16410400f84a91e3a12940038c0f0a6652f400681fb03da012a00fc0031e4a00846f680e7003e017c3c2401f804203ec6f640198016040a009c0211bda039c08f80190026398c03380408027001c29980130032008c78e83cf00063c940108ded01ce047c01a8ccb01be007c240860907fe00a425284cd079a0eb497384451e360db4314819f214a0e2404980690fe204e43c78efb020a07e40fe88d31dae3cac12791c4805300640108ded2242001c29980231e3a0f3c0b8802e8047006400580031e4a00846f684a9077a43ba00cc44f00063c949c1849f1e52104c7d04013802236c40018f25004237b4216801308761a4478e401380063c941de843b1e390046003800300223c7400980031e4a00846f684a901aa11040bd8533000600846f680671e5244849c1841300a500460038533000600846f6844b002200640bd8c0f01aa0f3c2408f2908264e0c89040198022112c29980031e4a00846f680e7023e129426587091e36040c3c587f9002603541e792a709020db41ff8bba8023000c008801382f6303a008c067030a153c1e7802e800f00ec003870f003647ea003c003007647ec00d854f124e03d2001c0211bda039c08f8cc9000e000c29980111cc600e40098019101a066c3d287a70f221e1c441925518aa123435982db0606476477d87d30dd20bc40fb8f2a8033000c008801b0e1d004e00180111cc600e429980211bda047c01a801900ce3c8400984670f5201f200cc0030022398c01c8533004237b408f8035123e004c2a38f208027000c0088e63007214cc0108ded023e0eec1e483c11e3a3cac78d83710026066c3d28791110649542528044802700445e392330e1d00462a58003802600440018f211c4e006473180cb1f890066713801100063c8400c80f51b8e393a00cce27004237b4073811f020623fc3c2908d0f3a05ec0be8db11e2a01dc00c835b203d00660608348802705c400880031e4200846f680e7023e398c065800b008100460018f21099200846f6801100da0edc1eb83d107be3c6c78e849d0942006444192550956004c0118193004237b4664800723f605f429d8f1505f2211a011c0031cc6002c7958f1d1e363c840108ded023e00d40148ec102be3a7c0fb802301f900a601a81f11969)) (q (ReplayFast.packedGroup 4 0x160008017134d00060008003000a269c000800300120d641b1895b0db2221c44c8759003e2e244b54009803e000400180051332269c30b86bb12d600443978153113200240834011800200440014001803a14b4000402191ba265a00ec01f0a42269c2fa8109003722643ac90ab132d00062958000802300140084007800e02da00bc70d056d001631f8004800318fc000401593ea0ada007c10b056d003698482b6800f18a415b4005803600741b28005001e007415b8365000a0ccc00380dd004e14b4005801f132a266c42e8998800f0d94062800f000b00340029325015d001600680050c7202ba002c01b002a001c0024015a3da433c17180a4800b006c00e936b035608b41ff800d02e206140148017056236bc1008f61002a501c16280051d3a42246aa401d801a02ba00dc00b0041003615b851d0a5e14a48fd800b000a007c4cd86ad001a265200bc3650039004604b801e80130ccc00b40039332007c044801f0006269c35d800912b626342e088990eb2004433985c2802300244ad898d0006269c35d85c11136265c24680108013000c00f84a50012025a008c01112f900260048003134e007c0158705004a268c00d8023275218ec1fa80a71132264c4cf875900b900ae00485130037268c00189a7003e26344ca8d2d1132) (q (ReplayFast.packedGroup 2 0x62938001000a25444ca8603003634b2000c0050d760024001872d000200342938015003225ac39986ad11321d648248993000e004a006c0090006089c0028707000200444ca800f001a0f844ad86252152266a008c005084e266a004c0090a46266a004c0050042001435e897c800b00144d3852d0005) (ReplayFast.packedGroup 0 0x16007c0048999000a1aec00080211335)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30167 : (runProg 6 (evenMask 217) (s30167,get4 s30167 0) p30167).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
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
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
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
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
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
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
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
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h10 h32 h46 h64 h78 h79 h90 h91 h96 h106 h111 h114 h124
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u74 := (R u10 Z440 10)
  have u15 := (R u79 Z705 79)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have good : Claims4 f s30167 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3644,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1002 68),(R (R Z5120 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1928,Z6194,Z1928,Z1928⟩,⟨(R u53 Z2761 53),(R (R Z7289 u46 46) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3854,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1134,(R Z5352 u90 90),Z1134,Z1134⟩,⟨Z2078,Z6454,Z2078,Z2078⟩,⟨(R u57 Z2927 57),(R Z7484 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u10 (R Z461 u2 2) 10),(R (R Z4428 u32 32) u96 96),(R u10 (R Z461 u2 2) 10),(R u10 (R Z461 u2 2) 10)⟩,⟨Z1394,Z5541,Z1394,Z1394⟩,⟨Z2377,(R Z6672 u64 64),Z2377,Z2377⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7719 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R (R Z4804 u78 78) u91 91),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1718,(R Z5687 u114 114),Z1718,Z1718⟩,⟨Z2585,Z6904,Z2585,Z2585⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3707,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1043 53),(R (R Z5235 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1971,Z6262,Z1971,Z1971⟩,⟨(R u53 Z2819 53),(R Z7352 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3886,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1166,(R Z5398 u90 90),Z1166,Z1166⟩,⟨(R u10 Z2156 10),(R Z6530 u64 64),(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨(R u121 Z2943 121),(R Z7535 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4468 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1476,(R (R Z5596 u32 32) u96 96),Z1476,Z1476⟩,⟨(R u111 Z2439 111),(R Z6730 u64 64),(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3204,(R Z7758 u64 64),Z3204,Z3204⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R (R Z4833 u32 32) u78 78) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1787,Z5792,Z1787,Z1787⟩,⟨Z2667,Z6976,Z2667,Z2667⟩,Z3445⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3756,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1090,(R Z5276 u106 106),Z1090,Z1090⟩,⟨(R u111 Z2012 111),Z6330,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨Z2869,Z7401,Z2869,Z2869⟩⟩,⟨⟨(R u4 Z341 4),(R Z4126 u90 90),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1208 u32 32),(R (R (R Z5436 u32 32) u91 91) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u111 Z2232 111),Z6561,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 Z3014 57),(R Z7596 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z599,Z4642,Z599,Z599⟩,⟨Z1517,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1517,Z1517⟩,⟨(R u111 Z2482 111),Z6800,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨(R u124 Z3291 124),Z7806,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R Z888 u2 2),(R (R Z4859 u78 78) u106 106),(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R u4 Z1831 4),Z5986,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2721 53),(R Z7027 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3530⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3799,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1116,(R (R Z5322 u90 90) u91 91),Z1116,Z1116⟩,⟨Z2050,(R Z6398 u64 64),Z2050,Z2050⟩,⟨Z2904,Z7451,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4263 u32 32) u90 90) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1279 121),(R Z5504 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 Z2287 124),(R Z6616 u46 46),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3094 124),Z7667,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u10 Z663 10),(R Z4775 u78 78),(R u10 Z663 10),(R u10 Z663 10)⟩,⟨Z1571,(R (R Z5633 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2498,Z6846,Z2498,Z2498⟩,Z3341⟩,⟨⟨Z966,(R (R Z4892 u78 78) u114 114),Z966,Z966⟩,⟨Z1871,Z6054,Z1871,Z1871⟩,⟨(R u117 Z2743 117),(R Z7234 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3671,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1010 68),(R (R Z5125 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1949 u46 46),(R Z6218 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2782 117),Z7301,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z225,Z3873,Z225,Z225⟩,⟨Z1146,(R Z5371 u90 90),Z1146,Z1146⟩,⟨Z2082,Z6486,Z2082,Z2082⟩,⟨(R u121 Z2931 121),Z7501,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z493,(R (R Z4435 u32 32) u96 96),Z493,Z493⟩,⟨(R (R Z1419 u32 32) u60 60),Z5558,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6688 u64 64),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3158,(R (R Z7729 u46 46) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4809 u78 78) u91 91),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1734 u2 2),Z5720,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2635,Z6919,Z2635,Z2635⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3719,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1059 117),(R (R Z5239 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1975,Z6286,Z1975,Z1975⟩,⟨(R u117 Z2833 117),(R Z7366 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z302 u15 15),(R (R (R Z3998 u32 32) u78 78) u96 96),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1177,(R Z5411 u90 90),Z1177,Z1177⟩,⟨Z2198,Z6537,Z2198,Z2198⟩,⟨(R u57 Z2951 57),(R Z7562 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u10 (R u4 Z560 4) 10),Z4510,(R u10 (R u4 Z560 4) 10),(R u10 (R u4 Z560 4) 10)⟩,⟨Z1495,(R (R Z5600 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u111 (R u79 Z2443 79) 111),Z6767,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨Z3208,(R (R Z7765 u46 46) u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z843 65),(R Z4838 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1805,(R Z5823 u114 114),Z1805,Z1805⟩,⟨Z2673,(R Z6991 u64 64),Z2673,Z2673⟩,Z3471⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3762,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1100,Z5291,Z1100,Z1100⟩,⟨(R u111 Z2020 111),(R Z6348 u64 64),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R Z2881 u64 64),Z7424,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),Z4146,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1218,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1218,Z1218⟩,⟨Z2242,(R Z6567 u64 64),Z2242,Z2242⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7622 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R Z620 u15 15),Z4704,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1526 u32 32),(R (R (R Z5619 u32 32) u96 96) u114 114),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u111 Z2486 111),Z6819,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨(R u124 Z3302 124),(R Z7817 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z4863 u78 78) u106 106),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u4 Z1837 4),Z6000,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2728 53),(R Z7187 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3545⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3806,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1120,(R Z5339 u90 90),Z1120,Z1120⟩,⟨Z2056,Z6410,Z2056,Z2056⟩,⟨Z2908,Z7461,Z2908,Z2908⟩⟩,⟨⟨(R u10 (R u1 Z392 1) 10),(R (R Z4291 u90 90) u114 114),(R u10 (R u1 Z392 1) 10),(R u10 (R u1 Z392 1) 10)⟩,⟨(R u10 Z1300 10),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u10 Z1300 10),(R u10 Z1300 10)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6630,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u124 Z3098 124),(R Z7677 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4780 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u79 Z1599 79),(R (R (R Z5638 u32 32) u96 96) u114 114),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2507,(R Z6859 u46 46),Z2507,Z2507⟩,Z3355⟩,⟨⟨Z970,(R (R Z5060 u32 32) u96 96),Z970,Z970⟩,⟨(R u53 Z1888 53),Z6074,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2748 117),Z7248,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3677,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1016 68),(R (R Z5198 u90 90) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1959,Z6234,Z1959,Z1959⟩,⟨(R u117 Z2789 117),Z7310,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z250 u2 2),Z3877,(R Z250 u2 2),(R Z250 u2 2)⟩,⟨Z1156,(R (R Z5378 u90 90) u106 106),Z1156,Z1156⟩,⟨(R u57 Z2095 57),Z6493,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2935 121),(R Z7511 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4440 u32 32) u96 96),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1450,(R (R Z5587 u32 32) u96 96),Z1450,Z1450⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6710 u64 64),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7735,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4822 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1761 u114 114),Z5752,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2649,Z6934,Z2649,Z2649⟩,Z3422⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3729,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5243 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1998 u47 47),Z6302,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2843 117),(R Z7387 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4008 u78 78),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1181,(R Z5420 u91 91),Z1181,Z1181⟩,⟨(R u111 Z2216 111),Z6544,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2955 57),(R Z7574 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4546,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1499,(R (R Z5604 u32 32) u96 96),Z1499,Z1499⟩,⟨(R u111 Z2448 111),Z6781,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨(R Z3233 u64 64),(R Z7786 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4844 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1815,Z5923,Z1815,Z1815⟩,⟨(R Z2692 u60 60),(R Z7000 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R Z158 u2 2) 4),Z3780,(R u4 (R Z158 u2 2) 4),(R u4 (R Z158 u2 2) 4)⟩,⟨Z1104,Z5303,Z1104,Z1104⟩,⟨Z2032,Z6361,Z2032,Z2032⟩,⟨Z2892,(R Z7430 u46 46),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z365 68),Z4182,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1230 u96 96),(R (R Z5469 u91 91) u106 106),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2264,Z6582,Z2264,Z2264⟩,⟨(R u124 Z3084 124),Z7641,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u79 Z639 79),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R Z5624 u32 32) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u111 Z2490 111),(R Z6825 u46 46),(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3317,(R (R Z7829 u46 46) u64 64),Z3317,Z3317⟩⟩,⟨⟨Z928,(R Z4871 u78 78),Z928,Z928⟩,⟨(R u68 Z1853 68),(R Z6014 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2735 53),(R Z7198 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3550⟩⟩,⟨⟨⟨Z175,Z3826,Z175,Z175⟩,⟨Z1124,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1124,Z1124⟩,⟨Z2064,Z6426,Z2064,Z2064⟩,⟨(R u57 Z2914 57),Z7468,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4364 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1310,(R (R (R Z5515 u32 32) u96 96) u114 114),Z1310,Z1310⟩,⟨(R u111 Z2322 111),(R Z6650 u64 64),(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R u124 Z3102 124),(R Z7687 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R (R Z4792 u78 78) u90 90),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u65 Z1689 65),(R (R Z5643 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6870 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3373⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1907 117),(R Z6098 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2752 117),(R Z7261 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1036 53),(R Z5218 u91 91),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1965,Z6250,Z1965,Z1965⟩,⟨(R u53 Z2809 53),(R Z7339 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z270,Z3882,Z270,Z270⟩,⟨Z1162,(R Z5393 u90 90),Z1162,Z1162⟩,⟨(R u121 Z2128 121),Z6510,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2939 121),Z7525,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4451 u32 32) u96 96),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1472,(R (R Z5591 u32 32) u96 96),Z1472,Z1472⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6719,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨Z3198,(R Z7744 u46 46),Z3198,Z3198⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R (R Z4829 u32 32) u78 78) u96 96),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1765,(R Z5767 u106 106),Z1765,Z1765⟩,⟨Z2661,(R Z6945 u64 64),Z2661,Z2661⟩,Z3428⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3737,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1078,Z5251,Z1078,Z1078⟩,⟨Z2007,Z6314,Z2007,Z2007⟩,⟨(R u117 Z2847 117),(R (R Z7394 u46 46) u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z334,(R (R Z4028 u78 78) u114 114),Z334,Z334⟩,⟨Z1195,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1195,Z1195⟩,⟨(R u111 Z2222 111),Z6550,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z3010 57),(R Z7584 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4570 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1507,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1507,Z1507⟩,⟨(R (R Z2476 u46 46) u47 47),(R Z6789 u46 46),(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨(R u111 Z3245 111),(R Z7799 u46 46),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨Z879,(R Z4852 u78 78),Z879,Z879⟩,⟨(R u4 Z1822 4),Z5970,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2701 124),(R Z7018 u46 46),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3500⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3789,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1110,(R (R (R (R Z5314 u32 32) u90 90) u91 91) u96 96),Z1110,Z1110⟩,⟨Z2040,Z6378,Z2040,Z2040⟩,⟨Z2900,(R Z7440 u46 46),Z2900,Z2900⟩⟩,⟨⟨(R u68 Z372 68),Z4220,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1235,(R Z5487 u91 91),Z1235,Z1235⟩,⟨(R u124 Z2274 124),Z6602,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3089 124),(R Z7656 u46 46),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z654,(R Z4764 u78 78),Z654,Z654⟩,⟨Z1553,(R (R Z5628 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2494,Z6839,Z2494,Z2494⟩,⟨Z3331,(R (R Z7839 u46 46) u64 64),Z3331,Z3331⟩⟩,⟨⟨Z941,(R Z4885 u78 78),Z941,Z941⟩,⟨(R u68 Z1860 68),Z6034,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2739 117),(R Z7211 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3833,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1128,(R (R (R Z5347 u32 32) u90 90) u96 96),Z1128,Z1128⟩,⟨Z2072,(R Z6446 u64 64),Z2072,Z2072⟩,⟨(R u57 Z2920 57),Z7474,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z436 u74 74),Z4374,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1353,(R (R Z5520 u32 32) u96 96),Z1353,Z1353⟩,⟨(R u111 Z2334 111),(R Z6658 u46 46),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7693 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z4798 u78 78) u90 90),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u65 Z1700 65),(R (R Z5649 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,(R Z6879 u46 46),Z2576,Z2576⟩,Z3382⟩,⟨⟨(R u4 Z987 4),(R (R Z5116 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1914 117),Z6178,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2757 53),(R Z7279 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3645,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1004 68),(R (R (R Z5121 u32 32) u96 96) u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1937,Z6202,Z1937,Z1937⟩,⟨(R u53 Z2762 53),(R Z7292 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3861,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1135,(R Z5355 u90 90),Z1135,Z1135⟩,⟨Z2079,Z6462,Z2079,Z2079⟩,⟨(R u57 Z2928 57),(R (R Z7485 u46 46) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u10 (R Z462 u2 2) 10),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u10 (R Z462 u2 2) 10),(R u10 (R Z462 u2 2) 10)⟩,⟨Z1396,(R Z5550 u106 106),Z1396,Z1396⟩,⟨Z2382,(R Z6674 u46 46),Z2382,Z2382⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7722 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4805 u78 78) u91 91),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1723,(R Z5696 u114 114),Z1723,Z1723⟩,⟨Z2613,Z6910,Z2613,Z2613⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1053 117),(R (R Z5236 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1972,Z6270,Z1972,Z1972⟩,⟨(R u53 Z2820 53),Z7353,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z3986 u78 78) u90 90),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1167,(R Z5399 u90 90),Z1167,Z1167⟩,⟨(R Z2157 u46 46),(R Z6532 u64 64),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2944 121),(R Z7553 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4474 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1478,(R (R Z5597 u32 32) u96 96),Z1478,Z1478⟩,⟨(R u111 (R u79 Z2440 79) 111),(R Z6760 u46 46),(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨Z3205,(R Z7759 u46 46),Z3205,Z3205⟩⟩,⟨⟨Z811,(R (R (R Z4834 u32 32) u78 78) u96 96),Z811,Z811⟩,⟨Z1788,Z5794,Z1788,Z1788⟩,⟨Z2669,(R Z6978 u46 46),Z2669,Z2669⟩,Z3458⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3758,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1093,Z5277,Z1093,Z1093⟩,⟨Z2013,(R Z6334 u46 46),Z2013,Z2013⟩,⟨Z2871,(R Z7407 u46 46),Z2871,Z2871⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4139 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1209,(R (R (R (R Z5437 u32 32) u91 91) u96 96) u114 114),Z1209,Z1209⟩,⟨(R u111 Z2233 111),Z6562,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z3015 57),Z7599,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z605,(R Z4674 u114 114),Z605,Z605⟩,⟨Z1518,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1518,Z1518⟩,⟨(R u111 Z2483 111),(R Z6805 u64 64),(R u111 Z2483 111),(R u111 Z2483 111)⟩,⟨(R u124 Z3295 124),(R Z7807 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z4860 u78 78) u106 106),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u4 Z1833 4),Z5989,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2722 53),(R Z7030 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3800,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1117,(R (R Z5323 u90 90) u91 91),Z1117,Z1117⟩,⟨Z2052,(R Z6400 u64 64),Z2052,Z2052⟩,⟨Z2905,(R Z7452 u64 64),Z2905,Z2905⟩⟩,⟨⟨Z384,(R (R (R Z4264 u32 32) u90 90) u96 96),Z384,Z384⟩,⟨(R u121 Z1280 121),(R Z5508 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2290 u106 106),Z6622,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3095 124),(R Z7672 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u10 Z664 10),(R Z4776 u78 78),(R u10 Z664 10),(R u10 Z664 10)⟩,⟨(R u79 Z1593 79),(R (R Z5634 u32 32) u96 96),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2499,(R Z6847 u64 64),Z2499,Z2499⟩,Z3351⟩,⟨⟨(R Z967 u91 91),(R Z4896 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1874 53),Z6058,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2744 117),(R Z7237 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3672,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1012 68),(R (R Z5126 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1952,Z6226,Z1952,Z1952⟩,⟨(R u117 Z2783 117),(R Z7303 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z228,Z3874,Z228,Z228⟩,⟨Z1151,(R Z5372 u90 90),Z1151,Z1151⟩,⟨Z2083,(R Z6489 u64 64),Z2083,Z2083⟩,⟨(R u121 Z2932 121),Z7502,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z503,(R (R Z4436 u32 32) u96 96),Z503,Z503⟩,⟨(R (R Z1420 u32 32) u60 60),Z5565,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z6694 u46 46),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7732 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R (R Z4812 u78 78) u91 91),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R Z1735 u2 2),Z5721,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨Z2639,Z6923,Z2639,Z2639⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3725,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),(R (R Z5240 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1976,(R Z6290 u64 64),Z1976,Z1976⟩,⟨(R u117 Z2834 117),(R Z7369 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z303 u15 15),(R (R (R Z3999 u32 32) u78 78) u96 96),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1178,(R Z5413 u90 90),Z1178,Z1178⟩,⟨Z2209,Z6538,Z2209,Z2209⟩,⟨(R u57 Z2952 57),(R (R Z7563 u46 46) u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u10 (R u4 Z561 4) 10),Z4520,(R u10 (R u4 Z561 4) 10),(R u10 (R u4 Z561 4) 10)⟩,⟨Z1496,(R (R Z5601 u32 32) u96 96),Z1496,Z1496⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6769,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨Z3209,(R Z7768 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4839 u78 78) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1808,Z5837,Z1808,Z1808⟩,⟨Z2678,Z6992,Z2678,Z2678⟩,Z3472⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3763,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1101,Z5294,Z1101,Z1101⟩,⟨(R u111 Z2021 111),Z6350,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R Z2883 u64 64),Z7426,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4150 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1221,(R Z5455 u91 91),Z1221,Z1221⟩,⟨Z2243,(R Z6568 u64 64),Z2243,Z2243⟩,⟨(R u121 Z3036 121),(R Z7632 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z621 u15 15),Z4730,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1535,(R (R Z5620 u32 32) u96 96),Z1535,Z1535⟩,⟨(R u111 Z2487 111),Z6821,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3304,Z7821,Z3304,Z3304⟩⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R (R Z4864 u78 78) u106 106),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨(R u4 Z1838 4),Z6002,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2729 53),Z7191,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3546⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3808,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1121,(R (R (R Z5340 u32 32) u90 90) u96 96),Z1121,Z1121⟩,⟨Z2058,Z6416,Z2058,Z2058⟩,⟨Z2909,Z7462,Z2909,Z2909⟩⟩,⟨⟨(R u10 (R u1 Z396 1) 10),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u10 (R u1 Z396 1) 10),(R u10 (R u1 Z396 1) 10)⟩,⟨(R u10 Z1302 10),(R (R Z5512 u32 32) u96 96),(R u10 Z1302 10),(R u10 Z1302 10)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6634,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u124 Z3099 124),(R Z7678 u46 46),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u79 Z732 79),(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R (R Z5639 u32 32) u96 96) u114 114),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6862 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3357⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5075 u32 32) u90 90) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1900 117),Z6078,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2749 117),(R Z7253 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3680,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,(R Z5207 u90 90),Z1023,Z1023⟩,⟨Z1961,Z6238,Z1961,Z1961⟩,⟨Z2806,Z7323,Z2806,Z2806⟩⟩,⟨⟨(R Z251 u2 2),Z3878,(R Z251 u2 2),(R Z251 u2 2)⟩,⟨Z1158,(R (R Z5381 u90 90) u106 106),Z1158,Z1158⟩,⟨(R u121 Z2123 121),Z6494,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2936 121),Z7516,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z517,(R (R Z4443 u32 32) u96 96),Z517,Z517⟩,⟨Z1469,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1469,Z1469⟩,⟨(R u111 Z2429 111),(R Z6712 u64 64),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨(R Z3183 u46 46),(R Z7737 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z758,(R (R (R Z4826 u32 32) u78 78) u96 96),Z758,Z758⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5753 u106 106),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2658,Z6936,Z2658,Z2658⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3732,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5245 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2001 u47 47),Z6306,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2844 117),(R Z7388 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u79 Z322 79),(R (R Z4011 u78 78) u106 106),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1182,(R Z5422 u91 91),Z1182,Z1182⟩,⟨Z2219,Z6545,Z2219,Z2219⟩,⟨(R u57 Z2956 57),Z7576,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4548,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1500,(R (R Z5606 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2454,Z6783,Z2454,Z2454⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7787 u46 46),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z859,(R Z4845 u78 78),Z859,Z859⟩,⟨Z1816,Z5954,Z1816,Z1816⟩,⟨(R u124 Z2697 124),Z7003,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3782,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1105,Z5305,Z1105,Z1105⟩,⟨Z2033,Z6362,Z2033,Z2033⟩,⟨Z2893,(R Z7433 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u68 Z366 68),Z4186,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1232 u96 96),(R Z5473 u91 91),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2266 u60 60),(R Z6586 u46 46),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3085 124),(R Z7642 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4756 u78 78),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5625 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2491,(R Z6828 u64 64),Z2491,Z2491⟩,⟨Z3319,(R Z7832 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z935,(R Z4872 u78 78),Z935,Z935⟩,⟨(R u68 Z1854 68),Z6022,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2736 53),(R Z7201 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3827,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1125,(R (R (R Z5344 u32 32) u90 90) u96 96),Z1125,Z1125⟩,⟨Z2066,Z6430,Z2066,Z2066⟩,⟨(R u57 Z2916 57),Z7469,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4368 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1346,(R (R Z5516 u32 32) u96 96),Z1346,Z1346⟩,⟨(R u111 Z2325 111),(R Z6652 u64 64),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R u124 Z3103 124),Z7688,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u79 Z736 79),(R (R (R Z4793 u78 78) u90 90) u114 114),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u65 Z1692 65),(R (R Z5645 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6873 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3375⟩,⟨⟨(R u4 Z982 4),(R (R Z5102 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1909 117),(R Z6100 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2754 53),(R Z7268 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3689,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),(R Z5220 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1966,Z6253,Z1966,Z1966⟩,⟨(R u53 Z2810 53),(R Z7342 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3883,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1163,(R Z5395 u90 90),Z1163,Z1163⟩,⟨(R Z2131 u106 106),Z6514,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2940 121),Z7526,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4452 u32 32) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1473,(R (R (R Z5592 u32 32) u96 96) u114 114),Z1473,Z1473⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6722,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨Z3199,(R Z7747 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R Z780 u15 15),(R (R (R Z4830 u32 32) u78 78) u96 96),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1770,(R (R Z5768 u106 106) u114 114),Z1770,Z1770⟩,⟨Z2663,(R Z6958 u64 64),Z2663,Z2663⟩,Z3430⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3738,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1079,Z5261,Z1079,Z1079⟩,⟨(R u111 Z2008 111),Z6318,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2848 117),(R Z7397 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4032 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1203 u32 32),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2224,(R Z6553 u46 46),Z2224,Z2224⟩,⟨(R u57 Z3011 57),Z7586,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4582 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1508,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1508,Z1508⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6791,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R u111 Z3247 111),Z7801,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨Z882,(R (R Z4853 u78 78) u114 114),Z882,Z882⟩,⟨(R u4 Z1825 4),Z5974,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2709 124),(R Z7021 u64 64),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3793,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1113,(R (R Z5316 u90 90) u91 91),Z1113,Z1113⟩,⟨Z2042,Z6382,Z2042,Z2042⟩,⟨Z2901,Z7444,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z373 68),Z4246,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1239 57),(R (R Z5494 u91 91) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u124 Z2276 124),Z6606,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3090 124),(R Z7659 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z655,(R (R (R Z4771 u32 32) u78 78) u96 96),Z655,Z655⟩,⟨Z1564,(R (R Z5630 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2495,Z6842,Z2495,Z2495⟩,⟨Z3333,(R Z7842 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z942,(R Z4887 u78 78),Z942,Z942⟩,⟨(R u68 Z1862 68),Z6042,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2740 117),Z7220,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3835,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1129,(R (R (R Z5348 u32 32) u90 90) u96 96),Z1129,Z1129⟩,⟨Z2073,(R Z6448 u64 64),Z2073,Z2073⟩,⟨(R u57 Z2921 57),(R Z7475 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u10 Z446 10),(R Z4382 u106 106),(R u10 Z446 10),(R u10 Z446 10)⟩,⟨Z1358,Z5521,Z1358,Z1358⟩,⟨(R u111 Z2336 111),(R Z6660 u46 46),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7696 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R (R Z4799 u78 78) u91 91),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u65 Z1703 65),(R (R Z5652 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2579,(R (R Z6880 u46 46) u64 64),Z2579,Z2579⟩,Z3384⟩,⟨⟨(R u4 Z989 4),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1917 117),Z6182,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2758 53),(R Z7282 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3647,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1006 68),(R (R Z5122 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1945 u46 46),Z6206,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2763 53),Z7295,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3866,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1136,(R Z5356 u90 90),Z1136,Z1136⟩,⟨Z2080,Z6470,Z2080,Z2080⟩,⟨(R u57 Z2929 57),(R Z7488 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u10 (R Z464 u2 2) 10),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u10 (R Z464 u2 2) 10),(R u10 (R Z464 u2 2) 10)⟩,⟨(R Z1415 u32 32),Z5551,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2388,Z6682,Z2388,Z2388⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7723 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R (R Z4806 u78 78) u91 91),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1726,(R Z5716 u106 106),Z1726,Z1726⟩,⟨Z2623,Z6911,Z2623,Z2623⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3712,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1973,Z6274,Z1973,Z1973⟩,⟨(R u53 Z2821 53),(R Z7358 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z281,(R (R Z3987 u78 78) u90 90),Z281,Z281⟩,⟨Z1174,(R Z5401 u90 90),Z1174,Z1174⟩,⟨Z2189,Z6533,Z2189,Z2189⟩,⟨(R u121 Z2945 121),(R Z7556 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4494,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1479,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1479,Z1479⟩,⟨(R u111 Z2441 111),(R Z6763 u64 64),(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3206,(R Z7762 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,(R Z5802 u114 114),Z1789,Z1789⟩,⟨Z2670,(R Z6981 u64 64),Z2670,Z2670⟩,Z3469⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3759,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1097,Z5285,Z1097,Z1097⟩,⟨(R u111 Z2014 111),Z6342,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z2878,(R Z7419 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4140 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1211,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1211,Z1211⟩,⟨(R u111 Z2234 111),(R Z6565 u64 64),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7601 u46 46),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z609,(R Z4676 u114 114),Z609,Z609⟩,⟨Z1519,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1519,Z1519⟩,⟨(R u111 Z2484 111),Z6809,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨(R u124 Z3296 124),(R Z7808 u46 46),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z913 u114 114),(R (R Z4861 u78 78) u106 106),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u4 Z1834 4),Z5990,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2724 53),(R (R Z7033 u46 46) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3801,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1118,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1118,Z1118⟩,⟨Z2053,Z6402,Z2053,Z2053⟩,⟨Z2906,(R Z7457 u46 46),Z2906,Z2906⟩⟩,⟨⟨Z387,(R (R Z4275 u90 90) u106 106),Z387,Z387⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5509 u32 32) u96 96),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2295,(R Z6626 u64 64),Z2295,Z2295⟩,⟨(R u124 Z3096 124),(R Z7674 u46 46),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z666,(R Z4777 u78 78),Z666,Z666⟩,⟨Z1594,(R (R Z5636 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2500,(R Z6852 u46 46),Z2500,Z2500⟩,Z3352⟩,⟨⟨(R Z968 u91 91),(R Z4897 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1879 53),Z6061,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2745 117),Z7238,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3674,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1013 68),Z5163,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1954,(R Z6230 u64 64),Z1954,Z1954⟩,⟨(R u117 Z2787 117),Z7305,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z248,Z3875,Z248,Z248⟩,⟨Z1154,(R (R Z5375 u90 90) u106 106),Z1154,Z1154⟩,⟨(R u57 Z2086 57),(R Z6490 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2933 121),(R Z7508 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z509,(R (R Z4438 u32 32) u96 96),Z509,Z509⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R Z5576 u114 114),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨(R Z2398 u78 78),(R (R Z6698 u46 46) u64 64),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R Z3180 u64 64),Z7733,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R Z1736 u2 2),(R Z5732 u114 114),(R Z1736 u2 2),(R Z1736 u2 2)⟩,⟨Z2645,(R Z6928 u46 46),Z2645,Z2645⟩,Z3418⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3726,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z5241 u32 32) u96 96) u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1977,Z6294,Z1977,Z1977⟩,⟨(R u117 Z2835 117),(R Z7379 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z304,(R (R (R Z4000 u32 32) u78 78) u96 96),Z304,Z304⟩,⟨Z1179,(R Z5414 u90 90),Z1179,Z1179⟩,⟨(R Z2210 u47 47),Z6541,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2953 57),(R Z7566 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4538,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1497,(R (R (R Z5602 u32 32) u96 96) u114 114),Z1497,Z1497⟩,⟨(R u111 (R u79 Z2446 79) 111),(R Z6775 u46 46),(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨Z3211,(R Z7783 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z849 65),(R Z4842 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1813,Z5845,Z1813,Z1813⟩,⟨Z2679,Z6995,Z2679,Z2679⟩,Z3475⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3775,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1102,Z5296,Z1102,Z1102⟩,⟨Z2026,Z6354,Z2026,Z2026⟩,⟨Z2890,Z7427,Z2890,Z2890⟩⟩,⟨⟨(R u4 Z353 4),Z4158,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1224,(R Z5459 u91 91),Z1224,Z1224⟩,⟨Z2247,Z6570,Z2247,Z2247⟩,⟨(R u121 Z3039 121),Z7633,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z637 79),Z4732,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z5621 u32 32) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u111 Z2488 111),Z6822,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨(R u124 Z3307 124),(R Z7822 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z917,(R (R Z4867 u78 78) u106 106),Z917,Z917⟩,⟨(R u68 Z1848 68),Z6006,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2731 53),Z7195,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3809,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1122,(R (R (R Z5341 u32 32) u90 90) u96 96),Z1122,Z1122⟩,⟨Z2059,Z6418,Z2059,Z2059⟩,⟨Z2910,(R Z7464 u46 46),Z2910,Z2910⟩⟩,⟨⟨(R u1 Z398 1),(R Z4328 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1303,(R (R Z5513 u32 32) u96 96),Z1303,Z1303⟩,⟨(R Z2320 u46 46),(R Z6638 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u124 Z3100 124),(R Z7681 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4787 u78 78) u90 90),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1659,(R (R (R Z5641 u32 32) u96 96) u114 114),Z1659,Z1659⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6865 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3359⟩,⟨⟨(R u4 Z976 4),(R Z5079 u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1903 117),(R Z6086 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2750 117),(R Z7256 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3682,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u53 Z1027 53),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1963,Z6242,Z1963,Z1963⟩,⟨(R u53 Z2807 53),(R Z7331 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z254 u2 2),Z3880,(R Z254 u2 2),(R Z254 u2 2)⟩,⟨Z1160,(R Z5388 u90 90),Z1160,Z1160⟩,⟨(R u121 Z2125 121),Z6502,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2937 121),(R Z7518 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z518 u15 15),(R (R (R Z4446 u32 32) u96 96) u114 114),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1470,(R (R Z5589 u32 32) u96 96),Z1470,Z1470⟩,⟨(R u111 (R u79 Z2431 79) 111),Z6716,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨Z3196,(R Z7740 u64 64),Z3196,Z3196⟩⟩,⟨⟨Z771,(R (R (R Z4827 u32 32) u78 78) u96 96),Z771,Z771⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5757 u106 106),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2659,Z6940,Z2659,Z2659⟩,Z3425⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3733,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1070,(R (R Z5246 u32 32) u96 96),Z1070,Z1070⟩,⟨(R Z2003 u47 47),Z6309,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2845 117),(R Z7391 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u79 Z327 79),(R (R Z4012 u78 78) u106 106),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1186,(R Z5427 u91 91),Z1186,Z1186⟩,⟨(R u111 Z2220 111),Z6546,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7577 u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4558 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1505,(R (R Z5607 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2472,Z6784,Z2472,Z2472⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7793 u46 46) u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z864,(R Z4848 u78 78),Z864,Z864⟩,⟨Z1817,Z5962,Z1817,Z1817⟩,⟨Z2698,(R Z7005 u46 46),Z2698,Z2698⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3786,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1107,Z5312,Z1107,Z1107⟩,⟨Z2036,Z6370,Z2036,Z2036⟩,⟨Z2894,Z7434,Z2894,Z2894⟩⟩,⟨⟨(R u68 Z367 68),(R Z4196 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1233 u96 96),(R Z5476 u91 91),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2267 u60 60),Z6594,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3086 124),(R Z7648 u46 46),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4758 u78 78) u106 106),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1551 u78 78) u90 90),(R (R (R Z5626 u32 32) u96 96) u114 114),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2492,Z6829,Z2492,Z2492⟩,⟨Z3323,Z7835,Z3323,Z3323⟩⟩,⟨⟨Z938,(R (R Z4883 u78 78) u114 114),Z938,Z938⟩,⟨(R u68 Z1857 68),(R Z6026 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2737 117),Z7204,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3829,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1126,(R (R (R Z5345 u32 32) u90 90) u96 96),Z1126,Z1126⟩,⟨Z2068,(R Z6434 u46 46),Z2068,Z2068⟩,⟨(R u57 Z2917 57),(R Z7470 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4370 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1347,(R (R Z5517 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2328,Z6654,Z2328,Z2328⟩,⟨(R u124 Z3104 124),Z7691,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u79 Z737 79),(R (R Z4794 u78 78) u90 90),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u65 Z1694 65),(R (R Z5646 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6874 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3376⟩,⟨⟨(R u4 Z984 4),Z5111,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1911 117),Z6170,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2755 53),(R Z7271 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1039 53),(R (R Z5222 u32 32) u96 96),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1968,Z6254,Z1968,Z1968⟩,⟨(R u53 Z2817 53),Z7343,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3884,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1164,(R Z5396 u90 90),Z1164,Z1164⟩,⟨(R u10 Z2145 10),(R Z6518 u46 46),(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R u121 Z2941 121),(R Z7527 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z546,(R (R Z4455 u32 32) u96 96),Z546,Z546⟩,⟨Z1474,(R (R Z5593 u32 32) u96 96),Z1474,Z1474⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6725,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨Z3200,(R Z7753 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R (R Z4831 u32 32) u78 78) u96 96),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1777,(R Z5782 u106 106),Z1777,Z1777⟩,⟨Z2665,(R Z6967 u46 46),Z2665,Z2665⟩,Z3441⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3739,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1087,Z5264,Z1087,Z1087⟩,⟨Z2010,Z6322,Z2010,Z2010⟩,⟨Z2857,Z7399,Z2857,Z2857⟩⟩,⟨⟨(R u4 Z339 4),(R Z4044 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1205,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1205,Z1205⟩,⟨(R u111 Z2226 111),(R Z6554 u46 46),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z3012 57),Z7588,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4586 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1509,(R (R (R (R Z5611 u32 32) u96 96) u106 106) u114 114),Z1509,Z1509⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6792 u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R u111 Z3257 111),Z7803,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R Z885 u2 2),(R Z4854 u78 78),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R u4 Z1827 4),Z5978,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 Z2710 124),(R Z7023 u46 46),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3503⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3794,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1114,(R (R Z5319 u90 90) u91 91),Z1114,Z1114⟩,⟨Z2044,(R Z6386 u46 46),Z2044,Z2044⟩,⟨Z2902,Z7448,Z2902,Z2902⟩⟩,⟨⟨(R u68 Z377 68),Z4248,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1242 57),(R (R Z5495 u91 91) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u124 Z2278 124),Z6610,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3091 124),(R Z7663 u46 46),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u10 Z657 10),(R Z4772 u78 78),(R u10 Z657 10),(R u10 Z657 10)⟩,⟨Z1566,(R (R Z5631 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2496,Z6843,Z2496,Z2496⟩,⟨Z3337,(R Z7844 u46 46),Z3337,Z3337⟩⟩,⟨⟨Z956,(R (R Z4889 u78 78) u114 114),Z956,Z956⟩,⟨(R u68 Z1863 68),Z6046,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2741 117),Z7221,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3837,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1130,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1130,Z1130⟩,⟨Z2076,Z6450,Z2076,Z2076⟩,⟨(R u57 Z2922 57),(R Z7478 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u10 Z453 10),Z4414,(R u10 Z453 10),(R u10 Z453 10)⟩,⟨Z1363,Z5533,Z1363,Z1363⟩,⟨Z2346,Z6666,Z2346,Z2346⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7699,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1706,(R Z5657 u114 114),Z1706,Z1706⟩,⟨Z2581,(R Z6883 u64 64),Z2581,Z2581⟩,Z3385⟩,⟨⟨(R u4 Z990 4),(R (R Z5118 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1919,Z6190,Z1919,Z1919⟩,⟨(R u53 Z2759 53),(R Z7283 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3651,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1008 68),(R (R Z5123 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1948 u46 46),Z6210,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2781 117),Z7297,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3868,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1137,(R Z5366 u90 90),Z1137,Z1137⟩,⟨Z2081,(R Z6478 u46 46),Z2081,Z2081⟩,⟨(R u121 Z2930 121),Z7499,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u10 (R Z466 u2 2) 10),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u10 (R Z466 u2 2) 10),(R u10 (R Z466 u2 2) 10)⟩,⟨(R Z1418 u60 60),Z5555,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2395 u106 106),(R Z6686 u64 64),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7728 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R (R Z4808 u78 78) u91 91),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1729,Z5717,Z1729,Z1729⟩,⟨Z2634,(R Z6916 u64 64),Z2634,Z2634⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1058 117),(R (R Z5238 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1974,(R Z6278 u46 46),Z1974,Z1974⟩,⟨(R u53 Z2822 53),(R Z7361 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z291,(R (R Z3988 u78 78) u90 90),Z291,Z291⟩,⟨Z1176,(R Z5410 u90 90),Z1176,Z1176⟩,⟨Z2197,Z6534,Z2197,Z2197⟩,⟨Z2946,(R Z7557 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u10 (R u4 Z557 4) 10),Z4506,(R u10 (R u4 Z557 4) 10),(R u10 (R u4 Z557 4) 10)⟩,⟨Z1481,(R (R Z5599 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6764,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨Z3207,(R Z7764 u46 46),Z3207,Z3207⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1790,Z5816,Z1790,Z1790⟩,⟨Z2672,Z6986,Z2672,Z2672⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3760,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1098,Z5290,Z1098,Z1098⟩,⟨(R u111 Z2018 111),(R Z6346 u64 64),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R Z2880 u64 64),Z7423,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),Z4142,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1212,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1212,Z1212⟩,⟨Z2239,(R Z6566 u64 64),Z2239,Z2239⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7619 u46 46),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z619,Z4702,Z619,Z619⟩,⟨Z1520,(R (R Z5617 u32 32) u96 96),Z1520,Z1520⟩,⟨(R u111 Z2485 111),(R Z6814 u46 46),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨(R u124 Z3301 124),Z7810,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R (R (R Z4862 u78 78) u106 106) u114 114),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u4 Z1836 4),Z5998,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2725 53),(R Z7036 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3543⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3803,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1119,(R Z5336 u90 90),Z1119,Z1119⟩,⟨Z2055,Z6409,Z2055,Z2055⟩,⟨Z2907,(R Z7460 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u10 (R u1 Z389 1) 10),(R Z4287 u90 90),(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,⟨Z1299,(R (R Z5510 u32 32) u96 96),Z1299,Z1299⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6628 u64 64),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u124 Z3097 124),Z7676,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u10 Z669 10),(R Z4779 u78 78),(R u10 Z669 10),(R u10 Z669 10)⟩,⟨(R u79 Z1595 79),(R (R Z5637 u32 32) u96 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2506,(R Z6855 u64 64),Z2506,Z2506⟩,Z3353⟩,⟨⟨(R Z969 u91 91),(R Z4899 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1885 53),Z6070,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2747 117),Z7242,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1015 68),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1955,(R Z6232 u64 64),Z1955,Z1955⟩,⟨(R u117 Z2788 117),(R Z7306 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z249 u2 2),Z3876,(R Z249 u2 2),(R Z249 u2 2)⟩,⟨Z1155,(R (R (R Z5376 u90 90) u106 106) u114 114),Z1155,Z1155⟩,⟨(R u57 Z2089 57),(R Z6492 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2934 121),Z7510,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4439 u32 32) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1449,Z5582,Z1449,Z1449⟩,⟨(R (R Z2399 u78 78) u106 106),(R (R Z6700 u46 46) u64 64),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7734,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R (R Z4820 u78 78) u114 114),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R Z1760 u106 106),Z5734,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2646,(R Z6931 u64 64),Z2646,Z2646⟩,Z3420⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3727,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5242 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1984,Z6298,Z1984,Z1984⟩,⟨(R u117 Z2836 117),(R Z7384 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4004 u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1180,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1180,Z1180⟩,⟨(R Z2215 u47 47),Z6542,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2954 57),Z7567,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4540,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1498,(R (R Z5603 u32 32) u96 96),Z1498,Z1498⟩,⟨(R u111 (R u79 Z2447 79) 111),(R Z6778 u64 64),(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7785,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4843 u78 78) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,Z5914,Z1814,Z1814⟩,⟨(R Z2690 u60 60),(R Z6997 u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3488⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3778,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1103,Z5297,Z1103,Z1103⟩,⟨Z2030,Z6358,Z2030,Z2030⟩,⟨Z2891,Z7428,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z361 68),Z4175,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1229 u96 96),(R Z5462 u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2249,Z6578,Z2249,Z2249⟩,⟨(R u124 Z3083 124),(R Z7639 u46 46),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4752 u78 78) u90 90),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5623 u32 32) u96 96),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u111 Z2489 111),Z6823,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨(R Z3314 u96 96),(R Z7823 u46 46),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨Z922,(R (R Z4870 u78 78) u114 114),Z922,Z922⟩,⟨(R u68 Z1851 68),Z6010,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2732 53),Z7197,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3548⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3823,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1123,(R (R (R (R Z5342 u32 32) u90 90) u96 96) u106 106),Z1123,Z1123⟩,⟨Z2060,Z6422,Z2060,Z2060⟩,⟨Z2911,(R Z7467 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u65 Z424 65),(R Z4340 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u10 Z1305 10),(R (R Z5514 u32 32) u96 96),(R u10 Z1305 10),(R u10 Z1305 10)⟩,⟨(R Z2321 u47 47),Z6646,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u124 Z3101 124),(R (R Z7684 u46 46) u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u79 Z734 79),(R (R (R Z4789 u78 78) u90 90) u106 106),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u1 Z1663 1),(R (R (R Z5642 u32 32) u96 96) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6868 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3372⟩,⟨⟨(R u4 Z978 4),(R Z5084 u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1905 117),Z6094,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2751 117),Z7259,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1032 53),(R Z5214 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1964,Z6246,Z1964,Z1964⟩,⟨(R u53 Z2808 53),Z7333,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z264,Z3881,Z264,Z264⟩,⟨Z1161,(R Z5389 u90 90),Z1161,Z1161⟩,⟨(R u121 Z2126 121),Z6506,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2938 121),Z7520,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z526 79),(R (R (R Z4447 u32 32) u96 96) u114 114),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1471,(R (R Z5590 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u111 Z2432 111),Z6718,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3197,Z7742,Z3197,Z3197⟩⟩,⟨⟨Z773,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z773,Z773⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5760 u106 106),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2660,(R Z6942 u46 46),Z2660,Z2660⟩,Z3427⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3735,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,Z5247,Z1076,Z1076⟩,⟨Z2004,Z6310,Z2004,Z2004⟩,⟨(R u117 Z2846 117),(R Z7393 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z330,(R Z4016 u78 78),Z330,Z330⟩,⟨Z1189,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1189,Z1189⟩,⟨(R u111 Z2221 111),Z6549,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z2999,Z7582,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4567 u106 106) u114 114),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1506,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1506,Z1506⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6787,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R Z3237 u47 47),Z7797,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z873,(R Z4850 u78 78),Z873,Z873⟩,⟨Z1818,Z5966,Z1818,Z1818⟩,⟨(R u124 Z2700 124),(R Z7015 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3787,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1108,(R (R Z5313 u90 90) u91 91),Z1108,Z1108⟩,⟨Z2038,Z6372,Z2038,Z2038⟩,⟨Z2895,Z7439,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4204 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1234 u96 96),(R Z5479 u91 91),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2268 u60 60),(R Z6600 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3088 124),(R Z7651 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u10 Z653 10),(R Z4763 u78 78),(R u10 Z653 10),(R u10 Z653 10)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R Z5627 u32 32) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2493,(R Z6835 u46 46),Z2493,Z2493⟩,⟨Z3327,(R Z7838 u46 46),Z3327,Z3327⟩⟩,⟨⟨Z940,(R Z4884 u78 78),Z940,Z940⟩,⟨(R u68 Z1859 68),(R Z6028 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2738 117),Z7205,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3830,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1127,(R (R (R (R Z5346 u32 32) u90 90) u96 96) u114 114),Z1127,Z1127⟩,⟨Z2070,Z6442,Z2070,Z2070⟩,⟨(R u57 Z2918 57),(R Z7473 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4372 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1349,(R (R Z5519 u32 32) u96 96),Z1349,Z1349⟩,⟨(R u111 Z2332 111),(R Z6657 u46 46),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3105,Z7692,Z3105,Z3105⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R (R Z4795 u78 78) u90 90),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u65 Z1698 65),(R (R Z5648 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6877 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3380⟩,⟨⟨(R u4 Z986 4),(R (R Z5115 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1913 117),Z6174,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2756 53),(R Z7277 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3696,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1041 53),Z5224,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1970,Z6258,Z1970,Z1970⟩,⟨(R u53 Z2818 53),(R Z7349 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z277,Z3885,Z277,Z277⟩,⟨Z1165,(R (R Z5397 u90 90) u114 114),Z1165,Z1165⟩,⟨(R u10 Z2151 10),Z6526,(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨(R u121 Z2942 121),(R Z7530 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 (R u4 Z548 4) 10),(R (R Z4464 u32 32) u96 96),(R u10 (R u4 Z548 4) 10),(R u10 (R u4 Z548 4) 10)⟩,⟨Z1475,(R (R Z5594 u32 32) u96 96),Z1475,Z1475⟩,⟨(R u111 Z2438 111),(R Z6727 u46 46),(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3203,Z7757,Z3203,Z3203⟩⟩,⟨⟨(R Z784 u32 32),(R (R (R (R Z4832 u32 32) u78 78) u96 96) u114 114),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1782,(R Z5785 u106 106),Z1782,Z1782⟩,⟨Z2666,(R Z6970 u64 64),Z2666,Z2666⟩,Z3443⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3741,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,Z5267,Z1088,Z1088⟩,⟨(R u111 Z2011 111),Z6326,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨Z2859,Z7400,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z340 4),(R Z4048 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1207 u32 32),(R (R (R Z5435 u32 32) u91 91) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u111 Z2228 111),(R Z6556 u46 46),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z3013 57),(R Z7593 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z595 u74 74),Z4616,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1510,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1510,Z1510⟩,⟨(R u111 Z2481 111),Z6796,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3259,(R Z7804 u46 46),Z3259,Z3259⟩⟩,⟨⟨(R Z887 u2 2),(R Z4855 u78 78),(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R u4 Z1828 4),Z5982,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2715 u114 114),(R Z7026 u64 64),(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3527⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3795,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1115,(R (R Z5320 u90 90) u91 91),Z1115,Z1115⟩,⟨Z2047,Z6394,Z2047,Z2047⟩,⟨Z2903,(R Z7449 u46 46),Z2903,Z2903⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4262 u32 32) u90 90) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1248 57),(R Z5501 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u124 Z2285 124),(R Z6614 u46 46),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3092 124),(R Z7666 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u10 Z658 10),(R Z4773 u78 78),(R u10 Z658 10),(R u10 Z658 10)⟩,⟨Z1568,(R (R (R Z5632 u32 32) u96 96) u114 114),Z1568,Z1568⟩,⟨Z2497,(R Z6844 u46 46),Z2497,Z2497⟩,⟨Z3339,(R (R Z7851 u46 46) u64 64),Z3339,Z3339⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4890 u78 78) u114 114),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1864 68),Z6050,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2742 117),(R Z7223 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3840,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1132,(R (R (R Z5351 u32 32) u90 90) u96 96),Z1132,Z1132⟩,⟨Z2077,Z6453,Z2077,Z2077⟩,⟨(R u57 Z2926 57),(R Z7479 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u10 Z459 10),(R (R Z4422 u32 32) u96 96),(R u10 Z459 10),(R u10 Z459 10)⟩,⟨Z1367,Z5538,Z1367,Z1367⟩,⟨Z2376,(R Z6670 u64 64),Z2376,Z2376⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7701 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4802 u78 78) u91 91),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1712,Z5675,Z1712,Z1712⟩,⟨Z2582,Z6902,Z2582,Z2582⟩,Z3386⟩,⟨⟨(R u68 Z999 68),(R (R Z5119 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1924,Z6193,Z1924,Z1924⟩,⟨(R u53 Z2760 53),(R Z7288 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30167 ok30167)
