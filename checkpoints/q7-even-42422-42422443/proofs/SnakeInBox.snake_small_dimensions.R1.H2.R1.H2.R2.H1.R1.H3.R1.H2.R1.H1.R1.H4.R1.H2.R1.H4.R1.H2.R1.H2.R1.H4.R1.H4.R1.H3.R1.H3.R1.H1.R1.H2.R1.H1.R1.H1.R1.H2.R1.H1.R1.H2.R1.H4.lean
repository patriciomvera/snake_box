import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s28499 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138547391594524) (lf 155653) (lf 155653)) (node (lf 11879653541) (lf 1008908577555300396) (lf 11879653541) (lf 11879653541)) (node (lf 132505178595533) (lf 9298185957018279116896) (lf 132505178595533) (lf 132505178595533)) (node (lf 2056403) (lf 990899680093700116) (lf 2056403) (lf 2056403))) (node (node (lf 10403045515) (lf 16107217008) (lf 10403045515) (lf 10403045515)) (node (lf 12550840499) (lf 112162266251316) (lf 12550840499) (lf 12550840499)) (node (lf 136904298930391) (lf 1022413883442593828) (lf 136904298930391) (lf 136904298930391)) (node (lf 1720444884563640382) (lf 999900282681229338) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 29139004465171) (lf 1026938371710943318) (lf 29139004465171) (lf 29139004465171)) (node (lf 13356277955) (lf 123159127523406) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 6789122472035066576908) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424565) (lf 999913477492047908) (lf 3424565) (lf 3424565))) (node (node (lf 1279038238836817932) (lf 1144016568389681180) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1679437) (lf 9371909862027747311674) (lf 1679437) (lf 1679437)) (node (lf 8389500973) (lf 999887087736193038) (lf 8389500973) (lf 8389500973)) (node (lf 3539301) (lf 1818844) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597579) (lf 125353251864620) (lf 1597579) (lf 1597579)) (node (lf 837765199679471754) (lf 139646433132588) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1728595) (lf 124809334849548) (lf 1728595) (lf 1728595)) (node (lf 7852433461) (lf 999883789738131478) (lf 7852433461) (lf 7852433461))) (node (node (lf 112159850864772) (lf 102263507550266) (lf 112159850864772) (lf 112159850864772)) (node (lf 1405189058262892568) (lf 8412553066105004310580) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 190221015138330) (lf 1022425979412856888) (lf 190221015138330) (lf 190221015138330)) (node (lf 3514795) (lf 114359544709146) (lf 3514795) (lf 3514795))) (node (node (lf 118207768879251) (lf 1144052852273938437) (lf 118207768879251) (lf 118207768879251)) (node (lf 918844288368394372) (lf 126458199326806) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16175128777) (lf 990893082486964236) (lf 16175128777) (lf 16175128777)) (node (lf 3547567) (lf 101166881374256) (lf 3547567) (lf 3547567))) (node (node (lf 2214830097) (lf 1117005965339246620) (lf 2214830097) (lf 2214830097)) (node (lf 130306960629957) (lf 1135019264605585484) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449927727) (lf 990906276760911886) (lf 7449927727) (lf 7449927727)) (lf 3482023))) (node (node (node (lf 319495) (lf 837768490630152197) (lf 319495) (lf 319495)) (node (lf 97318524477583) (lf 112161863598126) (lf 97318524477583) (lf 97318524477583)) (node (lf 48934106488855) (lf 124809334915092) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 104463671476246) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957263) (lf 1144016568994218042) (lf 5435957263) (lf 5435957263)) (node (lf 12819325107) (lf 1135006070466052148) (lf 12819325107) (lf 12819325107)) (node (lf 1144037465621446862) (lf 2056412) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3326229) (lf 999895885037305888) (lf 3326229) (lf 3326229))) (node (node (lf 5973155865) (lf 927837185984806940) (lf 5973155865) (lf 5973155865)) (node (lf 8486466154191170060422) (lf 131956831289446) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893003) (lf 118756651761676) (lf 893003) (lf 893003)) (node (lf 3244369) (lf 999917876880801848) (lf 3244369) (lf 3244369))) (node (node (lf 12013887651) (lf 1135032458745249820) (lf 12013887651) (lf 12013887651)) (node (lf 122609573945547) (lf 1144027563506171982) (lf 122609573945547) (lf 122609573945547)) (node (lf 62129856716849) (lf 6789095454835348815892) (lf 62129856716849) (lf 62129856716849)) (lf 3416479))) (node (node (node (lf 1253521) (lf 1144013270325116980) (lf 1253521) (lf 1253521)) (node (lf 62125695688749) (lf 927837186387722286) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061571222) (lf 124809334964250) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1121531563521802424) (lf 7010483408616565243930) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14027202705) (lf 1026933973664432206) (lf 14027202705) (lf 14027202705)) (node (lf 8523341871) (lf 125356808634426) (lf 8523341871) (lf 8523341871)) (node (lf 123709622460577) (lf 999880490532110348) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309861) (lf 118757993938976) (lf 3309861) (lf 3309861))) (node (node (lf 221203) (lf 14362001436) (lf 221203) (lf 221203)) (node (lf 1646789) (lf 9371864826031473524794) (lf 1646789) (lf 1646789)) (node (lf 1958059) (lf 999881590177972238) (lf 1958059) (lf 1958059)) (node (lf 3391835) (lf 999913479639531588) (lf 3391835) (lf 3391835))) (node (node (lf 783718705347707014) (lf 1144013269854748716) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1712209) (lf 1117018059967332436) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 6494001592850987663380) (lf 974947) (lf 974947)) (lf 98964972404764)))) (node (node (node (node (lf 548883) (lf 95666437472300) (lf 548883) (lf 548883)) (node (lf 1515689) (lf 112155823800364) (lf 1515689) (lf 1515689)) (node (lf 132505178595473) (lf 9298194966416557129828) (lf 132505178595473) (lf 132505178595473)) (node (lf 1728691) (lf 999913476418306068) (lf 1728691) (lf 1728691))) (node (node (lf 13624369291) (lf 16912449541) (lf 13624369291) (lf 13624369291)) (node (lf 837768498751226002) (lf 123157382692916) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 136904298930377) (lf 1022425978204897318) (lf 136904298930377) (lf 136904298930377)) (node (lf 140204310257855) (lf 7969849208440028119066) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 83417800140907063963435012) (lf 1035953267547095140) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 14161600707) (lf 136353267253326) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 999887087601975308) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178809) (lf 990888686185218086) (lf 3178809) (lf 3178809))) (node (node (lf 4228128795) (lf 1008918473160097820) (lf 4228128795) (lf 4228128795)) (node (lf 12249124497688531386380) (lf 8855464078357723643962) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175177933) (lf 91268994875406) (lf 16175177933) (lf 16175177933)) (lf 3457383))) (node (node (node (lf 7158066364012550996100) (lf 138547525812268) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532859376786292772) (lf 1135030259721961516) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 680003) (lf 1022405085873045518) (lf 680003) (lf 680003)) (node (lf 16980549861) (lf 6789122477532624715798) (lf 16980549861) (lf 16980549861))) (node (node (lf 81605370723237347941498886) (lf 1008908580172857402) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16711622837) (lf 918833285667848244) (lf 16711622837) (lf 16711622837)) (node (lf 16913268957) (lf 12751495230) (lf 16913268957) (lf 16913268957)) (node (lf 3227913) (lf 122060555894810) (lf 3227913) (lf 3227913))) (node (node (lf 117657945956486) (lf 360476) (lf 117657945956486) (lf 117657945956486)) (node (lf 1026932878649892996) (lf 139652339056726) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16712081637) (lf 7969849200743446724620) (lf 16712081637) (lf 16712081637)) (node (lf 3342661) (lf 107763951239216) (lf 3342661) (lf 3342661))) (node (node (lf 10625756950164750401552) (lf 125351037141020) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8707854109071898132676) (lf 9371954907919625748556) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194343) (lf 118756785979406) (lf 16175194343) (lf 16175194343)) (lf 3473779))) (node (node (node (lf 1368199) (lf 927840488210939956) (lf 1368199) (lf 1368199)) (node (lf 96218744414351) (lf 123156980039726) (lf 96218744414351) (lf 96218744414351)) (node (lf 122610110882003) (lf 16845537300) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577781975) (lf 990906277297782806) (lf 16577781975) (lf 16577781975))) (node (node (lf 3288604689) (lf 963882479369502796) (lf 3288604689) (lf 3288604689)) (node (lf 12550758555) (lf 9298167918430513791028) (lf 12550758555) (lf 12550758555)) (node (lf 193520556769360) (lf 6493893502061884063756) (lf 193520556769360) (lf 193520556769360)) (node (lf 3375389) (lf 101165807632416) (lf 3375389) (lf 3375389))) (node (node (lf 14563877015) (lf 918833285130780700) (lf 14563877015) (lf 14563877015)) (node (lf 4899528773) (lf 136355548954736) (lf 4899528773) (lf 4899528773)) (node (lf 811083) (lf 5682263785514463297550) (lf 811083) (lf 811083)) (node (lf 3424597) (lf 999907981678657598) (lf 3424597) (lf 3424597))) (node (node (lf 55528894341157) (lf 1144046255204073500) (lf 55528894341157) (lf 55528894341157)) (node (lf 131406606508239) (lf 9298167932724164952142) (lf 131406606508239) (lf 131406606508239)) (node (lf 16175194321) (lf 999883789603913748) (lf 16175194321) (lf 16175194321)) (lf 3539325))) (node (node (node (lf 1646745) (lf 13691314252) (lf 1646745) (lf 1646745)) (node (lf 11879702697) (lf 1035923578652622894) (lf 11879702697) (lf 11879702697)) (node (lf 1777753) (lf 16845586458) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 999887088541499418) (lf 2072701) (lf 2072701))) (node (node (lf 1812111379) (lf 1144027563506122759) (lf 1812111379) (lf 1812111379)) (node (lf 140200551866543) (lf 138550948364346) (lf 140200551866543) (lf 140200551866543)) (node (lf 1013431976714698912) (lf 990874390789013516) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3457325) (lf 999890387747520548) (lf 3457325) (lf 3457325))) (node (node (lf 10403070090) (lf 16107044892) (lf 10403070090) (lf 10403070090)) (node (lf 1663051) (lf 9298086856935755857978) (lf 1663051) (lf 1663051)) (node (lf 2056363) (lf 7010456380421731205134) (lf 2056363) (lf 2056363)) (node (lf 3539291) (lf 990910678565584966) (lf 3539291) (lf 3539291))) (node (node (lf 1035923583015338118) (lf 688172) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62128917192783) (lf 1135033558256894036) (lf 62128917192783) (lf 62128917192783)) (node (lf 811059) (lf 96766955749396) (lf 811059) (lf 811059)) (lf 112159112134684)))) (node (node (node (node (lf 1335429) (lf 1089580) (lf 1335429) (lf 1335429)) (node (lf 3154468899) (lf 113255335444524) (lf 3154468899) (lf 3154468899)) (node (lf 132506252353737) (lf 9372026979807314968678) (lf 132506252353737) (lf 132506252353737)) (node (lf 8121131109) (lf 118757188632596) (lf 8121131109) (lf 8121131109))) (node (node (lf 42334217805837) (lf 17046741118) (lf 42334217805837) (lf 42334217805837)) (node (lf 11363716797751741530148) (lf 136351522422836) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1117015867454570648) (lf 1022424879364341808) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1148555360443547838) (lf 990899680496353306) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 83572884127876) (lf 1117018060839911524) (lf 83572884127876) (lf 83572884127876)) (node (lf 55531042021443) (lf 15033172052) (lf 55531042021443) (lf 55531042021443)) (node (lf 16040911015) (lf 90169349013516) (lf 16040911015) (lf 16040911015)) (node (lf 3309881) (lf 990896382766727206) (lf 3309881) (lf 3309881))) (node (node (lf 1812127759) (lf 1117004865827602460) (lf 1812127759) (lf 1812127759)) (node (lf 114912724082829) (lf 9372026955618059157562) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135039063399366860) (lf 101164599672846) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3457387))) (node (node (node (lf 565253) (lf 11678031918) (lf 565253) (lf 565253)) (node (lf 26941189349415) (lf 1144052852273938476) (lf 26941189349415) (lf 26941189349415)) (node (lf 48933972369477) (lf 124809334865934) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023543) (lf 999887088273063958) (lf 2023543) (lf 2023543))) (node (node (lf 927820697673220230) (lf 1080966174210916410) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16711622809) (lf 927840484922605620) (lf 16711622809) (lf 16711622809)) (node (lf 123710025162959) (lf 1022431477910601798) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195149) (lf 6789140497428692369440) (lf 3195149) (lf 3195149))) (node (node (lf 2214797335) (lf 5637505052) (lf 2214797335) (lf 2214797335)) (node (lf 56630687883331) (lf 136354475212896) (lf 56630687883331) (lf 56630687883331)) (node (lf 16712081577) (lf 990899679556829196) (lf 16712081577) (lf 16712081577)) (node (lf 3342663) (lf 114361021104176) (lf 3342663) (lf 3342663))) (node (node (lf 2617548835) (lf 138546787287068) (lf 2617548835) (lf 2617548835)) (node (lf 8707854107422429315212) (lf 9371981929517390020684) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 5903633724897170210836) (lf 17114718439) (lf 17114718439)) (lf 3408249))) (node (node (node (lf 1187975) (lf 1008905279020367877) (lf 1187975) (lf 1187975)) (node (lf 131404458745999) (lf 136351119769646) (lf 131404458745999) (lf 131404458745999)) (node (lf 135804653084887) (lf 15234940950) (lf 135804653084887) (lf 135804653084887)) (node (lf 66528305946681) (lf 118757322850326) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10805715087) (lf 1117004865827602437) (lf 10805715087) (lf 10805715087)) (node (lf 2072763) (lf 9372026952319524274228) (lf 2072763) (lf 2072763)) (node (lf 123710025212113) (lf 999877191997177868) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522845) (lf 104464342564896) (lf 3522845) (lf 3522845))) (node (node (lf 12416458905) (lf 1035926877187244060) (lf 12416458905) (lf 12416458905)) (node (lf 5973286981) (lf 139654620758136) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 7010429358823966933006) (lf 1958125) (lf 1958125)) (node (lf 3424599) (lf 114361960628286) (lf 3424599) (lf 3424599))) (node (node (lf 1026913085091496068) (lf 11677319212) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 122609439662223) (lf 1117010363385823316) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175177905) (lf 7010483405318030360596) (lf 16175177905) (lf 16175177905)) (lf 3441023))) (node (node (node (lf 1006739467) (lf 1089620) (lf 1006739467) (lf 1006739467)) (node (lf 16174686377) (lf 1144009971320127534) (lf 16174686377) (lf 16174686377)) (node (lf 66526963769429) (lf 1022421579755667488) (lf 66526963769429) (lf 66526963769429)) (node (lf 25502392428) (lf 7010555466210603302938) (lf 25502392428) (lf 25502392428))) (node (node (lf 14161191059) (lf 125353386082388) (lf 14161191059) (lf 14161191059)) (node (lf 1564833) (lf 117661435084876) (lf 1564833) (lf 1564833)) (node (lf 843875) (lf 7010456379322219577356) (lf 843875) (lf 843875)) (node (lf 3457327) (lf 999900283352317988) (lf 3457327) (lf 3457327))) (node (node (lf 102264984453258) (lf 918836583665713180) (lf 102264984453258) (lf 102264984453258)) (node (lf 614467) (lf 1026922976333430842) (lf 614467) (lf 614467)) (node (lf 7584194661) (lf 999883789201260558) (lf 7584194661) (lf 7584194661)) (node (lf 3473761) (lf 14899789894) (lf 3473761) (lf 3473761))) (node (node (lf 3825541159) (lf 15435874348) (lf 3825541159) (lf 3825541159)) (node (lf 53331750395921) (lf 1144052852273938516) (lf 53331750395921) (lf 53331750395921)) (node (lf 2056437) (lf 990893083023835156) (lf 2056437) (lf 2056437)) (lf 8926167068)))) (node (node (node (node (lf 1335431) (lf 5637505029) (lf 1335431) (lf 1335431)) (node (lf 12550791339) (lf 126450682986540) (lf 12550791339) (lf 12550791339)) (node (lf 8855378520966094717072) (lf 1022401787203895308) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8389566549) (lf 5903651740395191353366) (lf 8389566549) (lf 8389566549))) (node (node (lf 81000834017453136398098436) (lf 918836587491065914) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12416622741) (lf 7600896326860307644468) (lf 12416622741) (lf 12416622741)) (node (lf 23220338762) (lf 124809335144496) (lf 23220338762) (lf 23220338762)) (node (lf 3195139) (lf 999907979262738458) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 1144039658738401380) (lf 1237015) (lf 1237015)) (node (lf 97926681079912863791333380) (lf 16912449620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175128805) (lf 990888684440387596) (lf 16175128805) (lf 16175128805)) (node (lf 3473723) (lf 118758396592166) (lf 3473723) (lf 3473723))) (node (node (lf 1288063580436119574) (lf 1008919572671741980) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 121510062301381) (lf 9371873843126332932172) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584211023) (lf 104463134605326) (lf 7584211023) (lf 7584211023)) (lf 3375473))) (node (node (node (lf 1613957) (lf 1080959577006932014) (lf 1613957) (lf 1613957)) (node (lf 34637770711055) (lf 810743596075876398) (lf 34637770711055) (lf 34637770711055)) (node (lf 12544308436063486623764) (lf 1022405086275698708) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8523800679) (lf 96767089967126) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187857) (lf 1135009369605242938) (lf 1187857) (lf 1187857)) (node (lf 1414164371814629402) (lf 1026919677798547508) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1144037465621446862) (lf 15235416144) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3195157) (lf 91270202834976) (lf 3195157) (lf 3195157))) (node (node (lf 3825410069) (lf 138546786959388) (lf 3825410069) (lf 3825410069)) (node (lf 118211393151171) (lf 131956697071716) (lf 118211393151171) (lf 118211393151171)) (node (lf 1117019166727536808) (lf 990906276626694156) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3440975) (lf 999903583229427768) (lf 3440975) (lf 3440975))) (node (node (lf 11476967587) (lf 1144031961552699420) (lf 11476967587) (lf 11476967587)) (node (lf 12322920481182758551622) (lf 1026933971449708622) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17114718383) (lf 999881590580625428) (lf 17114718383) (lf 17114718383)) (lf 3187075))) (node (node (node (lf 1187973) (lf 1080962875541815348) (lf 1187973) (lf 1187973)) (node (lf 8781505959783715651726) (lf 7896044228741662457902) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609976533143) (lf 1022413882771505178) (lf 122609976533143) (lf 122609976533143)) (node (lf 1693419988130136120) (lf 6051252716781923729434) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 11879456909) (lf 1144026464598868044) (lf 11879456909) (lf 11879456909)) (node (lf 1564735) (lf 113262180548666) (lf 1564735) (lf 1564735)) (node (lf 123710025113761) (lf 6789068428839538032652) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244321) (lf 108862389141536) (lf 3244321) (lf 3244321))) (node (node (lf 1269787) (lf 12482723868) (lf 1269787) (lf 1269787)) (node (lf 14564270279) (lf 8412634134196832010298) (lf 14564270279) (lf 14564270279)) (node (lf 1941675) (lf 5682272792713718054926) (lf 1941675) (lf 1941675)) (node (lf 3227993) (lf 122060556189758) (lf 3227993) (lf 3227993))) (node (node (lf 1368103) (lf 12080021548) (lf 1368103) (lf 1368103)) (node (lf 8781587041621250719886) (lf 1035951066443415636) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974965) (lf 7231862348601457147924) (lf 974965) (lf 974965)) (lf 1105925))) (node (node (node (lf 9597722763) (lf 15301910628) (lf 9597722763) (lf 9597722763)) (node (lf 3959857203) (lf 9371972905825460846638) (lf 3959857203) (lf 3959857203)) (node (lf 103972048106303450790821912) (lf 124809335013408) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16980484317) (lf 999895884634652698) (lf 16980484317) (lf 16980484317))) (node (node (lf 12013756563) (lf 138547391594580) (lf 12013756563) (lf 12013756563)) (node (lf 1515681) (lf 138552156323916) (lf 1515681) (lf 1515681)) (node (lf 1859747) (lf 999883789067042828) (lf 1859747) (lf 1859747)) (node (lf 3260721) (lf 990899681167441956) (lf 3260721) (lf 3260721))) (node (node (lf 18143888187405) (lf 1008908577555300380) (lf 18143888187405) (lf 18143888187405)) (node (lf 13758980235) (lf 1144016568389894202) (lf 13758980235) (lf 13758980235)) (node (lf 8389501029) (lf 7231844330904412749838) (lf 8389501029) (lf 8389501029)) (node (lf 3391845) (lf 14899871824) (lf 3391845) (lf 3391845))) (node (node (lf 11342766245) (lf 17046683692) (lf 11342766245) (lf 11342766245)) (node (lf 101553310987325458780586000) (lf 9372026971011221946454) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056439) (lf 7969849205141493235732) (lf 2056439) (lf 2056439)) (lf 125353251864604))))) (node (node (node (node (node (lf 548869) (lf 138547525812252) (lf 548869) (lf 548869)) (node (lf 1384613) (lf 1080966172666970156) (lf 1384613) (lf 1384613)) (node (lf 123709085573321) (lf 9371972933313251541088) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056371) (lf 990900779605344276) (lf 2056371) (lf 2056371))) (node (node (lf 11476787339) (lf 16107044871) (lf 11476787339) (lf 11476787339)) (node (lf 12148170915) (lf 113261777895476) (lf 12148170915) (lf 12148170915)) (node (lf 123709622509721) (lf 1022418281489170468) (lf 123709622509721) (lf 123709622509721)) (node (lf 210015244697662) (lf 101165404979226) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 29139004497941) (lf 1144031961552699399) (lf 29139004497941) (lf 29139004497941)) (node (lf 13624713411) (lf 125358150811726) (lf 13624713411) (lf 13624713411)) (node (lf 15906676933) (lf 7010483400919983849484) (lf 15906676933) (lf 15906676933)) (node (lf 3473717) (lf 118758262374436) (lf 3473717) (lf 3473717))) (node (node (lf 1279039888305586188) (lf 927853678659469340) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 42336231399437) (lf 8412724206189379584058) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 87970459942926) (lf 7315497005) (lf 7315497005)) (lf 3359079))) (node (node (node (lf 1335443) (lf 136347495268357) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 1026938369496236076) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 15234859020) (lf 5839167571) (lf 5839167571)) (node (lf 16980582645) (lf 84672461881366) (lf 16980582645) (lf 16980582645))) (node (node (lf 1171471) (lf 102263641767994) (lf 1171471) (lf 1171471)) (node (lf 11511308765289616048152) (lf 8855274923874838855732) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 139103322218701) (lf 124809469427768) (lf 139103322218701) (lf 139103322218701)) (node (lf 3383707) (lf 990910675612794906) (lf 3383707) (lf 3383707))) (node (node (lf 83573018345606) (lf 1144052852743716988) (lf 83573018345606) (lf 83573018345606)) (node (lf 8412634141899923931268) (lf 131955757547606) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175128745) (lf 999900281741705228) (lf 16175128745) (lf 16175128745)) (node (lf 3195205) (lf 990896383437815856) (lf 3195205) (lf 3195205))) (node (node (lf 6509830173) (lf 1144027563506122780) (lf 6509830173) (lf 6509830173)) (node (lf 121509793800333) (lf 1144026463994544204) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735119) (lf 114358739402766) (lf 8523735119) (lf 8523735119)) (lf 3359091))) (node (node (node (lf 581639) (lf 837768495663366196) (lf 581639) (lf 581639)) (node (lf 105015240155279) (lf 113261375242286) (lf 105015240155279) (lf 105015240155279)) (node (lf 12618104419557713788998) (lf 124809469132820) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16712130775) (lf 990900779739562006) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214731789) (lf 927853682350473292) (lf 2214731789) (lf 2214731789)) (node (lf 12819325099) (lf 1144013269855010868) (lf 12819325099) (lf 12819325099)) (node (lf 139652943757518) (lf 1859806) (lf 139652943757518) (lf 139652943757518)) (node (lf 3211543) (lf 96767761055776) (lf 3211543) (lf 3211543))) (node (node (lf 10268893333) (lf 95663149137948) (lf 10268893333) (lf 10268893333)) (node (lf 8486466157489772093574) (lf 136354877866086) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 892971) (lf 122060555780108) (lf 892971) (lf 892971)) (node (lf 3342673) (lf 14765457464) (lf 3342673) (lf 3342673))) (node (node (lf 8338730055520019054755) (lf 1144039658134208540) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912858300559) (lf 8412679181188222074958) (lf 114912858300559) (lf 114912858300559)) (node (lf 1657386792662171728) (lf 7010456383720266088468) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3441021))) (node (node (node (lf 1384593) (lf 12482723845) (lf 1384593) (lf 1384593)) (node (lf 62125695672361) (lf 9298086850338686091310) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076770979996205891734) (lf 122056126259226) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072827) (lf 7231844337501482516506) (lf 2072827) (lf 2072827))) (node (node (lf 7674638256168252850316) (lf 1080977169192976462) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819325103) (lf 126456320278586) (lf 12819325103) (lf 12819325103)) (node (lf 1013431976714764496) (lf 81373255860236) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162407) (lf 122060555943968) (lf 3162407) (lf 3162407))) (node (node (lf 221195) (lf 15033171996) (lf 221195) (lf 221195)) (node (lf 14564335817) (lf 927843783457488954) (lf 14564335817) (lf 14564335817)) (node (lf 1859787) (lf 82472901722126) (lf 1859787) (lf 1859787)) (node (lf 3440987) (lf 122060556238916) (lf 3440987) (lf 3440987))) (node (node (lf 8486285992611741450374) (lf 12482723884) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 53331750412365) (lf 1135032458745249876) (lf 53331750412365) (lf 53331750412365)) (node (lf 974931) (lf 7010555462912068419604) (lf 974931) (lf 974931)) (lf 1089564)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98964972404780) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 963882476215304236) (lf 1400875) (lf 1400875)) (node (lf 132506252353741) (lf 9371981942711529554020) (lf 132506252353741) (lf 132506252353741)) (node (lf 9224480056518695862450) (lf 114359142055956) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1155085) (lf 16912523388) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 125356405981236) (lf 1482805) (lf 1482805)) (node (lf 136904298930329) (lf 15235072038) (lf 136904298930329) (lf 136904298930329)) (node (lf 140203773386943) (lf 990896381961420826) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 83418980732527781374738436) (lf 1035953267681312868) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 14161633475) (lf 138552290541646) (lf 14161633475) (lf 14161633475)) (node (lf 65427854647335) (lf 87970325725196) (lf 65427854647335) (lf 65427854647335)) (node (lf 3211577) (lf 96768163708966) (lf 3211577) (lf 3211577))) (node (node (lf 2214780943) (lf 1026932871938015260) (lf 2214780943) (lf 2214780943)) (node (lf 12249124496039062568972) (lf 9150611983537613340730) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980484325) (lf 7674638246268285353998) (lf 16980484325) (lf 16980484325)) (lf 3506535))) (node (node (node (lf 106501) (lf 139646903238700) (lf 106501) (lf 106501)) (node (lf 11068532859376786292748) (lf 1144037459110920236) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14430134467) (lf 1022413881966198798) (lf 14430134467) (lf 14430134467)) (node (lf 16980549813) (lf 7010483406417541988374) (lf 16980549813) (lf 16980549813))) (node (node (lf 113811198713999) (lf 1026922978548154426) (lf 113811198713999) (lf 113811198713999)) (node (lf 136901614280873) (lf 8412634130898297126964) (lf 136901614280873) (lf 136901614280873)) (node (lf 138553499295948) (lf 15235268670) (lf 138553499295948) (lf 138553499295948)) (node (lf 3260681) (lf 14765211674) (lf 3260681) (lf 3260681))) (node (node (lf 117657878806662) (lf 102258474057756) (lf 117657878806662) (lf 117657878806662)) (node (lf 1630279) (lf 125359358771296) (lf 1630279) (lf 1630279)) (node (lf 16711983305) (lf 990896381021896716) (lf 16711983305) (lf 16711983305)) (node (lf 3162439) (lf 999907980739133488) (lf 3162439) (lf 3162439))) (node (node (lf 15100813465) (lf 126450682986524) (lf 15100813465) (lf 15100813465)) (node (lf 8117504253868195217548) (lf 8486529206778466173004) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114734831) (lf 122060555796494) (lf 17114734831) (lf 17114734831)) (lf 3506547))) (node (node (node (lf 1630343) (lf 98961684070405) (lf 1630343) (lf 1630343)) (node (lf 105015105904783) (lf 125356003328046) (lf 105015105904783) (lf 105015105904783)) (node (lf 119311441748167) (lf 1022401787874983958) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144050661371723990) (lf 999913476552523798) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 5436088337) (lf 1026932874152804428) (lf 5436088337) (lf 5436088337)) (node (lf 105015911276699) (lf 9371954894725486215220) (lf 105015911276699) (lf 105015911276699)) (node (lf 193520556769312) (lf 7010402336126691033100) (lf 193520556769312) (lf 193520556769312)) (node (lf 3440925) (lf 7969849211738563002400) (lf 3440925) (lf 3440925))) (node (node (lf 10805780629) (lf 927840484519739420) (lf 10805780629) (lf 10805780629)) (node (lf 5436416071) (lf 138554572243056) (lf 5436416071) (lf 5436416071)) (node (lf 811051) (lf 5903624714399380570126) (lf 811051) (lf 811051)) (node (lf 3473749) (lf 108864402407486) (lf 3473749) (lf 3473749))) (node (node (lf 88253503491431971867082756) (lf 1135043453861691420) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 122609573945487) (lf 9371972923417646891086) (lf 122609573945487) (lf 122609573945487)) (node (lf 16175194289) (lf 84672327663636) (lf 16175194289) (lf 16175194289)) (lf 3359103))) (node (node (node (lf 1646761) (lf 13825515598) (lf 1646761) (lf 1646761)) (node (lf 11879702673) (lf 1080959575597416494) (lf 11879702673) (lf 11879702673)) (node (lf 53332287348821) (lf 1022407286104293408) (lf 53332287348821) (lf 53332287348821)) (node (lf 208915598835820) (lf 87971265249306) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10134659219) (lf 123151745449989) (lf 10134659219) (lf 10134659219)) (node (lf 139650796044462) (lf 139650460008506) (lf 139650796044462) (lf 139650796044462)) (node (lf 1013431976446263456) (lf 82472767504396) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3506477) (lf 91270471270436) (lf 3506477) (lf 3506477))) (node (node (lf 12483518610) (lf 16643981340) (lf 12483518610) (lf 12483518610)) (node (lf 5302231115) (lf 9371873833230728282170) (lf 5302231115) (lf 5302231115)) (node (lf 1663147) (lf 7231817309306648477710) (lf 1663147) (lf 1663147)) (node (lf 3318163) (lf 999917877820325958) (lf 3318163) (lf 3318163))) (node (node (lf 1384489) (lf 14362001452) (lf 1384489) (lf 1384489)) (node (lf 53331750412305) (lf 1144040757645852756) (lf 53331750412305) (lf 53331750412305)) (node (lf 679987) (lf 7010591491709087449108) (lf 679987) (lf 679987)) (lf 112159246352412)))) (node (node (node (node (lf 1597573) (lf 102258474057733) (lf 1597573) (lf 1597573)) (node (lf 3959808043) (lf 1144027563506122796) (lf 3959808043) (lf 3959808043)) (node (lf 132506252353681) (lf 9372081023002843512934) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121131093) (lf 122060555845652) (lf 8121131093) (lf 8121131093))) (node (node (lf 80999653353768227677749252) (lf 17046683655) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11363716797751741530132) (lf 138550545711156) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1117012018962432152) (lf 1022425978875985968) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1148555359906676926) (lf 999906879751094298) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 810731505810817156) (lf 1135032459349426276) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 55531042054213) (lf 15301640276) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577781927) (lf 7010555458514021908492) (lf 16577781927) (lf 16577781927)) (node (lf 3359035) (lf 999903582021468198) (lf 3359035) (lf 3359035))) (node (node (lf 4228079639) (lf 1135019264605519900) (lf 4228079639) (lf 4228079639)) (node (lf 121509793849541) (lf 9298276008120105762874) (lf 121509793849541) (lf 121509793849541)) (node (lf 1957999) (lf 7969849201842958352398) (lf 1957999) (lf 1957999)) (lf 3506539))) (node (node (node (lf 1155205) (lf 837765192095219717) (lf 1155205) (lf 1155205)) (node (lf 34637904994343) (lf 98967723868206) (lf 34637904994343) (lf 34637904994343)) (node (lf 48933972254741) (lf 15234875406) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523817079) (lf 87970996813846) (lf 8523817079) (lf 8523817079))) (node (node (lf 7600842263877932630150) (lf 1116994970222804997) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1116994424494424216) (lf 9371873829932193398836) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 140202833862871) (lf 15235334214) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244301) (lf 999889287967440928) (lf 3244301) (lf 3244301))) (node (node (lf 3825410071) (lf 117653515894812) (lf 3825410071) (lf 3825410071)) (node (lf 56630687948871) (lf 138553498501216) (lf 56630687948871) (lf 56630687948871)) (node (lf 1117024664420122824) (lf 990900779068473356) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3375437) (lf 118759067680816) (lf 3375437) (lf 3375437))) (node (node (lf 2885984291) (lf 139646433132572) (lf 2885984291) (lf 2885984291)) (node (lf 8707854109071898083468) (lf 9372062994310682837068) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911055) (lf 6789077440436839301140) (lf 16040911055) (lf 16040911055)) (lf 3424633))) (node (node (node (lf 1253511) (lf 1008905281503756340) (lf 1253511) (lf 1253511)) (node (lf 7010555477762724118670) (lf 138550143057966) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122610110881943) (lf 16845553686) (lf 122610110881943) (lf 122610110881943)) (node (lf 1693419988264583256) (lf 122060555862038) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 11879456911) (lf 1117004866700378188) (lf 11879456911) (lf 11879456911)) (node (lf 16980074677) (lf 9372062981116543303732) (lf 16980074677) (lf 16980074677)) (node (lf 123710025212065) (lf 78074720927756) (lf 123710025212065) (lf 123710025212065)) (node (lf 3408159) (lf 999906880153747488) (lf 3408159) (lf 3408159))) (node (node (lf 14563942553) (lf 1080962874132037660) (lf 14563942553) (lf 14563942553)) (node (lf 5973352521) (lf 139654889193596) (lf 5973352521) (lf 5973352521)) (node (lf 1941731) (lf 990873291411587086) (lf 1941731) (lf 1941731)) (node (lf 3473751) (lf 990910678028714046) (lf 3473751) (lf 3473751))) (node (node (lf 8412526037914533249156) (lf 95663149137964) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 131406606491791) (lf 1135024762163740756) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507057660081) (lf 7969714097152671875092) (lf 132507057660081) (lf 132507057660081)) (lf 3473791))) (node (node (node (lf 1812045835) (lf 14362386518) (lf 1812045835) (lf 1812045835)) (node (lf 16174686353) (lf 8486466139891008454702) (lf 16174686353) (lf 16174686353)) (node (lf 66526426865737) (lf 1022424878290599968) (lf 66526426865737) (lf 66526426865737)) (node (lf 208915598835820) (lf 7305703371390492999706) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10403111059) (lf 126452897726548) (lf 10403111059) (lf 10403111059)) (node (lf 12819308721) (lf 123158993305676) (lf 12819308721) (lf 12819308721)) (node (lf 1876195) (lf 7674539165976971395084) (lf 1876195) (lf 1876195)) (node (lf 3506479) (lf 990896382632509476) (lf 3506479) (lf 3506479))) (node (node (lf 18143888236565) (lf 927843783054671900) (lf 18143888236565) (lf 18143888236565)) (node (lf 614411) (lf 1080966172667183162) (lf 614411) (lf 614411)) (node (lf 8389533805) (lf 84671925010446) (lf 8389533805) (lf 8389533805)) (node (lf 3490145) (lf 999917878491414608) (lf 3490145) (lf 3490145))) (node (node (lf 3288670245) (lf 16107044908) (lf 3288670245) (lf 3288670245)) (node (lf 62128917192777) (lf 9371972927815693402198) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007267) (lf 999900282278576148) (lf 2007267) (lf 2007267)) (lf 9060384796)))) (node (node (node (node (lf 1597575) (lf 8926167084) (lf 1597575) (lf 1597575)) (node (lf 11745452171) (lf 131948912214060) (lf 11745452171) (lf 11745452171)) (node (lf 8855446076609906966672) (lf 1022405085738827788) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8389566517) (lf 6493947550754970746902) (lf 8389566517) (lf 8389566517))) (node (node (lf 79174300680324) (lf 918836587625283642) (lf 79174300680324) (lf 79174300680324)) (node (lf 9002839869819446395028) (lf 837768492375031860) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 23220338714) (lf 15235153968) (lf 23220338714) (lf 23220338714)) (node (lf 3260675) (lf 108861986488346) (lf 3260675) (lf 3260675))) (node (node (lf 5838675991) (lf 1144040757645852679) (lf 5838675991) (lf 5838675991)) (node (lf 97926681115943860034904068) (lf 17046683732) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16711999717) (lf 999895883695128588) (lf 16711999717) (lf 16711999717)) (node (lf 3506491) (lf 14765309990) (lf 3506491) (lf 3506491))) (node (node (lf 1288063580436119566) (lf 1026933971449659420) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 130306960662733) (lf 963882476215369804) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584210991) (lf 999906878945787918) (lf 7584210991) (lf 7584210991)) (lf 3408241))) (node (node (node (lf 1105927) (lf 1144009971790233646) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122169870) (lf 8486313017503677579310) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12544308434414017740820) (lf 1022413882368851988) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523800663) (lf 999900282412793878) (lf 8523800663) (lf 8523800663))) (node (node (lf 1140973581) (lf 1135009369739460666) (lf 1140973581) (lf 1140973581)) (node (lf 1414164371814563866) (lf 1035926877187506228) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123160269340878) (lf 15235481688) (lf 123160269340878) (lf 123160269340878)) (node (lf 3227925) (lf 6789194540624220913696) (lf 3227925) (lf 3227925))) (node (node (lf 5972893717) (lf 139646432804892) (lf 5972893717) (lf 5972893717)) (node (lf 127008023109831) (lf 136354743648356) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664419893416) (lf 999913475881435148) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3457359) (lf 104465953177656) (lf 3457359) (lf 3457359))) (node (node (lf 12013838499) (lf 1080987063388209180) (lf 12013838499) (lf 12013838499)) (node (lf 12322920481182758551566) (lf 1035941170838667342) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16040714415) (lf 82473304375316) (lf 16040714415) (lf 16040714415)) (lf 3219847))) (node (node (node (lf 1253509) (lf 1116991671687872517) (lf 1253509) (lf 1253509)) (node (lf 8781505959783715618958) (lf 8412553062806469427246) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804653068439) (lf 1022418280818081818) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130777) (lf 6125039693076896153626) (lf 16712130777) (lf 16712130777))) (node (node (lf 14026940557) (lf 113255335444485) (lf 14026940557) (lf 14026940557)) (node (lf 4228341807) (lf 12482936890) (lf 4228341807) (lf 4228341807)) (node (lf 123709890961617) (lf 7010429357724455305228) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178789) (lf 990906277968871456) (lf 3178789) (lf 3178789))) (node (node (lf 3959660571) (lf 13690830876) (lf 3959660571) (lf 3959660571)) (node (lf 1646791) (lf 8855355991966666555450) (lf 1646791) (lf 1646791)) (node (lf 1958115) (lf 5903633721598635327502) (lf 1958115) (lf 1958115)) (node (lf 3277145) (lf 14765506622) (lf 3277145) (lf 3277145))) (node (node (lf 56628003282983) (lf 837768490630152236) (lf 56628003282983) (lf 56628003282983)) (node (lf 8781650092566125297806) (lf 1080987063388209236) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 958563) (lf 7969732111551181389844) (lf 958563) (lf 958563)) (lf 2953019397))) (node (node (node (lf 10403029131) (lf 15435874309) (lf 10403029131) (lf 10403029131)) (node (lf 3959840803) (lf 9372026949020989390894) (lf 3959840803) (lf 3959840803)) (node (lf 103972048137830297584074776) (lf 124809469231136) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1139548161054703836) (lf 96767358402586) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14161240211) (lf 138547525812308) (lf 14161240211) (lf 14161240211)) (node (lf 1450145) (lf 139651667968076) (lf 1450145) (lf 1450145)) (node (lf 1876069) (lf 84671790792716) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 999906880422182948) (lf 3309873) (lf 3309873))) (node (node (lf 10477894764999764770828) (lf 1026922976333217820) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13893198019) (lf 8412679170193105797178) (lf 13893198019) (lf 13893198019)) (node (lf 7315693645) (lf 7674566188674247294990) (lf 7315693645) (lf 7315693645)) (node (lf 3424613) (lf 122060556402776) (lf 3424613) (lf 3424613))) (node (node (lf 11879653543) (lf 918836583665713196) (lf 11879653543) (lf 11879653543)) (node (lf 101553901283135817486237712) (lf 9298276023513268551766) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023651) (lf 990896381558767636) (lf 2023651) (lf 2023651)) (lf 125353386082332))))) (node (node (node (node (node (lf 155655) (lf 139646903238684) (lf 155655) (lf 155655)) (node (lf 12416589993) (lf 1116994970222805036) (lf 12416589993) (lf 12416589993)) (node (lf 132506252353743) (lf 9371981940512506298464) (lf 132506252353743) (lf 132506252353743)) (node (lf 1859795) (lf 999907978860085268) (lf 1859795) (lf 1859795))) (node (node (lf 13624270987) (lf 16107233392) (lf 13624270987) (lf 13624270987)) (node (lf 12550824099) (lf 12080283700) (lf 12550824099) (lf 12550824099)) (node (lf 136903762043081) (lf 1022421580024102948) (lf 136903762043081) (lf 136903762043081)) (node (lf 210015244632126) (lf 7231979445490303877146) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 46731190542357) (lf 1026943869269082208) (lf 46731190542357) (lf 46731190542357)) (node (lf 14161584323) (lf 126457662455886) (lf 14161584323) (lf 14161584323)) (node (lf 16443547813) (lf 7674566187574735667212) (lf 16443547813) (lf 16443547813)) (node (lf 3506485) (lf 14765293604) (lf 3506485) (lf 3506485))) (node (node (lf 2214813719) (lf 112155823800348) (lf 2214813719) (lf 2214813719)) (node (lf 44535388872717) (lf 9298167921729048674362) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177957) (lf 90169483231246) (lf 16175177957) (lf 16175177957)) (lf 3408231))) (node (node (node (lf 1597587) (lf 136348368306220) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 1117010363385823276) (lf 26941055082509) (lf 26941055082509)) (node (lf 696403) (lf 1022399588314824718) (lf 696403) (lf 696403)) (node (lf 16712114405) (lf 6051252714582900473878) (lf 16712114405) (lf 16712114405))) (node (node (lf 3154255887) (lf 963872583899070522) (lf 3154255887) (lf 3154255887)) (node (lf 1405189058262794264) (lf 9150422829054728552500) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 138553499295948) (lf 15235219512) (lf 138553499295948) (lf 138553499295948)) (node (lf 3178761) (lf 999917874867535898) (lf 3178761) (lf 3178761))) (node (node (lf 963853893275631750) (lf 1144052852273938439) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1026930679425286276) (lf 136353804124246) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16711999689) (lf 101164465455116) (lf 16711999689) (lf 16711999689)) (node (lf 3227973) (lf 999903582692556848) (lf 3227973) (lf 3227973))) (node (node (lf 6509830169) (lf 117653516222492) (lf 6509830169) (lf 6509830169)) (node (lf 130305886822541) (lf 8486466156383682871372) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735087) (lf 990910674807488526) (lf 8523735087) (lf 8523735087)) (lf 3391859))) (node (node (node (lf 1171591) (lf 918833285130780677) (lf 1171591) (lf 1171591)) (node (lf 131403519221903) (lf 11677630510) (lf 131403519221903) (lf 131403519221903)) (node (lf 12618104419557713788950) (lf 9932922900) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17114783975) (lf 999907978994302998) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288473613) (lf 112155823800325) (lf 3288473613) (lf 3288473613)) (node (lf 12819325083) (lf 9371909858729212428340) (lf 12819325083) (lf 12819325083)) (node (lf 1843297) (lf 2056414) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 7969822190140798730272) (lf 3277079) (lf 3277079))) (node (node (lf 10805780631) (lf 1135002771930857500) (lf 10805780631) (lf 10805780631)) (node (lf 8486466157489704943750) (lf 138553901154406) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909387) (lf 14765096972) (lf 909387) (lf 909387)) (node (lf 3375445) (lf 14899675192) (lf 3375445) (lf 3375445))) (node (node (lf 1351717) (lf 1144040757645852700) (lf 1351717) (lf 1351717)) (node (lf 122609573945543) (lf 8855401038958056620110) (lf 122609573945543) (lf 122609573945543)) (node (lf 1657386792662171696) (lf 7969687075554907602964) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3473789))) (node (node (node (lf 1646737) (lf 12483338298) (lf 1646737) (lf 1646737)) (node (lf 11216124826914795094032) (lf 963865983540953134) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798002144061472918) (lf 10335576090) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089211) (lf 7969714100451206758426) (lf 2089211) (lf 2089211))) (node (node (lf 1204243) (lf 1080977169327194190) (lf 1204243) (lf 1204243)) (node (lf 17114325179) (lf 131953878499386) (lf 17114325179) (lf 17114325179)) (node (lf 8302034753247350751392) (lf 5903633720499123699724) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3375405) (lf 14765260832) (lf 3375405) (lf 3375405))) (node (node (lf 483355) (lf 15301640220) (lf 483355) (lf 483355)) (node (lf 1712329) (lf 8855364999165921312826) (lf 1712329) (lf 1712329)) (node (lf 1859755) (lf 5903651735997144842254) (lf 1859755) (lf 1859755)) (node (lf 3473755) (lf 14765555780) (lf 3473755) (lf 3473755))) (node (node (lf 1035920284480454790) (lf 13690830892) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62127843434573) (lf 1144039658134208596) (lf 62127843434573) (lf 62127843434573)) (node (lf 974899) (lf 7305703368091958116372) (lf 974899) (lf 974899)) (lf 102263507337244)))) (node (node (node (node (lf 1138821) (lf 98965106622508) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 1117004865827602476) (lf 3154485291) (lf 3154485291)) (node (lf 123709085556881) (lf 9298240002412830916708) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007157) (lf 990910675210141716) (lf 2007157) (lf 2007157))) (node (node (lf 24740957888523) (lf 16912449543) (lf 24740957888523) (lf 24740957888523)) (node (lf 31339638579237) (lf 126455917625396) (lf 31339638579237) (lf 31339638579237)) (node (lf 1117015867454570696) (lf 16845684774) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1148555360443678942) (lf 999903581216161818) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 99516071190675) (lf 1080989263820882020) (lf 99516071190675) (lf 99516071190675)) (node (lf 8338874188302428700867) (lf 139651802185806) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400242012121219142) (lf 990882087370522636) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3227961) (lf 999900283486535718) (lf 3227961) (lf 3227961))) (node (node (lf 4228128791) (lf 1035940071326973980) (lf 4228128791) (lf 4228128791)) (node (lf 12249124497688531337228) (lf 9298185936127558189114) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 15906676941) (lf 990888684574605326) (lf 15906676941) (lf 15906676941)) (lf 3359083))) (node (node (node (lf 172037) (lf 139647037456428) (lf 172037) (lf 172037)) (node (lf 11068532857727317475340) (lf 1144040757645852716) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14430134419) (lf 1022425976594284558) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 7674566193072293806102) (lf 16443547829) (lf 16443547829))) (node (node (lf 113811198697611) (lf 1026922978682372154) (lf 113811198697611) (lf 113811198697611)) (node (lf 136901614280857) (lf 8855355988668131672116) (lf 136901614280857) (lf 136901614280857)) (node (lf 16913244364) (lf 16845881406) (lf 16913244364) (lf 16913244364)) (node (lf 3293449) (lf 14899429402) (lf 3293449) (lf 3293449))) (node (node (lf 1253401) (lf 112155286667292) (lf 1253401) (lf 1253401)) (node (lf 56630151028807) (lf 126458870415456) (lf 56630151028807) (lf 56630151028807)) (node (lf 16711983273) (lf 999903580276637708) (lf 16711983273) (lf 16711983273)) (node (lf 3211591) (lf 108863462883376) (lf 3211591) (lf 3211591))) (node (node (lf 15100813457) (lf 131948912214044) (lf 15100813457) (lf 15100813457)) (node (lf 8707800064226900869260) (lf 9150611993433217990732) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194319) (lf 14765113358) (lf 16175194319) (lf 16175194319)) (lf 3252619))) (node (node (node (lf 79791760605869320014184452) (lf 98964972666932) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015105872015) (lf 126455514972206) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311441748119) (lf 1022405086409916438) (lf 119311441748119) (lf 119311441748119)) (node (lf 2039929) (lf 114359276273686) (lf 2039929) (lf 2039929))) (node (node (lf 5436219409) (lf 1035940073407561804) (lf 5436219409) (lf 5436219409)) (node (lf 9224227823600260169882) (lf 9371972909123995729972) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 193520556703776) (lf 7674485122781442850828) (lf 193520556703776) (lf 193520556703776)) (node (lf 3473693) (lf 990896382364074016) (lf 3473693) (lf 3473693))) (node (node (lf 12416393365) (lf 98961684070428) (lf 12416393365) (lf 12416393365)) (node (lf 5973286983) (lf 139654083887216) (lf 5973286983) (lf 5973286983)) (node (lf 614443) (lf 6493920524759159963662) (lf 614443) (lf 614443)) (node (lf 3490133) (lf 990906279982137406) (lf 3490133) (lf 3490133))) (node (node (lf 88255274414891845003001860) (lf 1144050653250650140) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 122609439695047) (lf 9372026966613175435342) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507191877809) (lf 6493974571253223391252) (lf 132507191877809) (lf 132507191877809)) (lf 3383707))) (node (node (node (lf 7379454317793767374980) (lf 13825531982) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16174686383) (lf 1116988373153251374) (lf 16174686383) (lf 16174686383)) (node (lf 66526426882133) (lf 1022413883174158368) (lf 66526426882133) (lf 66526426882133)) (node (lf 208915598835820) (lf 999889287564787738) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10403094675) (lf 123154362794068) (lf 10403094675) (lf 10403094675)) (node (lf 1564857) (lf 113263388508236) (lf 1564857) (lf 1564857)) (node (lf 1013430876934635680) (lf 6493947545257412608012) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3522861) (lf 999895885305741348) (lf 3522861) (lf 3522861))) (node (node (lf 12483518602) (lf 16912449564) (lf 12483518602) (lf 12483518602)) (node (lf 630859) (lf 963872580610719802) (lf 630859) (lf 630859)) (node (lf 9224444023323630321834) (lf 7969687072256372719630) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3375457) (lf 118760544075846) (lf 3375457) (lf 3375457))) (node (node (lf 2751782949) (lf 15033172012) (lf 2751782949) (lf 2751782949)) (node (lf 62127843434513) (lf 1144046255204073556) (lf 62127843434513) (lf 62127843434513)) (node (lf 13651122103079349665842) (lf 7674674278363839266836) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 113258757996572)))) (node (node (node (node (lf 1138823) (lf 102263507337260) (lf 1138823) (lf 1138823)) (node (lf 3154468875) (lf 117653516222508) (lf 3154468875) (lf 3154468875)) (node (lf 8855446076609906966728) (lf 9372081028500401651824) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8121131061) (lf 14765162516) (lf 8121131061) (lf 8121131061))) (node (node (lf 81000833945388945089052676) (lf 17046757502) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11363716796102272647188) (lf 139650057355316) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9150593986187843141784) (lf 1022431476434206768) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 9408965512754617893054) (lf 7674737332057157451802) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 98966046916740) (lf 1135032459483644004) (lf 98966046916740) (lf 98966046916740)) (node (lf 55531042086981) (lf 16107044948) (lf 55531042086981) (lf 55531042086981)) (node (lf 15503777959) (lf 7231916387398939181068) (lf 15503777959) (lf 15503777959)) (node (lf 3391803) (lf 104464745218086) (lf 3391803) (lf 3391803))) (node (node (lf 4228079631) (lf 1144026463994478620) (lf 4228079631) (lf 4228079631)) (node (lf 112713566560397) (lf 9372062984415078187066) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211047) (lf 990896381156114446) (lf 7584211047) (lf 7584211047)) (lf 3539307))) (node (node (node (lf 1220741) (lf 95666437783598) (lf 1220741) (lf 1220741)) (node (lf 26941189316623) (lf 7527082325669036064814) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544308436063486623812) (lf 1022399588717477908) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121147495) (lf 91269531746326) (lf 8121147495) (lf 8121147495))) (node (node (lf 927837190414786694) (lf 1116994971095728186) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1531963) (lf 963869282075836468) (lf 1531963) (lf 1531963)) (node (lf 140202833862863) (lf 124809335406672) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326221) (lf 90170691190816) (lf 3326221) (lf 3326221))) (node (node (lf 5972893719) (lf 126450682658844) (lf 5972893719) (lf 5972893719)) (node (lf 98530627489893313900199942) (lf 139653010145376) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117024664420122792) (lf 999907978323214348) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3440973) (lf 14765391920) (lf 3440973) (lf 3440973))) (node (node (lf 3422855203) (lf 1026938369496236060) (lf 3422855203) (lf 3422855203)) (node (lf 1695823) (lf 9372081008709192351820) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 7010438369321756573716) (lf 16040911023) (lf 16040911023)) (lf 3449251))) (node (node (node (lf 1384583) (lf 1026919680013271092) (lf 1384583) (lf 1384583)) (node (lf 8781505959783715651750) (lf 139649654702126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804250415255) (lf 1022405086678351898) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693419988264583224) (lf 14765178902) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 14026940559) (lf 1135019265209892940) (lf 14026940559) (lf 14026940559)) (node (lf 2072757) (lf 9372080995515052818484) (lf 2072757) (lf 2072757)) (node (lf 123710025179345) (lf 5903624713299868942348) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522847) (lf 107762877497376) (lf 3522847) (lf 3522847))) (node (node (lf 14564139161) (lf 1116991671687872540) (lf 14564139161) (lf 14564139161)) (node (lf 13490512069) (lf 7600977394952135344186) (lf 13490512069) (lf 13490512069)) (node (lf 2056429) (lf 999880490666328078) (lf 2056429) (lf 2056429)) (node (lf 3490135) (lf 999917877283455038) (lf 3490135) (lf 3490135))) (node (node (lf 1026919682161262724) (lf 1116988373152940076) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8781650092566125297862) (lf 1144031961552699476) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16174948529) (lf 999887088138846228) (lf 16174948529) (lf 16174948529)) (lf 3506559))) (node (node (node (lf 2885787659) (lf 15033475168) (lf 2885787659) (lf 2885787659)) (node (lf 1080961229026295952) (lf 9150548926545760272430) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 66526426865689) (lf 1022431475360464928) (lf 66526426865689) (lf 66526426865689)) (node (lf 208915598835820) (lf 7674638252865355120666) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 12013723795) (lf 136347495596037) (lf 12013723795) (lf 12013723795)) (node (lf 12819308705) (lf 125358016593996) (lf 12819308705) (lf 12819308705)) (node (lf 1892579) (lf 7969687071156861091852) (lf 1892579) (lf 1892579)) (node (lf 3211569) (lf 999903581887250468) (lf 3211569) (lf 3211569))) (node (node (lf 18143888236557) (lf 102260219002908) (lf 18143888236557) (lf 18143888236557)) (node (lf 13893214411) (lf 1116994970223018042) (lf 13893214411) (lf 13893214411)) (node (lf 7584194637) (lf 6493974567954688507918) (lf 7584194637) (lf 7584194637)) (node (lf 3514795) (lf 122060556337232) (lf 3514795) (lf 3514795))) (node (node (lf 3825541157) (lf 16643981356) (lf 3825541157) (lf 3825541157)) (node (lf 62128917192721) (lf 8855473100950141190230) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007251) (lf 101165002326036) (lf 2007251) (lf 2007251)) (lf 117656804573212)))) (node (node (node (node (lf 1204363) (lf 5637505031) (lf 1204363) (lf 1204363)) (node (lf 12550758563) (lf 136347495596076) (lf 12550758563) (lf 12550758563)) (node (lf 8855446076609906933904) (lf 1022418279878557708) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7852564565) (lf 7010456384819777716246) (lf 7852564565) (lf 7852564565))) (node (node (lf 918813498284261508) (lf 927843786880041018) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1515577) (lf 7896044232040197341236) (lf 1515577) (lf 1515577)) (node (lf 23220273178) (lf 16845766704) (lf 23220273178) (lf 23220273178)) (node (lf 3416479) (lf 990906277566218266) (lf 3416479) (lf 3416479))) (node (node (lf 5838659603) (lf 1144046255673950320) (lf 5838659603) (lf 5838659603)) (node (lf 125907840311491) (lf 123159664394326) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504023753) (lf 96766418878476) (lf 15504023753) (lf 15504023753)) (node (lf 3522875) (lf 14899527718) (lf 3522875) (lf 3522875))) (node (node (lf 1318945) (lf 1035941170838618140) (lf 1318945) (lf 1318945)) (node (lf 121510062301325) (lf 1026932871938080844) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735143) (lf 7674737325460087685134) (lf 8523735143) (lf 8523735143)) (lf 3441009))) (node (node (node (lf 122887) (lf 12080685108) (lf 122887) (lf 122887)) (node (lf 91277957943849737030778894) (lf 9297969756748374245422) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12544308436063486509076) (lf 1022418280415428628) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7986798679) (lf 990896381692985366) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214731791) (lf 1144016568389681157) (lf 2214731791) (lf 2214731791)) (node (lf 1414162721943142426) (lf 1080962874132299828) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 139653010940118) (lf 16846094424) (lf 139653010940118) (lf 139653010940118)) (node (lf 3277077) (lf 7674638256163890004000) (lf 3277077) (lf 3277077))) (node (node (lf 3825475609) (lf 11677319196) (lf 3825475609) (lf 3825475609)) (node (lf 7896134315035445444742) (lf 138553766936676) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117024664285675688) (lf 114358605185036) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3490127) (lf 999907981276004408) (lf 3490127) (lf 3490127))) (node (node (lf 11476983971) (lf 1144037459110920220) (lf 11476983971) (lf 11476983971)) (node (lf 12322920481182758518798) (lf 1080977167783460942) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 9372026984762097385646) (lf 5903651739295679725588) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3375485))) (node (node (node (lf 1384581) (lf 1116991672560844852) (lf 1384581) (lf 1384581)) (node (lf 8781505959233624260750) (lf 8855274920576303972398) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061571270) (lf 1022421579353014298) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712114393) (lf 6493974574551758274586) (lf 16712114393) (lf 16712114393))) (node (node (lf 11879587985) (lf 113255335444487) (lf 11879587985) (lf 11879587985)) (node (lf 69823216705583) (lf 117660227125306) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709890961569) (lf 7969660049559096819724) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195173) (lf 999913477223612448) (lf 3195173) (lf 3195173))) (node (node (lf 237595) (lf 13825064988) (lf 237595) (lf 237595)) (node (lf 14027399365) (lf 9150503897146556252218) (lf 14027399365) (lf 14027399365)) (node (lf 2056431) (lf 7010438366023221690382) (lf 2056431) (lf 2056431)) (node (lf 3293529) (lf 14899724350) (lf 3293529) (lf 3293529))) (node (node (lf 10847144907794660253702) (lf 918833285130780716) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8781650092566125265038) (lf 1144037459110920276) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 958547) (lf 990882087907393556) (lf 958547) (lf 958547)) (lf 8925839388))) (node (node (node (lf 11476770955) (lf 15436128358) (lf 11476770955) (lf 11476770955)) (node (lf 3959840787) (lf 9372080992216517935150) (lf 3959840787) (lf 3959840787)) (node (lf 103972048137830297449857048) (lf 15235022880) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2089087) (lf 7674674281662374150170) (lf 2089087) (lf 2089087))) (node (node (lf 7748434236364146507923) (lf 139646903238740) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 104465954111648) (lf 13825114190) (lf 104465954111648) (lf 104465954111648)) (node (lf 13134604257418382426180) (lf 6051252709085342334988) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3277107) (lf 107763145932836) (lf 3277107) (lf 3277107))) (node (node (lf 1279039888305635348) (lf 1080966172666970140) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13893197963) (lf 8855401027962940342330) (lf 13893197963) (lf 13893197963)) (node (lf 7315693613) (lf 7969714093854136991758) (lf 7315693613) (lf 7315693613)) (node (lf 3457381) (lf 14765719640) (lf 3457381) (lf 3457381))) (node (node (lf 12416524455) (lf 102260219002924) (lf 12416524455) (lf 12416524455)) (node (lf 101553901350691461298454544) (lf 9372081014206750490710) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023635) (lf 999903580813508628) (lf 2023635) (lf 2023635)) (lf 126452897726492))))) (node (node (node (node (node (lf 155659) (lf 139647037456412) (lf 155659) (lf 155659)) (node (lf 1450153) (lf 1144016568389681196) (lf 1450153) (lf 1450153)) (node (lf 123709085573265) (lf 9298240000213807661152) (lf 123709085573265) (lf 123709085573265)) (node (lf 1859763) (lf 990906277163565076) (lf 1859763) (lf 1859763))) (node (node (lf 11476885643) (lf 16644087928) (lf 11476885643) (lf 11476885643)) (node (lf 12550824083) (lf 117659824472116) (lf 12550824083) (lf 12550824083)) (node (lf 136903762043033) (lf 15235055652) (lf 136903762043033) (lf 136903762043033)) (node (lf 1720444884563640382) (lf 7674701303260138422298) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 46732801187861) (lf 1026943869403299936) (lf 46732801187861) (lf 46732801187861)) (node (lf 13624729795) (lf 131955220676686) (lf 13624729795) (lf 13624729795)) (node (lf 15369543845) (lf 7969714092754625363980) (lf 15369543845) (lf 15369543845)) (node (lf 3522869) (lf 14899511332) (lf 3522869) (lf 3522869))) (node (node (lf 2214813711) (lf 963882476215304220) (lf 2214813711) (lf 2214813711)) (node (lf 12248998395249496195084) (lf 9371954898024021098554) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16980517101) (lf 990883187016384526) (lf 16980517101) (lf 16980517101)) (lf 3424615))) (node (node (node (lf 1597603) (lf 138547391594540) (lf 1597603) (lf 1597603)) (node (lf 59926672416781) (lf 1144031961552699436) (lf 59926672416781) (lf 59926672416781)) (node (lf 712787) (lf 1022401787338113038) (lf 712787) (lf 712787)) (node (lf 16712114357) (lf 6493974572352735019030) (lf 16712114357) (lf 16712114357))) (node (node (lf 5301985295) (lf 1008908580038639674) (lf 5301985295) (lf 5301985295)) (node (lf 11511308765289616048152) (lf 9371783757939645825076) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15034196172) (lf 1022431477373730878) (lf 15034196172) (lf 15034196172)) (node (lf 3211529) (lf 118757591285786) (lf 3211529) (lf 3211529))) (node (node (lf 963853893275631750) (lf 95660598984732) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1026932878448541828) (lf 138552827412566) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16711999657) (lf 7674701295563557027852) (lf 16711999657) (lf 16711999657)) (node (lf 3260741) (lf 104465416306736) (lf 3260741) (lf 3260741))) (node (node (lf 6509830161) (lf 123151745450012) (lf 6509830161) (lf 6509830161)) (node (lf 130306960629901) (lf 9298167931624653324364) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449731119) (lf 999917874062229518) (lf 7449731119) (lf 7449731119)) (lf 3424627))) (node (node (node (lf 1237127) (lf 918833288956182580) (lf 1237127) (lf 1237127)) (node (lf 105015105904807) (lf 117659421818926) (lf 105015105904807) (lf 105015105904807)) (node (lf 12618104419007622332438) (lf 15234924564) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114783959) (lf 108861718052886) (lf 17114783959) (lf 17114783959))) (node (node (lf 5435957261) (lf 112159112200268) (lf 5435957261) (lf 5435957261)) (node (lf 12550824091) (lf 8412724202890844700724) (lf 12550824091) (lf 12550824091)) (node (lf 53332287299617) (lf 5903597691702104670220) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293463) (lf 999900283083882528) (lf 3293463) (lf 3293463))) (node (node (lf 12416393367) (lf 12080021532) (lf 12416393367) (lf 12416393367)) (node (lf 1646665) (lf 139653412798566) (lf 1646665) (lf 1646665)) (node (lf 909355) (lf 14899314700) (lf 909355) (lf 909355)) (node (lf 3391829) (lf 999906882167013438) (lf 3391829) (lf 3391829))) (node (node (lf 29140078338083) (lf 1135039055815114780) (lf 29140078338083) (lf 29140078338083)) (node (lf 114912858267791) (lf 9150548944137946316878) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510795824) (lf 990876590349172756) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3506557))) (node (node (node (lf 1384601) (lf 13691297868) (lf 1384601) (lf 1384601)) (node (lf 11216124826914660876304) (lf 1008901980485746734) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798001593970114710) (lf 15234973722) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056379) (lf 990879889286758426) (lf 2056379) (lf 2056379))) (node (node (lf 1543675923) (lf 1135020364855738446) (lf 1543675923) (lf 1543675923)) (node (lf 17114325167) (lf 136351925076026) (lf 17114325167) (lf 17114325167)) (node (lf 1013431976714764448) (lf 7010438364923710062604) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3440941) (lf 14899478560) (lf 3440941) (lf 3440941))) (node (node (lf 102264984453258) (lf 15435874332) (lf 102264984453258) (lf 102264984453258)) (node (lf 1777865) (lf 9150512904345811009594) (lf 1777865) (lf 1777865)) (node (lf 2056395) (lf 6493947546356924235790) (lf 2056395) (lf 2056395)) (node (lf 3490139) (lf 14899773508) (lf 3490139) (lf 3490139))) (node (node (lf 1035923583082487942) (lf 13825065004) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 53331750412361) (lf 1117019159478976596) (lf 53331750412361) (lf 53331750412361)) (node (lf 811091) (lf 990888684977258516) (lf 811091) (lf 811091)) (lf 102263641554972)))) (node (node (node (node (lf 1204357) (lf 360453) (lf 1204357) (lf 1204357)) (node (lf 3959791659) (lf 1144026463994478636) (lf 3959791659) (lf 3959791659)) (node (lf 132505178579089) (lf 9372081021903331885156) (lf 132505178579089) (lf 132505178579089)) (node (lf 8389599349) (lf 999917874464882708) (lf 8389599349) (lf 8389599349))) (node (node (lf 42333143965709) (lf 17046683653) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638464533) (lf 131953475846196) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008925627905540248) (lf 1022418282294476848) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1148555360443678910) (lf 104463939911706) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 810731505810817156) (lf 1117018059967332357) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1613893) (lf 14362001492) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219110) (lf 999889286625263628) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3277113) (lf 101166210285606) (lf 3277113) (lf 3277113))) (node (node (lf 4228128783) (lf 1080976068271767580) (lf 4228128783) (lf 4228128783)) (node (lf 121510062301387) (lf 9371972912422530613306) (lf 121510062301387) (lf 121510062301387)) (node (lf 16980484301) (lf 96766553096206) (lf 16980484301) (lf 16980484301)) (lf 3391851))) (node (node (node (lf 303109) (lf 810743599364210734) (lf 303109) (lf 303109)) (node (lf 1433647) (lf 1144050653250650156) (lf 1433647) (lf 1433647)) (node (lf 117661905731730) (lf 1022431474152505358) (lf 117661905731730) (lf 117661905731730)) (node (lf 1135043461982748852) (lf 990879889018322966) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 783705509597364358) (lf 1035930177802911802) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16711622825) (lf 9371864822732938641460) (lf 16711622825) (lf 16711622825)) (node (lf 138553499295948) (lf 15235317828) (lf 138553499295948) (lf 138553499295948)) (node (lf 3326217) (lf 6493992592248802672672) (lf 3326217) (lf 3326217))) (node (node (lf 1677910037) (lf 113254932512796) (lf 1677910037) (lf 1677910037)) (node (lf 56630687899719) (lf 131956428636256) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712081609) (lf 104463000387596) (lf 16712081609) (lf 16712081609)) (node (lf 3260743) (lf 999913478297354288) (lf 3260743) (lf 3260743))) (node (node (lf 123156108083344) (lf 136347495596060) (lf 123156108083344) (lf 123156108083344)) (node (lf 8707854109071898132620) (lf 9371972922318135263308) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194287) (lf 14899331086) (lf 16175194287) (lf 16175194287)) (lf 3375481))) (node (node (node (lf 1106053) (lf 963869285229969460) (lf 1106053) (lf 1106053)) (node (lf 131403384938639) (lf 131953073193006) (lf 131403384938639) (lf 131403384938639)) (node (lf 122610110881991) (lf 1022413882503069718) (lf 122610110881991) (lf 122610110881991)) (node (lf 66528440164409) (lf 990910675344359446) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 9731956877) (lf 1080976069681348684) (lf 9731956877) (lf 9731956877)) (node (lf 1532085) (lf 9371981916323250487348) (lf 1532085) (lf 1532085)) (node (lf 123710025212121) (lf 990869992742436876) (lf 123710025212121) (lf 123710025212121)) (node (lf 3490077) (lf 999903581618815008) (lf 3490077) (lf 3490077))) (node (node (lf 14563877013) (lf 1026919677798285340) (lf 14563877013) (lf 14563877013)) (node (lf 5436416069) (lf 138555109113976) (lf 5436416069) (lf 5436416069)) (node (lf 13355938164704931299370) (lf 6789068429939049660430) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3539285) (lf 999913479236878398) (lf 3539285) (lf 3539285))) (node (node (lf 810740302977712260) (lf 1144052852273938460) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 122609439694991) (lf 9372081009808703979598) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175177937) (lf 6789122476433113088020) (lf 16175177937) (lf 16175177937)) (lf 3408255))) (node (node (node (lf 1138699) (lf 688133) (lf 1138699) (lf 1138699)) (node (lf 132503030849681) (lf 1135002771931168814) (lf 132503030849681) (lf 132503030849681)) (node (lf 66526963769431) (lf 1022418281220735008) (lf 66526963769431) (lf 66526963769431)) (node (lf 25502392436) (lf 90170288537626) (lf 25502392436) (lf 25502392436))) (node (node (lf 12013707411) (lf 125353251864660) (lf 12013707411) (lf 12013707411)) (node (lf 1564849) (lf 13690896460) (lf 1564849) (lf 1564849)) (node (lf 827491) (lf 6789095450437302304780) (lf 827491) (lf 827491)) (node (lf 3408175) (lf 96768029491236) (lf 3408175) (lf 3408175))) (node (node (lf 102264984453258) (lf 17046683676) (lf 102264984453258) (lf 102264984453258)) (node (lf 647243) (lf 1008908577555513402) (lf 647243) (lf 647243)) (node (lf 1941613) (lf 990876589946519566) (lf 1941613) (lf 1941613)) (node (lf 3408225) (lf 14765572166) (lf 3408225) (lf 3408225))) (node (node (lf 3288670247) (lf 15301640236) (lf 3288670247) (lf 3288670247)) (node (lf 62128917192781) (lf 1144050653250650196) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023669) (lf 7969822183543728963604) (lf 2023669) (lf 2023669)) (lf 5637373957)))) (node (node (node (node (lf 1204359) (lf 112159112134700) (lf 1204359) (lf 1204359)) (node (lf 11745452195) (lf 123151745450028) (lf 11745452195) (lf 11745452195)) (node (lf 8265082710607389065360) (lf 1022398488668962828) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8389566565) (lf 14899380244) (lf 8389566565) (lf 8389566565))) (node (node (lf 81000834017446539126980612) (lf 918836583665713157) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170917) (lf 7527109350565335220276) (lf 12148170917) (lf 12148170917)) (node (lf 1117015867454455960) (lf 1022435874480783408) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3162371) (lf 990900780007997466) (lf 3162371) (lf 3162371))) (node (node (lf 98966248267908) (lf 1144039658604183652) (lf 98966248267908) (lf 98966248267908)) (node (lf 97926090784102505085681668) (lf 16643981396) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 7674638245168773726220) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440955) (lf 108862791794726) (lf 3440955) (lf 3440955))) (node (node (lf 4228046863) (lf 113255335444508) (lf 4228046863) (lf 4228046863)) (node (lf 121509793849485) (lf 927853679062138956) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523751535) (lf 999903580410855438) (lf 8523751535) (lf 8523751535)) (lf 3285391))) (node (node (node (lf 1351813) (lf 1026916381478387758) (lf 1351813) (lf 1351813)) (node (lf 34637904994319) (lf 7600869301964008489006) (lf 34637904994319) (lf 34637904994319)) (node (lf 12544182333624451366932) (lf 1022401787740766228) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8121147479) (lf 999895884366217238) (lf 8121147479) (lf 8121147479))) (node (node (lf 927837190347636870) (lf 1116994971229945914) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1414164371814629418) (lf 1008905279020630068) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 140202699579599) (lf 124809469624400) (lf 140202699579599) (lf 140202699579599)) (node (lf 3162383) (lf 7305658338692754096160) (lf 3162383) (lf 3162383))) (node (node (lf 2214797333) (lf 136347495268380) (lf 2214797333) (lf 2214797333)) (node (lf 118211393167559) (lf 126459138850916) (lf 118211393167559) (lf 118211393167559)) (node (lf 1080990369708572840) (lf 108861046964236) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3457357) (lf 14899609648) (lf 3457357) (lf 3457357))) (node (node (lf 11208532131) (lf 1035945568885194780) (lf 11208532131) (lf 11208532131)) (node (lf 44535523106831) (lf 1008919572671791182) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718415) (lf 990874391325884436) (lf 17114718415) (lf 17114718415)) (lf 3473785))) (node (node (node (lf 1646727) (lf 1035926879268028468) (lf 1646727) (lf 1646727)) (node (lf 8781442908838841073806) (lf 837765193840148526) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609976631447) (lf 1022407285701640218) (lf 122609976631447) (lf 122609976631447)) (node (lf 13872496543863466033208) (lf 14899396630) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805715085) (lf 1144026464464650316) (lf 10805715085) (lf 10805715085)) (node (lf 16912957620) (lf 112162668904506) (lf 16912957620) (lf 16912957620)) (node (lf 123710025179297) (lf 6493920523659648335884) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211553) (lf 990900780410650656) (lf 3211553) (lf 3211553))) (node (node (lf 7969822190145161576596) (lf 1144013269854748700) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 14027399367) (lf 918836584202731578) (lf 14027399367) (lf 14027399367)) (node (lf 1941707) (lf 81373390077966) (lf 1941707) (lf 1941707)) (node (lf 3211609) (lf 118760007204926) (lf 3211609) (lf 3211609))) (node (node (lf 1026919682362613892) (lf 1135002771930857516) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8191291231262545068174) (lf 1026943867054456916) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1085498367919390896) (lf 87970862596116) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 3539327))) (node (node (node (lf 5033271307) (lf 15033491552) (lf 5033271307) (lf 5033271307)) (node (lf 1466419) (lf 9298122879135705120814) (lf 1466419) (lf 1466419)) (node (lf 103971162662587912732344344) (lf 1022435873407041568) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16980549853) (lf 990888685379911706) (lf 16980549853) (lf 16980549853))) (node (node (lf 14161207443) (lf 136348368306260) (lf 14161207443) (lf 14161207443)) (node (lf 1515697) (lf 131955086458956) (lf 1515697) (lf 1515697)) (node (lf 1859779) (lf 990876589812301836) (lf 1859779) (lf 1859779)) (node (lf 3244337) (lf 104464611000356) (lf 3244337) (lf 3244337))) (node (node (lf 15944730714125) (lf 963872580610506780) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758980291) (lf 1135009369000935482) (lf 13758980291) (lf 13758980291)) (node (lf 7584194605) (lf 7010483402019495477262) (lf 7584194605) (lf 7584194605)) (node (lf 3375461) (lf 14765654096) (lf 3375461) (lf 3375461))) (node (node (lf 3825606697) (lf 16912449580) (lf 3825606697) (lf 3825606697)) (node (lf 101553901350691461298487368) (lf 9298239994716249522262) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 2007219) (lf 7674701299961603538964) (lf 2007219) (lf 2007219)) (lf 123154228576284)))) (node (node (node (node (lf 1335435) (lf 123154362794028) (lf 1335435) (lf 1335435)) (node (lf 12550758539) (lf 138546787287084) (lf 12550758539) (lf 12550758539)) (node (lf 8855446076609772716176) (lf 1022431474018287628) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7852564533) (lf 990876590483390486) (lf 7852564533) (lf 7852564533))) (node (node (lf 112159649513604) (lf 102260219002885) (lf 112159649513604) (lf 112159649513604)) (node (lf 1405154423310975000) (lf 8264979113515059462196) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 190221015138330) (lf 1022421581366280248) (lf 190221015138330) (lf 190221015138330)) (node (lf 3449251) (lf 999913476820959258) (lf 3449251) (lf 3449251))) (node (node (lf 10256777027746147745798) (lf 1144046255204073479) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 125907840344261) (lf 125358687682646) (lf 125907840344261) (lf 125907840344261)) (node (lf 16712081639) (lf 7010591487311040937996) (lf 16712081639) (lf 16712081639)) (node (lf 3350935) (lf 999900284157624368) (lf 3350935) (lf 3350935))) (node (node (lf 2214830105) (lf 1080977167783411740) (lf 2214830105) (lf 2214830105)) (node (lf 130306155323533) (lf 1117004865827668044) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927759) (lf 108861181181966) (lf 7449927759) (lf 7449927759)) (lf 3457393))) (node (node (node (lf 188423) (lf 12080701492) (lf 188423) (lf 188423)) (node (lf 97318524510351) (lf 102266258800686) (lf 97318524510351) (lf 97318524510351)) (node (lf 1761367) (lf 1022421578950361108) (lf 1761367) (lf 1761367)) (node (lf 17114800375) (lf 999903580947726358) (lf 17114800375) (lf 17114800375))) (node (node (lf 3288473615) (lf 1144016568860000314) (lf 3288473615) (lf 3288473615)) (node (lf 11584834533905444192282) (lf 1116991671688134708) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 139653010940110) (lf 1859804) (lf 139653010940110) (lf 139653010940110)) (node (lf 3293461) (lf 990888685782564896) (lf 3293461) (lf 3293461))) (node (node (lf 5972959257) (lf 918829986595848220) (lf 5972959257) (lf 5972959257)) (node (lf 8486430125394151096454) (lf 139653278580836) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909421) (lf 990910674673270796) (lf 909421) (lf 909421)) (node (lf 3211601) (lf 999913478834225208) (lf 3211601) (lf 3211601))) (node (node (lf 12013854883) (lf 1035953265466703900) (lf 12013854883) (lf 12013854883)) (node (lf 12322920480632667160590) (lf 1135020364117213262) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1974385) (lf 6493947549655459119124) (lf 1974385) (lf 1974385)) (lf 3391869))) (node (node (node (lf 1646725) (lf 1135006071070359604) (lf 1646725) (lf 1646725)) (node (lf 1450033) (lf 9371864819434403758126) (lf 1450033) (lf 1450033)) (node (lf 8191327264458147414166) (lf 1130507970409906202) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16711884985) (lf 6789122479731647971354) (lf 16711884985) (lf 16711884985))) (node (node (lf 14027071633) (lf 1008919575289135182) (lf 14027071633) (lf 14027071633)) (node (lf 8523341883) (lf 123157785346106) (lf 8523341883) (lf 8523341883)) (node (lf 123709890896033) (lf 990873291277369356) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227941) (lf 114359947362336) (lf 3227941) (lf 3227941))) (node (node (lf 3959660571) (lf 688156) (lf 3959660571) (lf 3959660571)) (node (lf 14564270277) (lf 9298077849736501100602) (lf 14564270277) (lf 14564270277)) (node (lf 1958091) (lf 990874390923231246) (lf 1958091) (lf 1958091)) (node (lf 3359067) (lf 999907982081310788) (lf 3359067) (lf 3359067))) (node (node (lf 127005338427555) (lf 98961684070444) (lf 127005338427555) (lf 127005338427555)) (node (lf 8781650092016033906830) (lf 1035953265466703956) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 958515) (lf 90169885884436) (lf 958515) (lf 958515)) (lf 98959536390149))) (node (node (node (lf 13624254603) (lf 16107044869) (lf 13624254603) (lf 13624254603)) (node (lf 11289668610479358230546) (lf 102266661453876) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 123709622509769) (lf 16845635616) (lf 123709622509769) (lf 123709622509769)) (node (lf 210015244697710) (lf 990893083426488346) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1220629) (lf 139647037456468) (lf 1220629) (lf 1220629)) (node (lf 4765294659) (lf 117661569302606) (lf 4765294659) (lf 4765294659)) (node (lf 13134604257418382426148) (lf 6493974566855176880140) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3375413) (lf 999907979933827108) (lf 3375413) (lf 3375413))) (node (node (lf 1279039888305635340) (lf 1116994970222805020) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 927853687049044106) (lf 9150548933142830039098) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8389501005) (lf 990879888481452046) (lf 8389501005) (lf 8389501005)) (node (lf 3506533) (lf 14899937368) (lf 3506533) (lf 3506533))) (node (node (lf 1384615) (lf 963872580610506796) (lf 1384615) (lf 1384615)) (node (lf 123709085573325) (lf 8486529217773582450784) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023603) (lf 104463537258516) (lf 2023603) (lf 2023603)) (lf 136348368306204))))))
set_option maxRecDepth 524288 in
private def p28499 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x439625884eaa19343240264099809a432404c50e38b561a3a870c7870f6a1ce286fc2a9053543763d0877ca1b718e42ce8490a1b3185c2bc90cf89de0c5486784fca1af1f0c33950d58b3a1432354c7ad0d5201321fec3fd216b42d402650d38c2e15e4277829b038a434627f90cf8cda42fe3bd87b50f8542ee85f90bb0cc14336245806ca177054485d47a58f821e942f6447d88fa042c865c7570d731eec35c447d86a211f2864c6b10d4d1b6636c81a8845f08bc13250c78292048a862c41300d942e657490b916a5430e13c8a92a183187c3d3c7b50f4e17b235bc7b90d6d40ce31c859d07b20cac34390330a191d4e31e84430ea61432358c7bb0d6142fe0a990bb81ba01b285cc2dd14a542de06f806c8bf317c42fc90b70a5e198485d90bf090242e285fc48f1982133c66250bd89b612a285dc5f10bf242dc330848b217312a46604905920a241c03650b78552199c16b46ab809a1aac3ad50b5a16a1aa23acc759216b1eb43a046df8f5a1b7a859c917123201b2858c0d500d942be13682fc82db18ec213849b0ece1dd438d87d50576151c343416b82da00740b550ad84e609c403650ab8b5e0962854cf8d0c323f6a250c2bb214a1282853c1a3099940ee14382852075412633285b92091429638e87210ed1428e33286450b621a3a850c4cd1f8f3f1c3af47518f6a1d4284fc7750e793f560af8fd4a13b1c8438e509b8f421e2284cc7cb0e26425e34090958bca0ada849c76f099542467e587bca11f059424e508d8f821dba845c6390b3a19fa844c0d30161421e30b857905b2413a842c3330a1940c63b99030a10702040b4508181220c541c5507f88020f6283ec36100d941ee1b79079884e126283bc6ab00991c363d6870c8e231dac3885075884e1112839c66705d21a4a351c6a30dc941c62cb8fe0a0df165c33f506d8b5e175a3c8c7910a9d41ae2d5868ca0d316bc12a50678c8e1a32832c3331ee1418e30c8abe8d3b1a743df506186da3e32811c36d0afe408a82fc2190ad93f863b990310ebe19fc35185d91fc141763e6875ea063127424d85452061416e0d18ee6a0b3019403481aea0af168c3424fdd8b561a4a3b9c7cb0f9e1a8c34e87bd0ec23f72350c6a10ee5400e0269003054d41560798168a0a703cc095502189563e02248c5812041123624680690921414616884a888cb199c32382e50d21117e23285fd08bd0df61be837b0051413e3359015209b18e42ce8680a09713d42d9833b0c92145a33ac6190ce94126174868e83c713d427c81e2a08b41142a7478d8d461e342a750478ce6153c3de87cd0f1941163c9849920871a843b350418afe3efe820866b0f7a1a8c3af87cb1f7d41061b785a30bb2177433f903f8836126281ec7c10ec140ee1bc8377005140e633f841b88361d8281bc02502d140d6044830b01f600a27c9c36f1f2540ce80987d0a063178c33f502f8c7619fa39bc7a10e6d40b62bb83e506d602441c4502b8d461f2c34050298b8a409e3df87c10f35409630b866aa0471f3c34e87610f961a8c3de866b0bba1262810c671203f1ef435187cb0cfd4076768901b9bfe05e469750198432096280bc2610b8d405680487caa0271ed43c3478f8f1e153a3a9c7890f421d4a808c54f0eca1e843c8500f82be3f02806c49907121d7c3e68732a0171d7c804c7cd0f791bc63d086f0824b02dc05a801d00c20492803c1e10b6a0792802c2a5009a400e38786ab8f2e1aaa800c301067d03c601b81f9036e074a077c0f101de182a7ffc0350c4e045a7fec44908a2182a7f9c51506b63fca1e6c3cd060e0cf27fdc1bd04413e0e7c18ffb06860d041e2830107513fee1aa835707513e0e1e68f829ff316cc7fbc3750ad93fce0248ff2821f03b40874ff581da05340874ff383ca009c1a04ff186ae0f1420e4fef80960d6c0364fed89ea1994322860a813700cc04d46dd8f761b727f4c0491fd13fae0fc8049036e07927f4c1e5002201b2395c7b90e553f9e332863f1fb11c5638a87c10da53f967ef849d05721d7c2ef8fe38d463f863de86729fbf1c4c38d86a30d421ef43b38fdd893612742ee8fdb8a8219ca7ecc5b905ce1a3a7ebc2db014e066a7eac2bd1fa717ac24f469f83921a7a157c2af056201b27e8c7a70f6a1c5a7e7c0eb02291cd616f8fc91f791a7e18a861d012213bc280877b0d3e1b9c39a8fa30a9a0e2a7e6c061091d3f2e3e687129f933eac3404fb59f6a13227e3c7cd0ed9106e34e87ce882b1054032841a9f8b0f8c1b583889f871c5438d869d0d421f3c3b3867f0a8a12727d1c5831f453f0616e85a504261a147d582ba9f3f13bc30f857d1f3d3efe2d1836f0cfe178c24c4f9582ba3e527dec2df1f77056c7dcc20f05753ede0b282be9f6b3e243b64fb38c363ec62c0866c9f5f1a0c34285d90a7e19b27cec2b90bbe3e727d6c15b1f4f3e9c35187bd0cde17642ef868305723eae3e78fa98f821c527d3c7130f963e9615c85e50d053e8e048822c9f4309e415b4f9f839214027cec2bb0a8619b27cdc75f0ec21a8c34e87bd0f9e3e66335853f0cfd3e5e0b28213093617ac15f4f9586da12727c9c5e709313e462d2820d0d023e3e2a787cf0f1f1f043c74f8d884a12627c5c16505753e263e687ca9f0f1a843ea4f85812205fa7c1c307068914d6109820f13a914ce299806b0a69) (q (ReplayFast.packedGroup 6 0xd47e74127808e049a095c047025504a60238128816b011405a40af808a02ba058c04501610276019809c814300cc0504113806a044a091c0470245045e01a8116839f00dc0e741d7806e075a0e9c03703a5075601b81d4864700e4191432180720c82193c039064d0c9601c8324865300e4194450989e6142233dc6630cf50f36022912c83c701240f140a5969602941e687cb0b7a4514440806d1692155c2a88a4f16461d7c24a8b2f229a11bc0ff87871e3208cc7ab47cb8aaa1544527863f0d1e1e1e16c89f3041a1e1c3c4c2e515c91e1e0b28fdf1f151d7e25a830722760f522dec0630a750f365a08a4f169a1e1c3e587cd0f7a15bc33840a596822c8c5a58129079a1d7c1fe80a50b791cf610689f2814b293c5a682e1209a1f4c3d087890c9a18f42d084f1110621fc286873d065e076c6468f211c723cdc08d83d31b1e02948024c8d90fe220c3268a4f169a0b84278904d0fa61e843c4863d0e7a076c2d0850d065e220411a8c8d167214b403680b91f3a0f4c6c891471ac519ce30d86729c9b0dbc1df475f96822c8c31e8a4f0b4213c4441887f02522d2430783fd169a16f4170904d076a1f2c3e987cd0f421ebc3c4850d0ca6195439e8141088211bc0ed8e4d228238e21feca4f16462d042db8343160e451419980631e5a3dc40f3868b1e2e08cc7a543cd96822d2c1e6875f025221fc4418b230c9a293c5a682e109e218f482687d30f421e2439e81db0b42143419790850f961f343de8881191a2ce4296806d07fa131405c84bd1f3b395c8a38f4487fb02e45278b4d05c2220c43f8f9d1c823d4408d83fc9f3b0bac1678e3593e63ecc5474c8d8af2185c827475f8ebe2c8a3b3c2e502d51d7e332863f084e1a3c16c82e515ca059424d875f0ece1f343ba87bd0e363e723c3c2e122490f365a08b230c7a293c2d084f1169604a45a4853b0c1e018c0f591450a6607fc27983cd227a143c6468e350f061e1c89c87cd0f6a36243d787d1032e194c826846f169a452459743cda28a0ed45a084f1149e2c8c441887f02523cc464e8e392272046c6c78307032e02948a684c522920ff45a68f2d079a40ca8a6cb4916461254597846f1e6544f65a48b41164618f452785a109e204a41198235227a452c5a691250f961f4c3e687a10f5e1e2432984410a19452e8a28b49164619948a49139092a2cbc2378da8a293199425a868d060e17ec89c5147823640128a2ca4f16462d041a18b07016a029c8a1c3331b3d1a5e34b800aa28303341fe513f834625a289ecd6318a2314c89c513b815e00841a043fd86960ff289cc0af010644de042856ca26b194c899c7b10f7f1f043df866a860f0f741ed8307068144c61a084f70612182a897cce51b6205dc70c4f87885610b4014447d827600c423e430b86160dfc00e842e8e7b167428746878b460eec3438f870e7944b606a83c32257021405851298afa0724114511ba236449e025845ea24b168431c8686981313bc2788c08a2470dac1f183baa2433c7411a8dae9e2b366411a8f14a23f39ec0ba8d1ca23b190c23085f50cc1446e321845f08c20c2419f51199a5637ec0bc8ecca19b1224866511782e605e467b51158292051c3305113890e118a887c5ad06ea0f6a868c48708bd40ae70981791a8540967598dd5051e3b1a702ce091aaa0edc7024cc79aca331c0bb8d4a915f0c544574cd19ae235540bb8cd09d23399c71781911afd34c600a801702d122be7008e9102ee34c23bec5ad0802175a204c5ad0812175a027c04f0a3e222c29490250c4e437c13b8811115e21e238ec71d0e421df2457c581115e083c81582bd02be1f8a815c61721dd1c4e3e687131dd7057c15e48af80be017402c805b1dd63f9c45790db117d40964458529102221e441e8fe98c2e13bc2c081c921a13bae13685af04320b8c7f48254809f222c29485f9009e3bac31390df04ee409416c910910ca4444418502590221604432820f056e1c4c3e687bd204a21e27f1cfe30f053bae2fc888b009e14a481591091dd620bc42a884310c215e430b8213221d3bae2fc902b2212222c02785290c363bac2c09113106e22ac48b820d221f0b7488751138bf2222c027902b1dd620c42fc9109222600dc0e48ef69dd73bac418508da11a1efa775d109009e3bac889c86522230b74448502ba056222a775c04f1dd5443e2d29098a21b04e480246a38d461c4a815c04f20553bae30d8529101220547758820a05720f416c85290c36219443c88311dd73e842bc90ee809f013c313828121bd013e294902b10f220f441888110af20724106910f045220c4027805d0022078401b910d04663baa887c6ed0e421f247d9510d806e3bda815c51f0a5240aa885c6170af219b2815c2e5112221e441e8831102221f42bc86170b4a072431c82d92056441a884c63f21c5441e277877709fd1ba63d086e8a20b00cc01c840b0765440e1b78f8ca20305dc62a4dcd9cba37340bb8cfea1ff16b420283dc9f43084c7d050fd9bae43ee68581771cd543e62d684050bad43de0e48eeea1eb109c24d50998cda402680490988e771e8439d50f3842609e4878c2b721df3f8c389447d886611f286fc035006e437a876c2890c151df63eb904c85230a44381c77d0f421c0a875c2290dcf1dec3da86e6a1d315842eb50e78de21c627e8cfd10bd9) (ReplayFast.packedGroup 6 0x2ce42bc866b0f7a417478e868d0b6e2c1c0538daf1f062c545978619167215e433587bd20ba3c743238691065a189c8798a8e9e3b12dc883432d962a186459c85790cd61f1c35087c521ba19343238b4110fe220c330853708d213f40f581ff0996132418980cb034a4014652832d1e89142e58a86190c9a191c5278b41110a220427986250cc214b403681e71e3a034c28591418d1a36bc2db80a7160d142e33284f1096e113c7fe8b0704ee029c21291031b3e36243b1850b0f4d3c7605c864710fe220c196868d1e6e3c747a28f790b6e44840ed913d960e03441f38ee7034a4012196c4690c3219942d084f110fe220c25b8ffd160e09dc053842522060dbc3b2876320ba1cec3a487a70eda0efc21c850b09960cb409b8f0b1e1e44ee0fb9004a273081c29b46d586de12620cdc7690daa25a40d1815d033544b621a912b8e921d8a879c2d905ca43cc572510f8c8e12cc240868d1e3244742db833f004a048a827c0f302451f062388f908237046c5a48a4f169a0b845a091250fa6443c2b787c11696183c827510f8236293c5a682e1168244943e7903d0fa21dac31c910f16962d2429986290cf61eb45978b152227184c2388652a21f046c5a48a4f169a0b845a091250f9e1a74307866ea20f440c58350d58d4e1bec133508588e22c52822c4b1160e40ce1b78fd59f1a2c5278cc45f08ba10b4091411b8146293c5a682e1168244943ea86a10f9e40f43e990dd0c86046c7ea8f191695046e58a856f20662d2c2c5858f1672046c57b50338ade18648274fd58c4619ec33087ad08d22cbc7c8d13f09951ece312853682371874052c31509f9028e052811b1696028c3e6832e8147029408d8b4b16820cbc5278b4d05c244943e7903d0fa61bc4591863d0b4213c431187b30aa2155c2b7858f15ee27cc7c880a306d640cc583411b814a046c1974f9788de194a1fec213057d0cbe103853a842b062c77342118c7e16dc346411b814a2d04591863d149e1684278888510fe220c4408f190c7e0ff458385b7040e14dc0368625084e02e4069866108d21d4c195832f06620f641b4837520f22bdc3b28763208615fc84d87510d5a143c83a82150422076c08d43fd968216841fe4f8381a602d278cca4f169a0b845a091251c9b1f3c34e903d21522c5239ec20d0f210f5e0ae8968860f157c1eb40a384be028c39e823a814b22140528b231682293c2d084f11f060c1a3dcc30106810c1e5a08a4f0b420c1c58383fd814e3932183c885014a1ee41fe87cd1692198c5918a4f060e12d48a68b2f092a11bc65d853b00c607fc8a582351e310c1e1838cc30a76018c3cf43fd910a0ff2726cb4116460ccc27887950f16427c72647cd8c4618fc3308b231682293c2d084f10f9a3e0e2b7858f15ee27cc106842706da41123e6c4691646168433d84270ea60ccc58385b70d1a133c24747b9910a02945a08b230c7a293c5a682e1224a1f4c3e887cf0ed640f43dc8b490f821ecc30687b516291f065a085a109e215bc2c78af713e608343ddc36d0f211ee65278b4d05c22c8c5a091250f9e40f444280a50c7a13c431187b30ade163c57b89f306da3e4208ec13d2009046e08d811d0d2e1a6a3dac46d0ca51ece5278b4d05c219ec3d684bd1eba0b44175473585a225a4572873513e51eb625187ab95ee1ea68308b148f47187c8834099805602623d0c2db1f2d1e7e02291388ea713c43a9479786da3f523cac63d21091e4e0258f828f0713c486a47798c86444a092c047024913f627784fc821300b4084450d89e214320e6c02f0399072e01781ca863300c418c431780620c5a04bc02b012d024e0158092812b00ac04a411f807e047a054c03d01510c6e018831a83bb01040ee410b805a042a19ac04306691d1e3e087468eeb1f043bc46af8f9a1aba397c7cd0f05002e3cb800a8e4f1e5c39346f98f2e1be2392c7970e5d1c863d687248d771eb435d47078e421c1a376c7210dd91b5639086d48da31c8436847558eea1d523a6c7750e991b3e3ba86ce8f231e843c8477b8f421e7a3b5c7b50f651c063da87008e931ed43a447298f6a1dea38fc71f0e511d0e38f87428e631c7c39846fb8ed61bea370c76b0dc11a663dd86988e471eec39146978f721a5a371c7b90dc517b63d585ec8dfb1ea42f646af8f4617b22a7c7950a9d1ab63c9854e84ff1bf413f404d8d5e0132353c6ad00991a96353804c8d371a94026400b8d36002a34cc6990015143e278850e8ec30b7c0b282b90bd60aec2a685e50a8e1a043e787c10ec2127a27fc4ef09fd140627785008d3f160c34f5109808a44aa863c047218d44163329108a1c7199487150df8c4e437a844c045211141ce200910e8efb16243be506b8b1244122fcc6630bf13f763328fdca0cf199483550538b7241ca803c66520cd400602490069feb036404d4ff3809640027ecc04720a53f3e01a8ff49f3b07fc7f9410f806a043a646c07b01351f2e3328fd883c301240f041e5809207920f4c04903d10d060258340868b012c1a2433f80960cfa19ec04b06790d0e02583428d231994348468f8cca1a3a349c6650d251a36332868c8d2b199434a41e78092079a0e8c03703a10b3633382cc813f00cc04f41c389f2070a186c4f70619045601a8114822300d408840b3808a02ca05bc045016d145e27a85168ebf))) (q (q (ReplayFast.packedGroup 6 0x38d27ead1851faa45ea8c2cfd5230a12ea849d17921253f5659780a3053a2d047ea8b490c6a2c5423886131e3a195c3b587629fab028c5978fd5169612dc7238b069fab0a745a08fd5169218d458a860f08e245e43d886569fab12dc583836f1c6a1ef482e8fd49c6b0aa471a44478b3e13c431e8333088e1e528c7d03d22051e2e8c78b14888f0dbc21387850f1640f484f8755093e0efc0c88446a31f167c1b784f11f1a1d9484d8794a31b096412d821703c9462e213846d1f1a110e22187510ec546260a68112a30f453c24e4fc985be3f243b05185814616dc31f82ed0d1d45be0e487a2a2bf020405b4e4786de3f9c1688a4f15ca029c16d819b8336423a3e0c0ef0225028e05180670f8214ea37dc6a70df609923e0cb41014645bc8af8e47164618f43e0848b04223dfc5a6859d21161f4c84d850d0882395c0a281431fb23b9c70b8ead02e625a2052c57b014944b68969060a2ff1f3c81e90608f83457c05180670f824582726c4b5169a3934845515fa2de45fc2588b23168212d45a6908b0146019c29b915f230739345a5517f8146019c8bf853aa3032d047a5c4b31e962d32822c2d12089457e2ce863d0f5a410c3ea915f0d0145fe8b780a30916019c29b86250cc218fc34384c2a2f72c8c2138b2f169211bc8bd4f91a1161f543508f90a2df45bc5918b2f162a109c8bec46b22f745944b447878b6e18fc3478fe70f0d45960d1815d22c91e1e3c38a4ea2f340f434e90a885870b6410582c31f162b928b7c0a31c8f019c3e0c6870a751e0e84587d50d421f0239ac73516951a1e3218067090e1ecc33040a39682028c3438e47197a2d343c18b2322c216ec84587cf207a452c1958b1520c245ba3c1c0a30d0e391c3c18cbd169a2d046628cc3211614cc3e7903d0f5a2d2c8198b070b761f3c7d4902315ee0dd42c6856d043241163b08ae48f071e0c723cb411c8e2d348229177a2ea2c8a3d6c6290b161eb433d5175a1161f3c81e917387ae43d28adc58f0cf541165a08e47169a1a1c7a5d08b0f9e40f48224e478d0e028c5a08885110212d42598b07068604a459183331c8e0b9c8ad8f4b05fa065c0c981ad1b3e3a6c8b8c081016145be57b916d87fe0dd41ea510f8b721efe31f868c8f071a1c5a0910f0c8612045a68f190cc218e4195860d0c4618943c18b4b16721e142bc87bea29718f48a587d2a2b709ac134806ca297426c3c146878d0e452c0518687168245b4108915aa2db2d048b0915b22d716e48035161960e2d04591834320c9457e16f82d115c932f617387cd8b721a4a343c0a30f9a457c8b08533025212545918b2f169211bc7288cbb197a12f4213916b1696162c3438af706da126482e876d099606341738f568d0f16ec1ba905f0d0d45ae2378cbb197a16ec8aa8af706ea16342b6821915ca45a60b5916782ca3a9a8b0d15f22c2028a7c2c1a31f09459624d91639f8e132a8b0cfe709793e462358f90a2bf1f345a0915d896e456e5a6908b0f9e40f458a842522b30f5c24d5157886a45363a6877ea24b129c33d47cd8f9a12fa7b6c57f0cd51f365838b2f01462d043d48b2306860ccc3e68b49092a11bc7b647cd9fce028a3d4c6470f951a1e5a48ae502ca2cbc58a849708e205ac753432d84264532051c0a3149e2d0419687cd0d0e0ffc57b87a922a645245a682e1224a3d74175902305a22d2a8aac60f22a1454e5918b49162a124c2368f7ea2a315fc823914fa01619aa3d4c4b5169a0b8489287cf207a1ea28a6c66d2287424415d46878f9a028c1f08a4f16822c1c0538687169a45146d784b316460d0c8a1514581aa02d26edc73b0ec91f3619680a307c2293c5a08b2f0f9a376c8a391492289452e5978b49162a125c2388f7ea29316dc8035147965e2d24591849508de3dfa6edc3e1149e0f2c6ed513f88e21322883c0df035d376e5978ddb2289429e0c384cc9bb72cbc5a484b702522c8c24a846f084e36a472884c903221dbc81e849a8f9b16f420e47ab88e2041c0e48dda865b028c1f08a4f16821f341968b4d05c2449434387cf160e40f41ff87aa8f9b028c5a091070f9a08445278b4d05c244943ea86a1165e0f8485347cd8146441c59783e1149e2d0489f8b4b0c46451c3e684bca28f190c25b8661169a11a41708fb5224944fe0519107165e0f845278b41227e45165a682e1224a1f5435090a7a14e25a289fc0a30792293c31f87870d1d441e5978a4f083a2c1c06f80d5014e44fc6c15047884e1ce61b684988d0f0b8431c80a706de1a1a196c0a3149e2d0431f910f065a2c1c1dec5b7096a1a32196cb230c7a0f842d080a706660ef439c90130a19046e109904681470cb419780a30236191c8a0832d09662cbc5a48b1508e2441a8a0ca4f0d1a16dc58380a71b5e02d405b80d1003a02047738123227b3ab40c28e56a2431d8c43fc76b0ca50cb6051811b0c8e293c8878b15165e0cb45a586230cc211a443f85372272018c0ff91070d1a3cdc2db80b52241441e8838a4e90ff191c311866108d22c543268a4f110a2204296806d03ce21fc85d80d3228212dc78e8453160e029c0cd88839b0606346b1487f8172191c43f8883220e1a3479b8f451ef216dc0fb913d2241441e25b8f1d160e4174053876d033643ce26582d90a17067417e432d8146046c8878b2f162a191c52786190a16) (ReplayFast.packedGroup 6 0xb6c7dbc2131f6d475616d82130ed242747db51d382ca0af28e8c15d239f109424d4501862a14028e6c36f0b4e0efa8e5c2c70c1547261be856c8e8f1d1c3e751c7884a41128e2c4812371470e1ff91c186ea066e2d9819aa37f05ac75651bd8c7e1a428ddc079005145d62dc9174a373190c8d951b78c92145a8dac63f2367189c1548660a363186c7cd9030a35f1dcc341473d8b4e1cf28d6c3a10ad946ae30d866ea353029c2d3823aa34f1abc3de5123814e169c89151a5a14a12728a9c54b22a5468e1b780a70b4e0eea8d0cfdf0571467e0a48128a33b035c1d6519583fa079a8c9c06300ce06ba8c1c151035e018c159518180c2107a8bec15b057145ee162816aa2ef0514091517585ce1a528b9c58d0649458630c8f6d201641828aec2790579456e2dd856c9f5b0b7c7d651598502182a8aad08d0995450685a83faa08b18cc8225121810602da842c07d01353e662128f98a0b705440364f4b8af219d23c5c7c707af1b3c0bf419b86760f52051c0a303361eb45a68b151e962d241eb878a9e972c540518f4b0f172d2c051819b0f5a1e2a7a5cf4b0a362ce23d7c30506411eb632285b10d19066e0cd87af096a12c45a68b230f5a2c52822c60f1f3612642a08545206b407c33547ad884e18ec7cc8b4b0f5a45ca7f6c6210f4d3e6630c91791f3612643e78fec87af18cc3078f9b07ae40c27b3c46f09951ebe3d78b149e3b1dbc3b6869d1f123e623d7cb2f0336109478e8b4d1ece2d2431984710c26194c3d887af207a40ce7c484991fdb151433f4f678146066c5978f1d0a362ce47a5878b16953d2e30e84250af219ac3de905d22b13c7621284b722fa2c8a583c74b21ba13f23c5c78b16991eb63b4909d20891e2e822842512d21c6c0ae8789a086126a222c4690ca50fde0dd81ce863f0614222431b82b60cb20cdcb0706de0c6c59184c303360c7c5a4878b01460c7c5a486370c1a428c213862b206618a45478763167213bc3d382790f110c7e306836f0c46189458a8b4b07ee2ce20cdc31b16462c1c1b7831f1692066c3c5cb4b162a0b0e307863708da44847c6419b863e2d24051831b09862c8c0cd82c316721e1c57b8b150c22109c236912c8f0f128c8ad430b8ec61262161c5b121461994591842709ea1eb42c587630ed219ec3a4909d162a128c161861308da25a42b6843508720c2c18781071fda142414b8a8e863f028c0cd8b070a362ce458a836f0c3a0c7c5a583f78af2453c7c6431f8c3a440c3b290dd063e19ec25180a515ed0c6e0cd8b0709662d342d1831b169218cc8bb867e8637066c2598b4d160e0c6c311862516961e2c59c431b8336120458384b3169a168c051864906de198428d8b3907ee1e1c3c58b4b06360cac22c8b1522061d9482190dd0e761f5418f83bf0d0a19ec0c7819709a638ca3c5c5791f7d1e1e2598b4d05b245dc82b43f7969a2c1c52783f705c2029c6cc915f016e02d4747801d00c203440918ed10f070614720431b8cc6028c2da864909ea221444085170636077c3048f87162a086c88187650ed2437484e831f0ada40d43b082cd15c90fde05184810c920bb4330433785ce428a0cdcb07033612fa198c1ff03c1066e05190a303362cba18fc61d0f150c6e305846301ea46620cdc2d906de0b9c1728a4f15ca029c0cd40a381461e1c7a58b07080613143c18b411ef20cdc5919195169214cc18d8b4b1e3a1eb45a690430faa422a18dc4fb0c7a0d1c8aa8af707ee0c7c3a08f670e420c6418d833106e2462a19bcf4b160e1e1c3c180a31682450419b8b4d22c214ca7a5cb411e961e0c5a0914123253d2e2238b229e3b028c3c384030f0616dc349836705e213aa726c7c70cd90cde0348643090a0cdc78c4787965e1e0c051806900ca25a40d7905a8f072d043c38b230f06393425a91749c9b2d043c18787210a2c8a723c58b0c5219ea3c1c78722f6391c3c387831696028c25e85b70c7e1a3c17687349c8f12ec3c3cb411e962d048ae878316961e1c5a48b2f097e2c543098f1c8f1715bc2c784fd062a2bda3c3c4bf160e391c597478396821e0c3c38b230f163934583478b8f162d02842d08509851e1e8c087838f061e1c8bd4f918f3e0f62397c7950ca61cbc3d74783962a1e1c5a4860f165e3c745a68b2f0f062d0278ec471168218d48908f1c8f0f2c548ce8b41165e460c59187871f222d328cec4bb2307028c5a08b150c32460c33587bd20ba3e2478e908b1699460e2bc852b1671454e82185eca25b0c548964e35810202ba39ac62306ce198232bc69d0f61028e5a08e350cae1cd4051853322a645045a69161a1161f3c81e87ad2305454e591916122a605440a381551dce395c7bf84eb031611046d783c71ee1466e0799199828e048a8cbc40709d5451e012833e8caf1cd40518b2f1c6a2d2432b8b4d22822c8c8a3846f02aa3dfa8a0d1490c8e450271ac735168238d45919161232b08448bad175169938d639a80a3232a38d45a651958c8608448a0d16b160e293c8a080a700c202d46d75193969a422c8bbc7cf207a40ca39ac73516824604591908522ee2d328c8c1ad055d421625a8447160d3f5610485368e6b028c5978fd5169a38d432bcb4121161f443b586390b3a0a745a487350c1e421432b51858c22195271acb4121161f3c7d48e35208a2d2a71ac7cf0d3a)) (q (ReplayFast.packedGroup 6 0x9b48554f7381ae3232397c63d08da1cba7b5c60f2069369e6d38f73076e3daa9a1c09b07654d0683b875b08f50c0e190932306060f5207cc0fb01f101c603880bb0129432e018834f20ed11e61ab83c70679042e08590cb08f14cfe123856ca5e3036c978533d87960354058533b82ee01cc06390c9263d4ce614782a6a66f054c24b533582a61cb2999c01d013548fe0aa923ea66314540f2532f82ee4c72996c36106494cae1ad8340a653055432f932786ce124a992c0d701354c8e180835506414c861af848ea63f031c1c28094a63b01cc04a53058c8e12dc982433586960cd2363c7110d8d4c6e2ab83dea63316dc3494fcd81da3f3298bc1bb05114c56006801500d93ffe7ff8110a62703bc088531180c2019424b4fff9ffe03ba987c29923114c3614c8fcea61701f403f856ca613114c8fc52af86c60524229848ea48b0d8492241f983f24aba35ec02d0d794c1e016813b06a61af28fcc14923f11cb601980d700d91c8e1a482ff066a0c5c391872ca60b16dc34a5149896e452211fc23f048a15b2282c0e9051e042204bc225012d03c628280f0824f05242298126a6070104980c6a70e220a7a97fc06902254bf608590cb08ed4bee22b80f7024d02ce1a1834500ca00840594fcd829e04420e6c0651f9906c60f681b103991c961e8917080071c9483b800306694be6041823f01650a8609e82a08d7b41dc35e810aa5ef033c03c80ae83a713cc27c81d2a5eb053c24b4c2f819a02fc61752f386be0c920a1c14301d60442978c39d0139307e06180cb183d4bbe00a805101394b461ac92d0a5db05cc074847c956b0a3c55a52eb8296045a974c17d25cf1b3c38d52e581da0452971cfcb0dfd4b8600e809c98b7316c62b828f186d4b7e06490d4a5bb17ec30284f509ee118c23083c5067d4b6e15e854d093d4b6627984f903a94b5e895843898ef32bc2198cba98e731cc2198c76a5ab0f2c91c52d389e613dc19252d189ea13dc2278340a59f32ec65c84c718f94b360a6811698d731ac4a652cb984205e462052c983ca0952635cc6f18d60a3c61c52c789e613d4962c06900ce14da15cc769213a0ae2961c36f09394b06070841ca57f165c3198680a56b00fc95a8d628d571aac23b52bd851e4aee0898d56a5730c0419252b58086367c95a80431b3e01047ce8d88a56f49ac09152b588b236ba959c1fd03c94ac60758143024d4abe0db81cea55b0cc428b52ab84061422954c14f021d4a9e30884fca51f18fc947519d81be4672952c0d11c694a8e2e985cd0ad94a861728fdca53f14c4036419b86ea10040cd509388e2424a94ec5ab251d1e562788794a53719ac80586d49f8f3f1c89f50a78c6e11bc89a43bb87d20dbc2cc85730cd61f143de87c70e76417435083bb214e127294cc33b2522119c28b90c703fe008c0f0472f8b3213c43975297828e04a294ac7c50ef6170a949c06102454a4619d864908b91b6635486d89ff313d47fc528f85ca1a3a946c87f0fa149ee93d8652a00f16ac803528b89661eb2944c7910df94a1e86e8764a50b0d8419441d78406075a941c29d08d219823a9c3330ea54a0610782b6924f083c493527f8ae619c293ec7750f3549ee3ba87b0a4f305647f052778ae619aa93ac5730ce549ce298804f00d949c620a841f01aa0f7a937c65d0cb6182a916c023003a0484916526d824e49ae07b80f50c1549a603c80cf0135499e2da8254a4cb008c8bb52638aa2157c1d643b38766155c1d55261874e0e5c2b646bf82120a7c38886be9fef0c94190858d1fed46de246849700ce46dc29d525f8ab215ac1d7525d86ca107c92dc5cf0b9215b2191c3610b120c8a92cc5850a71495e26d85d687bb18b42844307860e0f7292ac4c71efd1ad618b871f0d69494e0338494a4a3038420f524f80c21252926c0db0839492e2a8855f075d49260a98494a05303cc863439f8ae640a21c8c391073e15b2923d09b0df90c8e2818322a48b141c19240f981f2182a921c1f903c149060768110a47f197c159523d81d205dc085523b80f60272054c071015148e603c80cf0161425e7c48fcb212d48de34092359f560ada0e9c20103a540a6814866aa0fb00e483e4731a0ee01343628731023e002419a5233885e182a918d0bf09f948be05f80bd1d7935d606580c11ae937660168031005e37620eec1ef03b91b8637086a695a748bc569862117dd48be3098615158548b67c384608f730d543dc522b8362072a914c3250751288e2bc85811445489e010809aa44b00e401983ac9faf0b6c38ac2131fae1c5415d52238b0219c2910c14f022d487e0a9848f00ca06ba90ed0150ce1486e0488182a43311ac0839217884610e290ac0d70141484e0a28128a423034405a520f80f605a2906c0cf014135de0c88d76a417041c1495209859a0a1c095520785d2086482485ff059915ee30c8fb08a0315ec280520584320b32901c36d07154806083843aa3ff417436451fd8c661a0a8fdc0fb085e00840b451f981e6049a8fbc20d23513ebe3ea87c71f5d47d62ec866aa3e7158416651f184263e2a8f7c16523bd47b60e2830f0a11477e3b49043213a1f548ef51eb84f2083c8e951e986ce14f28f3c1c90c3e13fa8f2c165239d478e0ae849aa3c30b8434151df85be3e928eec2e10b4a1a128edc6190cdd476631a87a6a3af) (ReplayFast.packedGroup 6 0x471c59a546784a607fc8c6546586ca105a848c20f0af6424415b527ba4f64a9a6f3c36b1bcd518e27793ad014951860ff81e6a8bf18cc837502fa1ea106c817545d8b2e40ba356c57d0d59516e136877ca8b3057c8e7539588024e529dbc20f0aee4edaa2bc4f50a6551562b8826123ce1b9e37391288e0707248f387030529514e2d684011dc20d541d452e384f2083c0e482bd25c60a52a28c2df250141b6136906ca5cf4b9c0c0523785ba16941099236a89f4d740b3428d89fe0a3432a544d8faa4782a25c5a504f944ae21c912b093151262b58258a51313c42ce9288a88f3f2c3bb5445a69e0f62808d0111a314fbe81c857a9fa30dbc9f745498d1e1a442db84ba85271094083861304f2057c149849f0a9a15247e882bca8871094a1454418b4619fa222c445252150fe2b99418a87b1ef42f6d05d22050a4e13c86130ec61da482187490e02427421c8293057a193c2a585eca8771dac3da518b8666462aa1cc1651fbe47c2a1bd00b239d50d616d937aa8670344058543183f609d28f8c2db23e1301e5d38bc907ca301aa17c0032756175aa16c6470c1550ae2c3867aa07342447dc4297852e182a36dc5eb056d1a5e19d86490b664ab213ed03920c109ee13e827b0d2e1b6c0e5542982ca477c24d5415a0c21d9486e80a4a7f738547be84331ec93b8620093fb282939467708e51030a3a9aa13c41b0da9509620d91cea84712a47ad505f8b5e417aa10c35b08bd4d4e9a9877ca83f18a4284541d82ba39aaa0dcee51c2a05e46a25419a29e440a7ebc15b1fad505e164856ca82b162420093baa82742948e75411815e0f62a07cd951c7a062c766540d88020dd41d6540b86ba0ca2a04c165276103e69ae80f8a2c7458c8e74fc787d23f1c88154078eca440a9e2d36d06ce4f128a6d14d087150161af83288ee31dec3b854038b161422a00c039006e14228abc613062a455c9e753ff81a21e7a9fec42522594efe21193bea3b313c48ec53fba4d20f629fcd30b013d4ede9db82bca7ef18949cb53f5820e21829f9c5bb07b54fc609c8438a7df169c3c853d39f964174212815f27a54fb60b98438a7d701240258516a7d3165431a850ea7cf45c412c53e5805a00c421d47218e821c8418c53e38dfe13c431e86aea78313c49e053e18c7a4a22970c06125c14f7e0778114a1db009401390ec8e0b1d3438253dda1361e529edc57d09f94f663a685eca7af13c42cf8790a7ab057c9e690a505750c76013831d272d1ed630987b4a7a7127c2a682baa7a3153415e53cf862a4a9a9e6c15f27614b6e82e8fcb25b54f2e368817ca79316ec1ea47b58c6e1ed29e3c069278b019c29e51ffa76247fc0c053c3a54e49f693e85c28dd74dd49d8422b845605fc36786eaa78318f43d353bf88da10e29dec7630ed21e9c84e854b057d39de1b68e76a77300849dc53bb86ea0eba9dcc02502e103e607c8170a76f17a43c853b58122160c1154e77a0224ec2738cde31ce205dc6894de78b061e4268cc42506de127a1d2cde71cee05dc68c4395872a0e942b653b385d248129d8c425275f0db424f53ad8d5e1dda9d5c0d901414e6e2a8855f075140de9cb939b06413afe01090369cff009408a4743a6163fd2026c04d0e860fe26f8cebf1bce05cc73b4d219be239fc0bb8d20a753053c08953a780d6124a9d2c0db19194e8e12a82530b7645c27c8c5610aca15ac7c841c383be075c0e153a181f205a29cfc1f90a11422612a908904b94e76142938705994aae955853aa7370d849cb53998aee08aa3d2c4250f491cbe309872ea72f142495581cea72b16242d6837520e60f5493483550759153e1b6854f0f2242743b28796a07f40bc213903ea72701ec04f516b896645aa9c8c9af173e024450e538f8af2185c27f4309804e0c24998538d82ba40c29c5cb7302be26b29c4c63f0d1d12860b286850d06151c2a285e3094140567d9901523b94e1e00f802302d1461e1b69186a70b17bc347538386da4dda9c0cfb322521bb43e450c5882243129bdc67321223e828bec27922f94a0613c9280a36f0d9c8db52738a5e49ca000c34d0001042e09d810a8d7f04e435f518b8c6e462a898c04b226140361b6900c9ed718cc7b5522d80b648b2896c61d22591a1e0348686a66316c49bd50b7808e42da282c1390a09025e0628096a30b18d48c252af89aa4aba91fc209247d48ae0ff933083db07b491552a78ae24a9a3cac59f0f2902a605d80a8a6ff08040e8522f818248ba6bac0cd1ae94be60a59240a573034c97c52b5807a4ad21aac35525714df61af92d29fe70d547f9537b8c8a4ab297ec13b25f94de631f9066a6ef057c24e5375a14a0af29b9c41b0d014dc629f8543246d4dbe1ce85d6a6db0d9c24b4731840e14f2362c353019a1a6a001c0db0141000602184410e62000c00086c5023d4dae10d824f226d4da606a83cb22e14d9e2dd83d8a6cb4ccc088536381b232329b0c0d31c694d7e00d8324a6bb0224043856ca6b7037c20f5243836e490a9acc5ad06ea4d5e2c4856ca16f051485b53558c8e438a8acc66722b14d4e2c4837520e64d4611f934f81a61e7a9a6c6230f0d493e2fa85fd0cc1096e032924e84a7096c2b08252a6972c2c25a8b32a6931f5c34253478b720b9c10c82fb04b145ce8b983ae87570eac1d7858d25714d160689170a157)))) (q (q (q (ReplayFast.packedGroup 6 0xef45aa42bfa9a60b3c08486bf16ae442c0b287bd20ba3f2c24d908f260a17ac2a682be8d7f1834a69862708e204247a587c70d420a2c26581a3000b11c47a587c30e92450c3e386a10ed61f1486e8579222613f49c786590bc60c4c0fa84390e42001435f54df8b365376130839ea60b126c24e842706de2e6c9828b969ecf068c7b354dba9ae0a7aa6cc5ad07a9535e0fa938ea9ab15b484283aca06741748195441a206106ca2054d38c562be2a68c4710e55533e86e80a4a87715f439e5299859e50eca679298858712c4161543b8c4e471ca1d54cf85be533c8fe8626a99f1f3c7d48760a9931a74885543b859e2b6c3139301021218cc88587bd1f1250de16f8682a7d33d640c78daaa60318ac58c52998c562ba290bc46b242d4a1e16d82ba8f1f08343c750958d0a1a0c2a39094a39b084c7e851af884a0c5421d518b8c763e6286bc6391f3140e62cb86848c4f40e43138b16a07340e4084910b0f7a4174212849b02ca474431382cf12fd42a62bc9418a07318ac3138b4e978746bc8304b8d89de3f443e2910a944709d417e476f8af6056c81c41098c4e18b459d81090c5a2c4a362d05d1f961e82222c5ef0f950fee17390e2858718342fa844482134fa41fd86c50f5a042439586c5096a12cc5c6862d0c1a10941618bc314464a6a161c60d058650ec2a090d68ceb15cc33a4319a11a19ba084c42508e22e34145860d21260c643e187bd0e92417421c810902e6473a18cd1db1719042621291792152473c83084990ede1f0c1b884c90e9210d421c834f01d204dc0848318a01316cc94c46c58c5a2cfa19ac7650e764732118c5a504260b7480491da83b7168431a84f1084a15cc94393730cd60e7c899804103b611d43e287c30462426c3bd8fd10f221d243b5850d0b860dc49f283350d89450e0168031087944fea1b867487f70fec5c6862d227e471c605513f8c6a3e6459f43fb8c5a17bc1fd872b077a44fc34684b3231544fe31686270b5614ca390c4cb099204f4065930087f71c841fd94c904262e34316860d0bde2ce487182d922862592390c471171a18b43069373166d0fee1fd909317190fee2388b8d0c1a45848bc876f227e032c8ed83fb26e60b3c57143fb884a1f0c3de874920ba10d436a8f8d069e0fec1b88720a99b0ccca3d54c9a99218b452554c9a9924fa43168b3f0bde532e2dc868ea3172cdc581918b163d532631693e905ce2cfa9f4d1c717194dce31a857322694a1e2b98fe327d146be6ed91a2a29f4dcc87a4b8d8c5618b459e4b5f971a4ff45af4fb587de3ed2280d061250e1402818c5451f190d661ac83409c9b15fc2f185d9229e1ce21ddc61b07751dce3b99031235e1a1482185d90a7e3932a63c16b1d5553160b59476a9870db481f500d8b06024480654c18c6619fa96bd103020e109496b54bf8f7a3e2483754bd8d0a45e43e754bb8d3a19c2a5cc4bd07a944ce309857322661ed2a5bc1290246190c93554b58c4619ea794cf331bd210cc79454b38296043aa58c287059952be010801f206d52b600e80610225456e10c915aa707410c9c154a58b125292250c2df0941515e2799456a0bf199c82f431d8b1a0c729cec21d273948b6029922ca95718eca4145018c3a1402a06c5892819029630e80a4a3cf15f48f35303805e4c0a148c57d23ce072414851238e76448a815d02b1dc54e162c485ab08161e1c2eb82ef2709249e1098926a953102c1d783b306ee4cb2a53c77d0975529620585d68f4f1d8c3b487a7213a152c15e54a388020f5215fc2d9057d4e9e0aa93a705655276034949ca943097c9da5079a07a41e2360c6c1221550062c594009f471a8c7d1549f80c2105aa4ec0610831526e2cc83e90b852f368818bcca933083c375471f8e2e0af2360c6572225042638f86c10211525e2599006a90b1924a4254958b5a0f622e3c3ef0aea171aa49c5970b85379e2d18de6931715fc2bc898aa39316b48e454918abe0ec28f6d1ed1f45523e10785770f2152363088652a917056c7c2517fa2fe1a02a13d427290552261b79376a90f12c427144a18ec23eac250547f881651fa9ded3bd093d4ebe0af93aea90b0cec23354838b461a021ebc3d70e3552060318061056551fe2c4906c8d8b17142e186c50ca551ae20584e8a38712c48e151f784c247da395c6130e560b64a3582d105aa2b7c4b189ed15124a0408382790e2e1d243808295038a072459586290b1614241878425087551f61068261276951ae395946b05ca2b7c1738a4904262ccc16c861312c6450e337815b228551ee05391cca8f3084c0488261056e1a8c9cc545386ea514aa3bc15d1d5551d62d69352a87f03d4095527b8c260c5493d472b8e5650fc1688b32a84b0574a12867ea8d315ec0ae9436a87f51a430994751512258c08391ab0f861d249df8b1d260a191c58090e3287e2cbaa3ac2cf0e554efe30993bea8e7154492583b106ba1072a38c06104e9469e27791a7221551be0838e1286730ce4186415182a206baa36c03900660ec2a11c15f09351cae56f942305aa51b45448b2d0c6a1caaa36d0a3166a508c16a8adf0c662a24395c29312c50cd63958334a847184ca118adf28d62ccca368b2f0ae619ac3de905d23c951b63098fdd26aa51b28c5c36f231551b658e84bb05b62924136877d22a22bcaa35cb3328d3) (ReplayFast.packedGroup 6 0x4243138005023618dc236800b221621fc3e1400b8c4e046c002846d0c6e183432987b11f5240f431582cf036a1e8457440058212189c08d81db0e56002c7a587c305161834002400b8c4e046c0ed872b03660424315820b00162c2c444888d0349088e1ba94a28017088c8a4800a841718ac1678ae883b7088c0d9800b021218aca4b82cf03b6082c5a541db8016088c25987ad0bde0ef4a4b81b30236189c084860d0af2028c137821303b62e34582426f8c4e046c0d982230016525c25982cf0f5a028c30681db15c5088e11185ef00164a7413742238212088c2bc81b30c1a2b7418d896084df2c8c11181b30c1a537c4f542238c562c9a105c571229213bc57481cb161506ce1118a470016046c0849149036a3d2c3de905d036506d6005862b0bde1f2c52941b3a206290a002c471084a1d2488590930f7a41748e793ed0009046e0d9811b162906ce105810926020b3c00586270c1a17bc1fd90670af213bc5888adb148a06d40e58b0f096e2bf208dc1b302364c0431381090af2002c30685ef214e09ec1378b0e84f74c040d981090af2442c3e2877b29362bf2137c4b722e906ce980810904160b3c5b7910b0f7a41747e58a17041e067e0b291d30bd6126a08dd3010416183408d8a6729be285a08dc60d0212189c16793010416046c2bc800b033e2d8c853914916d9067e9808109221618340848627059e4c04105811b00160a2c2f787c50f861ef43b58fcb02f6067c53089d3036616dc107869505b23e2a0cfc59b21ba4e3c1cf81f3254e00c42bc84ef0426537c3c8881d06e20dcc13d91d6823715e408d819f2935046e2bc84ef16de046c533420b801617bc1de8afd001617bc3e58109260215e416784ef148a2b6c0e5c16506de473438c87651fa6475a0d2c2db02ca0dbc10581a50e321d940e541a5834a029c2d3836f05b6084c27786f10e7647340b091a9047a468c2b881ef07ce4b7a111c4450015082e0b287148397127c2f583fc836b15e485341b394ca12dc530400b80164a6458d419fa9921e6a0bdc6371f2d058e053833522050586277943a809b08340ad928680174a64313810909de18ac145860d0416002c60a8925124215c40bd847308ea01342cc836f22061d9486e877b0f2213fc2e285c302c607cc0e5404d8c56002c94c862702f611b45fe847508e611a40b084c50212082c60a85711242249430685f50bde2f3c258929108ba304c19586350b2a14343c2901321361dd43ce87b7279e13fc2e285c3230a07d4066804c82f705842629299001618ac2128921124a082c60a862702120a2c30689cf02ba455c5da81b3179e067c0bd87b70f6a52345fe86352386304a0bdc57109de437427e84ff062605ea0cfc4250a8a165424f8c130ec6470c3b587b517f905ee3bd815d084a17142e181f3019a0fe43a0873f0dbe1aa43588163033e04143c8843906e61d3c04b86d102f506ce212857112422494277828b0b320dbc88181b30eca1d8c32c90dd0ef61e443a484fd09fe17142e18163036a0c4c0fa81cb87da1b820d9d18f0f61058694c800b0c5609ba005c1092216082c0b087bd20ba40c4a1e800a82c707cc11181b30395002e313800b0bc61f0c3b587490f8a1dec86e929902120a2c30681b5112615e42e285c3019a4e3c0f984fd062600bc86c86a90e820fe423881630cb106d623a93f10cb1058e2bc85c50b8603349c781f3058613f2005c00b057e04242bc860d0f8a437427e8313271e00bc31387c30ed61ed43bd87bd21b24a6432986552226534423a94d7036a058c1cf85c3019a17b41fc827f0e82240c35442c3a1961c3ca6d427f87f209fc3a091c312361aa213fc3f911d242d20dac6270f861dac306865329a2002c3da87bd20ba082c94c8bf918220b0c5e641638416183400586270f861dac32994d1057e1ed494c81610b322c3459491c3168d058694c8b4c801704242bc860d0f8a437427e8311271e00bc31387c30ed61ef482e820b25320a2c31a86530862469c0da850f0a8a165448f849f02c605940b0800b04fd143e30681090c4e1f0c3b587c521ba15e431a84fd0ca611d423485f10e560c4c3da87bd20ba1dec84d820b253217d42f7850d0656143c2e18bf908ba12c45e6450f8c4e18d43e2909b0a1e1f0c3b5860d021243748c294d7271e4a641459303019a0e7c5a642bf8212436415f45f18c6a1b02105c5f104164c122f8c20b253204243158bb5014a1ddc82e93b102ba273a105c6bf0ad61624084862b0c1a17c48a1840b0416501c18783a926de0eb2105d2990c56082c5e754078af248c48855143897e18b62548f808be31afc2b58561228610042c4862d0be617c4a6985d706aa51128a1c5890c5a18aca29947f095109be21294e30c4d082e94c862b021253542c4840b0ac2175c2b5820b280e102c2c49299021213bc315860d21ba3f4427e8a7d061e09bc8a154e38e5653448b289cea9ab15f451846bfa9aa1afaa70c2cf02d5535608492990af217cc2f893590c1a5064586536f8ac2162403e8ff526dd534e2f985f126b250343be807d1fe9046e1b785a702354c160848579253218348678afa86370b6c18d51e58ad60ea2808c36f2021450e2f985f129a91c866bf84d71b491afe94c862b16a50afe94c8afb0c4e0afc577872b29a60b3c08485ef22161ef482e910323ca)) (q (ReplayFast.packedGroup 6 0x5cc62047038c3e1c0a7f1c043069a1b62644c04300823222193c381064d3f4e2b893c29f7313cc27a85d522713e5e211843a9f2719847a5c55b09e6154c27a8533179a175a084c04701e6042276dc0df1daf054c0d74ea181ae06ba724c14308c5390e2fd8605008e012c2314e0b808a46ea69ec2f91205322e2a985f30cf511de06d839d01410f9e27a84f707cd07ee23b94d108f5042627c84f7006604220f1c1fb0482078a049c073018a024a626c4f309f20872625c2431c6930a6057801d0245309603c8ff4971b30a40c281871849224e2ad856509e613d4640825504da22b4299488f89e62cfc44789f90afa224c12f82d505a234f454a8aeb23ce083c875488f98962a541678aeb111e2e3416d8a5498972e3452a889316a627e4106825f09e64e0459f4b8d912609b44498b8d161b22b4a2b4893911e0b6427a84f9112607a46258a549127223c16c855b0aca320412a488f89e62cfc44782d505a227e454a8c2715d5223e6268c8b171a17ec2f9866109ea2d1c2798b3f0ab6154c5a985790c2e223c2eb8b0d15f63f8c4494b0d89e62cfc5a986170af2433c58d4893912a10042078b0d24e61e542438b28911f13cc59f86170af2313464585fb0be62e3433083670c9a13d45a3888f1126156c2b1855309ee2d3429b81eb1c16390c7248b3509022c6c9968b292656433c57d83a9099e19b41ea87c527ba2c32724cc9b194a31f465c80c9027a0fcc8024e4389ea2d1c2ca84f3167e15e41f092952215382e1788caa9917515c65582f116a231342ad85530b7e175c640887f03d6080c70584f3167e18444478893171a326c6528c87191631f465d80c9027a34f45a9857922161f1486e84fd06a24c0c0e490d49a7b13cc69e8b3e9c1713d45a3863509e62cfc3088469190e194c3d8869d22162d4c69ec2d513f2072454a4c4d85de32aa456c5fb09e613d42f988ac985331340c88c28992305744c04c8189ea13e463bc1ff03c9312e6458c4b195531ce6398c3885330a6496648e591ca325a62acc4725da319a625c23319352e362798b3f171a0aa496c8a95190e07244fc4b15841217ec27984f50be63f5485d8b14971b13d42798533041221fc5c64c3f8dda08b2613d1e7288e4a0260ec0d918274c5404d482d905620b418f4c1186ce2f3251eca3d17fb05e40ba8c368f6b057c3da4bf9841221fa5e6c2070585195e32b866c971b156c2a982f70bad2c562ad85530bad2c1663b8c468caf195c8c24a519896309c0c58c54947b440461c492583f6078a490cc8f1906089460e491f83ea07dc640491b990a327c1478c3e920717ec2f9866091d3032480248e5987610cc64848c1990e326c1128c22917713cc27a88b780ca018c29b48b189e613e49bf48ad8cc20d9c89c48a98bf613cc27a85f30a6607fc33088a586ce14da451d311113b0d8c20e489ba7ea2012446c20d28a921fe1b282c2903b2b544e7810717e11f9e25986908f6f18cca2047b589e2167c80847a186c642c23c7c5731f7d1e2e75a8d0b044a3b0a3c2c72b16611d460838a3c8e833b947be84c71eed1c5608381c91bbd1b7e01a8033006e377c68881791d691b0625484ad0816489220cc36106050c7e297929e82e31c5436f88a902e20144025804500ae0c7c9a686230d822274390841909b650aa360c623060e136c360431f80a6015c18f84928d8319ec2a8931a863f22dc36f88a911461b0418f889c8d831b0438a86df115205c4025804508d20c1c87f874109b622c444d8e4724f622b218fc8b70d820c7ca2088c0863f015402b831f292e14ea38ac751008a012c0b886df11521c543a0872111391dd61998f6e8ea31b7c45484db02e23e023a0c3ff060d1c5638a88ba8e7f183c9b947158e2a22c444d86df115205c4028804b008a015c39f889d060e136c7c0473f876a0f9420c8f788e2b1b7c45481710e7e1c54460473f9136011402581710dbe22a487f904111391c867bc8f71076e36ba38ac045009643fc44e831f200e2b8c83288a48dc316b4025804506ea41fa0b8c17111521b7e23488a3084a45943f346c18c6618d4460831f15c51afe69e8ea102ee382a356c5a329810c7e2d8864527d505c626b84cf00a6015c2348171113a12c44528427063e2b8c2d993eb0c82124a354c36f207d05c626a84cf0d52135c0258017002a011423486ad0e4206140b88d6e8d5b062c76b83b71db51aa60258045008e390c72483b71abd0c7e31e8017002a011402384b502e22304748859d0d521a048a787d10ea20c7a354c18d0312387a34ac5810f1d196647288e30051195618a8e008c5708fc3cf46278882395a2f8c56b0ab251b22f6c2e114a10f5e04883d71f71143e0ae92c288eb083c16e84738b4a0a1222ed05d1f250efe1b7907b1bb60efa222c1871b2d10c690982fc87fb0dd49f943fb84f2041c1f6d2e705790f9e1ab8340871b0b9c8574387884a3fb21b9c15f22b90dc610991a921ce3e2a19ad0ef05790c6e109928686230e342a08386858713d42798538857f43748f34285a1320a142ef9234850b1a042ec909884ff1604107871b0f8e057c33685df057909ee277820f0d5909be2b9937a843b080c0e8420b850a087416641db8f163eca0dac639206906ce2cb9034834b18840838294823715fc339410980f600a2005c005006e00d414d40058c1a) (ReplayFast.packedGroup 6 0xe464a461190e2089c30888050dbe0b541c188611856235a36fc9a70f19184616a8611282a1b7a3c6c05d00be14f236fc9a700ba017c29e8383292e1fa442388c905a218dc1498898867b1eb4259833d255911ce0e48fa325010e0e251906a844f204442f822710921b7c3c6883508e608342be81c907051e3642c826110151b7e1138835109206cc02e89a70cc60034008805f0dbe202c29b82d110ce210c11088470b1e3fe440046df9022217c1138835109211cc02c81b300ba09d401b90f688e701640d9805d04ea269c01a8033006e2434410885504c23bbc6f48d1d051e3c8417c87f902f23b0a1b4c1771cf5089e41a83691022217c239803500660b54113822519c60b4441e81c9051e22ac69282dd05da34ba113c81106d20b5442f820d006600dc688822705a20e0c3f088430dbe0b741788ef687070b444d3885f0b4a0e0c3fc87e505ba425c3d1438385a200cc01b8d11006a377c007800d02ee05bc7374369906a217c42489a708e60b441b48855115609e491b86330c72244428f890886d3217c2d28811041a21241688033006e00e42be836910d6219c0e4878d1a220e0c77e486790be08342d287e11086219c9da436983660044006881110be169410688490b0e0b44110866306d21f84807884286d315f40198037007207243c68eef190e0da495183ac90d7217c10685a5108e2264894886785ba425c372484985aa20d6239888a9003217c16e85a50d0a1f3c81e8fa91f422134881884888e706cc4188473059e06cc43388351036213430d880090cf06cc30c881110622006400859729b9217e0d9883088e72194400857308e5215e08393be88e70b74239484fa03e3db2412c57f09de07244278f9f1f661f1437488250f21213e39487c31f6520961c1822c88e7084c239480190e222044008669009d20068e38886836720940d988c3100221c445c88752316471443941b3902220042c0884f036622e431c863b1002219c46188711f661ef482e910310e621d443591c310f906ce42f8881100216044388619036622e2427c8671186200443888b910a6462c7df884f1092470c86b885690cf2004438916110cd230e7f280330072230c466940d110123367f288b9100221c44128f9922c218e4467851f1199230e40084c50cd2016402f88e3094a230c20b89131eed230e471880110e2458446149139fca2004438861907c642a448948e39fca200443886190702244c2bc885f2832238a7f2c8b9100221c433a87c50ef615cc2cb84c520023f942e150019002131433480330072400425483b2a00322e440088710cea1f143bd857307c2524a7f2c87507de219a627c3151fc9244e412885f121a233c312907c90bf2004334804f10492006627907f104e0b3c42f9001122621c401a80370e2a2002800d07f104a189483e88d5189e209c167885f10e200d40199001100141fe1688c4f90ca222c40882d510e2313c41e87e31df3187477c507d806e00e42c68508a0cb165c2e250418b0e52d2800c1070122338a7f2cfb3217e3e7a7b1c583210109ee821827a9ec352ec3cd4f5f82ea05cc6714825904a221c45c91c710e120967af882511163d7c7b082d510153d8640d88b90c660b4440a82930fb93d7e4458c4f1ec23d7c3f14f6185aa072441e4f5f85aa20f41688035006e3d7c38a88a09ebf0b44007800d006e05bc0af8e6e9df3041c64b4e2b934e21e2700c035006e00e471583151df238040e481070fb938ae01a803310421fe4705c091020e337a6f7c4331ec535de12c900104a534562cb94c29a0f0cec29c4c598b0a14221d8cc59076132de27790c0996b374c68381771cc9067e847854d033d326e0c88e308d1b133c3464c9982ca0db47f249179cc235dc71548b991723f9c44848bf82ca0ae615c849a913723f444d8805134e245c4308621192e0b4445f4c9782be4b8a64ac3150122345262cc375083922e645c8890986304f46f748b99862316445c4c938ae644fa62cc00f001a059a45ccc3110e2221c45c805b00be1cac8b58493006a00cc439846d1d4e38446a081770fc522e602d805f098a125c443886508e2459a455c8ab134e22e2627c879134e222a618cc31112130ee2bc8581104130ce30790a69863481c02e85b905d208640088c3104ba428c0f24c31801e420a3c6c4ef0f1a1b9489446e78dce479a617d4d126e530ae34f882a934f18a4a0048e581a650c2060c0c121951e16910800526251c8e3c289a687cf3d841db8f5e811f0f9c047926900060e743918fb907cd1c8e64c80bf18610f9e65a808f01724ccc1f382fb185e30ac0608c9487cf00cc27c84f71c15023e61180c5186632dc64d835707ce41046498c4f018a325c2208c1f18da02e461280c5017630ac05c8caf061e30ec47289a502ee023c62c8723076a45c2820cfb919350d5e2fd860506ae118a64dcc9b184532de61980b91dae32d660f8c7c9937031c65c4c33984630cc0628c1f19363ee46364c9b89be32fa619cc23018e307c63a8cb509a632da1abc35725b930960a581ae983f309464d8fb9183d309605e8c33184a326a7dcc3651f71326e0648c9aa0630d2c83b4caf995e13cc27b932c9f2717ec2f98f929897034c62550118d4a1ac4808501381a645c2808c17526391af60b980e90d79401e30c94189fdb082483e4c4198c2))) (q (q (ReplayFast.packedGroup 6 0x23441c588f48e0b1c1439982d5005600b43ef884b05a247fc0af88408e670e2c015803110321fbc2c1920305a21ccc44f905d1f96083c3cb438b86da00ac018862110ca1d2c3a2873720ba0e2c2c187db05a24f344094705a69a00bc01682d505a22114462889704f2109431093e50e0a0a52435c5eb05791b2e36584250e924f92433c5df0bba00ac016815f03024b6c3644865884a4f92430c7490e024f942f582948023004411647a181da059a049c0c503de4324049400b80161e8242fc00b16290c7e005831e90bb002c8e448598016431242ac00b216d214e0058f86909b002c8c8484980164332423c00b2075210e00590ac86fb002c1be483d80163fba014c00b005101b6005806c9077199c0b548398b4a209a41bc92f088e24d21bfc08906fd20d6332942c90631204271482f9106065c0c78e328fc7010c3f1461f8c3e325a239c20f08e50dc616d837090571cac58848278c76453a381c57d0e0520262d68808900315a440048258cce456a060c03d01811b9e10786e6904305140d7481b8c3a46ba3f8c6210fe10ee606a83b88fcf0904472442b8c8e1f9a19cc42b0671205e00291588c5f00143174815807e395a408c5892951202e2af947290130dd477048058b12514a10bc6392511070e10b81c2900315647c847ffa5a63fda3fcc64920111fde00290d28523187c14847f184f2482a09ac6212415000609a80008fd303b484140f1800a03c23f1c0cb2061152e7738f5d031e36ba15fc2bf0fa50c2e2a6854b084a0e1c18547e18c4248623eec15b06351eae72a8dad03163b923c6ce55032236b23c2c1871abd1b7e0c28e548d83063c0cb8e2c8d4b39141db8e4a8d37063c0c68d60842b36bc10a8e5688c310041ba85ad09ee13d4657932b061e0f64934940c8587002c3be8207080216b41ba907307aa4d4c069835b1fde17cc30285fb0586121c88a84608caf03cc9498e348c230f4c1e7856c8537001414d45f182e614122dec453233d168606881ae828f051c091812908b649aa2cdcf8307a64d3a157c00b055d14361e680b50162107420b80830b5e4d5a21ec02b202110de2b8857316790f761a78031019604f435243c7805602ec34d43b9878e02c21c1c58302be083c73b431780ca16f211ac50d21c20ee2114c00b249e082482d42278c1e186c83141b3805a00ac66a416f829e1e1202fc237046a3c4202ecd8d1b0e08cc6ca405b8aee0834130822880b30d4418b404f887a177421b40398432095201bc00b040e01b2009c1770a0900368d18ddb1a31002e1138891006e00e40068887002609dc00582ed214621f414e804f0c2e15e432b4013809e00dc30b85790366004c418821305b643c201cc013001a013c01b86170af2089c0d990df04ee0e0c01c8059107500e6009800d0706437c13b80390b7e013c01b86170af213ec02e805f02de14da01cc013044e06cc02d883b10720e0c01c405b80b6147c440405b806e13ec02e805f0a6e003486f82770026084c02780370c2e15e401c8059a22243c201cc00d21be09dc009804f006e185c2bc805b2209004e0098864806f003401b803900b20f7443c40599022016442f804f0b42166c1308f610b89168643c858511010f9e2cd82610b890166027800d006e00e42b783dd1875004e167800c80231ba43e28670801b004c02c90a3001a004401c805d00be14dc29d93890aa24fda02cc01305ca016219ec56b0759004e113883d001a247400982271246186c0d9883b0b360e7c11381b310760984415404f8026222a007d28103923f2c3d1400d809e089c448883d00b24a742ff85ef05ca004c007800d006e00e40b482cd0ab215ac28486c10be20cf4413881b22c2205a19ec013067a23543f49469118d0cf600985831c0223dc47c87f10c2a05748c3416fa146016e16c90f080b3004c16b404f8026013a01ac20d0b422092009c2d5002500ce0bc817319d9004e00981b300b200d4019800f001a004402e82d102de1f8c19e82d905de0bc4057816703c2016c41788530c22210a02dc05b001e048c00681b300b202bc0098669006a00cc01b83e71156229c40a81a30392331c89781911cb10f9e02e81b3002207840068059015e004c4d3805b006a00cc02f83e7106e2414308c1a302b6331c72e82351cb50f9e6138810867b0cf44d3805d00be4414851853682df004c4d3805b006e017c24b816f0ff21ffc3fb87f10fc21f7423881c91e0505be009805b00be125c1688669006a00dc0b788ab114e228445a88430f5620520b7c2d1006a00cc007800d006e057c0b783e71cde372c67d828f02f23a0c17c8e6a87cf004c02d805f092e2174429884d08e23a9a1c1c1b30426083c404433d844e0b5444d882a8027004c113889085e70f9c6cd40138706004c2c394b50c4618fc88293790b56134426785d705e61982009c383134e089c02e805f067a004c47e433d8c220e0c9a682270366016402e833d1076235c48e8805105609d4130878c867b0e0c4d3805d00be004e31f8537077a06cc008801300be16c419e461187064d344d382270366016c02c805d00be42cc41b88ef119618fc1de88e10c2224341f28bc28c23269c113805d00b6016402f90b3070618fc1de88e111de06cc41b94971202147c0b1833312110e0e71586110dbe0e0c46988f70fcb1874a0a478d8066) (ReplayFast.packedGroup 6 0xbfc76990251d663b3c0fa82ef054e3b0438786f906860894684839d24d23b740608d808687203413380b900d90bfe1c184fb05aa075c783864d05a207d414782a70e161ae42f891be82db0b549108e168133026409c813d1bfa0bc46ea40999e7237cc17881371d8d016616a816d00b204b408b80991be604ec7a0409982720504707405985aa0e0c27d81d71e0e198c28f858720824d340b688150a5e0d0c1c0886705aa193404c82f125d63d1c7898dfd1e923ce47aa81f105fe0a3c153843300b21c9c38740998a3e161c820852f06864de4435886705a20b543b88f5d0ebe0bbc175838120da0e740b581651b923a047498e691cf23a6467c81f50192010c1a4822502f2026240ac53103ce41b4439838f10f91dc6311816d0cc217ec433886b269a4de429782d10b0e198c437906d081e1434168816b10d60594438416da69a4104297848f02a6052409682d52442147c1a19379070613ec0eb886b10ce193400882d10b0e198c43785af20da21cc1c7816b10f21dc4821887d02da205243ec5af19024cfa0b6c16d1d8e38ec0c28e8082db05946e4816d239e2ad243cc88f02ca21e4438ce691c42062c6b8486f82ca05ac1758e8c902b205477a8ef11df63acc77f8ee905de0d240f888e91dd91c76a55904d16410e0e294896513de21ac433815f1f761c6c8218383220a0bbc8e7849d06da0dbc5ce877d17710e0e4f7886b10ce3eec38d90430706057c8e78be48707147c433886b13de0e0c4d48bdf0e3a3eea2a7c20f0b06153a1c1c9ef10d6219c16a851f070626fc4a784f10c7209e494083870e2d0e0e43589ef041e219c16a851f0c460e0c212815f03862ffc4388ac68707083c3c3838327aa2eaa1c1c4f10c7216744378383155521be107886e90f70bbc882449989320db424d815d12e121e612583cd0ad921d61688ada90cf219c16f886a90e714bc2d7826d20da519ca2d840f008a0abc449850c90e313c431c886f84f21c7a435c2d112b22b6c16a8a7f13c614a457091e70eee41748e8486785b244141688aeb05b2441416a89f9152a25bc58d810704f2219a389c7130dfd219e2948703167d1c7e0af83870e3d21962ce857d0a9d1e967d4903d02be4ddc24d854d10d5118613c87a485870b0c230947490c7188496b48618c760c2a42dce1524423df23b9c2df02ca1dca428c4690e7d21361c38762909706b40d5831e8823104c20882af0baa0bf23f0c4250fc218ec81987448ce313348468670908b009c011842e9083300c1688b871456083c13c857d0392479c38187770f023f2c37682bd045a05dc4de483da9a2458a419c15d0346428424e4823969a2bec1f78b349033041c409c09123fd1fbe844808104b91f7e03491808fb7080c104829a8f130d8418283248e4b00ac06290768d6b03443924685818e4cba341c15f04f24ddc7e193d08cd74c7c1c286b48cb313cc312860a83871e240e142d384320b8c12c41c38faa40e47d780a30386147c32c41c383860b4a32cc1c30faa47f433541c38b0e070c33d80051c8e41043ea91fd0e361dfc16887df0cb2057c3ed41c38d061a140e187d520721dc43f782d116e5203e5518a0323ce2e223f7c7d520721a0c34287710fb6057c4b447db8faa1c6c7d247718faa413438d82d505a2147c57187711f491a163ea91fd20722d2434182d5038641343bf8be7157e14645f091e714391a0e3ea91fd0fb619ae3e386830d0a176429f866b169d1f6e3ea90390f8e1f6c34186850bb214fc335851f16951f6e3ea86850faa1f1c29f82d323ea1a0a169c7d5209a2d120e1c7c723b61f548fe904d0e36425434281c305a61f6c57141c38b4a40e48268b4115ca070c52747df926e2554940897e8ee32b8c0af8951250224d232ccb8b154a479c50242d3898a41420e1c7710a3e1dc481c84c50b6a19049f584f50432199c82b86830c7612a433b867905a615b428d84a706f2211c1bb8ff90c16070c32c842d17891dc681c91fd169247f426285b509ea086433390570d0618c431d93eb169e19dc1698771094e0de4423837726b2146430581c3005210b45e347db8a3e2b9a3e4c7450dfe188408387f1250610e23b8c6630b52161c2b6474f8b0e175a188c0910e6e1ba48f683108e0f13243b885c28da3411c0af93748d972b1413c8a27041e26e45ea83ed82be0e2ea0982bc861b0ddc18641838b1a199c2b6821f063a00a20c0c2e5220900461c5818100220b3c44481830b02203a0c1c3ed0306214430d86730f861b2c47543ed8fb61f7c7d9861b0f861b2c3f7418383061b443e486730cda18644254183805600b40d18182802321ec0c088890022203a14ac573243a5172008c0110a8e083c10688331fce22f431c849080231604015802f0021060616a82d1052a212c3ef818110810a56015802d052a1fbc40c889f041e057c13c83ec852b00c4017802d084a188421d874f0e0e0a5413c88628ea718fc33046cb805e00b44304181805600b40af88670d960602399c58324051c162ce875287170e2c399888881df03bc9d445078a0e3ad2295c6250902190c330852b0a5a0ac4409804b0e0a20f2409c64309023c62399c86f0c3221943a2874920ba1f0c7ed8f8c8e0b21348cb438b805600bc01887050716243c16a885b05a2208c7cf88b30afa1e041078c3e871718a416a878710b6)) (q (ReplayFast.packedGroup 6 0x10f45eb4103809a21ac16a82d1002225344988975135a160c13c820f020626cc16f85972502003c38c89a90a3626ac27887ba82073f9c8a48943132e0b6c7db90e723ed0136435895f111e01344358aee809b225c250804c8203034406982fc811b0dd42d983d880b70704110801d05110136435804d22922c6a026c897269a21ac008804d142e2edc5ed8bdd1fce0dc4533404d912e09e4435801100b63f9c0268a6b10ce2ef202dca211782083c0af937529110136168816b112e4d34435815f009a3f9c5108bc1097e1664a44836f18c6523c3b2404d912e1e94369815f04f221ac21f88991422236c46e8a61041e15dc13082db03460134437822b0572066438c81010206023421486e900b6071c34c86c3023d22660af859929120dbc3b28769213a4edc15e821313a5225e4358874911f21ac43ec2d5150914060e4850090d7223c16a82d114fe21ac43e8891020e0b4456b8091112705748ff452b896214aa448c2d112b1223e43e886b0c46223c13c86430f92256c10786eb82ca1baa447c2d50022251c5408a8f111702442bb820f06da4f340af88898eca1da439b86e9213a0e249da85c1276d220e31187c890fb0b449a6887d15be4d3443e82d50c46190c44187c91511220e43e934d12c521f643e82d112b221ac1078883071709e40b2838a910f01240ff806c910721f416a894686e309841b8487d85a221f417c816b03465072440ce1702e63b9a43ec6230c861984234842522c921e67f391491532013451b4873834647440ae93cb0ed121c61688aea90df068c0ad92e91dd521ae16889e30c46205449486430f9309e4212815f25b61f221c1d05d28b10c8602c903706420e0a433c1a31fad20fe3d287cf2115205616a89d8901b108c9ec8f968def1bdc88e47a38c7645fa3b8c1bb03a91cb601d89dc8e4f165c0514407884e109450a4403880e100c036470d8c3a188456646f788be508419d8fd48deb49547bc43e387de0f8c4cf46f3937626241f289988db7137424745f185be2cd212ec1e504b912e6032806b04e90d0e6d781971cad0a460ae892a84c70b84519416182be40ba04bc20f0c9a072437387a323ce1c0c14882631f961e0409c82bd0dda0a94116870b0d7248f201dc03b0f9e05847d4928122fa24b201dc16113ca4a0438d9043012e0d0c01d443d894e391a1c1c1bb0a110d0e57d914915e2099e0b290f482db15f48b7403b95e62bb44f2801102c200ec940871b208605b40089489131d05b6940871b208605b4a44899482db4a041f485990e36410c7f3816d291224fa0e1c4bb0f5905b62bb92810e321dec80b416185a22b5a060d1f70de6427c8d14097802200ee81c8af680234104008803a812714bc17b8409055d00461c1886b10ce0b542c3851f0022024c4ec809712620db48be815f2349025e04b892881331d8c8304097820e4f4c3a2881a8127083c61380930eca2a149e6894681271ba404994cf15622534a5090f8802300441c1886b10ce0b544f28c271501024e2be84ef06d6379c9eb8161159e3f9c51d408fa25a1c6436d407382be070a01dc4a700230e0c27d88670c9a147c00882d105aa161c2df8663070200ec1da852f0dc21df4200939528b60bdc17d82ef1086075c0968073195e327c6428c71124a3e4c6538c1f25a232240fa834f228101ce2d693590e8650349968021004e088201dd34d10ce00ec1769105097e3d7202cc025004e0a2201dc38309f60b540eb852f0a6241049a6864d0a3e004416885870b7e188c33180590126026408b80c102da01cc1778097097e12ec31f85ab0cc21d3c227838f073a103c0369315003200ec110856d195e31bc61e8c8f1942023c6418921026e07cc1a490d481830bc40b6407380b201cc311934d013214bc29882d502da0bbc060828f097e16ac3a7840f107e01b20b6d105097d03062c3934d2082188c04c82ef012e0b5408b80930a5e14c4168866302d612fc2d5874f071e103c0369315003208842b68c351872061461b4097808e0c7c25f840f0b56175a039d0410c464d3404c852f0a62161c039839d183a175c2d584be80e7024c1c184fb05aa075c820934d05a2161c31186630182025c039887b097d0306139840f00e5025e04c852f0a6201b400c85c9071e025a04cc4bf097618fc2438660812f14bc298816b016a12fc25d863f220a198417884870b7a4c54110856d171a315a049d34d1fce12fa039d34d070613ec16882d50b0e188c33185d70ab616ac93184b9265a1e2432190ec80b30e0c27d82d503ae14bc820838110ce193428f801105a2161c2df866300b24cb41aa839907460e4c9698021004a009c9dc906d044204540f4856d0132172c04980731dea3bfc7808d0f1cda3ba417880430696031c0f8843d1d6501ce0fa80731e4a3cac68d8e791e5e0bc4021834b018e10f4760407383ea01cc6708d3b1a6a0a3c06680430696400a039c1f5044a031413386f70dea1c3435882a7012e0a3c0398dc881273bc46f98f3d1e7e348c7408f0d1e3e010c1a5822502ee024a02ccf4510ce0b5431180590c8619849108099090e0e0c27d81d70a5e14c42df864d02da030417882fb1dea3c940fa828f054e1c3c37c8343044a34b417fc72d002a4c92060c62300b2190c330886720820b54910809902da121c1c184fb03ae14bc29885bf0c9a) (ReplayFast.packedGroup 6 0x188427883ed0d5e1bfc59581a50b160714284830f1019085e10b851b0132013441f8b20842f01344f5813504f2025c04c81070e06013458f4099809a258404c8217026a0b44354809712b209e421184730c7627bca2e8cb70fa111ce04c863b012e108c10b82d10d5204d44ac86210aee05844b24099842e0b4402680b30d52025c09a809912b21884311893b1372270c2bb842307da271432086610e6a003c24782d902a61b9c12f82fc87db13bc13c863d275a479a10bc96f009a258428d813505a21aa404b895904f2188421182172782259a10bc7d128b9026616889590c461e1c04b81350c42013413c8217127624cc49684230c76026449a851b28c627ba04cc4230131085e09a82790c461e1c04b86210d5202cc0268577041e11cc2cb8217130e18ec7e44217809a02cc3548097026a1884311878704f215dc107847307da10941b68217136e190428d86610b2a26d21f6c3ed009a02cc3548097026a1884311878704f215dc107847308460db410b896687db013405986a9012e04d431086230f0e09e42bb820f08e618ec21185970c82146c33081610a4e1fec42483ed22fd11ce3118995137210941b68473138a190428d866113861656234912c88e713c42ca93e087db06b405982d905ba0bf4135893c82c309e436441358c4605843c382d515020b540268a87012e0b4416a86a91a2a04d20b0c6a905a20b540268097026a251c1f68161153a2a7c2358fb528b90fb62cb862302c2276c54e8a97153e15dc211858f08d651743e987d10faa40fc81786e90e921a842a684cb02e605d49f6804f045a187418781c50a122a8209ac9e1154e255c107869907d9025e43e89e910ea04d43548571012d04d64af86a9009a0b442398b6d13fa2de45b8863b0aee165c28d8ae3026a34542138b57269a0dd4a2e903322961e6419585c307c20f9c52b85bb297111ce026827913d211cc37e8bd488e701344f48b130a3611cc107827902be0af438d90430d0505b610782790afa07240b6870323ce3f2c3c082bd0dda05dc11646a985aa0044547801113e6004438386a904f2013410783d716451c1e00889688d530b440088ae4853b13c438f40b3809a0b5400880b3053a1aa237ec20f07ad1aa64b489f316461aa4547429d81660bb414e804d0e0e1bf4389862104f21cb4851892913d627c43f8842327c51cb613c89f9125227ac43083d68e27205437ec70701660bb416a8577041e1bf43899389214616dc3968a8d0f6a2a0a396c63f11051c4e37e80b3041e1c1c14e804d05aa1cb43f882790e251cb654a8161950e165c0b046fd816615dc383804d05aa1bf44b78961128e108c31d862104f21cb428d89650d9313bc364472d928e09e4310896f12c2108c107896727821c5c16f82b68dfb02cc2bb870705da013416a8fe72712428c2db895d12c2251c4b3893d0846188413c84f10c7a473437e46d18da22992383c0b3009a0b544f4895f161e2a14354c20f04f20f5e0af82bd214a43d214ccdc31cc205e467840b385a202cc56d41358b2e2db43548b6281670a6417b82ed009a0b541688011026a3f9c9c490a3232a16dc53f895915ca2b740838a3f016609844f140b395c6378c6f082391a9a2b6405983331bc904d602682d505a200441eb8135154e2a7468a8aa2826b21c402682d115ba22441eb8299053a0b4409a84290da70244083889281334f0404c43d785a2256416882d514fe2bac02682d115ba0a6414e82d1026a2b5c9a687e107ad04d631d8423020e188409a86ff188a1aba366c10703923772364c6af22dd1b0e7668dfb02e63a2a1a0c94d126225d400789a8837f06fc0f2411982323a440c2818b1add01668988059068116660b98e1685733a046e4828f1cd900ee16a8011057200ec2cc8df1146a0984556469984f22a522ccc2d50e5911ce31c863b164110f60af9375275d10a613c89e287af09e456f4371927a25f4495888d12f50ae616a803b12910a260bb81751ba108ae6eb8dcb030a36ea0e3c4bd097616dc9c441c19d5a3d740c48ee6833305940ae89788207350c75481771c25025e13c8096809b21ac1688adb0382083c081804d0122160c43582d505a2056c0cc822b1f0a0b7c36686c90e6e3f2c7e282bd04f221e45614199820601340e0819910d60b5400881c7051210ac58d4289956e2f6c5ee82791fce299c16d9478838f040c0ad81c1009a024443582d505be3ef484e87d7038e2adc2398bd70a3641345ec41c7833201341c0864305a2188c33184810cc20ac417c816b19e2398462e920d296e35a40c58e1c838321ac4f4419982060134435864305aa0b44008862305b20bbc17682f10cc212040e081c70332277c50b8a2122fa3f9c8a4871913a6448c508419980220b44435804d02060bbc17886430c460bb433084810382071c16c81990457056c0d183d683330044168886b009a040c17782f10c86188c1768661090207040e382d503322ada0e3c38113fa2dbc5b98b7907de068c7f3914914ae10541308ebc8383190c31182ed0cc21204234804d10d60b44008822b0b0607045b781c716e508ae50d8a170aea071a0e0c6430c460bb4330848108d2013443582d50022160c0e08abd156e071e2cb83ef0e0d070616c8103009a4a0438d86cf29160666081804d05b211cc321862305da1984240838110d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1e35c80cd018a3412381c28f13b110a61ba83d8807710a401d46ff8ab2479237ec53b0a66080ca01434f8062032c1a7468d81921a32376c5b9231900ee48b803b1aca065c70c40bf817e1a32354c1370d511ade0f981f71d6102fe06680be878f02041dc434f869e1b62054c3c70d6e02a2373cec3030a38e2369c82f1b323b440c58e408177031c05d8da28da3025c61846cb99e6349c0ca8ccc8d9304e409b812f1c5110a601d8429031e06346ac46c78d1e12f235cc6b90186032c68b46b999fe031c75e46af9cd6360c0c88e328d5304f40988db28d330114067806c8d1b48bc6ba8d8a87630ec420f4683a216185c918467b8a06164208fc21b226e095a05fc0bf1af5039e073811e8cd7062c6dc43dd8d720f72320c4590255170e0a993208b2b0d3c99d45758cca12f229bc5530ac60eb223ec5bb05d511d602180411d6d07be78781ef1e4111ce076944e888707d499c429f8d8e0a7a21ec2e1148110ee3248462885f024490144299c3a39840c58d68807700ec0ca81890326356a01dc917030e06146ae4009801200ec0c28d60880f092c89040099cd200ec6c0400788fa10cc00380090cd50fb66648d4d02ee359a1ebc85308c50e167bb8d45070a3d921c1ccd3076e34da1b8c1f503ee3bba1b4c3691a390d06007896a86431604106836f0b4e0c843c887650f8a1b542ee8fb08643179c2ed929a863b18ec4b0430b85020c2c16f896e86170a0418582d90bfe532a185c2db12790a061408958852f109c221907a837312d498c41a5890243920b0c621240104ee1078284826b001414b410b8b0211d2059c0ed241d002e022800a813306e40e74097827604fc0a08dce810f158c2ad83d880b70204043825880b31104073810a809b054c247403b830e326a008c06728e1003e00780b30b16016c04b816105b204d4311863f0cc211a47f3804d05aa198c008831d0076249c02c830f0132109421a87451f963e2a04cc621128d0166279850927ee008c0dd9232807718fc01d87c913b100ee0af94131f75004604c800f80b6025c0b082f105de0b6409a80b30c7e188c33084690e6a3f9c02682d505a20044007803b0f0e069410787c900b106964f793fd13c901669ea8a808077188c00882d1009a025c7f3863f0166198439a816102d60b5409a82d905de0bc402d800f244207342478067258a16c43d680590cf6163c94280a1007622bc4f78e0b1515003e007816b0349003e49386230a6e16c43d680590cf615bc2c7894704f2003c15b892d13de533c38c400f801e25920d2d19f0c7e018c0338527091e0ef449e80b5061206940514309906e24ca0d2c26102ca359c72e818b1c35016e04b816105e20bbc16c8135016618fc16a86230cc2488439a8fe7009a0b4400880a3034a018c033852d091e1e1c050816b00b624c42bb834080b7016c0ad8dbf006639720d2c309012e02cc31f87350c4619847f3804d05aa0b4400881a500b21efa184c09702c20bc417782d9026a02cc31f82d50c4619849108fe7009a0b44008867b1c8e15bc2c7834102d637c4051805b80b609e41848a0902da2e72184c30913a6084c203843c8613083c13086d080b7277c1308a3880b318fc31186630cf21a340e6848f258e1e7c25d84a706ea15b402d860b00b20c24217829d80460074110405986ea016429b83d9063a0e64217802327ed085e02d856c834b02cc31180970c7e04d439a8fe7002216c42db8537034a1e1c04c41a5948a257c588886715f9058605980970c7e1cd431186611fce013400893890d221544a5a84cf039a123c0338153144504d61688adb05aa0b4453f80b3012e0b547f3804d05a2004409a837102c2108c08386210c7e188c3308469042e06948a6880e842f108c4f7912d13f64d344398a00834b108c08386210c7e188c3308469034a296c8a691e6834b108c0838621111a10e43a586e928fa2d649a68873170505865be89ff14b222345bd413585a202649a68959020e21cc56f40998b1613cc05980970c7e1cd402682d505a2188c33183210c161ebc42293f6812f085c0d280970846058416884990ec6069404b82170846058409a8099020e188405982d10c461d2421c84690cc2190457193c108521b4c56b41a582c20b44575934d042e058409a80970132041c31086a905a2069456f421782c201341688adc838b0f9480641618c4601343548097026a02640b08787038a083c13c87c911160f5c3188641053a2e920e2c62302c21e1c09a8279012e0264310804d038a282c21287c9279a10f43189152838b071409a8097013218ec13c830b07ad071631181610f0e04d413c80970132041c31086a9009a07145138a0f084615d410b89ef062a2c1c21d42178846188c3c38a0f0a3628b49e087632799071631181610f0e04d413c8099012e1aa410781c51df2085c28d888b176213c431e871e842f188c3c3888b175d071602682d50d95058602682d502c21b2c0b08099026a025c10b81c507da301431e838287db146c4204383841e09e414e41c5812e04d404c81070c42071210bc09702c204d404c81070c4228ac0e2d21707061d120b0c135012e026408386210d52085c0d2816113d90696a2e8747242d058635482170aee18ec04b8423026a18840d2851b02c22caa0d2c623012e04d404c8217165a18ec2118279020e) (q (ReplayFast.packedGroup 6 0xe64254867705aa4e7a2ccc5991d5904d609a93168d6707dc0f746a990d637a2342c37d2791091e12381bc8b2b0dd48844507836601ec0d980810e0d06ce41d93a080271aa40d98edf1d86375c7648d0b1cd638cc34281f7007e1acc2ca86bb1daa004c28348db98d2061462948d789521122469c4490c07003c25442178c06085a224ccbf0892234c46ac367266d234e7c0844926da055417e917b08a61b7a468c1432835233e67d8ceb032634ba466cdff1b96064c6dd489d87962272465c0f3241d1f268f4853303fe412a224c4490cba121c66094b68da33d6c72a81971b59112632186d10cbe0bf424381af01a21e3432e88b308923e02368c2f1090e190c32e8cc1256e1ae68bd86de8d0704dc36845a18af21a0a221c13908850f9e2bb83e68b3f05142d043db81061f22097c6b907b5039e09780e686f7052c75042238b5a088a19cc37b067108d62cf82349193184c61748c788a63e02462ccfb044a39ba461c2c505f922e608c816b11660b1422488b8917b0b8416f8a3e91734fa477148b582ea3082459c89f02d522bea408c8c9157003c24b48a7829e4d92450c55d0ace0f7a3d7ce031d2e05dc69944678f5e4c8c23348999c2e22647a2482b90562cc240ac8151279227606a889c87b7158c2ad83da913f199c8e5489b99ca08947124301a776492c2aa830091330a3c78348798c06181c0b748678b7651249b344ffa4fa13fa35bc6b71d5e07d475d47c984923fea3dfc5510ab209523d0cea91c2605cc77147679a863aa40ba8ee28de700b488646c18ae215dc4f7468d9aa6333c0bb8d6e8b8744f4773452da27a3b92115cee51a8a05d4755404d809a08aa246c07b0f410cbe1b392ab0a6508460a78ffe809b084402687bf0ab618fc332816e8423467c108430586ce0cba108c211045701341824211809a08441159239237a12342df852d009a1eb43e4452d8d1a01343df855f0aa216fc11582110b86035c0a981af09ba12241d4809b1826008429692f28d1b485411545c386c6138492643058f5a0c12246c767001108ae02687ad04560c162df87c8818b03140638f3084ef09dc3484281a1fa3d7c43c8dca84ef1a4c2ff91f2845718fc02691bd0f7e156c44c80050de61eb410882d9221e19942df848d0b861a3400782a9059e0bbc182829b02d609dc115828106121b04130894321222512182c135060a4912246c899059e05ac02691bd233e0bc40078211221e219c257848c913301348de82e50f03003c16b468d8abe154434683ad09b6073444e45c38abe154444c81cd0b861e0244cc4dd09c2492a44bc00f0959219e25684e9228a0462004c0091d591cd639a817502e633623ccceab1c2a05dc6a2448d809a08448de919f09191b063cc8ec0891b16fc20a82f110ce3dd21a7c0990ad901361a7816b00990f8e1f1848c869f0d3c26b82e5096a013498493870d821b4a376ce39031a3c9a360d0a322e2404c8af80630b720864964448d9e9a1b046d0434f891a013498486ed09ae12d41a785b922be1a2c36946d984f246821a7c89700990d2665786d9069e0d246584897a51e05aa435c1791a3920be9b182fc8ddb013431f87670a910eae85186ec809b467c02684d7075612d491c86ae875721ac02684d5099e0ecc1af84b5075620bc3e880b1112d0dde1d9858f1c8e0ebc1bb8324912f124c0a4804d09ae1aba1d5d19f009a21ac26a84cf07660d7c25a84d7105e3f9c05b86ae837b06f40f0404d87560d8c2df81cd113a0f2c246804d255e003c25481188757487c2468fe707564bdc8cf86ae875712340078fe7075621aa019c0331b99224e1ba9366911f0b0493743ab839a12ec25485b706ea0d9c1d5882f28212236254939a910712a4925487d971a2942115c22b21f608ac0b9887982f233ea346c551292102fe34680be8f1b1e34755424384863e0a01bc0d9006d21d63c18e6b1c66064c76847838f063a3c0c68e228f0706243c1486185660bf2315c3cf0c551ed60c38d988d5f1abc3da886090d721d426784d710d521d6253921f10d7467c36f441f86c6107a433c3e30e8e48e408c43f784060fda430cd730316388a3dac187030a358a36fc6df1dc91b9e3738e7a8dbf1b7c755478590c23b0a08cc7b502321e1474847478e8e3b923f0ce151dca05cc755405f8a4e01b202ec05f00ba1f8479148619bd205cc73d48459c0e34e40bb8e9c8e2744643898840902f421493040ef902e03ba389d119031a1c4a420ce2f032e35fa180c3b324be0dd41af87ff06020f5219ec559067920fe9be91ac906f4df4407482f876600841bc91728e8b17ec98541bf9fd606fc14d472d8e5a0aca364c6c9016100ce3a2803302ea335a40ac2611251203e2a985630751203610f80288fc308e478447bb80d61eea141c28305351f46032806109251f261b3853b0f77019c24947b58232387a3d2c60905351e6671b81851cf11e0644e83ac8e8f445c6e3817519bd0ace0aa82b28e8b00cc6df473599de05e46e0472d80d6494a38fca3d18362ff460b817318311c4e67481791b6d017e02f805c8d734b4404346a98d521ae2379c665029249b21f1c5bf0de60f8c1f489828e0f038c98a4085810a02da364c01f01064b2235ecc5b0312246a100c1370d79074e0e9820107ee182a064c0c90e0d1ae63648db10266373a064c0c90d71) (ReplayFast.packedGroup 6 0x304c06d80d7017e1a9a047c44b0efa01cc16786430bf205bc007808f0c0612fc70981071525042e2258073059e190c2fc816f0c06023c29481d7001e27dc294800f02161b3459e410b801e2a4a047c00f12d901ce0278643089617e40b7810b0f020aa4294851f00e6023c0b88fad1356262c49889a90b3a04ec18587f682e32b8c86d89fc811f147c0078ba1143e2ddc4d88be917c63024107886480e7042c22587810a52147c00784af009e17e400980730c860aa4145816f090e121432691db1e6a38547a187bd03ee04e41538f890e121c3c37186f921162b8c11881dd04ca3c6c05c888680e7003c2348073174e28a45c28c01041e533c16f808e80e7003c2348b5f02e20b7c212807282e3264c9fe89c08217013c2258487090a162428f81710a6214a40da810b20da103c005831f110e094c479908711e1042e0da804f02e22b6c522810b13d106d60b881b3801e2c620b8c44b0b12013c24381b3036a0884836840f063e3eb40b84221836606d422586430f02001415485890efa013c2fc816f090e121411085d70b26095c4f6832f1601095e28f846923b61ef43e38f890d4243cc826868115c61794118909113a1088629885890bf2103c2e4831f18264c5400c82210ada0e3c07c8798836b112c3c082a90a5206cc30c85890a3e1df402785f9090e06d418f840f0bae157c2c994bd05b20c2c17e926f0f1246720dac7ed0ff61ff42d18579036906ce00789f70896003c16b82a90a521df402781b3167a162420785d70b26157c836800f08d215f430e82eb05fa467418784fd0eee1dfc7c4874d086a178c85c86808367121c13d404f8c86112c2fc816f001e06cc1678257009e0cb21f1c93b12ae265462789c2865b003c257832d0a52075c32a84510e620f8c2bd87c70d9e041c36681a324362eba228c5d91329013e007844b03660b3c12b804f065b28845618fb30f8a437429491e717c9013e2258487009e225418f404f88d2112c0d982cf001e095c19685290b12103c2eb888d061e27e430c857b0f8a1f0c86e874927b6013c0838acc865b1df418cc93b065e268a12bc6430bf205bc56a881d04ae12bc294845084af273c5f884690efa218c5e741b3801e190c22585f902de121c24284c90f0214a44b78319095e06cc5bc8ba317ca442c9c187c68367190c00282a90a52147c29885f90f920cb438981bf0b5e06cc2ac85cf0f7e095c17892690a0e1d1a0d9c5af27f241b408f910703661d1a3e4cb6121b22e3a18ccb1b0896121c264896f090a2bac3e4840f220e20b418c876e8f93112c264896f15d61624294906d14aa0cb616d815b0c324fbc196876d8af227ba398caaf21b22b32389ca5f21b229e232acba921b2300a2ecc52921b2270a264c00f16a511465da8bf1280a1954607444fa42a3512225c01301450ff61708a5c87c7283c86c89ee86330b6418c82fc875f14a49af831e847f14a418f823f120e237c476881f0afa401a11fc4c9047e1db42ee85d9206509ee294831f11ce245441488fb02e2440c2d1836f04f50cbe2c090068633225415743018af24dea11fc3190991074e5c882db14f5004e00981d30b7e0bdc58641d383a60c0419780130b7e003c1f1823f1c8e1f2211fc5bb001e4c443318679047e113c3158893094d08fe2538375047e0ff20e9c30103a611441d780130b7e003c3e583e2875f12fc0e9439380424bcc9cd4245a21208fa0e9cf81094e0c0400783af002619e433185bf07c608fc12287e70cee0b541c981d2860b20fc77341d3802616fc1b383050e6246dc32485090896074a1d7c01306bf0bbc17d854a8603004c17782fb060212bc7728f5b2042114c0c68e548603004c1d782fb065e1c4c2548ee5198249a4180888324be0ecc229835f0ffe395475f886a8e27004c17782fb09521b7e6d68ee5031e3d6a1f1c4b90022125a1d7c01305f60ebc31690130dbd0ebe00983af27560bbc17d832f0a96114422984bf095e19940b7871307c51b7e22986de875f004c17b82fb05de0ebc080862d08a645c436fc4a90dbd21ae0c28eaa8b33166487e483f9c2e05e46a343af80260bbc17d832f0c5a114c22891430d1e0ebc01d470789521f821d7c55f0aa24d8c25483ae8d7712a4a0d45958ae641c2224cee31ca6062c6d5432f865e11242aac2d102d5112622480130b7e0bbc17d84a91f022274369444986c6052445584530c590cbe197801305de0bec22445038f063b9a224c5bf0b86227401d432f918e16fc009836325820bbc17d925106ea0e6c2548663001e125c0088149047e00ea009c5bf0892004c9be85f30aa613d4301832e84673c5411982371b11004e009815311a64db220fcdff1a5e05dc747436986d237a2203ce871a4e05dc6fb425184a20e9e1d38193032a358a1d3cd73032e388a128cd991c82064474742478cee12a20aac5550ace0eb2009c01311a64db40aa917b05f9023619d808c8027004c4699311014216fc224801311a64f1498883a3074e235c33b82d50136007c9cb40138892129c1b3844911a64bd42df8595278a140c20f936d02aa0bf4033853b02924c441c080130d5e0e4c2e188db048e101c05a8251107d091e82582470c21165620f88d326da16fc0a493c526221124253858d075a1654357441f91a64db42df836700ce14ec9e293110892228c20f904b0b1a))) (q (q (ReplayFast.packedGroup 6 0x163c3318087283e14ca043c1bb0d5e115c22d8459010e182a46ec2ab0efa000a46dc16b095208c2411c33b08751ae635c8d7e87930f2406d41d388e2074c41141799bfa05e476748d7876e0fe2469c10723fd231e3218623009e198245acec9116a3a0a45cc357259d22d60ba8d249157175c1ad85a9067d228e3f0888d0455227e7538d4102ee384244ed215065904f609e8cb4912b3124634817318fd08ee2fa86010bfa18149ef42398b4a08ea119c2331e4e3c2c11c8d8e9127190c9278462911f120488e4883809e447220bd06d082d1f06934832c844b3bcc79182251a5510a62ac90e8882f175c2d49460869f19dc1a78399094d0d3e1b283570b0e198c1a78429082e1f0408980630c92008c9cb8538869f0d942e48663071e045c9ef834f00ce1924441488d822e0454444c0612665219632188648f8310a41ab87c09107316429c47718c6a2d1a3acc667282d03e629b889f01f11bee11b86fa8d07384c6f78f7a8a4b18cc31c8b42890b0d4c1a58f68827b04f466e81751b8904f60bc817319e9025e34180971d8a04e409e8dd287f30d4c1fc875910c509ee243848500d9017e292805e83771dc40dd827a9103080c0e7486b96621cac5334865822e0454910922c90c70d4c23d481781b2205a42dcdf51d0605dc692434f83ae080c2c6834e845b07242be822c909b05dc7064841801e2a422a0c17b18661ec42a09078907f2134881482985ba06d47db42bf857e517a2b8d21510521f8227fc57109fd1a7e5e58ab31732284c34f8bc0905b027c050942f0042007c03280630b5240dc29c4829813e52b405047f784c227ba39ec63b0fed1b56106836f0daa178c2f38f8f29051b561b786d5284e1d942f0873c88bb16047d9820d0f8a1ef422e8fd08f2f041c0d846e5841e4ed4372905d1f961e5a2a7c577041e057c39a836d0122222224fc36d093e153a40fd41b255208aa406c64f0fe11e9e13c86210f4d1fde3198b24893f176c24f408f800a023a3e4c1430501023e04786608f2318643078b74893f179c2f085e9093d18567d889e28b6b148c036454d8b6a077c28b428d8ed618542b8828d196d088ea0687b904450cd633687bd20ba057c24e849b0a9a17ac19a47818bfe198224fc7a7093d058618781608eff09e430a87a68e6b109c9d744238846491a21ac43520691c4e39a8712872b028404d80db24c20e542c4807f0751095e12b85d68eef1d0c3be40ef8cce03ba3b6cc4118f11d3663c88b518c10a6688f8ec285130a641448d0302e6336a398c8811d591c4e6e78d0102ee397a384c03d01511be640b80a0852f0ccc14b46f583e207dc78546e38dc6374229bccaf061e14da20ec06900c21072118c2311b2a38f40c88e8a846308c46b781931abd1b8e6a581951b791b7637a8ee68cab195476586551cca06546be46cd879a174c2e693508d73063c0ca8e668d670d84443447987a64d421dcc3b9004211e2222c6b303121112359ce8d031e35c2353c26d26c119ae7358d83032a3b4220ad2a30829195632a8e89030e364a32ac189031e35b230ecf5d031a395a2f8c66b1aa917666cb8e3f03163b3a2bdc00f105508861108841281d11c62f88ade872311c423789a481b7036c00190850721143625e8f808a0f0b7c4ac43ef927a0b844b7430b8ae615dc49c41d387de10f203bc30b03a501d603b80750f21098e1318a9489fb036c91d446b89fa11c42358a7489fb29b42378a648993186430b861b1571114610c82e32155112e170893c87c70f8c4d944498b021db2221c2df15d110d631d8b1c855b165c817408f855a023a214c069293d0ebe29783ae87fb36040cb8e30865f155c2af85d683bb3a346fe81771a5905562d6840103ba1df207cc15524c603e2071c40f01c5090e12191450bad0cb67568d4702ee385a189cdfb1d1605dc695430b85be0ff2155c5ad0e9d0a9e69d8e0902ee3a7a12bc5a904ad09ee2c6939684cb03f4105880d0599095e1b3853884a70b7c9408fab23f908fe06a850c846306540cb8e1e845f16bca334221844206340c58d94844338f40c78d5e82171624085404f801e013c0f6c4a9197d07769a883d8836b42749a441b3808a012c183404f801e12a4225804f090e12140d9845305f6210c0228d31023106ce027844b0952121c24282fb1086011c02284488363109489541718b5a10a209dc047008a1b4a085d2630bad023e155806c809f190c007804f011e112c83390e308a60bc425286b8817f15e4803408f809e45247f3800f0c86112c2d5906721c6162422982f10bae19748a284a9117101ce0838872809f02fc085844b00e6023c29482cf009e11a428f865f03ae003c16784af10b63d0c782828f1576436c4ef40bf8216023c2428643089601cc2949405001e12bc16785f902de121c326801308d214c428f865f03ae376442d8f351e863c140fb8139051e110c05f870f110e079c37c80b9045d042e2258073011e14a400784af059e17e4243865d03ae042c5d08a1f158226c45f1809103923434a5b9215272649a408c408f8896013c039808f027606ca047c08f00e6013c225813b890e1214301865f0a5214c43be85890bf2003c234813b0bae220c9cd8c1301ae1e2444782fc82770f84207823e817f3d0c79a8f1b0d660a9c020870b0e221b740f681b1044a16846a2831324d2) (ReplayFast.packedGroup 6 0x1dda02ec0011ee60172043c82f23361b4a02ec001010e22bc41740018002181c02e80770aca0b3417880b7984631f40ba8c66800302dc97580b70ebe017403b800105ca00ec1729207048616dc1e583d10d1e17fc1668801018b520408040018ebe017443a805d0ebe488472886af00ee0b4416c82e305da0bbc12188b505320ed41e583d103ee03240f381a31c66000476c40b780ee0c5c8c9805d05e2082c0e782f905f602dc42d8369018a0864166828722ee23344678177118a1c0c73740c585f2017403b885b23260bc410581cf05f60dc482c80c522ee03f414391f2818b094446688cf01a248441e583d102ee031476b83b51c463a9c0008e9a81fb484c22d8459255a14ea05dc3a10cf502162b68611010902de05d85ab00ba01dc33382d1253a0b942f785ff0bfa191c322920704160b342ac856b043e02dc0fc905923260bec90981bb03da03f4883853900a6060c257823083f301dc33380bb00ba481c172929d0bfe0b342ac821f016e0c5c3af803a816f02dc2cd8409015d079e5988651166619bc3de8f8923fa2cd205dc05d00ee079c05d905923260bec0fc825101a23b5c25f805d00ee0f2c1e88429059a17fc3048463097907b60a58113220e0a1c0f641f990aa051421494b1024507b621482cc817701dc16884a90175079e03b82d105e20bbc05d84bf0efa12aa05dc05d04550226044816880bb017403b82d103d902a69658c78810f0b1403b407d81be3fc202ec07705a212a41cd82fb00ee0b1402e934507a64a94164825503f20ed40688ed70b3e1ad49b482f91e863df41b88d451caa3ddc7b780c70001017602e839b2326416403b82c506ee0e6c17c82fb23264164a598077058a3d6c7a188d51efa01f40a092b51c2a351479a8dad1eee00b405d81f7046e0d4c83b80a90df61d6c1da83e9010e07ea03ec8550da1017603b82c505920b44333805d00fa12aa02ec39b05f6464c82c8077058a08ec94e85ab2146191c90981bb24924da49a381e700ba21ac2358e4f1ea6065c6d2423b87360bec8c9905900ee0b14164823b008a4da406886b50b3e4a949a2808107a606ec76b82550a2615341eb84bc84770e6c17d8077058a08ec41086d087374b9418b438f87360e3c3ac431780ee0b4435d42ab8b9617449ae429d9da237fc0b98e8e848702dca5680b483a7045c14041bba4b2175a06ec45b256d021e21f84c080fb4d640dd407780ee0bec03e40138026013203ec0dd02d60a0406e808700ee3fd49d5802100fe0b5c331858f00fa074c7238c8b0e8616e42db84b9258248a20e9c077010e074c16b80dd00fa4eac2c78ff5003e19dc1d19397214614ca03ec16b097e1f849d582d70cc6163c7fa807d1ff2007c33b83a3272e14ca06ec077048603746124243911a1d140e982d70cf21d7c14e866300ee021c0b582430f961ea42dc826b0bf612ec315803a853b22340b5822b097a12fc0e982d700ee05ac33c84a70ebe48843318375105622e423c803a8487004408b41d385de01da043c07705f6021a0ddc4bb26aa12fa043c16b010e0a0403b82ef05f609cc050858924d2026c0dd82d70cc64c2c2fd8c8b21c611dc25f857b025e4b3a043c07705ae161c33182ef04e630943af826d010e438c2fd859b03a5085ea0683750f7205520e9c16b0075021e03b82d70b0e198c1778273184a1d7c136816b097a48842bd88b90b3600ea03bc1d300ee021c0b591830501074e9668076837716ac2d684be80ef021c0b581bb053a090c03b828105e2428c18b4077810e06ec14e8243042e037c06882f1097a12fc0b586bf083e0c5c19d808d10ce074c03b4217810e0a7410b4243853a06ec043816b05ae161c20484bb097e1ea49aa85ab04860bc43a380e3094d0a760dd8061022d08ee06f832f01a2018c03284bf097a1024a4a85851a0d06ee155829d232641641d882ab0b5606ec14e88210476021c0b582d705e21d3c20f946507960e9a0ddc1bb053a41648c982ab07630bc41bbd0a30a7506ee14e82ab05e206ea155c23b010e0a7441082ab06ee05ac253879886ef021c25f9059232605ac1788377079609421bbc2d70b1e198c29b84bd097e0e5c30883db069f412c29d42ab897e0a7416b882105560f2c1788396853b08ec04382168477021c0b58c25045605ac0438c2505ae0bf411d82e70d120a742538663184a1d7c2c78115022e009400e8069015e21f49ef86290cee0c941d88376853b309417e823b05ce1a2c16b8663010e05ac3a7834f28ca0f042538c8b24ba0a7408a434f8ebe1df491084bb069e08aa11dc3c5097a1d7c11d84bf2442208c08b806900ce14ea1e2c4bd0ebe08ec25f82d72442161c155877d078a118c2f791248e8b05ac115421782d60a02043c2172902085c17682d7111a021c332809b0142163c46e87450d1d237617c866502d6156c3f082d724d205ac33b86f9828e00ea10bd269042e035c1788821072f05ac128421785ae2234043866502d60bf434582170142027c001874f11764c2c33c87e0842f22340b587e105ae021c2c782fd0d120b9c345866508ee19dc1cb874f0df222ec030926902d6085c30592fb0d5d1be6a2b86f883774d54a53408782d6021c06b882124d20bc41284087897e0b5c46e888d02d6021c25387e0810f223425e84bf02d61f8416b92690cee11dc1d182d7011a)) (q (ReplayFast.packedGroup 6 0x155438f805d11620b5417b82ef00621af404e40d989464eac02e40a985f6017202cc0590a6e12b202cc00700b2017406c936500d23d2a02cc0070ab613cc2a984f501524d8c02c40a98aca181c02e88b105ee0a6c088405d800e156c279855309ea01662eb8532807b138476d4007807a0d9c65f804f000e054c36d403d9a7a001a018ccaf09e6253c4a683151291001e65f8007009e00c40a7810f0079013e240804e807b0d9c2474031800e00c400790bc8063001c0938367015200f40188caf061e158c2a99363075a01640078caf061e158c2a99363075a12aa02cc8ad000e017465784f3091601644214031800e049c01880a98ab613cc2a984f51162080c2eb88a4807b01740938007015213d427b810f009e0d6401e80f882230b5c17782cc81f332bc63e8cb9190e311c6338ca503ea0f7428240a9824e001c018c3670ab6154c2eb80a901f24b1c08881271152001c02e84f509ee131424084cf06b23224657803118f6328c62181390691049e32f8006821f001c084c4cf198500f601e81e319110276303829b013a31aa003ccbf001e001c25440f9983e31d40668c6c800f240c00382b107c20174279855309ea0d947dc82091faa43e420588590ffa390c3fa87ed0fd618f4199836b046901663fd87f3062a1faa003c5f30bf6198408784c5000e156c279855309ea03e408493630bae01647ea40f98c9a131463e8caf18aa32ea054c0f9123e07cc641403d808600f46164007995e32ec1a8805d0c9a32bc65d8cb9188e001c611409d995e0c3c639407b977e2fa42238bd280b30d6c1a3805d0c9a32bc1878cbb160a32cc623805918a1017602e80a900f6013c90f405d80ba02a40a7809d06c6049a04eccc3015201ec02780a9013a053c1b3807b091d049e03d8111809e123a04ec0a900f617ec2ad809d0e3e013c8bd86c6813b02a4968865f00f618140888453118e1de404e84a9106d0446054807b097649a4097409d81520d9c2ad855325de483401b85d7117648ec04e801d024e21f2054c9030152043e15492cc815317ec2f9866100ba02a4032805101be217a054c07b0bf617cc0a8866080bb043c054805d0ed9043e007807b095103e648f8c8e80f7330c088807b01f2133c0dd874c81f317ec2f9866101f205340df91b3021d03e62fd85f300f60444657830f0c0a154c054871f09a203e444b407b80f6133c65f407b80f606fe2b281bf0c0e17cc2fd866105da0b3203dc11103a201ec978855b0aa64d8c2eb88bb191906fe2f98cbf0bf6133c33082f7197e13440df855b0aa6175c0f088bb269a02820f0ccbf0bf6133c8d982d683a317ec2ad84f309ea17cc276866106ca3ee427e94a51fa906fe088816b0e9a133c38f85f30bf619848d992cc837702a42fd85f31f9a4c34330411189ae34f206ec01700a6044205bc02b19f902d605a9457016a154c00080b701ba052c17d855b220e175a06ec60705f2037205bc0b728ae02d206ecc4d053502de05a85fb016e438c00082cf01ba3ee460892cf08e232aa06ec0b5016e156c2a982fd17f2175a05bc001016a181c2a9855b05de175c43f87db06ca019c05b8143092e0d5a05bc4bb016a154c2ad82ef0efa45eca1780b6816b07b405a855d0ace1994178883b18d232b40c98c53104215d425f80d101be11641ec40b583da000417882fb05f2090c06e80d120b2464c4108ed7184a07bc0dd80b5096e1ea490840b581a2464c82c81bf016a14ec8259267010650ca05ac34f016906fe0688c251dae20848c98045000207840df81df097e208c0568852837707440dd92110f7e41b20ddc3d3209606ea0e8c1e1082e06fc28a81df0b0a10ec0e887a481bb00040f68243000a037414c41e1a4860a0c0f04299800207b417882cf072d03760a280dc848707b417d82f1097a428c1219059232607bc12a853a848707b41788001059e0b5412142558b5606ea121d21311b502162d5858904764484042423b879e16b41e593510bad07ee7a884c71ead07b600082d5095207ec11d81ed028649a435741fb847608aa0f6c1fb24d2000416782990cca090c0b5825505de4eac7fa881703da00742dc8011024600ea12ac001059e05ac0fd82990cca49a400282550df20bf212ac001048607ec14c866504aa0b54345926109550a660fd800105aa0a649b18706853307ec9348001059e0a64176816b011a0a7214cc2fd03f6095400082cf05aa090c0b584ab112a498423e84be84bb09a412e41fb83f6506a12ac00105aa12a42b0856904aa036c84293110e8220aa12ac25503f707ec000425584560004a0d85610ad21564167847284871f8411dd4e1000107ee16a84a883f3007409541ef879608fa07ec0ed283501de69f884d1d450176657830f27264e94407400180ee0b4402e800124d21594303807703de0b3425480fc83df0b149b18f730306323202ec05d05a201da0f3c6f503dd0236335818f031235ca02ec4a900ee0234172805d0002199c90381e703da07e47fa82fb0022007408987e083f301dc000808d05ca017493481f901ae20843c641f985fa520404d801d261e1f820f6c5ab0b12036c3a185d683cf485405093ab0307520417e40c98bfe21e2046c0770cce000402e92690ae212fc1e480c9097a02340809059232614ea080c88d0fc103f617887e10ebe1aba064c5890b5a) (ReplayFast.packedGroup 6 0xd5e003944e86a3001c4594135800e04d21a7c0070c550d2600393f8866b001c936411f800e047a0a3c007028d0c86003859a8423001c1084319800e1842184c007104908fe003823e8603001c41a416f800e05ba16ec0070e850ab600394b6853b001c42e427f800e417a122c00726d508f6003935883eb001c93541e1800e49ba0ecc0070f3d06fe0038ffc8307001c2b64179800e182a062c085095a1344062839d1dce0c146a381751d5a058e16792e4818b05748df4085810a25b40628085095a13ac25a84b302f2257c8bc86ef12ba401c2b9816328fe25a20bcc4eb096612d417290a3273a05e44ae8321061105e60bc893d0c7e060a0b1c93d0b4e058c053832b037e19140ec41bf837e25820ecc5b12146145c16c81d9047a084c4ac41bf8666259a062c08512da031404281bf12be13ac21281e1208a50a44bf41e18c3207d425881e083eb26044e689b908da45a20f0c9a32206410c3e38fb1127506fe0628085095a13ac0df842512de0784294947f0a3e07d48dc84b108960914a1385e50c7222fc571424592e625044cd8301129507d62fc815483c310940f091b9096207d44be895305be059436c41f58ae63efca14897283c310948c5942912ed06fe4d98975037e26b42fc852928fe26a44a1857905ba07d48e28154837f05942ca40c5810a25b4256808512be10942758667037e0314a3f81550962085c88190430faa24f44b7825d23c105560038589098607841ba93590b5a1df40aa8519102e0d5419e40c5884a028c2b99007042e12c40624217934241144d141bf895a02144af84eb0cce06fca3f851f127a0fbc0f084b1063216944ae89290b021b520f0c0070b12130c10b85ad102e1df20dfc08512be028c2b984eb018a12c4803895c834b401c4d140c592de462c4b04085834a12b427581bf03c2021425a815d06921da484e8765213612cc2628b272696031417390a30f2a2d12062ca530fba2ba2042c007096a05742598665098a0b94851939d03064d2c52980a7048a021416780c51ae509160518b27169e2c643978b4483c313ac25a815d06921da484e84b3236a3f9c0f08a5315d2430c8eb41e19fce05741a487650e760b948518b0b14a651ec5938333168906fe0d284eb096a057425681bf03c20a74a3f824525861da4821909d0f8e0ab43ee827f13a10ab63c88614848b091456c8afd0ede279a14ec4b502ba0a7496190430f8e49fc051429d81462c2456c85730c1e0cd2122ca4305b62b620f0c4eb096a0b949ce81e103070b949038245059e060a0f0c4b305ca12d40ae82cf018a39ac7478783024a02320dfc1a509d612d48da84b305ae3f9c0ae82e503c206fc1408e8f05374bdc04641bf9fb2457c36941a5853a05740d282ad053612b427584b10692410c3ea91dd169e517c35680a328fe298a0d2c29b034a4714156829d02ba0d248ef8ae902ba0d2482187d521162c2c82b82d9037e4e7458c8a93168a149c0e789f70a361c5459e4349a586473c5df42ad855a0a740f78347962e51a44fa42ad853a0a6c0d291c502ba16540518529055a473ca34904313de1f1c2bc867313b10ab62648afd02ba4b0c82187c71f6227a2151c16b1cd506c632781b0853b2d4c14d84eb09620a7415182a9a8d227e2151c15d05462f0496190430f8e3ec4510429d853647140d2815d053a14a415491cf20861f1c88591ab15990a760ae829d0c32473c82187c724ee46ac568429d97da15cc14e42a9853a15e45f2429d82ba2f0456192c3201619ca14dc4ad05360a7415482ad02ba0d1c5e98bfb17ee473c319947f2086513453b434782ba18ec87a90430faa4784051947f14a50ab62cb815d055a2f4c5fd83178c665092154c29902ba07bc5a4947f062e51a451282a913a90c5e5368bd105530b8441c429d96a60a8c14e90430f8e3ec44fc42a38c1e18645f7429b800e12b427584c3053616242fc877d0b5a147c40b8216853b05748e790f517a90a6e256829b053a2d4c393815d0886209c593429d89d6130c16780a316a62c9c003859706ea057487a88270eca0b8486e8a9314a620944fb858d23ce2cf214dc0a305360a64594429b884e0a640ae849b1636410c3e38674853315cc2cb815d1fc108263de815d04110a0e2ca91b112a50976319896a846b001c2d685590ad608d2122c2e5214616e410c825d2031090e0af849e84770244399423584760f6210ec1110599060e809818322e1082682e90f484074e4c08741f5929a4dec4a141f38e3a41344ce41ef8c66183c7cd938c827b11b49df80ff027907b67ec86d283c743645f98795181506fe0a181be818b3f6436980c522e1078695881be83a3508c24c41bf8da61fa443a41bb8b2e15cc93c41b38be237520bcd0491279054e7c1800701a609120a6cba3178240b4510413996d60f945b0412f825e111473481951b0104be2228ece824f05e469641118bee1e02087d20d001204a4970812a811b0b640464109911e220a07cc5a5105103660d986848153212c2084031826600c204ec6330ee101768118e4d20dd0166262883c806307c41514007997e330c02c80071f72304401880b505f64b3c3914059806213e4279821d000e13d4299855b0aa602d42eb8477118224a2018c03109a2330a018c10901520164018805d000e0b5408b8069179900c602c80d90946)))) (q (q (q (ReplayFast.packedGroup 6 0xc5e4a38279107d0c1649e82eb056a05ac0b28c65060a25748a4804d07223a9a182cfc7039615dc49842eb801e084c16a89af07162552154d0430d421d5487a84cb030a41d2141c15f1d5509de32191b3090e0c7a11dcdd51aaa061c6e4421788fe120c42142158c1e44d2108c0230352120c23f884308d206ec33484ad28fe1df4a5285a90422183c04e86530f621a743374211842210945a883470a4a17b4a13821684230d1c4d7420382d63ab40fec165192107ce0a4932683c3133c01141d182d61cc20d4c1bb004606a40e884cf0fa21eec0f08277059e32f41598275118507868cf81e10e7a170c10a81591f9a49a41678305050507868cf85c3042a3f34934830512dd077e0fe93a283a3008c26781e08353008c0dd81df0f7607443e884cf0351078e99488c283c305ac8cf85c283bf06ec01181e1099e077c3e881a9a33e06a20efd47f197a077a0f0c023099e19f40f088bd05d63d720f0c66928fe12b20d4c1a90b85074613682cf05c621820ddc1bb03a2008c240804d12de0aa458d41bb804612048cf81d1099e06ec2e141df96362bec594861922a107460a680a2838b0134051414d8a3e05320d8d1fb06a1053601184cf26f2122c244848109b617e4421832f0a52197432f865b05fa084416c8335029a230c16782c103c244c43c494d90362042c91c800883631124264866d0f7a3e240e281b11635071622484c90cda1ef47c487c5213606c41f18afb03c61a7a0d8c2030b3207ca0a6c023099e122424588430cbe0bf49bc814d28fe0baa0a6c6690959036621681df01b1051e31c942715d900d62bf8147006a16940a68bbb0daa28620a6c5a506da13c482687cf0d2a27a201acbeb17ca2b0c01a8a20828f29c45348a39209a1f3c34e8fb313a504f60a38660804701bc251813d12b601bc01181d1047604f6037802303a204f42518ad7029a128c16a8a81038a27920a6c4a305aa06c4504413d80de008c0e8810f029a043c18b816b279a1d8c3a4815f0b0e16aca4b84a30cc60b54007834906fe04f4543833713d50dfe548833713e90c5ea4b82d5001e2c5c587815f084e1cd431b877f1509053656d815d27621d8c3a487650e6e525c25182d5001e053440c8316866f024410783fa821f128c087895b021e08ee4af895928121d8c3b4909d05aa003c212896b0c26251c13c91d923ae259c19b893c821f128c11d810f05aa06c456b8a81038b083c0ae941306e506c60ae8b571552083c1b9871b208643d49618b9b22922e5a087c23b09460b540b581c503621b94107824302ba02442c1810f06fe0dcc542437f86da1c6438d873720860e2496185c11779043e25a9149021e33e20e2c15d0122160c1b68adb084a4ec43b2873707120f8427584b511a62a8c0e28a98847708ec25189e4862f28144ed885713fd08ee16a815d13d210949d889e304761f2c31887a713b108ee0ae93b1001e1da484e87630e021d2421289d9020e18843d387f106e610e432785348363222c051402380de008c0e881b109460b544ac81650476510c0b28985129a24c41b691a528a108ee4ca89b312ae24ec13c949883630c5c1bf815d239e1da484e84a303621d8456b41b182ba473c3b4909d0362041c3b0881313c506c63b2873702ba06c40a6c36d001e0b544ed80911ec608ec0a68aa086ff128c0ae837f16ae28247de871b2086478c24e85e30a8a3f221bfc15d06da127482187d50ed242743b287370b0e003c3b089fd16ea02442c18633071247841f0906d14ad0c5e58d84a3062e2d84507820f084a0b540078ad3155e2ecc083837304f2187c38b91d9175e14645d843179636057425193b10ec61d2421282d5001e2b4c18b81070872204c3b18701140e28bc40687a6862f003c16a93b10eca1cdc1b689e10122160c7b1842f029a2b320e8c2d100dd05362c38629027220b467a843323fd04e675f9387206d008e03784a302721344168816b004605341c78970829b07440a6427d841e0dca011c16b001e19e416a867708ee0a0408b8115004a008c81b93c68273128c09c82d1029a07444b89443130907460e883a123de25f20e8c36d0b2e0744319945f04fa1f3c4ba903d211d07462cb800f12fe26bc16f825d22fd05364ca89b3130250243b4909d05aa255c8f5893a827313ac25182d102720534051800f0b2e0c5c1bf863328be106c0e8437f86fe28343b4909d1f790c5e2cb8b5d062e2d5a0a6c13909d6053405141b182be477a0a6c00f0b2e06c40a6824313e906c6a2f841b1f2905360078b75084a28140e28b67096234545bf413995f62d34275839b02ba0db424e87650ec61cdc3a48701029a184c09c888b05aa278414987f1020e06c209cc425073a2e0450384b1027240320a6cb79029a2884258854f17a90e6e0078b4917de2e544458a2e83a307441cd8427084a12c45cd43a186da41849c5849c873b215c16a8aa6873750941cbc50f172d0dfe8e88b9e84ef0b9413b41a99c6a085209fc5c90b9e3afc0b5837f06d503168cd88c280e303cc82791990d0d01be062808509a21314256838107fe10341ce8ee71efe351c09f80c303521b5c358809500e201bc0588dae871f05947564007800e0e3a1cac00724b50aae00382aa86ef001c9ff436b800e1d62077c00701dd0da6003839486c7001c20a4359800e1b3206dc00701b5) (ReplayFast.packedGroup 6 0x46640f84ec81ef134c0f040f18e321f4c84a40ef8b760b4a073c1fb1da1037676887b51d1d030e0688c24816303bc724405786d60d5a02ac6630b0e0a72025c009028608ea024c36108aa467a018c0b51979006601880191b22011c17686d28063006417c8d908033006406e8d57008e358c018804901ce04cc6c481f1053d006600c80550516012c14580b08063014c00b803105164aec018828b00320154147804b839e3612018c0471ac6012c6cf8daf088236a421f80491b12014c02b80c301e21c3c018864d092a133c6d640f18096367c6d1834b0092011c3ec8d631b5e11046d48d8903e204cc95a87e320ee360c26b887707d60fd41f8886d110a05c443440c3808e358c0258d9f1b5e11046d4843f00a6015c26a848e8163014c00b92bc805b00b476180c31c7202c473d819305e23c9a058cf35016241440b540eb803a4bfa074d24f01cb091c19a40cb879608fa061c0b110420bc479380bd1cf603440ca8d8e817b03cc8bb40b1816200b476140b19e6e134c79a402d805a0674373917b0dd900b679b819d016200b40a18785241e1aa2016c13b1e6603a473d802d098e3cc49b48d8f031e45ec793402d82763ccc072843f08b23cb40a18de9005a02f41a680430262067407586ab268203dca6840bd8196030c05e8f311a3a4b546c740eb81ca115c22d80e91cf602c464e80eb1e42079c1b880f102f2142c165813481ef008c79a40eb81624662074c13b01ca1164796845b087e02c40c381891b1e3c9c8cc81370232061c6c78f33069a010c64e80ff1e6a03a40d384c701d60802074cf33069a3cd407480ff0262327497e80f701d73ca40758f30826f3c840f581e706e206dc0f2824d0a224ab207bc0cb005a3f8a075c3cb09a20d7411f40e5825602c609d8f3302620674012801d01ca03ac07987851cf6061c0c48d8f1e4e04dc05883d307960f447988f2d098e010c07b9297025237a47998c9d00d20184057824d0496079c98387ff1e5103de7998353076a03ac6f480e5004a327421f845b09624bf40fa872b1e522cc41fc8625064d02c60798e7b030e363c0ce80eb0f0a37a407b80f501ca0074012813b1e663274058806500c2035479884c706a604a421f845b25fa3cd47948023064a1964415413b8b7a3cda09bc0b9019602c41e58f30826304c409b8e390233050c6f440a98d4a3582052c5b32096060c0ff81bc814306b40d5806c811f17542764037858a046201ac00f006a006c57c801b095a120401b81e30902006c256813b006a14a40478b9d130a442c8058396811f00dc240852f0c86104c047801b014212b40d884d90a62216409d8223006a147c212813f01520abc16c80a50286051c3a3898c8447006ca4b80350a522ebc0078bb50af22e8c24084ad0276401c5cc4035801e006c2568223090204ec294852f065200dc28f8531292e212c8e28085027e000c209885901520abc16c82e3014a050c3a393fb006a26c2111d1c505ad078e42584ec8363120409d852f0a62147c41884e710aa446a09dc405290d029644981571cfe0cfa01bc01b10d2120400d94970a5206c402386430096118c210851f006e0b6439c8765208643743ea904d11e602944854037827612041a380470096224c26980368363236447f87e5123100de022804705ea34c4118401b8362006c20585f9006e190c32d81550446130c27541558b1216b416e877c806f00dc205934d010a055400d840b0a3e17e406b81e309a612c419b939b0dfe0da219bc5291fe60ebc3c481450ef1078e0aa8037068e212a0aac0370816078c0d885f902aa13ac111c01b0356035c29785311825078e2c4840b0a3e00dc27187931012102c01b84e30362130a01bc01b0a6214bc24586990cba17e41b084810362088c99a80370efa130c00481e302d5088e0d8801b0a6214bc24586990902102c37084c310da012c390414d808e1aba00dd34d029a088c4258529269a102c0a6822300364cb417d810a8447102c04241b18c7e16ac87182ef2949053629488110a3e17e423484810cb6197426e816f099e419c111814d036216620a6d34d0a52147c4b6814d066e1fd43fe87ed100e17ac382433790061fd43fe87fb0fe61fb430b8336810b021427642b99566057415c42f385e638142198da687172b8c5b6844716c50e26559900715850e1e252811886ff0004756436183ea431a1a8c6610c1a0e7a1a4c02309cd01be26984cf00dd0d1e0239126866b0d4431f864309790c5e02691b484ff114483683cd04fd0c1601184e485d7083c1c542678f0e128c20594a50c5220449cd85a9265a0d84010853900c6026a0e1c5870cc61e1c25194a50c520b74408410f90b2210c2eb40c1866a0304087804d12d1043e0e1889104ce1eb419a82d1021e0b5472390a305b20c5a0e1c2eb076a03040e1826685d70cd44b4889101820d1c44882670c8a1f2c175893c8183099c32287cb127a428c16c87ad066a0b448a484b3060a25f44b9897907d203044954305866a25a413386450f961eb4259800f060a1c8a133c26712cd0d1e02682d112ba25841a38963096a05ac1c7434788de45a219bc4f10c7a108c3ca410f89a6043a19ac2671122259c85182d905aa146418bc965128e309c494426785a22564007896b09e20b5431a895f128e09e418b838712ba1d8c8a4826712c1)) (q (ReplayFast.packedGroup 6 0x4144b1825101a230940d781511dae04b40ee80cb080e050401f816119b6347c694835305f6344c0fb80cd0de5058601f802b02ee031c6fc8deb05f60d4c89d8de2828336d40bb8ce680ef01dc934919320b20bfc0a2825080ef49a40a0812f007601dc0948889025505060a1837b00750416333816080ef258c03b803b08a6195405c80b5020a003c0a08189031e35246b78b11095e10cc1d18d6a8283003c01d84530caa1b8c58884330d7212bc1d18e63032a35e2082c0771da2258c0828173030e3542082c96300ee1b0c05a80b90076114c32a845b1b86317c08286230279041658884af08660e8c74240b980ee02e206bca4905c22cd205cc28112c501de4b1919320b220ac326800f009e0be417d825108b2208442a80d701720c4c1d2868d0f5e01dc4228d21090a08dc0ca83b703ee05043848cf6817310fc4b184af0702227c58880b9020a05046e08d4f032a37aa05cc0b902f20fb473881951ce6235c73a41798172107c0bc86cb02f611ec1a68e95032a36720bdc0b90eae1ac40bd8e7d265e37b20bdc75d0e2207dc152417986a6218c1fc875b07064ad442d81f70e4905860cc8c5e801b0034415414da5ee0a02006c00d0c8e0534007929d12c606645888161170a51a45004161a39e1da484e87dc801b003c4b1815d029a258c0bc8b11095210948a48bc9258600343b183e1180e1d24a6382cf251e2b240b0939a82f32cbc6498b10829b29247f3882a82171fdc01640bf8b1a0692054c96112d6183c33789630f861dac307817a813b072427f405185b60dbc0b281cb0bce176c2f085e92779009626f8022802f13ec0da81e3002e25bc0ae8051004a021600091be804b13ec0da81e3002e25bc0ae8051010a00940e185cb04cd02169ca80f7100900960da81e3081607d44b7801702ba05ac0128dc701ee3722028c16b0036003c25485f903223aa200bc01705a2273c4ab8fe91275009658d8107103a02fc559401783d60b440f18b1b036a13ec0f3805105f6102c16881f5035a021400b806f28fe199c1619211037e16240d5809d0c5e042c0eb814d06aa4cb43c480251d7e45dc22f864b02f20a9c66882b9076e02a416081971e9106fe33382c30b124c941d18f730042007c0ea82fb11560bcc17c82b8802f06b420586671022005c992836900424cb49cd40858816199c26e8811002e4c941c9836880a3078c0da82d103d6079ca3f840b09f618bc58d8667084a1c34277808508d201440de806f146229f440e82c30afa083421c8bcf1fa21d2a028c40b0cce1624402881128d6130c0df81b700a2095c1d48063244e4cb20fad22125d602120f3c1e3036a13ec254800103cd07ae168866703c606d427d801b032212a40f3d39503ce4bac972888d0ecd079e58d8e1328de20742bc838883c7079c16881e315d5079e0f389f91fd22d4a0f3c1e3154e2b444ab8b1b23a2410c3e3867505a22b520f1cb1b03c6255c175893a83c70ad40b58165163606d40f181eb020e3be443981e7145507ae0f18b1b056a05ac0b281b503ce2b2c0d180591081079e2518eaa83c70ad416b41e1a75e42941b941b595f62c6c0da850113f1073e258800b252106d655787e5158506961ba83088323028425f416fa4424bac0114115a8a20b7c0da410f8c8e419c16a800080d3050c0b78117022a118c0349146814b473c24e836d15dd027629085a90322018c087404792be12042348047013a02940e781d9139a27244e785730e7e271400581a483b312cc23241cf814a525c4b740a5814a02744b640a592be471c04e895f0902272c12e8f98813b0b44023c047251612044b7800b12ba257c12e9440801712c4005404792be120c23f8469014a525c02381cf03b225bc04e842503c210144ae8507284d07862d7906d0e9e15bc10a896c83b324f40e780a5090611fc023949712be25bc31985a528963f248f089710f9e1df481e910312e5029605281cf890225aa052c96912ce257c0e789590c2611a427886350ca61ec40ec82df014907664b680c105aa11844ab41cf90a2259a005c33b001503562b0855901aa07620aac2cd05f610a2098c60f0a81028611e840102aa04c419e4015802a028202ac01500a906f600a82108377005413b41b7802a085a087c015021d06a600a81a8836300540dd405f802a017a0cdc01504f5064600a85b4830700541324093802a024a0b8c0151095053600a8fec829300541144137802a0c7a09ac01510b101b600a885280a700544244051802a211a023c0151085011600a837c805300540144019802a01b200bd08524bd0056698805300a200540d78134802b04dc00c84d3002e0054022804702d21e3200cc015002e05a400c414789ae13747c0413f8b56060a09dcf7f0c4e3dc200cc045008e006472b81911d5904de6988135808a0532052c633251a4afa005c6490b66412c9f581ff06ce002c2418135080601b487f83d501a60cba005c0a5290a05249b685b3209607fc05294850292197409b800b1142012209bc3d50ace0ab2052c0a5009e4db2052c44d0bea16cc05283d52382155c09b40a5a1a217d4052819b0b9e04de8929020814b180482585b3278e1f7c1ba858d07be060c12480a4826b0d9c82581ff0c9216cc9f5848122da120c8f4840300da0f5418384190aae02ac3fc92430bea1422098c3550469) (ReplayFast.packedGroup 6 0x3c02c82d50b1618a472384a7152203dc0b7811b023a26440878aee823b083c00782d5152209e408e86eb135d047610786290b16003c1b982430dca1c642c9825f06220f842e0874f1691046e02c82d51c8e129c0b780f7001e2a44314858b143a24dc087c15f027203ce0838dc880b3003c4fa800f12d6083c02c8425001e0b545488ef903c22eb202cc00f135e2f849c88a1d05aa047454840578b5e015a028c10f167a014459c8103167e03cc59589650346003c59d815d00b22c4a081c965021e2cf40868b1f00a22ce40078102821f043c570814113dd043e08d8b3f12ca4e3482187c7021d046e0868b1f00a2058459c410d823e2cf4086811b167e259431d81271676183c78e8f66824f014459c811f167a046c59f863b13de12442ce851f166d046e0288b3900a6046a08fc00f02372cec09a810d9656014459c80f3167e16ac0868b3d0b0e2c4c08d937920ce1eb43498b3b0c622cdc236829716060bbc87c411b80a22ce40798b3f021a2cf458980f7096a50ac82082d51606183459d8a8b06de11b43cb8964821b014459c80f3167e04340298b3a821b183c0288b3901e62cfc086915115e904360288b390b560434a52410b85521f1a028c10b1656046c59f8051009a4524581836f07d220cc4b2405182362cfc08f82e705ca292c5708051001e46d4093405182362cfc0858b2b167601445819149163e04d6237842722ca2592093cb3d086e50d45454051823e042c59583e902362cfc1728ae105ce292c1b780511066030421b411f82362cfc2df90a30a66042c595811b167e003c9c48b3d086e16dc58183e912ca068c338410b82362cfc08f82e705de042c525411f82362cfc21590a303722c7c59b84471605046e08f811b09422b8208fc96505aa0a6459e411b82360b4459e411b92ca2a2c93a87bd20ba4e32087d22313dd03ce0798b3b021e003c59e410f81e62cec01a8b1f00362bd4213873920861f1c3b4909d12ca046c54582cf15c23ef44f740f38c6603cc59e8f99162503ce2c380f3160643e4086c02112c903ce58986330b4650944b2400b89620cec005869708be499418240dd811a037204dc3b302e5022617d802c80af086c08f824504b1015603181de8087395477287ab031a312c7ad402180860bec02b82ef024e02d40db80550042053c95892410075015602a86a728ed0086010805505f6506a010c27300aa015c453936305f61e8413990852756026c1bc85890112015402b8021008602d426a81b707524bcc28c87931012130a044c665027d015e13882fb0086049c05a805509da04d42e9840b0006173402b8181021a0b3c087822a80af0bec3a382f71076055c079808900ad060617d8043024e02d402a84ed0816000c972822a824f01547c04083a6c2152a02ac05504da010c0c0936106bd015617d804303020154177812e80ab049c1368273015e3e0c00f801d01060154254412785de0bec01181b70352010c0c0826d1fba06149b191f926c23f342aa8189059e049c40e81b2824f049c0d982e10ea229ba0c4d0b9024d06160f98502830303dc05a417b80860bf20bcc4d71f0101fe2aa8947001e000407b92eb1c8e13643cc9215264a163c010807f265a0ea20bbcf8105a205bc251816b113905d64a3817501ee05bc16881d082eb251c168816b114505ce1c28aee82cf008c2764163859e251a0b0c647253905163e3863708de0aa20a0c20f02ca3f7c0cf82bd2086177c3e38fb0825b011c273406d80da118a080c2d1298902961c082d5014a067408080a5033a15541154101a726040208ec20f04fa1a8c11640a5814a1554048811c82431364000411d9d560b4408e40a58702113c77240538302003c0528ae900a6458456d4053830202940298ad6814b04840298165025a47c438d9043014904b67f3800f14a50486029910505b23f9c0b280691fbe0c6c52040698afe3262029c0430b5616242eb840f0c7e006c833877d0302003c25d81bb05ad010e43d80528083010c0208f1680a70bec139827100a6180c034410f90760d5a047c3d3011d040ea4b810e81ab03dc25440b98ad2035203ec4d900f9009626d802481431ca4146408f81a60d3a034c2fb04e609c402980690a19014e0298023011d01a617b827104e6066c0dd85f905f604dc03482ab25ca055c090816880d3003c13981bb05ae0bec177827104e6066c2ea85cb0a3e044492786430a5206ec01a85f904da003c166812d020601a440083d1014211641c3406985f64ae403480b905020fbc07341038dba2194254810312c504b68428368824703dca3b40f5824604a421680f5060104760af82908227190c02786608213013c8dc410581a2052c1678113003a0a1c90280ae81d30e0425340cd89ba3b5a059c0cd1da201dc0a180e90166062c0b180ed091a059c0408cca816702cc67340e9819a050c03b864d12c604140748fcd1da200ac0d085d91eaa4c3479c811d021207dc0f88f251e2609049b0411d86a60d347a783c71e91042601f811c81d301dc0a180cd01d203b4841822081d33f3498680e8820b38f49868fcd01d238fa066d2f900ed009e7ce922b0a2a042401383d1067d01de415800f00ee12a47454077819a258c03b828902863b440c2817519cd033603b882b001e03340a19213028a06bc06880b909523d62066d0590c9a))) (q (q (ReplayFast.packedGroup 6 0x4d0a09fc2192241000e001862c8273000c22140bb800602ea03dc00300f504c6001830a824f000c4a2412380062c9a08fc00316d1045e00189ca8217000c5c94107800624e2081c00312d9040600189c681b7000c59940d98006294a06ac003169d03060018c0c814f000c60a40a580060b5a050c0031525026e00189d6810f000c514406f8006164202ec00301a900de01b8220806b451490884ec80374da49a284ec802b000c258806f0246005405e917b268a1b4200ad17b002a2344a0d87e90da5005691c80868017000c03389ed0016006c4f383ff13ca00544f980a513f201744fb401b800627dc05289f9002a1e3c4f9400b800627dc00a89f300161f3c34e80a6801702944fc800b006a27aa005c00b0f9e1a7404d400b800602944fc801b00ce27b44fb801513e615cc7df89e7001627c431c91e113a1006e00189f7014a27e400a89f30ae6019c4f680a113d63efc4f3801b13e218e4a5f809b8006026c4fb40a7a4ee18644f440a1800627dc05087cf0d3a0272050c0a513f200d600a945d13e5006e0e7904b067612c406c40158006019c4f680a513f2006c2d189e7080a16744f8853f13ee147c290852313ea0054319816708d2085200dc01b00ce27b401a947f13c900d601a89eb014a530c4fc4035800602944fc806713da27dc01a89f50c1e18cc050884f13c9028603389ed28fe006e05289f913a2169403389ed05c2028406089e7014e27d400d803513ca27ac3d189e88143000c03389ed13ee05c405040c18006019c4f68405014a27e44fb81bd09d212c44f5882702ba24a2053c0a513f21edc4f440a5925202940ae80c113a2029c3d689f101b627ac87a87650e7653344f382e52631036e03381d913d9029e00180c113a2057403389ed096a01bc25989e7024e27ac05385a71ade0efc9c3832b06664cc44f840c18006029403389ed05d2481c829916b21463afc25a806f13d627c41a2877513cd0296001806713da278c05289d1197a01bca6240a5800650e44fb4067800627dc04e87bd20ba019c4f3850f1251019e052914900cd029600189f913ee02943de809c814b000c4fb905d271a24a2050c9f503de24a2033c00313ee019c4f985731252057489f89e8813f183c31b846f021649da033c9eb00ce000c09889f6813b488c04dd1db13d102160018b4480ff2d4c001c003018101ce8f3805080cf014c4fa405982ca1b143de92770bba177c8ea849a802f1b4c8af8874801f4fec04d4003800619f403340038006003c16a807305a2016400b809f010a02740ba807f02ed02762128633052612643b190430e921f54a2f809d1711021600782d100e605ac577815d010a3ab204ec1070526206c5ad4003801e01cc00b80590c660b44001858720da00843a7859302ba22f434087cf207a3e548e78aee801f0b4406d807280070b4400b80590006028400783ff08162d943db8b72801f016400180a1001e2bbc5ad84050f6e2d52007c025014a01ca001c0a107c20b5404f86c10b2e016404e800313de27f47e9800f062a0ffc4fd409d8b2e0f8454d8aa1001e3f4c1ff8315152d000e04f83e1000618340508597013a2b82050c025023e01ca007c633084a524c3ce879b014240f48818a988007009416a800325ca1d7ca1587870206045c975949d07961aba001c00f09c200943c382d1000604fc039400f813e1e1ca05802527f650ac00782d5013e2c6c0808138827f05ac3a3405786b2451402b933c8273253449889a9135e0afc4d6409f85aa391c0b780f7094618a42c58073027252bc04f832c826b0ce40144127a2be51da08ec143083d046e30e8ee6821f02f48148348820748840b792eb09cd03ce7c084c50952131406040e98952030603982d102d60b54007810280e70b544a3801700b224a4168825312b1005e00b806712dd005e03380f300e6005c007882b010b03dc052407385a20b5400784c502d6019c0fe837e80cf01cc00b8067018101ce16a80170702021406080a501ee01cc07486470f5a003c331867705e2008c23f804908ce1bf2039c2ef0b0e16ac92b807281d3005c04280c1014a0bc40e28022810b005c007842b0182029407b8cbd1fba02140bb8023274e0bf2042c2fb09720044249802280e70bc4011406781d2029200bc2d1002e019c16a811b010a0304007810f10562b6c0398a7e820705741bf40858182003c08186290f0e021208dc0c115ae0b5402c8aef0206391c54089e504f2041c0ad820f10de1cac0b785551b95019e57d801700ce0b4408d84a31c8e049c4e1411b80ce0b5400782d112de02160af808480cf005c1688b8f16c218a43c382d505a226040b581fd00b2003c5c38001034639a446a8b7929a23a9200bc2d1002e21c456b84fb001e0b5403380c10236043e06080db8946531200bc2d1002e030406d810f023a049e251811f82d60a0a08ec0c105aa13ec007811b80021eb4299410f85aa2a04060816d13c9036e06084fb00ce0b545778a811df22792033c0c1004216ac3a7836505aa003c331938500021eb47ee853922f60bc403380db03a503ce1688202802f0b5400b405986820164168800f05aa05740b5810109460dfa02cc00f00b203cc168897e81e70b440878059001e2d7416a800f16ea02940ae816b01ee2a440b780f2821f016400782d1094e25fc0528b5c80b3) (ReplayFast.packedGroup 6 0x1a3c2db85610aa2532c167801105fa01d4166860908c60d6c03240758036457c074803680cb118c7ea8ff327ed015e94b843080870be482c91930f66044a020c89b1c4d00b620284b109d1007e0689177003b007405740138bee0bf4088811301990046008801300060bdc17782fb003e0b3c0168667011e15640208875059a16f40888064808349a49b4896f00ba207c3a08b34805b03a436f401f8006007c05a801100ad007e00f802b805a029200fc2fb05de004c008801f02b60a8c0d18b34803f26040b58875029e0372008c011014a01d400882fb05de0bdc00f817b12b20424051802b02720a5456e402b9da2068c043401f802201d400180b512b100461678011004209b44a3893d01aa4772008c003002202d405185970262040c7b5896a80230b3c009800305ee0bbc17d825f0022251c4b481030b2e15cc00f401180220864326804303463b24015804f249e044416680e51dc900ae260809d07a20f2c3f392691db2010476f8eb91a160d2c06381f100561bcc8028dd702664ac4719404384be036c4f68a890146186c2c08597008610d2043ced100ee02cc9b1901a80eb000c03a864d016a0b7c17782fb04be03c48fe877b0f9e3ea40438597012a03740ac82bb0a86419204accad04be023c2b785c4810f097c17782fb05be3b4404a91fd0f9e1a7465680870bbe026c7d3866d02b215bc06e808f811e054a04dc10104da049a04ac2df01e21bc41098fc1030e08e2043d1fd0f9e3ea431980f926e20adc2a3820f1ed60404136809a80eb000c3b980b705be0bbc17d8ed10ee601d404381a3020d021e03a8773010d01d617d82ef05ee05ec16f80f119523b4479d87730026097c107809501b6068c0d38074812b083c16f80f10dd2514408a9129213a165c3eb80a680eb1dec37482a10e161ac408085970aee171c9cc80750129029e053851b018103563e7869d02c2040a032c0b512dd015e009896e808715cc089860d24ee409c832401f8c3640d4318831d009e0d42009c2ef003e0354009401180220192009c2ef0086191c347801f22923e0c00180130c9a02d417d810d01c2258a021c057003f000c009864d016a0bbc3d4810b2995004e00182ef00261ea4a658fe7164a010c05a801e80270bbc00980d5a6aa034e13982fb013a1a9c05781f910e9004e177800301aa034c05a8b490026038434786470217010c02940e18006199417782fb0aa215842af85b7064203749b180e90e820384405836281a70bbc85182f70216034a086c6d32612037206ac2ef05ee2cc406a810b8026028a06ad0a301a71d4c3128207116e09d205bc0b5022d02b617d81c10d4e152a055c0cd028e013c46a40a98326395a053cb41209a029a04fc3431eb9021697b825080f702b409a406b84d602ac077406985ca006a033c08120a9014e00f8960805f00bc05b402d803e2584029896f005a2564005820f05be040c05185730b2e0a12029c04f236900b61678052803f040c4af918b12de10fc4ac801f005a3f9c18b893d128e0b6c1378102805b007c0338963003600b4173881480cf007c081809f12d5007e081801f127a10fc173801b1fce02a200fc0670146258c00f85ab294a256416d806912b5019e262843f014602a4029c10300a6258408480a480a7019c029896e80cf256403387cf0d3a442c294810c80cf18eca1b406580ca037482786d280cb00449b080d3185221d202bc2fb00220bbc04e812926c221d2026cfb30f8a1dec1f34049800a0122016c01f005900c60a2929c803f0bbc00dc01b00ce1f3485181b90cca09b4032822f024a136402b933d071a1efc00f92b28037019ca6580310f9a03dc2dc9389214610ac0dc816d0146013400d806b024601ec04280d502161cbc08f40d582ca3a9c23680d480d715cc035816f16ea401c5b3416f8ae60e2c899900715fd01ae0b28eaa80cb019c2dc90a30372019403586c90755049603385b92712428c2eb825503fe1efa033c42b0372019c871816d024a457c908887480cf019c051415fa74a506a033c42b009a05bc0dc815f00ce3f64368416d885605b20b7c1b902be10ac07b869102db019c018816a82bf00d4908802282af466ca589198828b0b94018409d83da0372018c09d00860b240a281b9006219148af815705f64e740f48233149a111c5214157808606e404e82c9028a457c32381ec828b010c0dc86450b72055c9ce815e813b010c0dc86470bfe4ecc0ae806781ba484c12840438c7e20ac0b68067008600c431f809d059e05bc4a38145020505be05a8f7e813b25ac06a81a322aa02720b6c0310c7e11bc4b580d504120272021c647233e18fc12d82e5059e1cb476b80e905fa010c43a4145828a3eca0b0cfb323b624c2018c0310c8e27aa0aec13f22be0b32018c6450bfe0b940ae85b904324ecc01881b9270e055c0afc1e50fdd055e031826927cd00c60ae80310c7e055c65e415d8062191c58e82e50c8e06e41678123148e2a1c22e8afe82af02d439140318016055c0af86450c8e488c3e2877b02ba2fd401883e714e505760b0815724461f143bd84c50c8e00c40ae88c907ce29920aec15f0c8e2c8a018c15d098a18fc01841618c7e191c592415f8c7e0b3c26292a100020576323896082af191c091414fa4d21f22066c0cd035a0732066c0cd02f23b5a03cc3b300f2)) (q (ReplayFast.packedGroup 6 0x1c0078013059a464c00193450091000e013801905b208640728007001e0c3c00185a1232616ec01c80510a364e740f2400f859e001482c919305b2000404f801b268a16ec0078055017e0254181400f800a0b3c000801b01763afc0594007859e001400c8007000203cc4154007804e02ac17c82d904320394009924f059a003c003802d26d21b42003c21905b2009c17c8013059a037c9d180ab0032416407280310cce44747ce8043268a0f0c12780ad000e1432021c02705b20864072809e801f009c0558019001e03a407986831621003e013821905b20be400982cd1ee602ac927802d001d00a623a9004804f00640148031097e006401482d90062009c25e403581460ac40634027800a0b3c000939d006a009a015cfd9241100a600c821905b200340ab811a8033000c16c80190052006c01581b1008500ae014801900360b640158067023500ae01480190036011c002802b028640aa014c005002a006416c80570056013c026401985b2051c014939d00be0062014c2cf035a051c0d582d9043203940ce80050006006c0ac938727463afc02f8227013e4d14040824f005203ec63b922b110e073c032916d24ee04ec3e38af10d9e05fc048800a8007012c022800305b2001400a805980a6006a021c2cf04320d2446180430565014e087811a8097011400182d9009601347ec811b009f03dc0708004809b0864018801b059a001493480f709861d1c1e580c902cd012e001821905b2012c022800305b23f6407580f70441011600182d90062009c02680451fb203c2026c04505b2000c0138081009a00c425e800502d203b4074902a809b000c16c8027191a0864031826b019e01269ce8d76808b001416c8003004e004402382cf00060b64013804501d24b94815404580620b3c16c8003004e4e7400080d3006b16ec3218011009e03bc02d806707a201b2013c2190062006c10582cd000a02d406984bd002217dc2ff8609050e16ec0778045061201ec01c926907a231dc0588061014e1d1a001c2f905b24e7410c80e505f602ac01a805f249e004c8c982cd1aee03449d181af004e1de40e38002806b0b649ce804900330b3c00282d9273a086417d80310cce02d409080d301ee06ac0d685bb01de0c6401c86b318ee221c03c851d006a0062024c2cf05f2006ca598881059e22640504047800a49a4465802b806203bc06980dc8047008c03f4021a336046a002c1030056008416789470092001449e85a505c252f402340058042001410c82e3273a097403080b6809300847cc895e808f008480a893080430084015c9590282002a010c03112dd00160158053000a0082015c0590056013402c800504320b8c02380e91f0212fc035804920b206bc76b882102a205244118070809300340ab80cc808f0134171939d00b208643338643008e01d4034805f02ce012443a82cd0bee04f202fc2e3043206ac17d82f9035a044402f82cd18ee4e8a034c01b06924d1405e809e809b24f402c81030212251c026800a80b3023c081859700b20974034867f0f9e1a747d98162811f0164002896e80b301644b789590ee6040a02cc95902061ea402c893c80eb14ac258808f021e006a034cf991261012e166943f007501269b484d901ee45ec36f402589b203dc0af936901ee050c26c87aa80470b8406c401f81ee006a00cc06900ca006200ec2cd0ab2158410c83768037002417880230286006c3e080d51d59006e7ae8003003600240118ead003a007c06a401d803a2562011cead01523d741788008803f007c10c80e4803b0b7c0fe4009998a000c1a4801d025e012c07f80090006467c02480db008d007600e81430b8500769348003004600943a3801d000600940964023803a49a400183050502011a00ed269003a000c27481a90502040a00ec023014a0ee405c807501ea0b8c00e40f5800600942964075a412140a011c02324d21d1c16780528047170c00180490045001e0038074817315842b5813f043202e41ea40f1897a03ae06e85d881cb02f4a58917681c73f3ca5988c281c31b4c93480fd2105037634d83fc81b7029416282f10e61032e06580eb267903567ae81951b5d00fe01f900481a712fc00a84c2819b3b9472a818d1eb501ce039800a816f005c63b80b6800b16fc00240a382f6028a063c137014503060aa80a2817709fc05140b7a0d2028a00bc017014501f62df807c81670c8c05140ad872a028a053c5bf0175026e07180a2812b16fc9ad40938126028a047c5bf0ded021e11e80a280eb16fc93840718b7e1a1a037c529014501a629180a280cb148405140618a3e028a02ac5bf0a7900d62df806e806300c4002401d825204ac030801c800b001402a814505ca00d4034814505ca1a4425d80558146051417282cf00d21a440009149128e040c4b183bb12b9010e1028054806b0ef42a4402786b6009a016c0f701c9001617280048043257c4b08103231625ba00bc011004209b417782fb015a034c07b8047005a00d436f400d80220bf2002c0050c7e006c2a440058c7e532c34785b7000a003417c8016801b006c00891052146010c17e4005a37a114c032863f0d1e16dc88290a30036003407480430e82107407a8005014901968de806508a618fc3478561220a428c03881570439019600d90a3220a010c027939d0c7e) (ReplayFast.packedGroup 5 0xa00040b5800280030004001d477003e000a000c2c50001000e074947680034e740008009000e0bec00182cf1ee622040748225001500260048001018a00340008009059e038c934800500064072006c0eb00ba00da004c011000f001c0018f5a800f03dc0018f5c8003000400f800680030004003d4770009000600282cf00360004333800d002e001c17c919320b2004c00e80c110aa0942003c01b059e00140068001000601dc33380070012028a006c011000a0b3c00d80010006199c006800705f2464c82c9107007a01f404a88550296493c0888399061a060a006c005000601dc167801b0002199c00682f900260b3400e821f04a24c9408e400d801a002691f80e6800f006c00284770512050c065803a8007005400180190536003c01880070006035c01180050346002c2c082cf04c619cc3e386a1002a006400484cd07ea0fcc265846900020b6410586cf0022009414380210c9a002400283f70662009c07f814302fa064c02040278d6e00bc3898097006600fc01486411135009601880070006035c00280150032002c16781a300220b64166821f011a02bc03180990f15006601880030046001c06b800b0b020b3c13180050ce61f1c36781a3002a05640ed817d011603fc00c805d28350066001801505b2006432b811a80330b642a5400f8062000c011800b0b020b3c1318005000e035c33987c70d9e068c008801505b2199c0128159058e0b240ed8f850116003c043815d0136009c00c80ea804f0014003801505b200d405a40258062001c0018005059e005416c8009016a00340108287059a156404984be804300148c49199029a00ea00cd19b001900560108015000e000c01882cf000a000404482630046002c13092750f7a3e2452a908b0032146c5264021802a001c0018031059e0014000806f04c6008c0058fe900a1005600182d900364a9404f80bd0035001e00a800705b20be4010801a802b001c00d800305b20054952809f000e006c16c8003017a005604182fc800f001c00182d9000a03dc00a809d28ee195c070401980e61ca43e1927e801f10f457d4007800a005426981ab00060b640948007254a1b42003c1ab000a005416c812900060214269800504a204143cc400380060bec167821905b2001c0ab802b001a003c0028019002a006a003c00305f60b3c16c8007000a003c00c801b007600540264019800a0bec9b18019004a046200cc2fb00a5003e17d80f700b1001e0088003859e086416c8019004e039400194b301860942001c21905b2009c17c801901ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28499 : (runProg 6 (evenMask 217) (s28499,get4 s28499 0) p28499).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h27 h45 h46 h47 h64 h78 h79 h86 h91 h94 h96 h106 h109 h116 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s28499 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4042 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1008 68),(R Z5108 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2059,Z5841,Z2059,Z2059⟩,⟨(R u121 Z2940 121),(R Z7148 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4354 u27 27) u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1268 121),(R (R Z5315 u27 27) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2274,Z6354,Z2274,Z2274⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7350 u47 47),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z446,Z4598,Z446,Z446⟩,⟨(R u65 Z1689 65),(R (R Z5457 u27 27) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,Z6782,Z2585,Z2585⟩,⟨Z3566,(R Z7554 u47 47),Z3566,Z3566⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4825 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1924,Z5558,Z1924,Z1924⟩,⟨(R u53 Z2762 53),(R Z6943 u47 47),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3783,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4166 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1070 u86 86),(R (R Z5156 u86 86) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2083,(R Z6014 u46 46),Z2083,Z2083⟩,⟨(R u57 Z2956 57),(R Z7185 u47 47),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4382 u106 106),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R (R Z1417 u27 27) u32 32),Z5334,(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),Z6506,(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨Z3337,(R (R Z7387 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z523,Z4729,Z523,Z523⟩,⟨(R Z1760 u106 106),(R (R Z5476 u27 27) u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u116 Z2698 116),(R Z6835 u46 46),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3620,(R (R Z7642 u64 64) u128 128),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z760 15),(R Z4856 u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1967,(R Z5670 u106 106),Z1967,Z1967⟩,⟨(R u53 Z2819 53),(R Z7023 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4257,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1161,(R (R Z5210 u27 27) u91 91),Z1161,Z1161⟩,⟨Z2198,(R Z6154 u46 46),Z2198,Z2198⟩,⟨(R u121 Z3027 121),(R (R Z7264 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4420,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u94 Z1474 94),(R Z5380 u106 106),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R Z2452 u79 79),(R (R (R Z6700 u46 46) u64 64) u128 128),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3420,(R Z7431 u47 47),Z3420,Z3420⟩⟩,⟨⟨(R u4 Z566 4),(R Z4773 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1815,(R (R Z5499 u27 27) u91 91),Z1815,Z1815⟩,⟨(R u53 Z2724 53),(R (R Z6877 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3691,(R Z7724 u47 47),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z854 65),(R Z4892 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2005,(R Z5716 u106 106),Z2005,Z2005⟩,⟨Z2869,Z7057,Z2869,Z2869⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4310,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1186,(R Z5258 u106 106),Z1186,Z1186⟩,⟨Z2238,(R Z6278 u46 46),Z2238,Z2238⟩,⟨(R Z3101 u128 128),Z7298,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z379 68),Z4530,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u15 Z1573 15),(R (R Z5425 u27 27) u91 91),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2498,(R Z6745 u47 47),Z2498,Z2498⟩,⟨Z3495,(R (R Z7482 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R u45 (R u15 Z612 15) 45),(R (R (R Z4804 u27 27) u78 78) u91 91),(R u45 (R u15 Z612 15) 45),(R u45 (R u15 Z612 15) 45)⟩,⟨(R u116 (R u68 Z1860 68) 116),Z5531,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u117 Z2745 117),(R Z6914 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3735,(R Z7805 u47 47),Z3735,Z3735⟩⟩,⟨⟨(R Z964 u91 91),(R Z5087 u86 86),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2030,(R Z5776 u106 106),Z2030,Z2030⟩,⟨(R u57 Z2920 57),Z7095,(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4122 u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R (R Z5128 u86 86) u106 106),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z2066,Z5855,Z2066,Z2066⟩,⟨(R u121 Z2944 121),(R Z7160 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4361 u27 27) u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1282 u91 91),(R (R Z5320 u27 27) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2285,Z6422,Z2285,Z2285⟩,⟨Z3256,Z7365,Z3256,Z3256⟩⟩,⟨⟨Z461,Z4674,Z461,Z461⟩,⟨(R u65 Z1700 65),(R (R Z5461 u27 27) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,(R Z6790 u47 47),Z2611,Z2611⟩,⟨Z3581,(R Z7574 u46 46),Z3581,Z3581⟩⟩,⟨⟨(R u15 Z708 15),(R Z4842 u78 78),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1948 u46 46),Z5573,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2782 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4184 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1098 u30 30),(R Z5176 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 (R u45 Z2100 45) 57),Z6042,(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u121 Z2977 121),Z7191,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z304,Z4396,Z304,Z304⟩,⟨(R u96 Z1433 96),(R Z5353 u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R Z6597 u64 64) u128 128),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3353,(R (R Z7392 u46 46) u47 47),Z3353,Z3353⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R (R (R Z4753 u27 27) u78 78) u86 86) u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1764 u106 106),(R (R Z5480 u27 27) u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u116 Z2703 116),Z6851,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3641,(R (R Z7666 u64 64) u128 128),Z3641,Z3641⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4862 u78 78) u106 106),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1971,Z5692,Z1971,Z1971⟩,⟨(R u117 Z2833 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4270,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1167,(R (R Z5215 u27 27) u91 91),Z1167,Z1167⟩,⟨Z2216,(R (R Z6168 u64 64) u128 128),Z2216,Z2216⟩,⟨(R u121 Z3039 121),(R Z7279 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4478,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u94 Z1481 94),Z5401,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6719,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3451,(R (R Z7443 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨(R u68 Z581 68),(R Z4787 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u4 Z1822 4),(R (R Z5503 u27 27) u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2731 53),Z6885,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3710,(R Z7779 u47 47),Z3710,Z3710⟩⟩,⟨⟨Z882,(R Z4900 u78 78),Z882,Z882⟩,⟨Z2011,Z5736,Z2011,Z2011⟩,⟨(R u116 Z2891 116),(R Z7065 u47 47),(R u116 Z2891 116),(R u116 Z2891 116)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4324 u27 27) u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1213 96),(R Z5272 u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2242,(R (R Z6292 u64 64) u128 128),Z2242,Z2242⟩,⟨Z3158,(R Z7304 u47 47),Z3158,Z3158⟩⟩,⟨⟨(R u1 Z392 1),Z4551,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1594,(R (R Z5429 u27 27) u91 91),Z1594,Z1594⟩,⟨(R Z2504 u128 128),(R Z6760 u46 46),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3531,(R Z7498 u47 47),Z3531,Z3531⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z4809 u27 27) u78 78) u91 91),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1871,Z5540,Z1871,Z1871⟩,⟨(R u117 Z2750 117),Z6923,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3741,(R Z7823 u46 46),Z3741,Z3741⟩⟩,⟨⟨(R Z969 u91 91),(R (R (R (R Z5092 u27 27) u86 86) u91 91) u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2038,(R Z5781 u106 106),Z2038,Z2038⟩,⟨(R u57 Z2927 57),(R (R Z7117 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4002 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4130 u27 27) u86 86) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1036 53),(R (R Z5138 u86 86) u106 106),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2073,Z5865,Z2073,Z2073⟩,⟨(R u57 Z2948 57),(R (R Z7166 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z248,(R (R Z4366 u27 27) u91 91),Z248,Z248⟩,⟨(R Z1310 u30 30),(R (R Z5324 u27 27) u91 91),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2291 u106 106),Z6462,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3260 u128 128),(R Z7373 u46 46),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4682,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1720,(R (R (R Z5466 u27 27) u91 91) u106 106),Z1720,Z1720⟩,⟨(R u116 Z2646 116),(R (R Z6805 u64 64) u128 128),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3586,(R Z7601 u46 46),Z3586,Z3586⟩⟩,⟨⟨(R u15 Z716 15),(R Z4846 u78 78),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1954,Z5583,Z1954,Z1954⟩,⟨(R Z2805 u86 86),(R (R Z6991 u64 64) u128 128),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4194 u27 27) u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1130,(R Z5192 u86 86),Z1130,Z1130⟩,⟨Z2138,(R Z6086 u46 46),Z2138,Z2138⟩,⟨Z2999,(R Z7199 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R Z329 u79 79),Z4408,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u96 Z1439 96),(R Z5363 u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2432,Z6630,Z2432,Z2432⟩,⟨Z3373,Z7400,Z3373,Z3373⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4758 u78 78) u86 86) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1779,(R (R Z5491 u27 27) u91 91),Z1779,Z1779⟩,⟨(R u116 Z2710 116),(R Z6859 u46 46),(R u116 Z2710 116),(R u116 Z2710 116)⟩,⟨Z3651,(R (R Z7677 u64 64) u128 128),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4866 u78 78) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1975,Z5701,Z1975,Z1975⟩,⟨(R u117 Z2843 117),Z7038,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4285,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1175,(R (R Z5219 u27 27) u91 91),Z1175,Z1175⟩,⟨Z2221,(R (R Z6230 u64 64) u128 128),Z2221,Z2221⟩,⟨Z3068,(R (R Z7286 u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨(R u68 Z365 68),Z4501,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5414,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨Z2482,(R Z6728 u47 47),Z2482,Z2482⟩,⟨Z3458,(R (R Z7460 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨(R u68 Z589 68),(R Z4794 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u4 Z1833 4),(R (R Z5507 u27 27) u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),Z6892,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3719,(R (R Z7786 u64 64) u128 128),Z3719,Z3719⟩⟩,⟨⟨(R Z913 u86 86),(R (R (R Z5058 u27 27) u86 86) u91 91),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2021,(R Z5758 u106 106),Z2021,Z2021⟩,⟨(R u116 Z2898 116),Z7073,(R u116 Z2898 116),(R u116 Z2898 116)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4330 u27 27) u91 91) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1226 96),(R Z5276 u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2254,Z6314,Z2254,Z2254⟩,⟨(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64),Z7334,(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64),(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4568 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z5445 u27 27) u91 91),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6770,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3540,(R Z7519 u47 47),Z3540,Z3540⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4814 u78 78),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u53 (R u45 Z1888 45) 53),(R Z5545 u106 106),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u53 Z2754 53),(R Z6929 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3761,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3761,Z3761⟩⟩,⟨⟨(R u4 Z978 4),(R (R (R Z5097 u27 27) u86 86) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2045,(R Z5788 u106 106),Z2045,Z2045⟩,⟨(R u121 Z2931 121),(R Z7124 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R Z4010 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4149 u86 86) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1064 117),(R (R Z5152 u86 86) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2079,Z5966,Z2079,Z2079⟩,⟨(R u57 Z2952 57),Z7173,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z254,Z4374,Z254,Z254⟩,⟨(R u94 Z1326 94),Z5329,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R Z6478 u46 46),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨Z3319,(R Z7380 u47 47),Z3319,Z3319⟩⟩,⟨⟨Z493,Z4692,Z493,Z493⟩,⟨Z1735,(R (R (R Z5471 u27 27) u91 91) u106 106),Z1735,Z1735⟩,⟨(R u116 Z2693 116),(R Z6825 u46 46),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3594,(R (R Z7626 u64 64) u128 128),Z3594,Z3594⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z4852 u78 78),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z1961,Z5662,Z1961,Z1961⟩,⟨(R u53 Z2809 53),(R (R Z7008 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4238,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1146,(R Z5198 u106 106),Z1146,Z1146⟩,⟨(R Z2159 u46 46),Z6110,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3010 57),(R (R Z7237 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z334,Z4414,Z334,Z334⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5376 u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2448 u109 109),(R (R Z6670 u64 64) u128 128),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3413,(R (R Z7422 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4766 u78 78) u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1802,(R (R Z5495 u27 27) u91 91),Z1802,Z1802⟩,⟨(R u116 Z2716 116),(R Z6870 u46 46),(R u116 Z2716 116),(R u116 Z2716 116)⟩,⟨Z3683,(R Z7702 u47 47),Z3683,Z3683⟩⟩,⟨⟨(R u65 Z843 65),(R Z4875 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1998 u47 47),(R Z5711 u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2847 117),(R Z7050 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4298,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1179,Z5226,Z1179,Z1179⟩,⟨Z2233,Z6246,Z2233,Z2233⟩,⟨(R (R Z3078 u52 52) u64 64),Z7293,(R (R Z3078 u52 52) u64 64),(R (R Z3078 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z372 68),Z4512,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1553,(R (R Z5420 u27 27) u91 91),Z1553,Z1553⟩,⟨Z2489,Z6737,Z2489,Z2489⟩,⟨Z3471,(R (R Z7473 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨Z599,(R (R (R Z4799 u27 27) u78 78) u91 91),Z599,Z599⟩,⟨(R u68 Z1853 68),Z5526,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2741 117),Z6901,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3727,(R (R Z7791 u46 46) u47 47),Z3727,Z3727⟩⟩,⟨⟨Z917,(R (R (R Z5073 u27 27) u86 86) u91 91),Z917,Z917⟩,⟨Z2026,(R Z5769 u106 106),Z2026,Z2026⟩,⟨(R u57 Z2914 57),Z7087,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R Z3914 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4346 u27 27) u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1242 57),Z5302,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2266,(R Z6334 u46 46),Z2266,Z2266⟩,⟨(R u94 Z3204 94),(R Z7340 u47 47),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4582 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R (R Z5452 u27 27) u91 91),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6776 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3548,(R Z7542 u46 46),Z3548,Z3548⟩⟩,⟨⟨Z663,(R Z4819 u78 78),Z663,Z663⟩,⟨(R u117 Z1907 117),(R Z5550 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2758 53),Z6938,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3776,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3776,Z3776⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R Z5101 u27 27) u86 86) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2052,Z5813,Z2052,Z2052⟩,⟨(R u121 Z2935 121),Z7140,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4026 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4044 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 (R u68 Z1012 68) 116),(R Z5111 u86 86),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z2061,Z5842,Z2061,Z2061⟩,⟨(R u121 Z2941 121),(R Z7154 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4355 u27 27) u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1270 121),(R (R Z5316 u27 27) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2275,Z6358,Z2275,Z2275⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z7352 u64 64) u128 128),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z452,Z4619,Z452,Z452⟩,⟨(R u65 Z1692 65),(R (R Z5458 u27 27) u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2598 116),Z6784,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3568,(R (R Z7560 u64 64) u128 128),Z3568,Z3568⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4838 u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1931,Z5566,Z1931,Z1931⟩,⟨(R u53 Z2763 53),(R (R Z6945 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4177 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,(R Z5159 u86 86),Z1077,Z1077⟩,⟨(R u57 Z2086 57),(R (R Z6026 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2973 121),(R (R Z7187 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z281,(R Z4384 u106 106),Z281,Z281⟩,⟨(R Z1418 u27 27),Z5336,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2388,(R Z6522 u47 47),Z2388,Z2388⟩,⟨Z3341,(R Z7388 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4730,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1761,(R (R Z5477 u27 27) u91 91),Z1761,Z1761⟩,⟨(R u116 Z2699 116),(R Z6836 u47 47),(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3633,(R Z7656 u46 46),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z762 15),(R Z4858 u78 78),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1968,(R Z5671 u106 106),Z1968,Z1968⟩,⟨(R u53 Z2820 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4258,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1163,(R (R Z5211 u27 27) u91 91),Z1163,Z1163⟩,⟨(R Z2210 u47 47),(R Z6158 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3028 121),(R Z7274 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4470,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u94 Z1475 94),(R Z5381 u106 106),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R Z2453 u79 79) u109 109),(R (R (R Z6706 u47 47) u64 64) u128 128),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3424,(R (R Z7433 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4774 u78 78) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1816,(R (R Z5500 u27 27) u91 91),Z1816,Z1816⟩,⟨(R u53 Z2725 53),(R (R Z6878 u46 46) u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3696,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3696,Z3696⟩⟩,⟨⟨Z859,(R Z4893 u78 78),Z859,Z859⟩,⟨Z2007,Z5719,Z2007,Z2007⟩,⟨(R (R Z2880 u52 52) u64 64),Z7059,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4313 u27 27) u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1195,Z5266,Z1195,Z1195⟩,⟨Z2239,(R Z6281 u47 47),Z2239,Z2239⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7299,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z384,Z4538,Z384,Z384⟩,⟨(R u96 Z1581 96),(R (R Z5426 u27 27) u91 91),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2501 u128 128),(R (R Z6747 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3498,(R (R Z7483 u46 46) u47 47),Z3498,Z3498⟩⟩,⟨⟨(R u45 (R u15 Z614 15) 45),(R (R (R Z4806 u27 27) u78 78) u91 91),(R u45 (R u15 Z614 15) 45),(R u45 (R u15 Z614 15) 45)⟩,⟨(R u68 Z1862 68),(R Z5532 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2747 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3737,(R (R Z7812 u46 46) u47 47),Z3737,Z3737⟩⟩,⟨⟨Z966,(R (R (R Z5088 u27 27) u86 86) u91 91),Z966,Z966⟩,⟨Z2032,(R Z5777 u106 106),Z2032,Z2032⟩,⟨(R u57 Z2921 57),Z7109,(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R (R Z3990 u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4126 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R Z5129 u86 86),Z1023,Z1023⟩,⟨Z2070,Z5856,Z2070,Z2070⟩,⟨(R u121 Z2945 121),(R (R Z7162 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z228,(R (R Z4362 u27 27) u91 91),Z228,Z228⟩,⟨Z1288,(R (R Z5321 u27 27) u91 91),Z1288,Z1288⟩,⟨Z2287,(R (R Z6446 u64 64) u128 128),Z2287,Z2287⟩,⟨Z3257,(R Z7366 u46 46),Z3257,Z3257⟩⟩,⟨⟨Z462,Z4676,Z462,Z462⟩,⟨(R u65 Z1703 65),(R (R Z5462 u27 27) u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2633,(R (R Z6792 u64 64) u128 128),Z2633,Z2633⟩,⟨Z3582,(R (R Z7577 u64 64) u128 128),Z3582,Z3582⟩⟩,⟨⟨(R u15 Z710 15),(R Z4843 u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1949 u46 46),Z5574,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2784 117),Z6976,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3791⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4186 u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1100 u30 30),(R Z5177 u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2123 121),Z6054,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2979 121),Z7193,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z317,Z4398,Z317,Z317⟩,⟨Z1435,Z5357,Z1435,Z1435⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z6598 u64 64) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3355,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4754 u78 78) u86 86),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1765,(R (R Z5488 u27 27) u91 91),Z1765,Z1765⟩,⟨(R u116 Z2706 116),(R Z6852 u46 46),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3642,(R Z7670 u47 47),Z3642,Z3642⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4863 u78 78) u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1972,Z5693,Z1972,Z1972⟩,⟨(R u117 Z2834 117),(R (R Z7031 u46 46) u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4273 u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1169,(R (R Z5216 u27 27) u91 91),Z1169,Z1169⟩,⟨Z2217,Z6170,Z2217,Z2217⟩,⟨(R Z3050 u91 91),(R Z7280 u47 47),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u4 Z352 4),Z4490,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1485,Z5402,Z1485,Z1485⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6722,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3454,Z7456,Z3454,Z3454⟩⟩,⟨⟨(R u68 Z583 68),(R Z4788 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u4 Z1825 4),(R (R Z5504 u27 27) u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2732 53),Z6886,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3712,(R (R Z7781 u64 64) u128 128),Z3712,Z3712⟩⟩,⟨⟨Z885,(R Z4901 u78 78),Z885,Z885⟩,⟨Z2012,Z5742,Z2012,Z2012⟩,⟨(R u116 Z2892 116),(R (R Z7067 u64 64) u128 128),(R u116 Z2892 116),(R u116 Z2892 116)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4326 u27 27) u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1216 96),(R Z5273 u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2243,Z6294,Z2243,Z2243⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z7306 u64 64) u128 128),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4561 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5430 u27 27) u91 91),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R Z2505 u128 128),(R (R Z6763 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3533,(R (R Z7500 u64 64) u128 128),Z3533,Z3533⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z4810 u27 27) u78 78) u91 91),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u53 Z1874 53),Z5541,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2751 117),Z6924,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3756,(R Z7824 u47 47),Z3756,Z3756⟩⟩,⟨⟨Z970,(R (R (R Z5093 u27 27) u86 86) u91 91),Z970,Z970⟩,⟨Z2039,(R Z5782 u106 106),Z2039,Z2039⟩,⟨(R u57 Z2928 57),Z7119,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4004 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4133 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1038 53),(R Z5147 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2076,Z5868,Z2076,Z2076⟩,⟨(R u57 Z2949 57),(R (R Z7167 u46 46) u47 47),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z249,(R (R Z4367 u27 27) u91 91),Z249,Z249⟩,⟨(R Z1311 u30 30),(R (R Z5325 u27 27) u91 91),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2292 u106 106),Z6466,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3261 u128 128),(R Z7374 u47 47),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z490 u106 106),Z4686,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1726,(R (R (R Z5467 u27 27) u91 91) u106 106),Z1726,Z1726⟩,⟨(R u116 Z2648 116),Z6820,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3589,(R Z7602 u47 47),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z717 15),(R Z4847 u78 78),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1955,Z5584,Z1955,Z1955⟩,⟨Z2806,Z7004,Z2806,Z2806⟩,Z3808⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4197,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1134,(R (R Z5193 u27 27) u91 91),Z1134,Z1134⟩,⟨Z2151,(R (R Z6098 u64 64) u128 128),Z2151,Z2151⟩,⟨(R u57 Z3000 57),(R (R Z7201 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z330,Z4409,Z330,Z330⟩,⟨(R Z1444 u91 91),Z5372,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2433,(R (R Z6650 u64 64) u128 128),Z2433,Z2433⟩,⟨Z3375,(R Z7408 u47 47),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4759 u78 78) u86 86),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1782,(R (R Z5492 u27 27) u91 91),Z1782,Z1782⟩,⟨(R u116 Z2713 116),(R Z6865 u46 46),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3671,(R (R Z7681 u64 64) u128 128),Z3671,Z3671⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4867 u78 78) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1976,Z5706,Z1976,Z1976⟩,⟨(R u117 Z2844 117),Z7042,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4286,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1176,(R (R Z5220 u27 27) u91 91),Z1176,Z1176⟩,⟨Z2222,(R (R Z6232 u64 64) u128 128),Z2222,Z2222⟩,⟨(R (R Z3073 u52 52) u64 64),(R (R Z7287 u46 46) u47 47),(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z366 68),Z4502,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u94 Z1533 94),Z5416,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2484,(R (R Z6730 u64 64) u128 128),Z2484,Z2484⟩,⟨Z3462,(R Z7465 u47 47),Z3462,Z3462⟩⟩,⟨⟨(R u68 Z590 68),(R Z4795 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u4 Z1836 4),(R (R Z5508 u27 27) u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2738 117),(R Z6897 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3721,(R Z7787 u46 46),Z3721,Z3721⟩⟩,⟨⟨Z914,(R (R Z5063 u86 86) u106 106),Z914,Z914⟩,⟨Z2023,(R Z5759 u106 106),Z2023,Z2023⟩,⟨Z2901,Z7077,Z2901,Z2901⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4334 u27 27) u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1228 96),Z5280,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2256,Z6318,Z2256,Z2256⟩,⟨(R (R (R Z3183 u30 30) u46 46) u61 61),Z7336,(R (R (R Z3183 u30 30) u46 46) u61 61),(R (R (R Z3183 u30 30) u46 46) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4572 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1637 96),(R (R Z5447 u27 27) u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6773,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3542,(R Z7535 u46 46),Z3542,Z3542⟩⟩,⟨⟨Z653,(R Z4815 u78 78),Z653,Z653⟩,⟨(R u53 (R u45 Z1891 45) 53),(R Z5547 u106 106),(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R u53 Z2755 53),(R (R Z6931 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3762,(R Z7834 u47 47),Z3762,Z3762⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5098 u27 27) u86 86) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2047,Z5806,Z2047,Z2047⟩,⟨(R u121 Z2932 121),(R Z7125 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z4012 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4150 u86 86) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1065 117),(R (R Z5153 u86 86) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2080,Z5970,Z2080,Z2080⟩,⟨(R u57 Z2953 57),Z7176,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4376,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1338,(R Z5330 u106 106),Z1338,Z1338⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R Z6490 u64 64) u128 128),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨Z3323,(R (R Z7382 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z500 15),Z4707,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1738,(R (R (R Z5472 u27 27) u91 91) u106 106),Z1738,Z1738⟩,⟨(R u116 Z2694 116),(R Z6826 u47 47),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3595,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4853 u78 78),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1964,(R Z5663 u106 106),Z1964,Z1964⟩,⟨(R u53 Z2810 53),(R Z7013 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3827⟩⟩,⟨⟨⟨Z88,Z4250,Z88,Z88⟩,⟨Z1153,Z5203,Z1153,Z1153⟩,⟨(R Z2161 u46 46),Z6122,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3011 57),(R Z7245 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4416,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5377 u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z6686 u64 64) u128 128),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3415,Z7423,Z3415,Z3415⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4767 u78 78) u86 86),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1808,(R (R Z5496 u27 27) u91 91),Z1808,Z1808⟩,⟨(R u116 Z2717 116),(R Z6871 u47 47),(R u116 Z2717 116),(R u116 Z2717 116)⟩,⟨Z3684,(R (R Z7704 u64 64) u128 128),Z3684,Z3684⟩⟩,⟨⟨(R u65 Z845 65),(R Z4885 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2001 u47 47),(R Z5712 u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2848 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4301,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1180,Z5229,Z1180,Z1180⟩,⟨Z2234,Z6250,Z2234,Z2234⟩,⟨(R u116 Z3086 116),Z7294,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4513 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u15 Z1567 15),(R (R (R Z5421 u27 27) u91 91) u106 106),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2491,Z6739,Z2491,Z2491⟩,⟨Z3488,(R Z7475 u46 46),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z602 15),(R (R (R Z4801 u27 27) u78 78) u91 91),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5528,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u117 Z2742 117),Z6902,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3729,(R (R (R Z7793 u46 46) u64 64) u128 128),Z3729,Z3729⟩⟩,⟨⟨Z924,(R Z5074 u86 86),Z924,Z924⟩,⟨Z2027,(R Z5770 u106 106),Z2027,Z2027⟩,⟨(R u57 Z2916 57),Z7090,(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R (R Z3977 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4349 u27 27) u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1253 57),Z5309,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2267,(R Z6338 u47 47),Z2267,Z2267⟩,⟨(R Z3205 u128 128),(R (R Z7342 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4584 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R Z5453 u27 27) u91 91),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2560,(R (R Z6778 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3550,(R Z7543 u47 47),Z3550,Z3550⟩⟩,⟨⟨(R Z674 u46 46),(R Z4820 u78 78),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u117 Z1909 117),Z5553,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2759 53),Z6940,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3778,(R (R Z7843 u46 46) u47 47),Z3778,Z3778⟩⟩,⟨⟨(R u68 Z1002 68),(R Z5103 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2053,Z5814,Z2053,Z2053⟩,⟨(R u121 Z2936 121),(R Z7141 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4028 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4046 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1013 68),(R Z5112 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2064,Z5846,Z2064,Z2064⟩,⟨(R u121 Z2942 121),(R Z7155 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4356 u27 27) u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5317 u27 27) u91 91) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2276,Z6366,Z2276,Z2276⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7362,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z453,Z4650,Z453,Z453⟩,⟨(R u65 Z1694 65),(R (R Z5459 u27 27) u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2601 116),Z6787,(R u116 Z2601 116),(R u116 Z2601 116)⟩,⟨Z3569,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3569,Z3569⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4839 u78 78) u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1937,Z5570,Z1937,Z1937⟩,⟨(R u117 Z2780 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4178 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,(R Z5162 u86 86),Z1088,Z1088⟩,⟨(R u57 (R u45 Z2089 45) 57),Z6034,(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨(R u121 Z2974 121),Z7188,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 Z289 15),Z4388,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5337,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R Z2395 u106 106) u109 109),(R (R Z6530 u64 64) u128 128),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3351,(R Z7389 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R Z541 u79 79),Z4731,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1762 u106 106),(R (R Z5478 u27 27) u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 Z2700 116),(R (R Z6838 u64 64) u128 128),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3635,(R Z7657 u47 47),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4859 u78 78) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1969,Z5675,Z1969,Z1969⟩,⟨(R u53 Z2821 53),(R Z7027 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4265,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1165,(R (R (R Z5212 u27 27) u91 91) u106 106),Z1165,Z1165⟩,⟨(R Z2212 u47 47),(R (R Z6165 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3036 121),(R Z7275 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4473 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u94 Z1476 94),Z5389,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2454,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2454,Z2454⟩,⟨Z3427,Z7439,Z3427,Z3427⟩⟩,⟨⟨(R u68 Z577 68),(R Z4782 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1817,(R (R Z5501 u27 27) u91 91),Z1817,Z1817⟩,⟨(R u53 Z2728 53),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3707,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3707,Z3707⟩⟩,⟨⟨Z864,(R Z4897 u78 78),Z864,Z864⟩,⟨Z2008,Z5721,Z2008,Z2008⟩,⟨(R (R Z2881 u52 52) u64 64),Z7063,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4314 u27 27) u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1207 u32 32),(R Z5268 u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2240,(R (R Z6289 u64 64) u128 128),Z2240,Z2240⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7302,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z387,Z4540,Z387,Z387⟩,⟨(R u96 Z1583 96),(R (R Z5427 u27 27) u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2502,Z6749,Z2502,Z2502⟩,⟨Z3527,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨(R u45 (R u15 Z615 15) 45),(R (R (R Z4807 u27 27) u78 78) u91 91),(R u45 (R u15 Z615 15) 45),(R u45 (R u15 Z615 15) 45)⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5538,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u117 Z2748 117),Z6917,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3738,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3738,Z3738⟩⟩,⟨⟨(R Z967 u91 91),(R (R (R Z5090 u27 27) u86 86) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2033,(R Z5778 u106 106),Z2033,Z2033⟩,⟨(R u57 Z2922 57),Z7111,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z3994 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4128 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1027 53),(R Z5135 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2071,Z5858,Z2071,Z2071⟩,⟨Z2946,(R Z7163 u46 46),Z2946,Z2946⟩⟩,⟨⟨Z236,(R (R Z4363 u27 27) u91 91),Z236,Z236⟩,⟨Z1290,(R (R Z5322 u27 27) u91 91),Z1290,Z1290⟩,⟨(R Z2289 u106 106),(R (R Z6448 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3258 u128 128),(R Z7367 u47 47),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z469,Z4678,Z469,Z469⟩,⟨Z1706,(R (R Z5463 u27 27) u91 91),Z1706,Z1706⟩,⟨(R Z2634 u52 52),(R Z6802 u46 46),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3583,(R Z7585 u47 47),Z3583,Z3583⟩⟩,⟨⟨(R u15 Z711 15),(R Z4844 u78 78),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1950 u46 46),Z5575,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2785 117),(R Z6978 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4188 u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1101 u30 30),(R Z5186 u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2125 121),Z6074,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2981 121),Z7196,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z323,Z4400,Z323,Z323⟩,⟨Z1436,Z5359,Z1436,Z1436⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R Z6600 u64 64) u128 128),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3357,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z546,(R (R Z4756 u78 78) u86 86),Z546,Z546⟩,⟨Z1771,(R (R Z5489 u27 27) u91 91),Z1771,Z1771⟩,⟨(R u116 Z2707 116),(R Z6853 u47 47),(R u116 Z2707 116),(R u116 Z2707 116)⟩,⟨Z3644,(R (R Z7672 u64 64) u128 128),Z3644,Z3644⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4864 u78 78) u106 106),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1973,Z5695,Z1973,Z1973⟩,⟨(R u117 Z2835 117),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4274 u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1172,(R (R Z5217 u27 27) u91 91),Z1172,Z1172⟩,⟨Z2219,Z6174,Z2219,Z2219⟩,⟨Z3052,(R (R Z7282 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z353 4),Z4494,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1499,Z5407,Z1499,Z1499⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6725,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3455,(R Z7457 u46 46),Z3455,Z3455⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4789 u78 78) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u4 Z1827 4),(R (R Z5505 u27 27) u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2735 53),Z6889,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3713,(R Z7783 u46 46),Z3713,Z3713⟩⟩,⟨⟨Z888,(R Z4902 u78 78),Z888,Z888⟩,⟨Z2014,Z5749,Z2014,Z2014⟩,⟨Z2895,Z7070,Z2895,Z2895⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4328 u27 27) u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1217 96),(R Z5274 u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2245,Z6302,Z2245,Z2245⟩,⟨(R (R (R Z3180 u30 30) u61 61) u64 64),(R Z7317 u47 47),(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R (R Z3180 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4564 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R Z5443 u27 27) u91 91),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R Z2506 u128 128),Z6767,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3534,(R Z7509 u47 47),Z3534,Z3534⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z4811 u27 27) u78 78) u91 91),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R Z5542 u106 106),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u117 Z2752 117),Z6927,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3758,(R (R Z7826 u64 64) u128 128),Z3758,Z3758⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5095 u27 27) u86 86) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2040,(R Z5785 u106 106),Z2040,Z2040⟩,⟨(R (R u57 Z2929 57) u61 61),Z7122,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩,(R Z4008 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4134 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1039 53),(R (R Z5148 u86 86) u106 106),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2077,Z5871,Z2077,Z2077⟩,⟨(R u57 Z2950 57),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z250,(R (R Z4368 u27 27) u91 91),Z250,Z250⟩,⟨(R Z1313 u30 30),(R (R Z5326 u27 27) u91 91),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2293,Z6470,Z2293,Z2293⟩,⟨Z3263,Z7377,Z3263,Z3263⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4688,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1729,(R (R (R Z5469 u27 27) u91 91) u106 106),Z1729,Z1729⟩,⟨(R u116 Z2649 116),Z6821,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3591,(R (R Z7604 u64 64) u128 128),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z719 15),(R Z4848 u78 78),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1957,Z5585,Z1957,Z1957⟩,⟨(R u53 Z2807 53),(R Z7005 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4214 u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1135,Z5196,Z1135,Z1135⟩,⟨(R Z2157 u46 46),Z6102,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3001 57),(R (R Z7226 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z332 u79 79),Z4410,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1447,(R Z5373 u106 106),Z1447,Z1447⟩,⟨Z2435,(R Z6658 u46 46),Z2435,Z2435⟩,⟨Z3380,(R (R Z7410 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4763 u78 78) u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1787,(R (R Z5493 u27 27) u91 91),Z1787,Z1787⟩,⟨(R u116 Z2714 116),(R Z6866 u47 47),(R u116 Z2714 116),(R u116 Z2714 116)⟩,⟨Z3674,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3674,Z3674⟩⟩,⟨⟨(R u1 Z819 1),(R Z4870 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1977,Z5707,Z1977,Z1977⟩,⟨(R u117 Z2845 117),Z7044,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4290,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1177,(R (R Z5221 u27 27) u91 91),Z1177,Z1177⟩,⟨Z2225,Z6234,Z2225,Z2225⟩,⟨(R (R Z3074 u52 52) u64 64),(R (R (R Z7289 u46 46) u64 64) u128 128),(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z367 68),Z4506,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z5417,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨Z2485,Z6733,Z2485,Z2485⟩,⟨Z3467,(R (R Z7467 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨(R u68 Z592 68),(R Z4796 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u68 Z1848 68),Z5521,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2739 117),(R Z6898 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3722,(R Z7788 u47 47),Z3722,Z3722⟩⟩,⟨⟨(R Z915 u86 86),(R Z5070 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2024,(R Z5760 u106 106),Z2024,Z2024⟩,⟨(R u116 Z2904 116),(R Z7079 u47 47),(R u116 Z2904 116),(R u116 Z2904 116)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z4342 u27 27) u91 91),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1231 u86 86),Z5282,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2258,Z6326,Z2258,Z2258⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),Z7337,(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4577 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1638 96),(R (R Z5448 u27 27) u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6774,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3546,(R Z7536 u47 47),Z3546,Z3546⟩⟩,⟨⟨Z654,(R (R Z4816 u78 78) u106 106),Z654,Z654⟩,⟨(R u117 Z1900 117),(R Z5548 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2756 53),Z6934,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3763,(R (R Z7837 u46 46) u47 47),Z3763,Z3763⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5099 u27 27) u86 86) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2050,Z5807,Z2050,Z2050⟩,⟨(R u121 Z2933 121),(R (R Z7127 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4016 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4151 u86 86) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1067 117),(R (R Z5154 u86 86) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2081,Z5986,Z2081,Z2081⟩,⟨(R u57 Z2954 57),Z7179,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z277 u86 86),Z4380,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1394,Z5331,Z1394,Z1394⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R Z6492 u64 64) u128 128),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3331,(R Z7384 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z506 15),Z4718,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1744,(R (R Z5474 u27 27) u91 91),Z1744,Z1744⟩,⟨(R u116 Z2695 116),(R (R Z6828 u64 64) u128 128),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3596,(R (R (R Z7631 u47 47) u64 64) u128 128),Z3596,Z3596⟩⟩,⟨⟨Z758,(R Z4854 u78 78),Z758,Z758⟩,⟨Z1965,(R Z5666 u106 106),Z1965,Z1965⟩,⟨(R u53 Z2817 53),Z7016,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4254 u27 27) u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1155,Z5206,Z1155,Z1155⟩,⟨(R Z2162 u46 46),Z6126,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3013 57),(R Z7261 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4417,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5378 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2450 u79 79) u109 109),(R (R Z6688 u64 64) u128 128),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3417,Z7428,Z3417,Z3417⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4769 u27 27) u78 78) u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1813,(R (R Z5497 u27 27) u91 91),Z1813,Z1813⟩,⟨(R u116 Z2718 116),(R (R Z6873 u64 64) u128 128),(R u116 Z2718 116),(R u116 Z2718 116)⟩,⟨Z3686,(R Z7715 u47 47),Z3686,Z3686⟩⟩,⟨⟨(R u65 Z849 65),(R Z4888 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2002 u47 47),(R Z5713 u106 106),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2857,Z7053,Z2857,Z2857⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4302,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1181,Z5231,Z1181,Z1181⟩,⟨Z2236,Z6258,Z2236,Z2236⟩,⟨(R u116 Z3092 116),Z7295,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4515 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1568,(R (R Z5422 u27 27) u91 91),Z1568,Z1568⟩,⟨Z2493,Z6743,Z2493,Z2493⟩,⟨Z3489,(R Z7476 u47 47),Z3489,Z3489⟩⟩,⟨⟨(R u45 (R u15 Z603 15) 45),(R (R (R Z4802 u27 27) u78 78) u91 91),(R u45 (R u15 Z603 15) 45),(R u45 (R u15 Z603 15) 45)⟩,⟨(R u68 Z1857 68),Z5529,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2743 117),Z6908,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3730,(R (R (R Z7795 u47 47) u64 64) u128 128),Z3730,Z3730⟩⟩,⟨⟨(R Z942 u27 27),(R Z5076 u86 86),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2028,(R Z5773 u106 106),Z2028,Z2028⟩,⟨(R u57 Z2917 57),(R Z7091 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R Z3978 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4350 u27 27) u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1254 57),Z5312,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2268,(R (R Z6346 u64 64) u128 128),Z2268,Z2268⟩,⟨Z3211,Z7347,Z3211,Z3211⟩⟩,⟨⟨Z436,(R Z4586 u106 106),Z436,Z436⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R (R Z5454 u27 27) u91 91) u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R Z2581 u52 52),Z6779,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3559,(R (R Z7545 u64 64) u128 128),Z3559,Z3559⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4822 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u117 Z1913 117),Z5555,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2760 53),Z6941,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3780,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3780,Z3780⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z5105 u86 86) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2055,Z5816,Z2055,Z2055⟩,⟨(R u121 Z2937 121),(R Z7142 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4032 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4048 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R Z5114 u86 86),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z2065,Z5848,Z2065,Z2065⟩,⟨(R u121 Z2943 121),(R Z7159 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4358 u27 27) u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1280 121),(R (R Z5318 u27 27) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2278,(R (R Z6398 u64 64) u128 128),Z2278,Z2278⟩,⟨(R (R Z3237 u47 47) u61 61),Z7364,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z459,Z4652,Z459,Z459⟩,⟨(R u65 Z1698 65),(R (R Z5460 u27 27) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2602 116),Z6788,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3570,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3570,Z3570⟩⟩,⟨⟨(R u15 Z707 15),(R Z4840 u78 78),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1946 u46 46),Z5571,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2781 117),(R Z6967 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4182 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1092,(R Z5164 u86 86),Z1092,Z1092⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6038,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u121 Z2976 121),Z7190,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z301 15),Z4394,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1420 u32 32),Z5339,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z6578,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3352,(R (R Z7391 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4751 u78 78) u86 86),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1763 u106 106),(R (R Z5479 u27 27) u91 91),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u116 Z2701 116),Z6850,(R u116 Z2701 116),(R u116 Z2701 116)⟩,⟨Z3637,(R (R Z7659 u64 64) u128 128),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4861 u78 78) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1970,Z5691,Z1970,Z1970⟩,⟨(R u53 Z2822 53),(R Z7028 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4266,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1166,(R (R Z5213 u27 27) u91 91),Z1166,Z1166⟩,⟨(R Z2215 u47 47),(R (R Z6166 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z3037 121),(R (R Z7277 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4474 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u94 Z1479 94),Z5397,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2472,Z6716,Z2472,Z2472⟩,⟨Z3428,(R Z7441 u47 47),Z3428,Z3428⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4784 u27 27) u78 78) u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1818,(R (R Z5502 u27 27) u91 91),Z1818,Z1818⟩,⟨(R u53 Z2729 53),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3708,(R Z7773 u47 47),Z3708,Z3708⟩⟩,⟨⟨Z869,(R Z4899 u78 78),Z869,Z869⟩,⟨Z2010,Z5722,Z2010,Z2010⟩,⟨(R Z2883 u64 64),(R Z7064 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4322 u27 27) u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1208 u32 32),(R Z5270 u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2241,(R (R Z6290 u64 64) u128 128),Z2241,Z2241⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7303 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4548,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1588 96),(R (R Z5428 u27 27) u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2503 u128 128),Z6755,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3530,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3530,Z3530⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z4808 u27 27) u78 78) u91 91),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5539,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u117 Z2749 117),Z6920,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3739,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3739,Z3739⟩⟩,⟨⟨(R Z968 u91 91),(R (R (R Z5091 u27 27) u86 86) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2035,(R Z5780 u106 106),Z2035,Z2035⟩,⟨(R u57 Z2926 57),(R Z7114 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z3996 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4129 u27 27) u86 86) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),(R Z5137 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2072,Z5862,Z2072,Z2072⟩,⟨(R u57 Z2947 57),(R Z7164 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z243,(R (R Z4365 u27 27) u91 91),Z243,Z243⟩,⟨Z1302,(R (R Z5323 u27 27) u91 91),Z1302,Z1302⟩,⟨(R Z2290 u106 106),Z6450,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3259 u128 128),(R (R Z7369 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z487 u78 78),Z4681,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1712,(R (R (R Z5464 u27 27) u91 91) u106 106),Z1712,Z1712⟩,⟨(R Z2635 u52 52),(R Z6803 u47 47),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3585,(R (R Z7587 u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z713 15),(R Z4845 u78 78),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1952,Z5576,Z1952,Z1952⟩,⟨(R u117 Z2787 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4190,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1129,(R Z5191 u86 86),Z1129,Z1129⟩,⟨(R (R Z2131 u106 106) u109 109),Z6078,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R Z2998 u106 106),(R Z7198 u46 46),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R Z328 u79 79),Z4402,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1438 96),Z5362,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z6626 u64 64) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3359,Z7399,Z3359,Z3359⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4757 u78 78) u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1773,(R (R Z5490 u27 27) u91 91),Z1773,Z1773⟩,⟨(R u116 Z2709 116),(R (R Z6855 u64 64) u128 128),(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3647,(R Z7675 u47 47),Z3647,Z3647⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4865 u78 78) u106 106),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1974,Z5697,Z1974,Z1974⟩,⟨(R u117 Z2836 117),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4278,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1174,(R (R Z5218 u27 27) u91 91),Z1174,Z1174⟩,⟨Z2220,Z6186,Z2220,Z2220⟩,⟨Z3062,(R Z7283 u46 46),Z3062,Z3062⟩⟩,⟨⟨(R u68 Z361 68),Z4498,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 (R u94 Z1527 94) 96),Z5411,(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨Z2481,(R Z6727 u46 46),Z2481,Z2481⟩,⟨Z3456,(R Z7458 u47 47),Z3456,Z3456⟩⟩,⟨⟨(R u68 Z587 68),(R Z4793 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u4 Z1831 4),(R (R Z5506 u27 27) u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6890,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3715,(R Z7784 u47 47),Z3715,Z3715⟩⟩,⟨⟨(R Z911 u86 86),(R Z4903 u78 78),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z2018,Z5752,Z2018,Z2018⟩,⟨(R u116 Z2897 116),Z7071,(R u116 Z2897 116),(R u116 Z2897 116)⟩,Z3882⟩⟩,⟨⟨⟨Z175,(R (R (R Z4329 u27 27) u91 91) u106 106),Z175,Z175⟩,⟨Z1218,(R Z5275 u106 106),Z1218,Z1218⟩,⟨Z2248,Z6306,Z2248,Z2248⟩,⟨(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64),(R (R Z7319 u64 64) u128 128),(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64),(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4566 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R (R Z5444 u27 27) u91 91) u106 106),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6768,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3538,(R (R Z7511 u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z4812 u27 27) u78 78) u91 91),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R Z5544 u106 106),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨Z2753,(R Z6928 u46 46),Z2753,Z2753⟩,⟨Z3759,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3759,Z3759⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5096 u27 27) u86 86) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2044,(R Z5787 u106 106),Z2044,Z2044⟩,⟨(R u121 Z2930 121),Z7123,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z4009 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4142 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1062 117),(R (R Z5150 u86 86) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2078,Z5958,Z2078,Z2078⟩,⟨(R u57 Z2951 57),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z251,Z4373,Z251,Z251⟩,⟨(R u94 Z1319 94),Z5328,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R Z2294 u106 106),Z6474,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3317,(R Z7379 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4690,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1734,(R (R (R Z5470 u27 27) u91 91) u106 106),Z1734,Z1734⟩,⟨Z2665,Z6823,Z2665,Z2665⟩,⟨Z3593,(R (R Z7617 u64 64) u128 128),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4849 u78 78) u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1959,(R Z5653 u106 106),Z1959,Z1959⟩,⟨(R u53 Z2808 53),(R Z7006 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4230,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1137,Z5197,Z1137,Z1137⟩,⟨(R Z2158 u46 46),Z6106,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z3002 57),(R Z7235 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z333 u79 79),Z4412,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5375 u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2444,(R Z6662 u47 47),Z2444,Z2444⟩,⟨Z3382,Z7416,Z3382,Z3382⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4765 u78 78) u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1796,(R (R Z5494 u27 27) u91 91),Z1796,Z1796⟩,⟨(R u116 Z2715 116),(R (R Z6868 u64 64) u128 128),(R u116 Z2715 116),(R u116 Z2715 116)⟩,⟨Z3675,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z840 65),(R Z4871 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1984,(R Z5710 u106 106),Z1984,Z1984⟩,⟨(R u117 Z2846 117),(R Z7049 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3862⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4294,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1178,(R Z5225 u106 106),Z1178,Z1178⟩,⟨Z2228,Z6238,Z2228,Z2228⟩,⟨(R Z3075 u64 64),(R (R (R Z7291 u47 47) u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),Z4510,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u94 (R (R Z1551 u78 78) u86 86) 94),(R (R Z5419 u27 27) u91 91),(R u94 (R (R Z1551 u78 78) u86 86) 94),(R u94 (R (R Z1551 u78 78) u86 86) 94)⟩,⟨Z2487,Z6736,Z2487,Z2487⟩,⟨Z3470,(R Z7470 u46 46),Z3470,Z3470⟩⟩,⟨⟨Z595,(R Z4798 u78 78),Z595,Z595⟩,⟨(R u68 Z1851 68),(R Z5522 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2740 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3726,(R (R Z7790 u64 64) u128 128),Z3726,Z3726⟩⟩,⟨⟨(R Z916 u86 86),(R Z5071 u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z2025,(R Z5768 u106 106),Z2025,Z2025⟩,⟨(R Z2909 u128 128),(R (R Z7081 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z4344 u27 27) u91 91),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1235,Z5283,Z1235,Z1235⟩,⟨Z2264,Z6330,Z2264,Z2264⟩,⟨(R u94 Z3203 94),(R Z7339 u46 46),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4578 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R Z5450 u27 27) u91 91),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6775 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3547,(R (R Z7538 u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨Z657,(R Z4817 u78 78),Z657,Z657⟩,⟨(R u117 Z1903 117),(R Z5549 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2757 53),Z6937,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3775,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3775,Z3775⟩⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5100 u27 27) u86 86) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2051,Z5812,Z2051,Z2051⟩,⟨(R u121 Z2934 121),Z7139,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4022 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4164 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1069 117),(R (R Z5155 u86 86) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2082,Z6006,Z2082,Z2082⟩,⟨(R u57 Z2955 57),(R Z7184 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4381 u106 106),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5333,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z6498,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3333,(R Z7385 u47 47),Z3333,Z3333⟩⟩,⟨⟨(R Z517 u27 27),Z4719,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1750,(R (R Z5475 u27 27) u91 91),Z1750,Z1750⟩,⟨(R u116 Z2697 116),Z6830,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3613,(R Z7640 u47 47),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z759 15),(R Z4855 u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1966,(R Z5669 u106 106),Z1966,Z1966⟩,⟨(R u53 Z2818 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4256 u27 27) u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1158,(R (R Z5208 u27 27) u91 91),Z1158,Z1158⟩,⟨Z2189,Z6134,Z2189,Z2189⟩,⟨(R u121 Z3026 121),(R Z7262 u47 47),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4418,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1473 u61 61),(R Z5379 u106 106),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2451 u79 79) u109 109),(R (R (R Z6698 u46 46) u64 64) u128 128),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3418,(R Z7430 u46 46),Z3418,Z3418⟩⟩,⟨⟨(R u4 Z564 4),(R Z4772 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1814,(R (R Z5498 u27 27) u91 91),Z1814,Z1814⟩,⟨(R u53 Z2721 53),(R Z6874 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3690,(R Z7720 u47 47),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z851 65),(R Z4889 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2003 u47 47),(R Z5715 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2859,Z7056,Z2859,Z2859⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4306,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1182,Z5257,Z1182,Z1182⟩,⟨Z2237,Z6260,Z2237,Z2237⟩,⟨(R u116 Z3098 116),Z7296,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R u68 Z378 68),Z4528,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u15 Z1569 15),(R (R Z5424 u27 27) u91 91),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2495,(R Z6744 u46 46),Z2495,Z2495⟩,⟨Z3491,(R (R Z7478 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R u45 Z609 45),(R (R (R (R Z4803 u27 27) u78 78) u91 91) u106 106),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R u68 Z1859 68),Z5530,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2744 117),(R Z6913 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3733,(R Z7800 u47 47),Z3733,Z3733⟩⟩,⟨⟨Z956,(R (R Z5078 u86 86) u106 106),Z956,Z956⟩,⟨Z2029,(R Z5774 u106 106),Z2029,Z2029⟩,⟨(R u57 Z2918 57),(R (R Z7094 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z3985 u78 78)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4353 u27 27) u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1256 u27 27),(R (R Z5313 u27 27) u91 91),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2273,(R (R Z6348 u64 64) u128 128),Z2273,Z2273⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7349 u46 46),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z440,(R Z4588 u106 106),Z440,Z440⟩,⟨(R u1 Z1663 1),(R (R Z5455 u27 27) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2582 u52 52),Z6781,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3563,(R Z7549 u47 47),Z3563,Z3563⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4823 u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1919 u109 109),Z5556,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2761 53),(R Z6942 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3782,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3782,Z3782⟩⟩,⟨⟨(R u116 (R u68 Z1006 68) 116),(R Z5106 u86 86),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z2058,Z5838,Z2058,Z2058⟩,⟨(R u121 Z2938 121),(R (R Z7144 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4038 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28499 ok28499)
