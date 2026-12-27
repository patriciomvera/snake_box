import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s21609 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 6862999539014284247086) (lf 548875) (lf 548875)) (node (lf 101716973740197) (lf 127552879132686) (lf 101716973740197) (lf 101716973740197)) (lf 53332690001999) (lf 3277113)) (node (node (lf 13892706443) (lf 9371909858729212428340) (lf 13892706443) (lf 13892706443)) (node (lf 17114325179) (lf 891803991993270310) (lf 17114325179) (lf 17114325179)) (lf 136904835899561) (lf 3375481)) (node (node (lf 2617548835) (lf 9150611994532729618510) (lf 2617548835) (lf 2617548835)) (node (lf 14027399367) (lf 13288325190) (lf 14027399367) (lf 14027399367)) (lf 13577312605488510992432) (lf 1144013270325116980)) (node (node (lf 12550758539) (lf 972881979761164350) (lf 12550758539) (lf 12550758539)) (lf 132505178595529) (lf 1121530463204868280) (lf 1144050653250650119))) (node (node (node (lf 7158066364012550996100) (lf 7896125293534955274286) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228325399) (lf 14765162516) (lf 4228325399) (lf 4228325399)) (lf 1859779) (lf 3457357)) (node (node (lf 14161191059) (lf 927843784262795322) (lf 14161191059) (lf 14161191059)) (node (lf 1548465) (lf 127555160834096) (lf 1548465) (lf 1548465)) (lf 1958125) (lf 3441023)) (node (node (lf 12148088997) (lf 9371981935014948159574) (lf 12148088997) (lf 12148088997)) (lf 1695947) (lf 2023669) (lf 1144016568860000314)) (node (node (lf 26941189349391) (lf 7305550241306580729868) (lf 26941189349391) (lf 26941189349391)) (lf 5973368901) (lf 17114710206) (lf 1026919677798285340))) (node (node (node (lf 1237127) (lf 9150611976940543574062) (lf 1237127) (lf 1237127)) (node (lf 136901614280873) (lf 108861718052886) (lf 136901614280873) (lf 136901614280873)) (lf 1892455) (lf 3318163)) (node (node (lf 117657878806662) (lf 1144016568389992506) (lf 117657878806662) (lf 117657878806662)) (node (lf 125907840344261) (lf 114361826410556) (lf 125907840344261) (lf 125907840344261)) (lf 7315693645) (lf 131950321729564)) (node (node (lf 1035923583015338118) (lf 9372026978707803340900) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 130306960662733) (lf 8121147495) (lf 117654187327493)) (node (node (lf 1450033) (lf 6124994650483552600078) (lf 1450033) (lf 1450033)) (lf 103367511432038939215052822) (lf 3211535) (lf 112156629106716))) (node (node (node (lf 1812062219) (lf 7600977391653600460852) (lf 1812062219) (lf 1812062219)) (node (lf 1548349) (lf 6789149506826970382372) (lf 1548349) (lf 1548349)) (lf 66528037642343) (lf 3178857)) (node (node (lf 12550627467) (lf 8855401037858544992332) (lf 12550627467) (lf 12550627467)) (node (lf 127008023109831) (lf 118760007204926) (lf 127008023109831) (lf 127008023109831)) (lf 8523735119) (lf 1080959577141149742)) (node (node (lf 12416524453) (lf 1022435872735952918) (lf 12416524453) (lf 12416524453)) (lf 936862535504150670) (lf 2039929) (lf 1080989263820882020)) (node (node (lf 417827) (lf 846754801579950094) (lf 417827) (lf 417827)) (lf 6510288969) (lf 3490077) (lf 1117010363385823260)))) (node (node (node (node (lf 1204357) (lf 8855247898978539700270) (lf 1204357) (lf 1204357)) (node (lf 101716973625493) (lf 990882087907393556) (lf 101716973625493) (lf 101716973625493)) (lf 1576312652513853518) (lf 3440955)) (node (node (lf 3288473615) (lf 8855473082258443518004) (lf 3288473615) (lf 3288473615)) (node (lf 12819325103) (lf 127554489745446) (lf 12819325103) (lf 12819325103)) (lf 9150666052579048063144) (lf 3187075)) (node (node (lf 12013838499) (lf 9150666037728258162766) (lf 12013838499) (lf 12013838499)) (node (lf 14564270277) (lf 120960238469200) (lf 14564270277) (lf 14564270277)) (lf 1085498367919587536) (lf 927843786745823290)) (node (node (lf 11879620749) (lf 1022435875957178438) (lf 11879620749) (lf 11879620749)) (lf 131955422773452) (lf 25502253116) (lf 918829986595848220))) (node (node (node (lf 303109) (lf 9371873826633658515502) (lf 303109) (lf 303109)) (node (lf 3422871575) (lf 6789149499130388987926) (lf 3422871575) (lf 3422871575)) (lf 13134568226422340206660) (lf 3375445)) (node (node (lf 14161240211) (lf 9150512904345811009594) (lf 14161240211) (lf 14161240211)) (node (lf 4765294659) (lf 114361557975096) (lf 4765294659) (lf 4765294659)) (lf 1958115) (lf 8925708295)) (node (node (lf 1368103) (lf 1035953265466703968) (lf 1368103) (lf 1368103)) (lf 1679437) (lf 2023651) (lf 1144026464598868044)) (node (node (lf 34637770743823) (lf 6493947545257412608012) (lf 34637770743823) (lf 34637770743823)) (lf 186922882973716) (lf 3482023) (lf 1144013269854748700))) (node (node (node (lf 598033) (lf 9150666020136072118318) (lf 598033) (lf 598033)) (node (lf 34638710399003) (lf 14765178902) (lf 34638710399003) (lf 34638710399003)) (lf 108203214782563297027211302) (lf 3440993)) (node (node (lf 3825410069) (lf 9371972912422530613306) (lf 3825410069) (lf 3825410069)) (node (lf 1026932878649892996) (lf 120958896291900) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1974509) (lf 139647037456412)) (node (node (lf 3825541159) (lf 9372063008604333998182) (lf 3825541159) (lf 3825541159)) (lf 8707800064226900869260) (lf 8523800663) (lf 1035945571099918422)) (node (node (lf 1450159) (lf 8560027918612425900046) (lf 1450159) (lf 1450159)) (lf 118211661586583) (lf 3178773) (lf 1117004865827602460))) (node (node (node (lf 13624254603) (lf 8855355988668131672116) (lf 13624254603) (lf 13624254603)) (node (lf 4094074909) (lf 127554355527716) (lf 4094074909) (lf 4094074909)) (lf 66528037642281) (lf 3285391)) (node (node (lf 33537050976269) (lf 8855473095452583051340) (lf 33537050976269) (lf 33537050976269)) (node (lf 1646665) (lf 127556100358206) (lf 1646665) (lf 1646665)) (lf 17114734831) (lf 1144009971790233646)) (node (node (lf 15637881001) (lf 15235055652) (lf 15637881001) (lf 15637881001)) (lf 1071970524325265550) (lf 1693419988264353848) (lf 1144039658134208519)) (node (node (lf 12550824099) (lf 855762000834707470) (lf 12550824099) (lf 12550824099)) (lf 14564376776) (lf 3162411) (lf 131948912312348)))) (node (node (node (node (lf 1204359) (lf 7600896323561772761134) (lf 1204359) (lf 1204359)) (node (lf 9002857885867424759972) (lf 7969822183543728963604) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 193520556818512) (lf 3547567)) (node (node (lf 5436219409) (lf 7600977394952135344186) (lf 5436219409) (lf 5436219409)) (node (lf 12819341497) (lf 103365904662576) (lf 12819341497) (lf 12819341497)) (lf 9150666052578913616040) (lf 3416479)) (node (node (lf 8338730055520019054755) (lf 1080981565830070358) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638143177) (lf 14765719640) (lf 15638143177) (lf 15638143177)) (lf 1085498367650955440) (lf 1026922978548154426)) (node (node (lf 846773498378748044) (lf 15235416144) (lf 846773498378748044) (lf 846773498378748044)) (lf 712787) (lf 1720444884563640414) (lf 1080959575597105180))) (node (node (node (lf 1351813) (lf 9371909855430677545006) (lf 1351813) (lf 1351813)) (node (lf 1515577) (lf 101165136543766) (lf 1515577) (lf 1515577)) (lf 134705812644037) (lf 3359063)) (node (node (lf 83417800140907063963435012) (lf 8486466146488078221370) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 13624729795) (lf 7674701321951836094524) (lf 13624729795) (lf 13624729795)) (lf 1859755) (lf 95666571690012)) (node (node (lf 88859811084653856798556166) (lf 1117019159478976608) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12249124496039062568972) (lf 1859763) (lf 1035941172919189582)) (node (node (lf 97318524510375) (lf 104463000387596) (lf 97318524510375) (lf 97318524510375)) (lf 48934106587207) (lf 3211529) (lf 102261024309276))) (node (node (node (lf 1646727) (lf 7600896326860307644468) (lf 1646727) (lf 1646727)) (node (lf 11584825526706189451290) (lf 96767358402586) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 9076870068535266394310) (lf 3391845)) (node (node (lf 32437539397643) (lf 9150666026733141884986) (lf 32437539397643) (lf 32437539397643)) (node (lf 98531217821735768226848774) (lf 127555966140476) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1957999) (lf 927837189676056622)) (node (node (lf 3825606697) (lf 15234875406) (lf 3825606697) (lf 3825606697)) (lf 52232238784527) (lf 974935) (lf 1117010364392734806)) (node (node (lf 1450153) (lf 8560036925811680657422) (lf 1450153) (lf 1450153)) (lf 1108004270019068054) (lf 3211543) (lf 1035941170838618140))) (node (node (node (lf 81000833945388945089052676) (lf 8486430114392524308532) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1548469) (lf 96768163708966) (lf 1548469) (lf 1548469)) (lf 136905372803303) (lf 3457393)) (node (node (lf 1269903) (lf 963883576398102606) (lf 1269903) (lf 1269903)) (node (lf 7047028807) (lf 114362363281476) (lf 7047028807) (lf 7047028807)) (lf 16040911055) (lf 927840488210939956)) (node (node (lf 1433771) (lf 124805710594086) (lf 1433771) (lf 1433771)) (lf 62127843434573) (lf 136905641238745) (lf 1117019160351539302)) (node (node (lf 29140480991253) (lf 7674728318260832927758) (lf 29140480991253) (lf 29140480991253)) (lf 16644776136) (lf 3309873) (lf 1080989262411497500)))) (node (node (node (node (lf 1597579) (lf 8486340039101441851438) (lf 1597579) (lf 1597579)) (node (lf 9002857885867424645268) (lf 107762072190996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 811075) (lf 3162439)) (node (node (lf 1812127763) (lf 8855355991966666555450) (lf 1812127763) (lf 1812127763)) (node (lf 1564857) (lf 114361021104176) (lf 1564857) (lf 1564857)) (lf 909411) (lf 3539325)) (node (node (lf 11342749859) (lf 9150611998930776129622) (lf 11342749859) (lf 11342749859)) (node (lf 13758980291) (lf 15571058792) (lf 13758980291) (lf 13758980291)) (lf 974899) (lf 1080966174210916410)) (node (node (lf 1062952877562298508) (lf 15235481688) (lf 1062952877562298508) (lf 1062952877562298508)) (lf 14430134467) (lf 14093884494345342271550) (lf 918833285130780700))) (node (node (node (lf 188423) (lf 1116988373153349678) (lf 188423) (lf 188423)) (node (lf 8120639513) (lf 103364159832086) (lf 8120639513) (lf 8120639513)) (lf 9003074085041039229092) (lf 3490135)) (node (node (lf 12080816260) (lf 1026922976333529146) (lf 12080816260) (lf 12080816260)) (node (lf 6778626117) (lf 7969885255928744820796) (lf 6778626117) (lf 6778626117)) (lf 7584194661) (lf 113258757996572)) (node (node (lf 783718705347707014) (lf 1144050653250650208) (lf 783718705347707014) (lf 783718705347707014)) (lf 121509793849485) (lf 16712114357) (lf 1117005965339246599)) (node (node (lf 8781442908838841073806) (lf 9396011020) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 52232641372183) (lf 3326217) (lf 1116994970222805020))) (node (node (node (lf 109962438164612) (lf 8486340042399976734772) (lf 109962438164612) (lf 109962438164612)) (node (lf 855787295844221082) (lf 104463939911706) (lf 855787295844221082) (lf 855787295844221082)) (lf 9076870067985174806694) (lf 3408231)) (node (node (lf 12550627467) (lf 9150512914241415659596) (lf 12550627467) (lf 12550627467)) (node (lf 127008023060679) (lf 936853182406590526) (lf 127008023060679) (lf 127008023060679)) (lf 7584210991) (lf 95666572099630)) (node (node (lf 11879653543) (lf 9932922900) (lf 11879653543) (lf 11879653543)) (lf 100949364581849158054887438) (lf 17114783975) (lf 136347495694343)) (node (node (lf 1466419) (lf 8560081961807954444302) (lf 1466419) (lf 1466419)) (lf 1777753) (lf 3162395) (lf 117654187327516))) (node (node (node (lf 1171471) (lf 963869282746941492) (lf 1171471) (lf 1171471)) (node (lf 69823216705583) (lf 846767995719483430) (lf 69823216705583) (lf 69823216705583)) (lf 136905372803301) (lf 3424627)) (node (node (lf 1564815) (lf 9371909873022863589454) (lf 1564815) (lf 1564815)) (node (lf 5973352521) (lf 936857580453101638) (lf 5973352521) (lf 5973352521)) (lf 16040714415) (lf 1035926879268028468)) (node (node (lf 11745452195) (lf 15235219512) (lf 11745452195) (lf 11745452195)) (lf 62128917192777) (lf 1121531563521933496) (lf 1117024658043895920)) (node (node (lf 33538661720085) (lf 114358739402766) (lf 33538661720085) (lf 33538661720085)) (lf 14765670554) (lf 3522869) (lf 1144040757645852700))))) (node (node (node (node (node (lf 548899) (lf 7527082325669036064814) (lf 548899) (lf 548899)) (node (lf 101716973740181) (lf 82473304375316) (lf 101716973740181) (lf 101716973740181)) (lf 69825498701911) (lf 3309881)) (node (node (lf 13892968591) (lf 1026919677798645812) (lf 13892968591) (lf 13892968591)) (node (lf 1564847) (lf 114360350015526) (lf 1564847) (lf 1564847)) (lf 136905372803273) (lf 3408249)) (node (node (lf 2885984291) (lf 9371972923417646891086) (lf 2885984291) (lf 2885984291)) (node (lf 14564270279) (lf 127556637229126) (lf 14564270279) (lf 14564270279)) (lf 13577312605488510795824) (lf 1144013269854748679)) (node (node (lf 11879669925) (lf 1044959920871243838) (lf 11879669925) (lf 11879669925)) (lf 132505178579145) (lf 3113068) (lf 1144050653854679160))) (node (node (node (lf 1089541) (lf 9371864819434403758126) (lf 1089541) (lf 1089541)) (node (lf 3825524759) (lf 9932881940) (lf 3825524759) (lf 3825524759)) (lf 1859747) (lf 3457359)) (node (node (lf 12013723795) (lf 8412643141396086767674) (lf 12013723795) (lf 12013723795)) (node (lf 1515697) (lf 103366441533496) (lf 1515697) (lf 1515697)) (lf 1941731) (lf 3473791)) (node (node (lf 15369314469) (lf 9150666042126304673878) (lf 15369314469) (lf 15369314469)) (lf 13893197963) (lf 2007267) (lf 1144016568994218042)) (node (node (lf 34637904994343) (lf 639588119208902668) (lf 34637904994343) (lf 34637904994343)) (lf 5973368853) (lf 140204243271870) (lf 1035926877187244060))) (node (node (node (lf 1368199) (lf 9371972905825460846638) (lf 1368199) (lf 1368199)) (node (lf 16711622825) (lf 936831192174034966) (lf 16711622825) (lf 16711622825)) (lf 57731273252903) (lf 3342687)) (node (node (lf 1677910037) (lf 8486529196882861523002) (lf 1677910037) (lf 1677910037)) (node (lf 918844288368394372) (lf 990910677894496316) (lf 918844288368394372) (lf 918844288368394372)) (lf 893005) (lf 131950455947292)) (node (node (lf 1384489) (lf 9372063007504822370404) (lf 1384489) (lf 1384489)) (lf 121510062301325) (lf 8121147479) (lf 117654187327495)) (node (node (lf 62125695688721) (lf 675618015739559950) (lf 62125695688721) (lf 62125695688721)) (lf 119311441748119) (lf 3244303) (lf 1026932871938015260))) (node (node (node (lf 9597722763) (lf 7896125296833490157620) (lf 9597722763) (lf 9597722763)) (node (lf 33539064504349) (lf 8560081973902582349860) (lf 33539064504349) (lf 33539064504349)) (lf 62129454243881) (lf 3309929)) (node (node (lf 15944730714125) (lf 9150548943038434689100) (lf 15944730714125) (lf 15944730714125)) (node (lf 7896134315035445444742) (lf 120959030509630) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8523735087) (lf 1116988374025961518)) (node (node (lf 15637749925) (lf 124804636852246) (lf 15637749925) (lf 15637749925)) (lf 8781587041621250719886) (lf 66527500640313) (lf 1117018060839911524)) (node (node (lf 12550840499) (lf 8560136005003482988558) (lf 12550840499) (lf 12550840499)) (lf 8120967257) (lf 3522845) (lf 1144031961552699420)))) (node (node (node (node (lf 1335429) (lf 9150395804158429397038) (lf 1335429) (lf 1335429)) (node (lf 134702591025301) (lf 90169885884436) (lf 134702591025301) (lf 134702591025301)) (lf 53332690018385) (lf 3473723)) (node (node (lf 5435957263) (lf 9371981916323250487348) (lf 5435957263) (lf 5435957263)) (node (lf 140200551866543) (lf 8560118009296671146032) (lf 140200551866543) (lf 140200551866543)) (lf 8855486620552901755048) (lf 3219847)) (node (node (lf 11476983971) (lf 9372026966613175435342) (lf 11476983971) (lf 11476983971)) (node (lf 15638012101) (lf 14765654096) (lf 15638012101) (lf 15638012101)) (lf 1085498367919587504) (lf 963872583899070522)) (node (node (lf 15906250917) (lf 124807858077766) (lf 15906250917) (lf 15906250917)) (lf 131955422773448) (lf 25502253116) (lf 95663954444316))) (node (node (node (lf 565253) (lf 963865984212058158) (lf 565253) (lf 565253)) (node (lf 4228177943) (lf 8560036930209727168534) (lf 4228177943) (lf 4228177943)) (lf 13134568226422340206628) (lf 3424597)) (node (node (lf 1220629) (lf 9371873833230728282170) (lf 1220629) (lf 1220629)) (node (lf 13356277955) (lf 118759604551736) (lf 13356277955) (lf 13356277955)) (lf 1958091) (lf 131950321729543)) (node (node (lf 6912548903) (lf 1080989262411497568) (lf 6912548903) (lf 6912548903)) (lf 42336231399437) (lf 2023635) (lf 963883579015348302)) (node (node (lf 34637770711055) (lf 96766418878476) (lf 34637770711055) (lf 34637770711055)) (lf 186922480205844) (lf 3514795) (lf 918836583665713180))) (node (node (node (lf 79791760605869320014184452) (lf 9372026949020989390894) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11584834534455804051498) (lf 10067099670) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 131407277777095) (lf 3473761)) (node (node (lf 5972893717) (lf 8855473085556978401338) (lf 5972893717) (lf 5972893717)) (node (lf 1630279) (lf 14765490236) (lf 1630279) (lf 1630279)) (lf 15906676941) (lf 810743599364210734)) (node (node (lf 7046766631) (lf 9372063014101892137072) (lf 7046766631) (lf 7046766631)) (lf 1695823) (lf 1040503) (lf 1080981567239487574)) (node (node (lf 16174686383) (lf 90169483231246) (lf 16174686383) (lf 16174686383)) (lf 135804116066455) (lf 3195157) (lf 1144026463994478620))) (node (node (node (lf 11476885643) (lf 9150503893848021368884) (lf 11476885643) (lf 11476885643)) (node (lf 12685107381) (lf 6789194543922755797030) (lf 12685107381) (lf 12685107381)) (lf 108807456308923179341512744) (lf 3375473)) (node (node (lf 1279055281468424212) (lf 9371981929517390020684) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4899528773) (lf 7674737355146901635140) (lf 4899528773) (lf 4899528773)) (lf 16175194319) (lf 1144009971924451374)) (node (node (lf 1400875) (lf 1022420480646676518) (lf 1400875) (lf 1400875)) (lf 1712209) (lf 13872496543862660726840) (lf 1144039658738401380)) (node (node (lf 12550824083) (lf 8560145012202737745934) (lf 12550824083) (lf 12550824083)) (lf 16644776150) (lf 3408175) (lf 136347495694364)))) (node (node (node (node (lf 1335431) (lf 7896044228741662457902) (lf 1335431) (lf 1335431)) (node (lf 9002857885867424759956) (lf 101165002326036) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 193520556769360) (lf 3178821)) (node (node (lf 1204243) (lf 7896125300132025040954) (lf 1204243) (lf 1204243)) (node (lf 12819341489) (lf 104465416306736) (lf 12819341489) (lf 12819341489)) (lf 909421) (lf 3441021)) (node (node (lf 1351717) (lf 1117010363385905238) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 14496284760) (lf 1663051) (lf 1663051)) (lf 1085497268139327664) (lf 1035930177802911802)) (node (node (lf 1062952877965000868) (lf 120960775381080) (lf 1062952877965000868) (lf 1062952877965000868)) (lf 680003) (lf 1720444884563640382) (lf 1116988373152940060))) (node (node (node (lf 1613957) (lf 1026916379263762478) (lf 1613957) (lf 1613957)) (node (lf 3825639449) (lf 7305757412386998288406) (lf 3825639449) (lf 3825639449)) (lf 128108474179749) (lf 3408215)) (node (node (lf 10000416900) (lf 8855401027962940342330) (lf 10000416900) (lf 10000416900)) (node (lf 14161600707) (lf 855787289602146364) (lf 14161600707) (lf 14161600707)) (lf 1663147) (lf 98965106622492)) (node (node (lf 96218610196643) (lf 1144040757645852768) (lf 96218610196643) (lf 96218610196643)) (lf 12249124497688531337228) (lf 1728691) (lf 1035941173053407310)) (node (node (lf 97318524477583) (lf 114358605185036) (lf 97318524477583) (lf 97318524477583)) (lf 52232775721031) (lf 3227913) (lf 1026922976333217820))) (node (node (node (lf 1384581) (lf 7896044232040197341236) (lf 1384581) (lf 1384581)) (node (lf 11584834533905444192282) (lf 101165404979226) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 9076870068535266394278) (lf 3424613)) (node (node (lf 10404224881745549475850) (lf 9372026955618059157562) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 113812943986883) (lf 882809986878046270) (lf 113812943986883) (lf 113812943986883)) (lf 7584211047) (lf 963865986695086126)) (node (node (lf 7046832169) (lf 1022407285298987028) (lf 7046832169) (lf 7046832169)) (lf 43435743043599) (lf 17114800375) (lf 1144031962022789206)) (node (node (lf 16174686377) (lf 91268994875406) (lf 16174686377) (lf 16174686377)) (lf 9076770979996205891734) (lf 3277079) (lf 1080977167783411740))) (node (node (node (lf 9887797105876965343236) (lf 8855364995867386429492) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1564735) (lf 7231952430489609371686) (lf 1564735) (lf 1564735)) (lf 132506789404873) (lf 3482023)) (node (node (lf 1564827) (lf 8486466157483194499150) (lf 1564827) (lf 1564827)) (node (lf 5436416069) (lf 14765555780) (lf 5436416069) (lf 5436416069)) (lf 16040911023) (lf 927840488345157684)) (node (node (lf 1400995) (lf 15235072038) (lf 1400995) (lf 1400995)) (lf 44535523155985) (lf 136905641107641) (lf 1144040758115811430)) (node (node (lf 33538930286629) (lf 882783598598979598) (lf 33538930286629) (lf 33538930286629)) (lf 14832787611) (lf 3391797) (lf 1117018059967332380)))) (node (node (node (node (lf 1335443) (lf 8855274920576303972398) (lf 1335443) (lf 1335443)) (node (lf 4228325427) (lf 990906277163565076) (lf 4228325427) (lf 4228325427)) (lf 811043) (lf 3227975)) (node (node (lf 10134659219) (lf 9150503897146556252218) (lf 10134659219) (lf 10134659219)) (node (lf 1564849) (lf 118759067680816) (lf 1564849) (lf 1564849)) (lf 909355) (lf 3359103)) (node (node (lf 12148056227) (lf 9371972927815693402198) (lf 12148056227) (lf 12148056227)) (node (lf 1679563) (lf 15570108510) (lf 1679563) (lf 1679563)) (lf 811091) (lf 1116994971095728186)) (node (node (lf 1062952877964951692) (lf 1859678) (lf 1062952877964951692) (lf 1062952877964951692)) (lf 14430134419) (lf 17114775790) (lf 927840484519739420))) (node (node (node (lf 319495) (lf 1144009971320225838) (lf 319495) (lf 319495)) (node (lf 11511308765289616048152) (lf 104463671476246) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 8707908163813707907236) (lf 3178841)) (node (node (lf 1237015) (lf 1035930175722487866) (lf 1237015) (lf 1237015)) (node (lf 97926681079912863791333380) (lf 891816086621175868) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 925805) (lf 117656804573212)) (node (node (lf 8486285992611741450374) (lf 9150621013826612281444) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 121510062301381) (lf 16443547829) (lf 1117005966346223694)) (node (node (lf 8781505959783715651726) (lf 127552744914956) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 103367511432038939215151174) (lf 3195149) (lf 1144016568389681180))) (node (node (node (lf 1006739467) (lf 8855274923874838855732) (lf 1006739467) (lf 1006739467)) (node (lf 855787295844155546) (lf 118757591285786) (lf 855787295844155546) (lf 855787295844155546)) (lf 1908841) (lf 3424615)) (node (node (lf 1269899) (lf 9371873843126332932172) (lf 1269899) (lf 1269899)) (node (lf 118211393151171) (lf 114361960628286) (lf 118211393151171) (lf 118211393151171)) (lf 8523735143) (lf 1026916381478387758)) (node (node (lf 12416524455) (lf 15234924564) (lf 12416524455) (lf 12416524455)) (lf 114912858300615) (lf 17114783959) (lf 139646903238752)) (node (node (lf 434227) (lf 96766553096206) (lf 434227) (lf 434227)) (lf 6510288983) (lf 3195163) (lf 1026938369496236060))) (node (node (node (lf 9961448974183116652550) (lf 8486466143189543338036) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8523341871) (lf 103365233573926) (lf 8523341871) (lf 8523341871)) (lf 132506789388489) (lf 3506547)) (node (node (lf 10403111055) (lf 1080977167783559246) (lf 10403111055) (lf 10403111055)) (node (lf 7047094345) (lf 114362497499206) (lf 7047094345) (lf 7047094345)) (lf 1974385) (lf 1080962875541815348)) (node (node (lf 12550791339) (lf 1022421581634715708) (lf 12550791339) (lf 12550791339)) (lf 62128917192721) (lf 1121531563521802424) (lf 1144046255673950320)) (node (node (lf 11363464596172608782372) (lf 972855591146553358) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14765605018) (lf 3408183) (lf 1117024657037197340))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7896017207143898185774) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915996995749) (lf 84672327663636) (lf 103915996995749) (lf 103915996995749)) (lf 69825498701903) (lf 3359035)) (node (node (lf 927837190347636870) (lf 1144013269855109172) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 17114325167) (lf 14765309990) (lf 17114325167) (lf 17114325167)) (lf 136905372803241) (lf 3424633)) (node (node (lf 11208532131) (lf 8855473096552094679118) (lf 11208532131) (lf 11208532131)) (node (lf 15638012103) (lf 972891875030270032) (lf 15638012103) (lf 15638012103)) (lf 132507191877809) (lf 1144013270459334708)) (node (node (lf 11879669901) (lf 15235268670) (lf 11879669901) (lf 11879669901)) (lf 114912791199944) (lf 25502253116) (lf 810743593928343580))) (node (node (node (lf 106501) (lf 927837187193028654) (lf 106501) (lf 106501)) (node (lf 4228276263) (lf 127553281785876) (lf 4228276263) (lf 4228276263)) (lf 1876069) (lf 3244369)) (node (node (lf 14161207443) (lf 8486430117691059191866) (lf 14161207443) (lf 14161207443)) (node (lf 104466222612656) (lf 104465953177656) (lf 104466222612656) (lf 104466222612656)) (lf 1941707) (lf 3506559)) (node (node (lf 15369412773) (lf 9372026971011221946454) (lf 15369412773) (lf 15369412773)) (lf 1663171) (lf 2007251) (lf 1080976069681348684)) (node (node (lf 26941189316623) (lf 6051198665889813790732) (lf 26941189316623) (lf 26941189316623)) (lf 5973254165) (lf 3162371) (lf 1080962874132037660))) (node (node (node (lf 1630343) (lf 8855473078959908634670) (lf 1630343) (lf 1630343)) (node (lf 136351858458792) (lf 114359276273686) (lf 136351858458792) (lf 136351858458792)) (lf 108203214782563847118798918) (lf 3375457)) (node (node (lf 3825410071) (lf 8855464078357723643962) (lf 3825410071) (lf 3825410071)) (node (lf 8412634141899923931268) (lf 972880879913992252) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16175177957) (lf 136348502523932)) (node (node (lf 2751782949) (lf 9150666050922397696102) (lf 2751782949) (lf 2751782949)) (lf 130306155323533) (lf 991351) (lf 117656804655190)) (node (node (lf 1369121227842846736) (lf 82472901722126) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 135804250415303) (lf 3260687) (lf 1035940071326973980))) (node (node (node (lf 10403029131) (lf 8412634130898297126964) (lf 10403029131) (lf 10403029131)) (node (lf 4094124085) (lf 8560118002699601379364) (lf 4094124085) (lf 4094124085)) (lf 66528037642341) (lf 3359083)) (node (node (lf 33537051025429) (lf 9371909871923351961676) (lf 33537051025429) (lf 33537051025429)) (node (lf 8486430125394151096454) (lf 14765506622) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7449731119) (lf 1116988373152940039)) (node (node (lf 12416589993) (lf 1022418281489170468) (lf 12416589993) (lf 12416589993)) (lf 1071971074416656526) (lf 1693419988264484952) (lf 1117018059967332359)) (node (node (lf 12148170915) (lf 103363622961166) (lf 12148170915) (lf 12148170915)) (lf 103972048137830297584074776) (lf 3195173) (lf 125351037239324)))) (node (node (node (node (lf 1597573) (lf 9371756733043346669614) (lf 1597573) (lf 1597573)) (node (lf 134702322458773) (lf 91269397528596) (lf 134702322458773) (lf 134702322458773)) (lf 1585320401457315920) (lf 3522875)) (node (node (lf 3288473613) (lf 9372026952319524274228) (lf 3288473613) (lf 3288473613)) (node (lf 17114325179) (lf 101166881374256) (lf 17114325179) (lf 17114325179)) (lf 9150634525732254580904) (lf 3375485)) (node (node (lf 12013854883) (lf 9372062995410194464846) (lf 12013854883) (lf 12013854883)) (node (lf 14564335817) (lf 13959413840) (lf 14564335817) (lf 14564335817)) (lf 8892402629997261095088) (lf 102263507648570)) (node (node (lf 12684927117) (lf 15235334214) (lf 12684927117) (lf 12684927117)) (lf 131955422757064) (lf 25502253116) (lf 1026916379263352860))) (node (node (node (lf 1155205) (lf 8855401021365870575662) (lf 1155205) (lf 1155205)) (node (lf 11437512784544570687526) (lf 91269531746326) (lf 11437512784544570687526) (lf 11437512784544570687526)) (lf 13134568224772871192612) (lf 3473749)) (node (node (lf 1946329107) (lf 963872581281824826) (lf 1946329107) (lf 1946329107)) (node (lf 13624713411) (lf 14765457464) (lf 13624713411) (lf 13624713411)) (lf 1958059) (lf 136348368306183)) (node (node (lf 6912532515) (lf 1144039658134208608) (lf 6912532515) (lf 6912532515)) (lf 44535388872717) (lf 2023603) (lf 113258758144078)) (node (node (lf 91277957943850287122169894) (lf 103363488743436) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 186922882859028) (lf 3383707) (lf 927843783054671900))) (node (node (node (lf 1106053) (lf 9372062977818008420398) (lf 1106053) (lf 1106053)) (node (lf 11584834534455804051482) (lf 127553416003606) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 128108608413863) (lf 3490145)) (node (node (lf 5973155865) (lf 9150620990736868098106) (lf 5973155865) (lf 5973155865)) (node (lf 56630687948871) (lf 1044938474623057980) (lf 56630687948871) (lf 56630687948871)) (lf 1941733) (lf 837765197128482862)) (node (node (lf 3288670245) (lf 1022408384407977998) (lf 3288670245) (lf 3288670245)) (lf 52232238784583) (lf 7986798679) (lf 1080981567373705302)) (node (node (lf 132503030849705) (lf 6936723447322287325198) (lf 132503030849705) (lf 132503030849705)) (lf 1108004270019068102) (lf 3227925) (lf 963883575726948380))) (node (node (node (lf 7453250302387237781643) (lf 9371864822732938641460) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1548475) (lf 6936768496512700645414) (lf 1548475) (lf 1548475)) (lf 132506789404901) (lf 3408241)) (node (node (lf 1279055281468424204) (lf 9372026965513663807564) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 5436416071) (lf 891820484667686980) (lf 5436416071) (lf 5436416071)) (lf 16175194287) (lf 837768495663366196)) (node (node (lf 3959808043) (lf 1022425978204897318) (lf 3959808043) (lf 3959808043)) (lf 44535523156041) (lf 1693419987324829752) (lf 1080990363332509798)) (node (node (lf 837768498751226002) (lf 104463134605326) (lf 837768498751226002) (lf 837768498751226002)) (lf 136354006221000) (lf 3457327) (lf 139646433230876)))) (node (node (node (node (lf 1204363) (lf 837765194645454894) (lf 1204363) (lf 1204363)) (node (lf 9002839869819446395028) (lf 103364025614356) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 827491) (lf 3195205)) (node (node (lf 1543675923) (lf 918836585008037946) (lf 1543675923) (lf 1543675923)) (node (lf 1564861) (lf 107763951239216) (lf 1564861) (lf 1564861)) (lf 893027) (lf 3473789)) (node (node (lf 55528894308389) (lf 1144031961552781398) (lf 55528894308389) (lf 55528894308389)) (node (lf 5302231115) (lf 127557845188696) (lf 5302231115) (lf 5302231115)) (lf 974947) (lf 1035930177937129530)) (node (node (lf 1062946280492531852) (lf 124809066037336) (lf 1062946280492531852) (lf 1062946280492531852)) (lf 679955) (lf 1720444884563509310) (lf 1144009971319816220))) (node (node (node (lf 1105927) (lf 1035923578652721198) (lf 1105927) (lf 1105927)) (node (lf 8120639541) (lf 7969840199041750106134) (lf 8120639541) (lf 8120639541)) (lf 134705543946405) (lf 3424599)) (node (node (lf 98966046916740) (lf 9150548933142830039098) (lf 98966046916740) (lf 98966046916740)) (node (lf 8338874188302428700867) (lf 104466221613116) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1071986468854513834) (lf 102263507337244)) (node (node (lf 127005338443943) (lf 1117024657037197408) (lf 127005338443943) (lf 127005338443943)) (lf 114912724082885) (lf 1108019663920054450) (lf 1080977169192976462)) (node (node (lf 7010555477762724118670) (lf 118756651761676) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 52232775720983) (lf 3260681) (lf 1035930175722176540))) (node (node (node (lf 1646725) (lf 837768493180338228) (lf 1646725) (lf 1646725)) (node (lf 103916399648923) (lf 846761398649716762) (lf 103916399648923) (lf 103916399648923)) (lf 8781695141208057757862) (lf 3457381)) (node (node (lf 1270030489893355530) (lf 9372062984415078187066) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 118211393167559) (lf 891817186132803646) (lf 118211393167559) (lf 118211393167559)) (lf 8523751535) (lf 963865986829303854)) (node (node (lf 7046897705) (lf 1022418280415428628) (lf 7046897705) (lf 7046897705)) (lf 52232104501263) (lf 16712130791) (lf 1144031962157006934)) (node (node (lf 1974449) (lf 6936768483318561112078) (lf 1974449) (lf 1974449)) (lf 1108004270018969750) (lf 3293463) (lf 1117005965339246620))) (node (node (node (lf 13758472331) (lf 9150512901047276126260) (lf 13758472331) (lf 13758472331)) (node (lf 4228341807) (lf 8560118003799113007142) (lf 4228341807) (lf 4228341807)) (lf 132506789404841) (lf 3359091)) (node (node (lf 1237135) (lf 8855401038958056620110) (lf 1237135) (lf 1237135)) (node (lf 5973286981) (lf 13154107460) (lf 5973286981) (lf 5973286981)) (lf 17114718415) (lf 1026919680013271092)) (node (node (lf 1532075) (lf 15235153968) (lf 1532075) (lf 1532075)) (lf 62128917192783) (lf 136904835801273) (lf 1144040758250029158)) (node (node (lf 33538930286613) (lf 107761669537806) (lf 33538930286613) (lf 33538930286613)) (lf 14832722075) (lf 3424565) (lf 1144039658134208540)))) (node (node (node (node (lf 1597587) (lf 9150422825756193669166) (lf 1597587) (lf 1597587)) (node (lf 3825623079) (lf 114359142055956) (lf 3825623079) (lf 3825623079)) (lf 1876195) (lf 3260743)) (node (node (lf 10403094675) (lf 9371864826031473524794) (lf 10403094675) (lf 10403094675)) (node (lf 12685090993) (lf 14765391920) (lf 12685090993) (lf 12685090993)) (lf 811051) (lf 3383707)) (node (node (lf 15369281699) (lf 8855473100950141190230) (lf 15369281699) (lf 15369281699)) (lf 13758980235) (lf 811059) (lf 1116994970222804999)) (node (node (lf 1433647) (lf 15571116136) (lf 1433647) (lf 1433647)) (lf 1728707) (lf 140204243271870) (lf 963869282075574300))) (node (node (node (lf 581639) (lf 8486529190285791756334) (lf 581639) (lf 581639)) (node (lf 12416622761) (lf 107762206408726) (lf 12416622761) (lf 12416622761)) (lf 9003056068993060733092) (lf 3277145)) (node (node (lf 10256777027746147745798) (lf 1080966172667281466) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 112713432342723) (lf 108864268189756) (lf 112713432342723) (lf 112713432342723)) (lf 7584194637) (lf 9060483100)) (node (node (lf 1035920284480454790) (lf 9371981942711529554020) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 130306155323589) (lf 2023543) (lf 1144027563976278094)) (node (node (lf 8781505959783715618958) (lf 8559955861018387841038) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 103367511432038939215151126) (lf 3244301) (lf 927853678659469340))) (node (node (node (lf 1812045835) (lf 9150422829054728552500) (lf 1812045835) (lf 1812045835)) (node (lf 846779546229620890) (lf 14765211674) (lf 846779546229620890) (lf 846779546229620890)) (lf 62129454243941) (lf 3457383)) (node (node (lf 1532059) (lf 963882476886474828) (lf 1532059) (lf 1532059)) (node (lf 127007486173379) (lf 990910678028714046) (lf 127007486173379) (lf 127007486173379)) (lf 7449927759) (lf 1035923580733145134)) (node (node (lf 15637749927) (lf 1022420479572934678) (lf 15637749927) (lf 15637749927)) (lf 131405666967751) (lf 16577781975) (lf 139647037456480)) (node (node (lf 3959857203) (lf 8560117990604973473806) (lf 3959857203) (lf 3959857203)) (lf 8120901719) (lf 3277083) (lf 1035945568885194780))) (node (node (node (lf 9961593089371192508422) (lf 8855401024664405458996) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12819325103) (lf 8560145025396877279270) (lf 12819325103) (lf 12819325103)) (lf 132506789388457) (lf 3539315)) (node (node (lf 12819062927) (lf 1117005965339394126) (lf 12819062927) (lf 12819062927)) (node (lf 7047159881) (lf 972886377472131142) (lf 7047159881) (lf 7047159881)) (lf 62129454063665) (lf 1116991672560844852)) (node (node (lf 11745452171) (lf 12617277500) (lf 11745452171) (lf 11745452171)) (lf 101553310987325458780586000) (lf 9187586568371679461560) (lf 1144046255808168048)) (node (node (lf 11363464596172608782356) (lf 118756785979406) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14094516378) (lf 3424567) (lf 1144046255204073500))))) (node (node (node (node (node (lf 1138821) (lf 8486313017503677579310) (lf 1138821) (lf 1138821)) (node (lf 103916265447573) (lf 7231862348601457147924) (lf 103916265447573) (lf 103916265447573)) (lf 69825364418639) (lf 3391803)) (node (node (lf 1140973581) (lf 9371972909123995729972) (lf 1140973581) (lf 1140973581)) (node (lf 2089151) (lf 11140841510) (lf 2089151) (lf 2089151)) (lf 9150666052579048063176) (lf 3449251)) (node (node (lf 11476967587) (lf 9371981930616901648462) (lf 11476967587) (lf 11476967587)) (node (lf 14027399365) (lf 118761215164496) (lf 14027399365) (lf 14027399365)) (lf 132507057660081) (lf 918836587491065914)) (node (node (lf 12684976293) (lf 15235317828) (lf 12684976293) (lf 12684976293)) (lf 1080978823360118984) (lf 3113020) (lf 837765192095219740))) (node (node (node (lf 172037) (lf 9150512897748741242926) (lf 172037) (lf 172037)) (node (lf 4228276247) (lf 90170020102166) (lf 4228276247) (lf 4228276247)) (lf 57731139018789) (lf 3342673)) (node (node (lf 12013756563) (lf 8855364999165921312826) (lf 12013756563) (lf 12013756563)) (node (lf 1597507) (lf 891813887597920312) (lf 1597507) (lf 1597507)) (lf 1941675) (lf 9059926021)) (node (node (lf 8412526037914533249156) (lf 9372062999808240975958) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1663115) (lf 2007219) (lf 1144026464464650316)) (node (node (lf 34637904994319) (lf 81373255860236) (lf 34637904994319) (lf 34637904994319)) (lf 186922882973764) (lf 3416479) (lf 1116991671687872540))) (node (node (node (lf 204817) (lf 9371981913024715604014) (lf 204817) (lf 204817)) (node (lf 1531963) (lf 118757322850326) (lf 1531963) (lf 1531963)) (lf 108203214782563847118798886) (lf 3408225)) (node (node (lf 5972893719) (lf 9150611983537613340730) (lf 5972893719) (lf 5972893719)) (node (lf 1026930679425286276) (lf 118759872987196) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16175177933) (lf 139646903238684)) (node (node (lf 3288670247) (lf 9372026979807314968678) (lf 3288670247) (lf 3288670247)) (lf 121509793800333) (lf 8523800679) (lf 1026938369496236039)) (node (node (lf 1369155862660448272) (lf 84671925010446) (lf 1369155862660448272) (lf 1369155862660448272)) (lf 119311441649815) (lf 3326223) (lf 1080976068271767580))) (node (node (node (lf 11476770955) (lf 8486421107193269551156) (lf 11476770955) (lf 11476770955)) (node (lf 4094124061) (lf 103365099356196) (lf 4094124061) (lf 4094124061)) (lf 62129454227497) (lf 3457387)) (node (node (lf 33537051025421) (lf 1117004865827766348) (lf 33537051025421) (lf 33537051025421)) (node (lf 8486466154191170060422) (lf 12751454270) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16175194343) (lf 1116988374160179246)) (node (node (lf 15637815465) (lf 1022420480512458788) (lf 15637815465) (lf 15637815465)) (lf 1071971074416623758) (lf 1693419988264484920) (lf 1144039658604183652)) (node (node (lf 12148170899) (lf 7231979438893234110478) (lf 12148170899) (lf 12148170899)) (lf 136903762043081) (lf 3326247) (lf 126450683084828)))) (node (node (node (node (lf 1138823) (lf 7527109347266800336942) (lf 1138823) (lf 1138823)) (node (lf 6936804533563976614036) (lf 96766955749396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 193520556818520) (lf 3350935)) (node (node (lf 5435957261) (lf 9372062981116543303732) (lf 5435957261) (lf 5435957261)) (node (lf 17114325167) (lf 846773493277622320) (lf 17114325167) (lf 17114325167)) (lf 9150666052579047833768) (lf 3391869)) (node (node (lf 12013887651) (lf 1035945568885276758) (lf 12013887651) (lf 12013887651)) (node (lf 15638077641) (lf 127557308317776) (lf 15638077641) (lf 15638077641)) (lf 1085498367919390896) (lf 102263641866298)) (node (node (lf 15906349221) (lf 13959454800) (lf 15906349221) (lf 15906349221)) (lf 1728595) (lf 2089087) (lf 1035923578652311580))) (node (node (node (lf 1220741) (lf 9150548926545760272430) (lf 1220741) (lf 1220741)) (node (lf 11437512784544167936022) (lf 96767089967126) (lf 11437512784544167936022) (lf 11437512784544167936022)) (lf 130307766132933) (lf 3490133)) (node (node (lf 3557007381) (lf 8412679170193105797178) (lf 3557007381) (lf 3557007381)) (node (lf 14161584323) (lf 12348801080) (lf 14161584323) (lf 14161584323)) (lf 1859787) (lf 95666437472284)) (node (node (lf 6912598055) (lf 1080990361923141728) (lf 6912598055) (lf 6912598055)) (lf 12249124497688531386436) (lf 1859795) (lf 1026933973664432206)) (node (node (lf 91277957943849737030778894) (lf 855760901323079692) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1761367) (lf 3178761) (lf 963872580610506780))) (node (node (node (lf 1384583) (lf 7527109350565335220276) (lf 1384583) (lf 1384583)) (node (lf 11584834534455803985946) (lf 91269800181786) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 135805189808295) (lf 3514795)) (node (node (lf 1269787) (lf 9371981919621785370682) (lf 1269787) (lf 1269787)) (node (lf 98530627489893313900199942) (lf 12617236540) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1941709) (lf 837765197262700590)) (node (node (lf 3825541157) (lf 936826794463068174) (lf 3825541157) (lf 3825541157)) (lf 44535523106831) (lf 974951) (lf 1117010363385823239)) (node (node (lf 16174686383) (lf 7674593210272011567118) (lf 16174686383) (lf 16174686383)) (lf 972895731106496662) (lf 3162391) (lf 113256140750876))) (node (node (node (lf 1155085) (lf 7896134304032744914996) (lf 1155085) (lf 1155085)) (node (lf 12685107381) (lf 8560081975002093977638) (lf 12685107381) (lf 12685107381)) (lf 136904835916005) (lf 3441009)) (node (node (lf 1269911) (lf 9372062994310682837068) (lf 1269911) (lf 1269911)) (node (lf 5973286983) (lf 936856480941473860) (lf 5973286983) (lf 5973286983)) (lf 17114718439) (lf 918833288956182580)) (node (node (lf 10994520702000933650442) (lf 936839988602601510) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 53331750412365) (lf 136905775325369) (lf 1080990363466727526)) (node (node (lf 1482805) (lf 7305793436785970806798) (lf 1482805) (lf 1482805)) (lf 136354006221000) (lf 3178801) (lf 1035953265466703900)))) (node (node (node (node (lf 1335435) (lf 8412553062806469427246) (lf 1335435) (lf 1335435)) (node (lf 9002857884217955877012) (lf 104463537258516) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 843875) (lf 3293509)) (node (node (lf 1812111379) (lf 8412634134196832010298) (lf 1812111379) (lf 1812111379)) (node (lf 12819308721) (lf 108863462883376) (lf 12819308721) (lf 12819308721)) (lf 892971) (lf 3506557)) (node (node (lf 10773132748219717271556) (lf 8486529212276024311894) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13893214411) (lf 1802334) (lf 13893214411) (lf 13893214411)) (lf 974931) (lf 1080966174076698682)) (node (node (lf 1062952877965000844) (lf 14496325720) (lf 1062952877965000844) (lf 1062952877965000844)) (lf 1761491) (lf 1720444884026638398) (lf 837768490630152220))) (node (node (node (lf 122887) (lf 1080959575597514798) (lf 122887) (lf 122887)) (node (lf 8120639529) (lf 846759199626461206) (lf 8120639529) (lf 8120639529)) (lf 9003074085041039229124) (lf 3473751)) (node (node (lf 98966046916740) (lf 9371909862027747311674) (lf 98966046916740) (lf 98966046916740)) (node (lf 1613893) (lf 107764756545596) (lf 1613893) (lf 1613893)) (lf 1941613) (lf 102263641554972)) (node (node (lf 127005338427555) (lf 1144046255204073568) (lf 127005338427555) (lf 127005338427555)) (lf 114912724082829) (lf 16712114405) (lf 1080977169327194190)) (node (node (lf 8781505959783715651750) (lf 14765096972) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 48934106488855) (lf 3293449) (lf 1080966172666970140))) (node (node (node (lf 1646761) (lf 8412553066105004310580) (lf 1646761) (lf 1646761)) (node (lf 855787295844221098) (lf 103364428267546) (lf 855787295844221098) (lf 855787295844221098)) (lf 9076843046387410583718) (lf 3359079)) (node (node (lf 1269907) (lf 7896134317226884448332) (lf 1269907) (lf 1269907)) (node (lf 127007486189767) (lf 108864402407486) (lf 127007486189767) (lf 127007486189767)) (lf 7584211023) (lf 95666437881902)) (node (node (lf 11342766245) (lf 1022420479438716948) (lf 11342766245) (lf 11342766245)) (lf 100949364644900102929465414) (lf 16712130775) (lf 126452897726560)) (node (node (lf 16174686377) (lf 7674638246268285353998) (lf 16174686377) (lf 16174686377)) (lf 1108003719927611542) (lf 3326231) (lf 1144027563506122780))) (node (node (node (lf 112159649513604) (lf 9371873829932193398836) (lf 112159649513604) (lf 112159649513604)) (node (lf 8523341883) (lf 101166210285606) (lf 8523341883) (lf 8523341883)) (lf 136904835915977) (lf 3391859)) (node (node (lf 1564823) (lf 9150548944137946316878) (lf 1564823) (lf 1564823)) (node (lf 7047028805) (lf 127556503011396) (lf 7047028805) (lf 7047028805)) (lf 17114718383) (lf 1026919677798285319)) (node (node (lf 1400971) (lf 1022420481854636088) (lf 1400971) (lf 1400971)) (lf 62128917192781) (lf 1121531563521933528) (lf 1117024657909678192)) (node (node (lf 31339638464533) (lf 108861181181966) (lf 31339638464533) (lf 31339638464533)) (lf 14765670602) (lf 3506485) (lf 1080990361923141660)))) (node (node (node (node (lf 1597603) (lf 9371783754641110941742) (lf 1597603) (lf 1597603)) (node (lf 4228325415) (lf 118757188632596) (lf 4228325415) (lf 4228325415)) (lf 1892579) (lf 3342663)) (node (node (lf 12013707411) (lf 7896134307331279798330) (lf 12013707411) (lf 12013707411)) (node (lf 1548473) (lf 11811930160) (lf 1548473) (lf 1548473)) (lf 13355938164704931299370) (lf 3408255)) (node (node (lf 125906229436579) (lf 9150621006130030886998) (lf 125906229436579) (lf 125906229436579)) (lf 13893198019) (lf 1666396739890462770) (lf 1116994971229945914)) (node (node (lf 26941189349415) (lf 7010402336126691033100) (lf 26941189349415) (lf 26941189349415)) (lf 1728659) (lf 17114775742) (lf 98962489376796))) (node (node (node (lf 1171591) (lf 8855464071760653877294) (lf 1171591) (lf 1171591)) (node (lf 16711622837) (lf 891795195900248086) (lf 16711622837) (lf 16711622837)) (lf 9003074083391570215076) (lf 3342681)) (node (node (lf 14429642899) (lf 1116994970223116346) (lf 14429642899) (lf 14429642899)) (node (lf 125907840311491) (lf 936852082894962748) (lf 125907840311491) (lf 125907840311491)) (lf 893029) (lf 126452897726492)) (node (node (lf 1035923583082487942) (lf 9150666049822886068324) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 114912724033677) (lf 8523817079) (lf 1144027564110495822)) (node (node (lf 8781505959233624260750) (lf 81373390077966) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 103367511405016791359471638) (lf 3162383) (lf 963882476215304220))) (node (node (node (lf 2885787659) (lf 9371783757939645825076) (lf 2885787659) (lf 2885787659)) (node (lf 855786745484361882) (lf 10335535130) (lf 855786745484361882) (lf 855786745484361882)) (lf 66527500755045) (lf 3506535)) (node (node (lf 12550627475) (lf 8486466156383682871372) (lf 12550627475) (lf 12550627475)) (node (lf 127008023044291) (lf 972881979425620030) (lf 127008023044291) (lf 127008023044291)) (lf 7449927727) (lf 1080959577006932014)) (node (node (lf 11879653541) (lf 1022425977131155478) (lf 11879653541) (lf 11879653541)) (lf 1071971074416656582) (lf 1144050661371723990) (lf 1035953267547095140)) (node (node (lf 483379) (lf 101164599672846) (lf 483379) (lf 483379)) (lf 66526963769431) (lf 3375389) (lf 1080981565829988380))) (node (node (node (lf 11745222795) (lf 9150548929844295155764) (lf 11745222795) (lf 11745222795)) (node (lf 1564859) (lf 104464745218086) (lf 1564859) (lf 1564859)) (lf 136904835899593) (lf 3252619)) (node (node (lf 104463940632718) (lf 1144027563506270286) (lf 104463940632718) (lf 104463940632718)) (node (lf 13490512069) (lf 118760544075846) (lf 13490512069) (lf 13490512069)) (lf 13577312605488510992464) (lf 1116991671687872519)) (node (node (lf 12550758563) (lf 15235252284) (lf 12550758563) (lf 12550758563)) (lf 132505178595533) (lf 1121531562716496056) (lf 1144050653720461432)) (node (node (lf 11363464594523139899412) (lf 9530228750) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1810636) (lf 3473719) (lf 1144050653250650140))))))
set_option maxRecDepth 524288 in
private def p21609 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd4c33985ed0de130666148c2c8bdb17b432e84eb035a30642234c2d809a014c0058139182a09cc610803317ee30b436d87110ebe2cbc0ea8417025e153c26f860b17fa19cc22d865d088d30b60ed8273184200b401884bf185a1b340ea819502d61812616c04d00a6002c09c8c1504e6308401680311856303660681d5032a05ac27184bf172230b2617c12f088d30b65e087129857154c5e94c29805a00c41308c2783aa066a612c4e31721308e29283c30af530360198bf7181a1d9a610c031005a307260fc4bf0b09305620f8c14983b07540ba81949837154c5ff4c1988b607042854c1794ce28540fb8aa2965f05b45974c1588e215545fd4c13825207040d64c1188e2303e273850a9723161428ccb910a31188e3398622981b12fc39086e902da302e0ee8605849616b62d68604981305b413a824a980f00b401881cb02e20652602c23f180709c41074c01895a143a5ffc4e90b392ff601680310a1612b40ca4a7383aa142a530c0310066298453a842714e52fee273845297f313b40e7850a97ef107429b8479086d1956339865480fb00dc03e45e589b611122d9c67f0b66012a08bc04b0bca045a329c5850c77194c34386928b9f18ec34485ce8cef1a4433b851e8b971a2c2e54bf5812a02f22fec6870bf919e634386790a3d17ce34885f28b7f1a242df4bf397c6182a2ddc68b0b752fc631483a88bcb17942d845fb966617ea5f7c29d0a151dae3b3876b00b1075e0eb805897db072c27681ba97d705cc0104be98ab213bc2ce4be784ee193231ac6870c691836308860c97cb07240db4be38ce619725cdc3db16251a6e13b8b9a8a331a6c30285930a32092a5f0c76f0d192f7e1fe852b0b452f763488646973b105c5ce4bdb8a8e136c2c84bd9859a11121b1c37f06c5180e18580588bb31a242ec45b58b6a012a114c6410c0506be11481ae85170a2c2d04bd7889a12325eac4d50b21199e276850e893f199c24f4bd389d2166a5e8c4c906422f0a5e7c55b0b352ece29981e903d62ecc1fe45a78b4e1a3a2d6c5ad0d1a16125e6c08306c92f2e29685a28b2f13842cb4bc989d216825bfc4eb16fd19362a585948b5716ac3264bc789aa2d221dec3db07790f5606e8b28879f0f5429583ce978b138c2a5827b0b252f0e27584b486470c8c18f80209783160c2d48bbf8a8e136c2c94449882e11225dec3170cb12eee0ae8157087119962d68665093d2ee62c58bb7893e1a3434e8664976b0c9c5d9c32500412ec618e831900412ebe22e8446975b196c3504bab8842108c0104ba984fe097a5d3c549080e16425d2c6950c4319cc3104ba38a022e8634786910cd92e7e58f866a8cb3133c5bf460789aa164a2f5c08302f60a240dd45a997221a6a1a9c4170c0e182c2d385a90bd6196433381af08920d4c24f465b8d0e196a5cec2cd089118de32e86730c6d2e6e0ef824a973305b40ef8252972f0e441dd4b95872e0fda5c9c39707ad2e4634e868c971f19cc2f64b8d827213cc09e4b8b808604e42798b6a8b6b19a42da4b8985560b9210cc03102ae0414093420f841e149c10c4b87872e0fe204fc0a1013e14d25c2c1e304ad2e0e017853901712dce226830516e50ac602282b1062e0b8a5c0c15902ae064a5bfc17509692df6278831709692dce0218b7296f7010c0ad805896f301dc5bbc171099e2dd618d84b496e704f400f82e696e30114182805896df01dc267819296db0a641518a928bcb1a2c2f24b6b82ae010c082813c96d3010c0ac813e8c331a2430c4b678aa62d7627b82850b392cb61218058963b0c3c02c491d923a162c34685ad0c0a19d4125849d0a3d247624a84970a3e092c33c86870c11241606e884584fe2d3205bc09b016d1fde1c883db077518c63fb89470c6209cc2a58845123a100c2ca869b0b5a1a3413f8b59119521164a388450c6123a627c8368908b0e5c139827f0506232c42284e302da2d8c0678b2b07fa241418d88e89613035c06d802095c70c94172476f8d3a1812318c7f7128e1dbc3b68631019e035c06d80dd11962c245ae8ae3163a100c48e8b2d108a2d9613c84e302da2d8e0ef854b04a62d8659a8592965b020c27c836506d20c0416d8021084605e425a834107192c763fb8b2d0c612b8e58e8ae296bb1fdc3188905080a2cb606e88cb019e099c5964ae384ee2b8a474c38911d20dbc5adc40516192d3e59e840c96130c6c19083f511d22414202836f07122c22318cb5b0b5a18c434d8b4f16ba0ff4190890516bf13845a44b5d969e0e3c1cb891d0a920f6c2c883bd09c2138c05d8905108a020c07f4b5b969a232c3468b5984ce161a5abc25f16ab12cc0bf8181091312241fe4b5385b600825a8c36f08212d3e2028403120a2cac48e4b4d82ea09b412d4b2d84ee2cb25a5c27909c605b42cb8b35049d2d262a58590968f078c10b4b4587b610325a1c41d086d2d0611f8212967f0c242bb4b3d963e19122c4c589092e092a59dc2bf00412ce61cb8b3786420fda598c32107f92cb659885ad0d1a2cb430385a70d3e165c2498584966b1a7c599c6910c0d2cc6302869b049a14642ca4b2f83ba092a596c24f092e1612595c32116530e5c1fe4b2789861612592c2870b412c8e0ef825096430aac17f8537058d2c7e34e869a963b100c1fb8397123912261ce839f0041121e24380570911) (ReplayFast.packedGroup 6 0x19403b4cc58162331405e451d8ab6167228ac5150a3a33762c98b350495336e033807696a702fc5a94ba39746160a301c0330c053366321856699af124c2c94cd58b721a02669c1df12393346030807c999f30e42c3468b85fe1a2a666cb4305821a2a665c17504b533262d48586998f0f6c0578391075133162e585d0998717d40fe4cc1815e07f265fc36f11c132f6260842c9977138c41b4cb987b60f8c4914cb7914e0dbc44c4cb589e215741708450996702bc3fe4b2f84ca2cba658c26d18d132be2a08678995b125c1284cab82e206ea654c171096910b615c842c84ab095429a4323864612d22cac5830b521652653c199068e10fa63bc59f0b4214b463b4ca58aba14d262dc4f118b5328e265853b1685115e29b8456994304bc1164c9f8aa6167a646c27d191932762ab8c969937154c64b4c9987ba0e9a64bc539047e15ea64ac1250871324e5d685ec992315742294c8f882e153c33c41818302096a646c17b1709322e1348586991316e43464c8780ae0fc2642c12f14fd0f0616583c099071a642c543bd87220ef25a0c53916813206259819698ff077c1264c7d84ce22f263dc26904ce216a63cc15b027d31de2568256831f063c25a4c75824a31ce266843e98e30a0462f4c6f83ba0942636c391074d31ae59e840e98d305d412b4c6783c614d2632c69f18c7169c2c14c61897e160a62fc1751709317608d819288af155422b4c5b85c20d7a62cc4f10a4a148417084510ae20f3262bc54907b63156627840e970b09ac5c24c53855e0b0a628c55909de166a619c27d18651a4611f85788c4b1a4c16586908c2318443124c4f8c8e19142d38b1f188b160c24985909777116c165845088af11bc2288457094213cc5dd8c45027131362d48584989713cc2284c49815e09a41d5858b188f18bc34b4c45820a10e2621c2ab05c52ee6614836f17721a5a620c58517c2093261fc3a5144530f6134858a98771874340443788fe10da160c4cb05822d0a61cc5a70d052e6618a8b9886af0dac1ab4c3788be159a61ac1bb037a05e409e4c3382f6095a618c45f16c713045b14c2f850a30b627b85a09853130c2c14c278ab62d72611c16d04ce162c60ecbe1049d2fd627a8bce97b30f7c5894bb98b5610325ccc16d04ce2ee25bcc167091517c60e880588b6f0f8c2b241c78b6e17c40e34b6f89862f025b1c2b908512b8e1ef85648d3b05b412946918c6a0eea1b0c4ab06c11a2e15582e68d130f742b2435389ca0d4a343c02d16f11a160168b6e886f107421b467f8a9a2f6233ec27716c519ee20b8ae28ceb14ac611467380722fd22f2c4170bc919c62648c268cd3132460e465782ca0162328c275173110a620a84288163009c0584445882e111215dc02b057501ce012807280e3009403840bd807202f203dc03700f504c601d8130859f00f416742d1807a0b42223c417088d193e34886508b731a742dc461d8d3a195a2e2c6690b89186e334861c8b9b19fc2e646118cfe186a2fcc6110bf1178e30885e28c73193c31c462f8c9e18ba2f0c64f0bc1127e339849e8cc719cc33846438d0e1a122fac6870be918ae343862a8c1f183c321463f8c1e18fa313c60f0c4d187e307861e8c83190433145f18c8217c230ac68b0c29176e34585da82df1a240b740058d12001228fc67d0a3d17a633d851e8b7319d428f416f8bd205ba025c5b9009516de2db804a8b6316c402545af8b5e012a198c2b909820cc40378199022610b25d7c4d3082e2eba215c415085510b620a842c86b701141ad4c0d884230325fdc41f17f52b661bf8ad89723131c5c84bed82e22fb2145c4f705152e2e0ab8b8a971b010c5c64bbb883a2eea5c4c045171117ae27c85ea974f13845d34b7382ba2dca09cc043027104ee021813a827b010c09e414180860502173c04505cd0b9602282e485c70114171413f808604fa03bc02d00ed04462118110856b108415a40b3805e02ca042c03f0109116620f8458816f00bc05b40c18082030205ac02f016902e601780b88873107421c443d883a10f222bc41f08ad115620f845488a7107c2294451883e1142093c031024d0b1601982c4858700cc16142c780660b1a164c033059110ee20e843a887f107421f4ad580622b525fbc4c517ed301e2648c06964300cc59045a5864212d2002c5a500093096097846115110ace1738421056614d21cdc39907360082571c4db088d0d6e1ad8ae29843148c2948576983714dc23c8576983301141e74b3f93da069453f44378a6e2cfc21b45818aae0f44292857a8aff15fc2908580981b0c0c18482b495b313ac18b836495ab013c009812693d327a456c834f15a92e46275837f0a1d0136603802f0062301402645ed882e137c2a78c2e809b30840198bf7185217b460d804d0d961bd43768701097e19760b6865c809b17b4614804c8cbb09e4612404d983630840198bf7009a1b6c388876703aa2ff413c84e31822116c597875f0c16105c2a386730cba30ba026cc1b184200b4026800b0062014c25f8139182a303436686e90dba07540ca827709b605ac5c84c0d9842303413a827b0e4130360268053001604e460a8c21005a00c46064bdd88261a3e5ee868e8bdb3084614803317ee0134005805304e604e460a8c190d961bd437686f9082a12fc0b681df049604bc2a784df0c16)) (q (ReplayFast.packedGroup 6 0x359e0f38d669b0718346c0c6990b0d35fe249849719b935f618883f09af70c6c5ca4d7985f202442d74d578616355a6bbc20b19e135d629b84389ae712941b244338866049a6b8c4c90a1935be25684b306d135b61a18cde9ad7128425681929ad3155c1eb4b1d82ce2c72225c44b06ba0b926b3c1e50041339e0828ce69acb13ac18b84c7096917ee0ef822f0bf6092a6b1c55b17fd0cbe18a832e9ac32e842814d5f8a4a14ac2bd4675879e155c33a83cc837b058414f8190836b06f425681b495fb047408849fb897633da036c07502ee01b22ecc9fb160a0d3c57e45c981aa17642e44c9585e60aa41a68c948c7b16d431e83e4938f131421c40a985c6271c17340a78152029a6a4c2a91a910d161a280769abb00ac17985b49ab70c0c02c498b80c2262a6acc56f0ae6027a0cdc33f00ed06460c884a70335355e219848c9aab113409e4d4b81c6352a163c30b058d354e1a380769aa30aac17f82c29a9f0cfc1c24d4d86120fa26a5c05d00e1352617682ce9a8f05a402c4d4580b6021c03e4d3f88f213142854d1380c601da64ac3b9059d2f5e0b18b70970713d42d04b73861a0fba536c009002201624fec10903d9272e4e580b293eb0bb41a6837c93972e0c04f42018402049a4e3c4f108a526fe033806909690b1621982c493170d3c03e4967805a01624b2c4f50b45258e1db80bc92ab025c0fb80b08417082c05c46a98d521f92497c92f12ca25dc0fc895492af07d406480b092a700c4016819880cb12c4298841d0846148c0cb819300ca254a300c5b50ac6180411d49538426049a0e3c0c5038d254604d80b2925f24bc4ab81f312a524be0fa81f712cd24ae0318117868601da080c101022d1e0668985008ecb0c0c1f847598ba602f204ec09d016917ae20e84230bd51d3e3a7892908ca24ba3a7c45f08c224aa39cc41d0846058c093471d930e0e944cc46ff883a108416346f783a605a42854065805e0192372c307067e0e32356c41d083e0144027848a8d531f9c22e87e88d17036c06b8baa8bd70584093444f8d422efa21ac98b132a0edc4b14065813a01945d5443189aa14fc2c943c98a763252051c03901462712106c4a1094e06ea101c219099a2d0a051c0a3007a27dc10183c713fa0f2410689bf089e27d459082ab079614ec21884351401113e10689bf007a27dc10183c7074a27f2106c3c9007a27dc10183c713fa028c01d89d3016e083410585390a76272c4ef83cb13ea113c500815d17ad113e2b184270ec90f2e15582c6879300f44fb8203078e27f401d89d300ae0b6417f813d13ea006c1d280b3137d080e01e89f7040627f41e482ff1a7d0f2610189fd007a27dc01d89d316e6280406080a3003a026c4df83cb086a14ec16383c8886b028c01d89d305a2277c2b186ff074a07dc4fa89cb086a0b1a1e5c03d13ee2c841e4c3a513e9080e01e89f70076274c5b98a0101460c0c06083ed013614e459085730a6e26fc4fa89df0432272c0fb84270ded028e01d89d3007a27dc4a88203078e0c0c060801d0146113c17342038076274c101815b02ba15fc4ef89fd1402158c0ac803d13ee03dc4f683c9079627fc2cf878104ee09ec3ac871d0dca10142f58738879300ec4e9820302b605742bf89df13fa28042b1874f07b61a2a101c951007a27dc01d89d30d5a277c10180c10036028c227813c840700ec4e9803d13ee25441e4810d027a03bc53682d9138e0b4414f820316f627944df80e50d51350e19083648d5b00ec4e9803d13ee2544356813d003604341e480c08d5b27f401d89d3007a27dc0208951089a113c5368a010146158c06086ad05b201621e4c3c9079614d26a0c15b02791a2e4fe803b13a600f44fb874307ba1d64536868b1a7f27d41d289bf01360302536c44d089e15da0f4c1ab14d905fe0f4817f04ad34f626582bf087d34762678198967b154c68e450787c614fc59e840e8a0b141c28284b49a77010401f80fe8d5f1ac4357827f16af03745d980dd16ad2ece2998bb29a73152c2c94c5b862e0dfc62d4d3786360fda69ac4e708e21422699c5c50bb934c662685908a27075c288c5130942144233fc4170cfd34be2c18c390ac934b62ad859e9a5718743464d298d2a198c27f4bb387fa0c9c5d94d27872e0f32692c2e10aba0f32691c46109fd34861ea80dd0966097a68fc4650ac92df620f8b7c987f2bd461f8b129a3b0a042ce4d1b819e346618d8b289a2f0c841af45f38be61a0a68ac5930936092a1d1c5f50c8619e40fe83a30ad1344e321866e9a2315742284d0f89d22f3a686c6830acd342e237857c9a130dbc1c48b0a9a0f116c0e085009a0b037c0598b468cdb049426681928c9f193c3364cd999b21a82681c4650851340658f859299ff066c0cb811b02ee008267ec2670b1933ee295857c99f312ec2c14cf784ca161259ecb3d0b2133d61cb8534992b133464a4b9f973e13fa679c631125d33c604f80b299530304051c0a5014614d22f3c31709f232a22e3c2cf085f187c2e34367894212ac1a442d182b60912098c44302620b4430f85e6867b10bc19e82c486c30d841b34cef86860e32654c4cf1951291e1dc8a46963713f458d4ced80ae0e2a675c4bb174533a625284b303250d1619b83450969029e053853499cf055c09c4ce5878e0302671c3af07d1338604e80b299bf) (q (ReplayFast.packedGroup 6 0x13842c187cf0d1a099c714469b8b261a6c34f849718c5316e273841f16ea05ac34d8c5b0a3e209234dc5930d361a7c13282670b4e1e7c6f88e0a9c5f399445d8e67118234b47174e678f62396c5df8bc115ca22f434f84bf07fe169c45c8c8b0b0e21541308c43024a0d1c3384e658a8a1ec45f488c11cb638bc57288bd07fe398c3468b1f0b26138462d88a09cc7322c7018df110a939865fc81b502ba30d272fc4bb115a22ec23086891cbb318c3414e37898a38da72bc30f070931e60ea82a50ac20fac4c28ae11cae0f744158c79190a243a72dc4d51aad39661908d8e9caf13b46c7817119d22dac0db4e5582e219b24c0c56107d6105c4c083dd121d38be2b083eb1c5e22b23c3c4650f0d36c66d885ec9ca70e441ee89810cf1094e24d82529ca3057409f4e4f825e373a726c6770cf21a7c3498cd69c97190c6c6821b1b51392627085909c8f14fc5ea4e458c5e0ea2721c1d5172133561c88cd49beb16e431486811be9390606783fc9c7f073c3334bf18a862fc266ec27909c605b466e4e3d81ae00825f8c39107ba16e45f84e3b810613e42ff84b3037510b6260842d16c6044c22d8d6b0a1538e656c83fe9c6f11b4285466589ca0c543324e35895a065a719c4c9032938c6349862b0751335e66b85829c5f0f745704e2d857e0ad26cbcd951b2e0fda715c68d1c532c7c3b78d149c4f117c33d4e258992065a711c4db0891307660e85868ecb0f443b283d69c4305b4128492988ca24a25ddc583177612ec45e4bbb8b06161c25d82670fd10eee2a183dd072218d432183bb17761a2267bc1dd191233da70fc4b9093d38766d48dc3121d367e0b88d9e8ac72b1c56885631545386e2ad85349c33105c26e8bb6840b081429a4e1787fe2ce26f7cdef16513856018802f042d36b63108655082a13046d683309c27020c0da4e1194422c441d28af2996705c426481cb19650a2606e82889c1f13ac1bf850c9c1b138c2c9482589c62092680cd010d19382e63087e48a3f13b45bb45158a2a147c33c860d0d42345228ac49d0a29209627088249c132b1c55b83a5142901ce02d808700e5363e2768d8e97570c241f840e181c2037c5d54e0789ee2dda5efc28d01ba2f7a702c37f062e0d22701cc6111713806277845099ab150c66a868885930c241644dff851e2fa26fec033006210fa6fbc2b71bed36be1c88dae9bf704140ca4df988b61a226fbc62b074d32be20b8cae9beb1a246f1cde3074d37ce22d850c8bf317e434c4df188da0f220c4c189041d37be5da8ded895e14d248ec1df12392ed60f28bb49bd7359c29a4d8d8722363248ec3911239341e09b8d0699f7149467d4de985f616ca6f3c2b9065d379605787009bc7116c15b8b429bc3044c0ca4ddf8aaa11426eec5270a5a15f25ccc4c309ca2e6248ec55112391e1e2b283a10f0d376e021804508b13766259819499a715146694dd7856e10ea6eac45b079223126e9c5db01a50e8e2a281db0745374622d83c9118d373e26984610a82111a6e6c6551b65372e266843a8163025c0584dc991860f2442c4dc78bce1aba6e2c02700560eaa6e1c4610a82159a6e0c811102632d440c4dbf9b62225a6c6c4171b1936f619083fa9b770dc41974db9864217fa6dbc327064a359c010811b042136d631785e899330e4464c45a589f216926d9c2b90f0d1a262a186889b4305c46d08cb31712064a6c6c54d0cf102ee05d83d68f0312e423287811b1936c622d83c882230794088445389de15642294daf87ba0ea26d6c16b093d0c2e18482c2822305cc08842af855e0c2a6d5c031005a0642185cc4307920c2c1614b75898e2dd25d9c17503c609bc12e4b5596aa2ecc12e44578a76115a5efc25f095a12cc5ef4b3b937e01da327c64f0a01189e237855508a5115e2658b43167610e2156c2ad05850df6025862706f90bfe29b846f08ae10e421e82ff0556132c1614da98a860f742b44da7808a0b7c010466b89560ff230ec61d0cd5369609b80209b47118449e4da1832e344c0da4cb3832e344c6554c3b996622325e6c54109a611842238c3b0acd2cee08f8b3a8bff13e45e6428982f60a2412f422d83aa132428741ad82da077c097822d035a2e3c2ff4c1389ce14346098bfa98bb05cc62e4d0789e606dc68384529b3f13b40e584c90a16064c22d8d9d822610ae25f842a976b14cc0f38bb507f9366e16e835e9b330fe41fd839f1b2f0c9c0104d95873a0c941fb465986361962088c11b02210d9627583649b2713240ba8192892305a42484d9188be17b26c7c171099212d26c6c4651b092dfe264832116fd362e25085210b39362662685929b0f33dc5f08b2e9b0b08d42a285669aaf12ec6c24ca78996329a032c4a300c904c6178813085670114159469b8a961a6a666c4cb1999145624c85149a73135469c4d55808201620dec1650379255606489549317022c4c54963818e258a37bc4c90ded30de2a08c368897058c6ab443382c610ca19ec30f06790c76182844a80db0c74036420182c20802162c30b0589340e0ae8d548f0f12e4681467f89ba19fa33dc5470cf519ce06186728bcb151c2f246af8d5e1e1a051c03701450f2e17f83ca98eb0c2437f4c438a7631d25c5c2ff18850d6e180835a971304145c54b6185fe2e220dfc4f9010606fa34dc27716c21a6a6c2cc651a71) (ReplayFast.packedGroup 6 0x94c20283210f3519f63e384c30b2a094c20283210fa512660ef82770a8a12641c7831b04a6124c24b8e410cf9094e24c838f0b061a341fe8b1f0ede094a343c1d5099e05c40c98121099e075434381968f8b17b43e24cd78d061a042d38b1f19ad094e2c980cf04a50c8e27583229c0709dc72d4df988b635c2343c4ed17f238fc187848d083e1a1a6fac4050819375e27084050a0d316e10c8c5b16d536c626481d51b4b12cc1938077032d336e26481d519b606426d0c1710325336e66d81929a1b13e46864d7f81060a0c0e484f9195535e61ef840c888f0b842234d2382e213b40e581b69a230a0c0db4d0d810606e2343c9bf0d0d341e17083d6889f0a0c2274d0589922fe2680c40506ea103266ac2611987151463c459989c2101c2cc41fd83be07f263cc1df04ee35fc63c4ca587221262650cb9518c71294255850a8317344c0dc41838306062c25a482588b6144222ac4e708a91146239855d09ce0b6422841e1883607842dc43f781ba0f54259825a85bf0e5c2ae882505be0f32095c3ff07ed03f6095827f02560a1c07e812b04e623043f68267123a24547148c7f0c1a1a645ac4bbb897e1812412c41f0ded1f9e2798d1081fb04ac13f80fc8a2b2ecc092853b1a0903f609582730a8a03f414185151a721f9c41b45158d3e169c5dd40fd825609fc07e8545025609cc28a868d163e1dbc3f38283102a318c3c545159852161c3e08267112903f6095827f01fa328418d812b0a8a09cc28a81df1be2077c2a2878b0fca05b427187e719ba19f43508265019e190c3cf8b29079237e43ec45158f62205445c87e70d461a7c5f185a71916398c42a8db1117503f62a2812b194203f20fec235015e098c0fe40fd84e614541c780fc8a2b20943f388150f16077c1338514904b109420a86a10d3e19e42d381df1c0503f6212827301fa2cc4412859310571a7c2d38c6081fb09cc06780fd15b220942c9869f1666169c41586511c053286141812a98f3362424d860498c7077c1338d1498b7139c71b4c31932e322224cce4d092a1264680858296ef20ec6c388848f0f12ec2c18add0d2a1a4c32a86430f0d2b7620a8c8918c1260611a81db04d233020f5c2db0569037e0f580df04b104ae095890f81ba2d3247fc4d509c223ea41ac23503b6322c057826919861a4a1d1c23504d20e8a415cc6110651f9e13d8e0c8e870f746fa47418392395216fc1e5176a0b7c58446f7872e3292344c36b066516260b08d6b0ded04b623085450cb6190c6e7821f0acd04ae095812d0d1216240ef8bc904ea2fa4617882b106e20d420b8adc8d13162413b868912291a6e262846d17f11a2613b868916b21fb2344c39104ee077c2a286930c8619e46d48689082a08d422d892d079222122c4cd2d0b1119be34a869317c6190c34d45898b12158413b8275126e20ec25d85830d2a1a4c5f186630c8619bc34d89328cdf1d743ad855d09e6111c17082df11fe135c1c98b091c15162613b8275107615843ad875d0b1213b40e78e0b1c521fb4345826716b21a343b78b2302d62dd40dd81b71a262dac7194589839e113a096c12d1a5a2f2445e8be91cbd04b609588c104f6205409688ad0b1230a444a87411176392c26d866f0d422e9c45080831b722b641b588bd0976348a3a0c8c1025604b445685891852225413d88150e1b107c2798b768b130f741c8827b102a1514349868d0c6a190c58f8da9174e088445083bf0642020c16588e8825b04b4460421b8436159a096c12b04f620543868561025a22f45dd84bb09aa1a543498be30cc6190c70580d701b6162445d869b9b86087c6e745898aba13cc2238da7072705e4683412d825609ec40a83970a8a1c343878561039e13b422788bb09b616241ff889516720fdc5c38d95098630a445084a5096612bc19380d700421a540db83930caa18845f1812d1a61162613d88150e1a1c3c18d8b290d16147a227c4ed072e107c22382df089e0ffc1fb8b8709660c9c06b8da5036d113e276831b16ea2ca403581791c79111e2ae8397079a35f4228439384c2132428f8da0825b13842a28129026e041445d8c311c46111c45c834d08b6375c197412b9c5e04b469681df0a8a15841f58be913022b8409583dd18f213240ea827109d2098428588790726116c11a8d0c825b38bc096856107d62b8422783dd0d36245472d8910825b04b471743959a2606521c9cb330b4e1622096c98503be15141c987ed025a316c0ea87e7177e1a8434f85fd1666169c61485890f82098428f82a50f1608c4650439384ce2d64572868d07fe1dbc18d8c63049904b63f68e5b0fd104ae0ef8cd503be15141338b59123a334c34a86930d1a1d0c3a08911121e0e541c98be30cc6190c3b784bb08c2134c6e7850109fe38742b2824d025604b411c80d1000a35e266ac7d90fd21f9c56ec46119a9113e56e81df0a8a113c133891d1afe2f04487444f8ac20fac3ec87e71ca6113a714c0cf1c172ca45c3831b07fd37c61338e2b16b1318e0678b288d37318c34d8add8fda2454133891c8d3715142b08c6307d6107c6f883ff15ba1a6c1ee84e309c220ac72c88f09be3077c2a28c63083e1a6c28f849909c639341c8882a98c7139c20f854503be316c3f6826716b21a343b7824b049a05ac0678b7507fe2e1a62dc1df18b60ffc59c869b0926)))) (q (q (ReplayFast.packedGroup 6 0x73420281330a0d16e664587b4839b1c4c38a88a516561a2c1908b3907fe2fd446781cd103216c62ff8599068216960bc85a4839b1ed45e2827b0d3e396c2d388cb18c2322c461812510b106c602c8303061a0d820bec68d163e2f12099c1331196135426c88cf184e2062099c4d1026620642718bcf119d04ce26887130e2a309c46784e1114a020c0be8133064236e4345859902f214141418c34826705f461388cf09c222943898715039a06c468681330b33020c1908b0905b623a20d8cc27119e138445280830e261c540bc8d6f05b62c220becc27119e138445284d10e261c5404181cf050606ec0da80ff021605f45a98d6e828b056408581b1027104060a28100874b2a6c50783a51529162672285f68a370f7c5dc418b89da05c40e5818b032d074e0e98588893b09c43a0446b8a921662216c5471c4508062638e0482130424100441b96e2016401f8360815b08f40564419839236821dfc45f12810e8e2d68c7e86f713043ba42bb8a422f4a0cdc5591c0103461bf835e815b058c1074005833602b400283910cda03443ce8b5904ce1a343b78c09185e2012068c0ad046e066c2b080fd07d60f8c58880d107fd08e61338c08846f0a1c5e440d1863600141c8838f015a066c2a281df07fa033c0688b5904ce1a4c34686430ede16dc328824d08b609cc5f482370f0e11841e48916846f1d343a5882d0d16381a068c7df0976160c349864318a216dc23087dc800b02b40cd85450ac2077c00280fd07d60f8c66189970cf219dc349868316b2160c2db84b70976116c06887a483c313a411640058a8a077c56e80ad0336158407e83eb07c6078424e8417092a106420d89930b060ffc349868d0d2e0ca431586350c861dbc2d58dc507520e9c2db8569056e0bdc22d8239046e0aec30b86130c2a19042358ca3000a0efc2d8837b082500163ed87470009078656e86790cee1a4c3418b590b0616dc25b84bb08b616e43f880d189d229ca056c19b04a6158421680ad071e146c1c887530eaa1f8c5ac82670d261a341d1876f1102302441884ed01fa0fac1f180d107fe09c456140d186360ff4067868b164605ac5ba40ad885a13ec129854503be17cc34d8add19861d0c349868d0c56190c33c8c8f0ede07846e283a9074e15a42b2849d08320adc17b823708b611ac33080ad098a2d0c29d87a90e060012056c7f50ed2001613380ad04a20344002474398522d643e5469b885a066c129854503be0f743f18add16b2099c48d869319a6323c13a89210d3620c22f9c42d0336094c2a2856103be131c24c87e719860fac2f98add0f521fd429d8743082e12543fc858308da1a4c6fb8b428fcf12640cd82530a8a15840ef87e307d617ce6188b58885b066c12980fd07c610b41c887e30be622043f183e30ac20fac133868784e22b1a216c2530a8a077c34386790d2610b2343c0fd07c615840cd83eb132d16e629d83e30cee16e2216c58316b212ec3fe43bf807a00e41df435399aa31820cdcccf03350b7e5f9865083fb0d4c328419b885a066c16f82530a8a13241338b590d261a342fa86430ede07f4604880d17f2116c3f3442d8336099c5ac868d0ede302434986430d2a195416f825309920754138812512fe1a1c6d88d8f104610b4421468798120b7c129854503be1a1c3f3c5b701f91a1e13881d51b56116c1e4831b0ac22ca4067868704a2210c375816b08be1a2c5ba84e7108d1a1e13886868337094c0cd87a90cdb330c24cc3e301f9066e16f8499024b07541388c43024a19b46b5867102ee066c116477585720cba3b9c46d087519be34a8621065d126607e82df04a615142b086c90d8e1fd47058c61019e1a4c34686430ede16dc328845f0f2a1fe4227c1cf089d0b7e12982df01fa34241f185f30a8a077c70580cf01b6035c4818da50932099c5ac84bb0d261a3462086430ede09d42db825108b605ac33783ff0fcd19be20e831b099612d4279880d0dd21bac22b449984a615141338b5909761a4c337864311d61dcc3ba84991b4d36963be877b11da22345ac8da508ad342619483ff16721f9c684890a92070b7c70580cf01fa0f8c2b082530a8a077c7158e2f088e1e1c481837517ba2d62223c4f1088d38be0ef88ed1282099c25f8c4104ea1c344254e2b85be382c06780fd04a615140ef8e2b04ce12ec3c3866f127938ae4a0863116b2335622f8cd49b4f094c4458b590bf22602337c1df16b219bc62048db810623a2197c36f065d1f9e59c838916160dd41bb88da8def198c70e42df84a615140ef80fd07c61b2436387fd1c1612ec6618787019e1a2c2c187a90fea1a4c346853b0c861dbc2db865108c21e543fc82df0dee0f645da81e703ca159406d8da708b61f9a714cbe1181117ce2a2823503fa17cc2b44e1d89ae0dd427f4de384ea20326d2c69308b6341e32185b699ab30e42db4ccf8ab63316143859e9987151411a8265199e15a2604c1df181116e62dc86830c52378c2db4b51812a3312125c16d04951f162ae8d068f87116c1b58d708f1305cc09c467d87fe36f224cc49908ad16562018b128933116c2db4493880a2d42129ccc304ca099c07e8cd504ee15140ef8e03093219f40ea84c90b2a094c24984c30f86164c1e487410d46116c236878917c61f12129cda504a51f0e26184bf0f8516563cc84c30b2a) (q (ReplayFast.packedGroup 6 0x1a2411c81fd0662307c34683370512141c58f84410a4a08bc3ea85e5880a2f9a117c083045d141e29c87b886630cc419bc1fd097e08e42c1868d163e14e42f2433383fa12fc11c85830d1a2c7c29c8bc510390cc622084ed03fa12fc2c186950c42195413085390a46073c2648d8f02e20c4c67481970662044c3e4842b066e37e211cc2390a0e14e40fe84bf0d1220f434a8621066624343ba88ef0d1a1104291851f109a139418d876f17c6139c4a4854f025e112416687f3124d08e6283853903fa12fc344883d0d2a1884199890d0eea23bc34687ff0882148c28f884d0ede196411c88d4866720f4346876f0882141c29c852309d60ccc2f38bbd109a235411c87fe86671104275883d0d2a188432a85070a7207f425f88ef057232f45b1811308b607541388d710ce20dac03783328fe72ca406e80cf0ca22352344c5390d12141c49c46898a721104344883f0a46147c3f9468983fa12fc220853911ce0ae413881d51082194c2c5845b0d2a19543108cbd022619c46b5806f0d1235c2420c539107e1fac13388bf191a1fce5e288388c6309dc40e4611839e14422f2cbc50f25141e15d8440888f2cc407d822f95b21d9205dc22f059602ea1d1c26704ee0e8a220c4410a72149428388bb06360ff4420844701ba380c45444478882210426a81fd0a4a22ec18d8c610d1a2c7c1fe85390fe6111c2a4859301ba09dc45f44478fe6110442084d503fa18c445d8c610d2a198c5f186550652141c25f85391226111c498845d19d610a427f85e50122352430889f48fe718c422084030a4a22ec18d83fd0a72148c06e87f3116a1f8428c85e7105d1fce29288bb06360ff406e8441108213540fe8c610d2a12fc22387f31162355a3f9c45d0fe52106318852511760c6c28381fd097e110429c893512121fec201892311460f544a288d11782146442088489177141c31884410a7222ec20188c71246385c48448c7917614e4283878311b20e241bb88c587fe2c2a45dc5070a7214943b288fc916309dc0e6484184ee323446845078c62110429c8405080e244c2208631080a14e428389350a720f5470188be8a0f110431884050a720c6c4738313094a110427081fd1852141c34a47f389aa14942908be30cc6179427f82cb06d60f5c07d83608c6307f463084410c6213542f944b989720ae43f98c28907f1a7c2d3883d98c207f2318c1fd0a7212fc22085830d1a2c7c3188b5f121118c629c89350882163c0fe84bf0b061a3458f8bdb0c62111c1f58b9b1245111e29c84468d1f0dd42c1868f16891fce5d28dba8f0714943b2c3ff166d194e3298b628d0f0f6c54d453b84ce1812220c5390e9a110413f88d5050621340b681df04e607f425f860504ce1ffa220c5390e9a1e0c3bf8b5711aa07f425f85390e9a24e42c186950c42149429084410eea23bc18d83fd0ffe099c1388acf01de10043b28926888307f429c874d129614ec3ff82670d0e110422e848704e22b42343c539121a24e429289491146249c1f583db0d0d1d362908cc483fb14e43a6853b1046231c0ef81fd1286152c13b8df10fe507f629d874d0a7214840fe8b5d108107f629c874d0a76208c46385250a4209d40b6828712ca08dc48085a317d224fc255893b09760ff42a7812f019e07f23f7c54b18f11d3629d85390a4e1fbc3a680fd07c620f425d85830d1a1a5c58f85ab0cda34044588289107e111c45d483d907a22c646288b0907b1d3407e883d0e8d23163a680fd09c614fc47485930d3e169c2c184bb096e125c35285ab0d462e3c1f18cd70b6e1fbc002845b0a7614844628c1306d6104a462c8c3118923a613d874c918703745d948af86360ff23a6c74d18a21fba451ccb51afa349241fc005115d1d3629d874d1047149c3da451989c605b413c82670a322d623f7c7ef04fe317c3f7c83f104614ec451893d118614fc27182790b261a7c2d38b590fdd228e41f88230a76001446480fd07c6216413d8b6f112e23140ea8b911bae228a41fc5210b3614ec274882318e220fc45288cf825e2062466c4f70b39208e41180fc917700144514823904622c629d8005120a205a411c82311620f8c42c85410a7622ec26d883d0b22313c20686a10d3e0dac32185a70b6e160c22d84b7191a20fc465c4ed039e143245dcc8d0e9920f629d84050806323441f8253114622bc59c80831c71208e29d8823107a22c60028c8d0399229600281cc90470f8c42c853b0a42208a42cc54109761184697482396ba208a41fc0051189208e41f800517fe0a0440b48198976373c69585828fcf0b2c094842c8f6b09fc1358c688ed314fc66c8e468e9b0014464474787c614fc62a42e786060b9a3a1c4d5173e2f523a0c1d51c491c561878d468e270c8446d470389ea2c9234dc3eb16251a0e1b78401168919b620186158a922f520e6c8bb039a22c41ed86148cc312ec6328bd48c2b22ec30a88cf039a22c42a4840318a9190623c861783aa144230ac6170976185230bc5ff119a0734458854311760f7c2c186930c8615942b4845b046a08dc4658d1f1b91185611b88ca8c270dd425d840d0d1e160a2ffc287193d17de0be8c288b7314fc2c8450784e236b20e6c8bb026707340998ccf119e101428388cd0b7217ce3468b1f169116e62c18c610976230c46584790b723722283cccf119e) (ReplayFast.packedGroup 6 0x222a0fdc1dd04ca07ea489c41f1226119422e89489227107420f8da31285243627e8974921315ec1888b78920714a420e841f0a46121c0ae857b12030c4424548fd861a0e2a475cde50d8d23a6187877491cf1ffc057888e91b3129c256850a91a30c3402c40fd81fa04a2463c4a11ae522fe24c85688907120c2428058917714842928178909327e4420c35515f520e65868b01069e27fa3fdc045008201443bc839707ae155c1f8477980a20fa22adc55b072e05e21cac32107291bde27a831706d10d8e2758045007e0c5c1b145b989c216e2355c4bf17b6117437b86a28c7b11740e645f989de15646ed45a186060c341af43f789d6345a1b9cd95161236621b6c4711bbd097e134868883ff09a464585f903fd08ce0188bd6837f0c0c67283c7003a0b8a0bcc041008a0f5a08ac7370e6a0082011c1790b42008c13f8778804705e406e87fb1a762d5c01186ab037e1d2c1ea8d1916560fdc69084a50e4a1cd4130852703b2078c6fe84c3080a163437d87610d2a1a4c32a86210c5617d43608cbd1bce02bc4c08cc1057204541b68373046618f41d641bf81ba34ec5ab83af037e2cc4299817504bd1fee13f81788fd70ae462441bf8e96101c39a41798b42234c45e8403080a22cc453839706422cac07d87b7039a1fac2c3839706422cac07d81cd0e321c5c34a868d17c62c7c5df8bc504e6206c0df81790b311fae63d8d7f10362f14351869f17c6169c2f68c611ba917f60e481948177151c0978bc504f61a8c3508be30bfa02ec21645a1850e1682313c627099a11bc6738d748f8b34b445945a1845e33142ad85a1116608bc20088bc845f03745ef852d0a6608ba3bcc8d30efa1dec5ab45a18b3e168429584ab09ea0ff406e88a68eef0ecc1db8a4a8b6301dc26489be8b4701146ad45958b2a2414468459585be252c0948595072e1de43bb87fb1c161464424868b0b4610144848321166e16c43b245a385be252c3fd85191092168c3468b1f162e2f6c1ff870d1289168e5ac87fa8b2b248c1f5812907b60b7c2ca894a8adb0e5c19080fa85bf0a1c6288945185e21240978d2d0b3e1684491852b095613d41fe8909019e0b7c147453d96c20f3a28eccad187913de13b891c872b13d41b4428f8a9a15b2094c5a30fd6241445f8267108213dc2c6869517c6147441c817116ba0a3c2ac850716d604a42648bed03960e52094c28f0a0e04a45ae85591262309c489853d126a1f146bf8b9d11f914763f58905117e099c45844f78b461fac48288bf04ce147427b8839116338a45ac451d8b46147441c88a39c0e14a45ae451d8b461fac48288bf04ce0a1c28e8275123a244a420c5a3097608dc49a4327826612bc1938dea907f37b41fe482382660e5c2ad8dee8fcf105470f47c589b2134c41c8dff12611ed620a84bf176e307a3c3c5ad04a11dd620f841d091918ee614863b1979168e49c8905117e09dc2d1893909b624c420f84e111fa138c41c87751cb224d22d1c5a3127106fe46d87e7037d1dd649c84d5120a22fc13b85a38a96164c34f85a70b461faa384c2771a711a2625d85848cd7152c68a45a3920a2d6445f450782e2141a2b6c4dd173914e619282b48a2f02bc0ff4515898630f2283c4f717c9113e1378514875312fc5e04353893224e41ed8926866f04cc1088d77042d04ce3a6813281a30c5c068410180760402117c66b0b4507f62a18ae2826707f409984bf045e160c34a86550856044c24c86930c8615b4118862b0aca145c1d480ab180508e63448b62826708bc0fe846502660cdc11c88ed08be251c25f845b18521e1c34a89250c4232d4485877501f90cde11c81fd097e08bc22f8133066e23ac49984990b0610c434a89210c421dd470b8906866f139c22d82e1899229ca11cc1fd045e117c11c831b0a4a0ff406e88a4847308e411781fd08ca04cc002882311a508e622d85070a4a116c2908bfb1a6e0d0c291851f04e2339c338421b9872161207dc4f105c21f1407d8368826720fc117813304a6149c3da8337045e03f42028403113d04ce11c88410082149c41f87b5066e08bc29f81fd0a7203f42028709097e160c10d83530d1a04cc4538b1f178a113c40848418a4214941e883d7060614e41f8483f847208bc0fe821b107e210429281fd18c21a4c32185270f6a08bc29f85b706a61d9422d81cd06fe141a420c0fd045d20fe29387b5066e08bc41f88b3080603f210dcc610d1a2c7c3498643043520fe0fe852518c212fc29387b5045e14e445181cd107b2f0434a869317c6190c713821f186d1e1e1ee8431857230a46238c6c843714fc232843104361e1a3f9cdb30d1318ec614465984f6396a220c4411789179618d8b091651141e26385230a42139c5fd8b75028a1432220cbad1b210cde117874701f90cce4158bda8663138427188108473094c117c22f04720ccc198854904ce31e2117c33703fa12fc11c868906620ccc133865d18c21a3458f84410a721494417822f0bca23da19bc33303fa12fc19882391c16033c1d1433384721a2422085390a4a148c2908333080a100c19b871f0e3622a445a806b89d6111c3b28b3107ae2dd403580d705b62faa19bc68904720ccc20184050a72149406e8e0b166223da199c823066614e4292823903fa31843468b1f0882152c2c884e1045e22a2198c5270a72))) (q (ReplayFast.packedGroup 6 0x1c04057802f005a00c401981c91432065426684cf07ba1d9a347c17b07db00bc0188c0487bb0ae4393417b82f630bc3a6428b88021a3a13ec2cd172d05ee145877f005e014c02a8c8d048a1c0411a817b0ea60fb41ee88eb142105ee13e817b0ed209b4077825a8ed301541368c330a5a14cc1f883d08e9b1dfc00287208e8f00c401984cb1bfa10ec29b848e8c77126442c43bb83ba130c1328c40866707246d5418589762f02025c2a90096187c67182ce81f72e346558138817702e40998cf080d706143d68783030a1eb43a687bb06420ccc3d78525165603ec0e6806b0f6e04cc3cb852106fe36e435781db017507c668386a080d71d343dd806b0f7204cc3cb83bb039a11840f8806b0f720eec0e684610e9a1eec26a87b1097621642c1840b1a510eee19987af030a1eb4292832101f62caa0f8c2350ed101ae19987af030a1eb40358c59039901ae09987970e9a1eec0c287ad0a6e1ecc03587b703e21354630869517c612fc2918547178211745d78ceb0346371a035c3330f5e06143d686b70d6a1494291852100d50cce3d883db0e9a1eec2a487b1030a1eb419987b70cda1a8434f86430b4e18ec3dc856508c2073427883ba8c7714dc312cc610f650cce3a687bb0a921ec420181850f5a13ac31d87b90a6e0ccc3d981cd07223184312836c8c771d343dd87b10be7100c3a343bb8f621d343dd8549080614841dd83ab8d261a8462241858f621d343dd84050a460eac2f981cd0c761ee429b87b31772184c63087ab0f6e1a5c18d84e708e20db426385ab096a2c84206836b0a1a06141a4463b87561ec43a687bb080a04cc3cb853f0b721a8432182350ad117ce3d8874d0f76101419987470f710cce3a687bb0a6e0ccc3d943ab8f621d343dd840509c212643dc85370f6617cc6304239996a07320f8c7ab057218ec11c8c2908b6117434981cd0c5632d43d7854907220eac0f88adc9213101461f48af915e0ffa425c84b15de0d3c576484b86aa0d44575471d85260adc38e4047808e012442580bc91d30aa4167484b8ba6186c167464f85e216d2163c2530f5d0a4e4c3864f18ea0b1c14946ab921a2672149c4a309521424610899d0d560a4c094464f8c9e261a423c2530f2d210e35b82530d89142e0618b50837312a425181b90546142a41fc92f0d651d3e221874887570e441d54739933a24344c846ff8a5214bc2988523107d1aae4c8899b0816266221ac4350d560ecc1da895e8d5726241dc89608c9f0c1c37f42c7883a1084163460d9a6603521dfc5290a5e010402283d28527107420f874e849b12641f241b982d215d44744127880a1aaa032c12712f2019410f841f0846245c0328273024e09344ce84a90962107420f81b9036e073c1df84868467058c0c9406580ca08cc1498984877f14a420e841f0a4624242bc423384660a0c12683be8b5b162c25d84bf12810efe25484b1036e06e44c1424d824e14a4251852308b62fe42bc83be846701941308233083a210c25f827104da203440f85ad03b6019413085290a5e14c4291824d019e20fa0dcc41f0846057409e406580ca25ec20f8423037225ac14181408373049c4bb822301ee2572032c065046614c40dc8c3309bf0a4442f82670f510a4613482650f7506e640682690f29019611981270a62148c10881b900c9097625484b11a21019620f8523024e14c41088b6b022612a425881210522019412e8d11103e099c3ca4291883a107c0e081c903aa210c4258847097e248c14841b9883e2dac25484b1007e1bac0e481b88523193c2154233846609fc26f42338466107c211819d02820a444b944df8a6232c2119c73903be107c20e823304c2092c305860d17c61a642f68c1f127908ce2948523024e137c2bc857b062205b40ef841f084606740a0841d126a0a9407c8233025e24f448987f8846712a42578945129a25c4018823302c625b41b4805906aa1cfa49ac5230a52049c26f85790af60c4420f841d03aa2de226fc41f126a067426f4935883e108c0ce8917828225ca489c4bf0a751ce620f8423033a05044b985290a46049c22d8579033a107c26fc00512910a460e6812f103d049e39c899d05221ce425484b10946049c48b8913052208c42588531083e070414b825703aa251c469854f09be09d40d6491792260a444b28739095214c42518523122e059449a823f1c2a0efc2848bf9061a1bac02c493582ca091449a81c9109524d625189650e7212a42848bf9009a0c343758b2c922f128c1488739095212c4093c41d0846142c1df8243047e049c0c94913922608fc48b8423083a090c0938291096214c420f8945052e095c49a82650c7a232249ac97f05231ce44ce895b12ea0a4414e8739126a211c4b9893f1309211e20e841f108e212c22e884292cb1ce429485230aee25a44b24949929204bc4264975895212c414e8291036d25a639c84a3095229ca4b2c99d077f244c20e841f0b2a0efc4a34443888626724adc41f08463502221c973088626324a5c99d130e109c4b449458962128c0c949439bc6217a49fc1a312e91ce649f823f0e7212c4251829f0546064a49fc41f083a121c0b488e9095208b249cc5eb032524d625484a317dd194e25f86528e3b1c744ad421b8436159a498c5290a4615ea48bc41d083e245a491c4d909a6211a48bc88708ba) (q (ReplayFast.packedGroup 6 0x12ec04286e30a82289410d8a68827700c4019843d1b1610ea003c04d0016014c02f8425001a2fa409d819b000d0136212800d17d201340298055033e122a0cdcae903562a2208ac425001a2fa4004804d0cd202143b8845d0ec502160068c9f0849001e006800700be0f7404289eb0016014c02f8425001a2fa409d800707ba02140e2802f006227444e489bd034607e40fb89d913c60a744ee400d850e1092004c04d03361d84005800700120f74006811500be1b7c2728055071606820cdc19b009a1c94212805300aa10fc3a38be905020b7a0d0c033005a066c026872500be1b7c0e285fd099e1c5c1a4826502da0c4c3da419b884a31440cd804d084a31440cfc0310066014c02a8753099a123c21d419b87ba066c398804d0e6a0154194838700a6122c397845d1219066e02f804d03361b7c1b8805507ba0ca41c38425001a3144172819f10822c320cfc05f000e0f7404289f88337067c0cd82730342015402683dd06520e1c212800700be0214016800d00662fa4172868f065a268c1a689a0834309cc21283dd00be002c006805300aa0d441a781ab17d204ec1728a808337066c026819f098610940e2802d0066361c38b81a106a20a344d7832d15a50686212800700be0f740428281005a00cc4f3832d133d067e026805507ba0ca41c3800700be02144fc819b009a130c02a83dd06520e1c0cf81a9131e19943468582833f0134261805507ba0ca41c38425038a361c38b828d0d8209a41368ab0833712f42c18371097a139418a8055009a0f741948387084a001c02f80850016014c34a868d0c46198c28184ff08b606841ac894f059619940cd819f0276273a0d0c371097a017c005805303420694332813912dd10961ee804d02f6017c02980550dd21dec39e84d909761d6c1c583750a9e1c9c18a8c290d2a198c70e850308ca10943bf87210ea605b43f3876a8a9f05ec25d805f0dd213640168031006633e434a86630a06070426785ec893f12cc1a4446582f600c4019845b08ca372c3b343dd8e0605ec02f86e9009a1dec1ee872102da071413284bb04ea302a1eec42502f61c0c1ee85fd0e4d0f760bd804d0e061dec02f86e909b20714029805507ba1dfc136817512a613343c0876a87bb0ca40bd803300a6015436382690ea609b43b583dd156d08be146822e884b07040168031093d0cce25d848c835b153c0d642bb88b6372a0e2c1c502f6331438041c5809a1bec02f86cb02f61c04005805300aa15642a9813b0df21bf42478c24809b0134199826d084a0ccc13081c5124605ec2628dfd05761d320e2c05f0dc61c6c3b18c0917e60712212c05f084a1b3400286e288bf05ec02f86e908b6117c22986dc884b1b440bd84250e421b4e25f848d84ea361a212c42500a6015426481d517fa314424646d180a605ec38086d3048a1bf402f800b02721b2c00486d1000a1bb41408be91ac61be4060812f0dae1bd42628dfc8daf014c02a842508be12345158a61044229f2369c17b18561c02368c52102f62f4c38042df8e2e001416f46698cd21e0a35ac12f051d1a3e42589f113e60d344f7466988ca117c3b643dd82f60f7232cc1dd19b917be132865c8bdb37641a4417b8bda05ec02f85ef1c061b322f6c5ed0bfb00b4018817504da34722f6c5ef00be17b436b45ef8cb205ea2f6c17b020605ec02f866d178a1b4c5e384051c2e1b4224fc26d03210cae2a4832a86db139c1b64333805a00c4338432b88061642135c279165d05ee02f817b0dbe09ac2ca8253178a1c5c35082010bea1bec4c086c084d7017c0bd86df178a1a7c2d38c2918c2251a0e2c0310066131421d81c508b617b43b8417b80be05ec02686e304a61b3401680310cd108060178031026609ac5a341c5806200cc3b9417b809a07145e2869f0b4e30a435285ab005a00cc0bd86ef0dfa0c6c2638201069203f424c86f106d637d20e2cbc50d3e2ccc13d854b165e0714026c4c9009907160168031038a19a438d41c58d42190c0cec235117d05ee099802f005a00c40bd825304e22d1c338871682f700b4018859504e219c2081c5a919f1017e0ce817b19f21a3458f805f038a02bc3848102838b0ccc138826d02f6067467c868d163e1c24376419d833a017c603893e833b00c448b823f02df00bc601405f80be00b40188171180e0ccc13885fd096e133c0b7819d0e961da436087250df60e443f5419d86660984489817a82df00c401681710bfa133c252812b872e04aa02fc945005a00c40b88c07066609b42fe8717099e017c38341038d1e1ad202fc17b09aa0674017802d0066130c67c86950cc6269c50c895906560cb424f850300be040c0b7814d011a17bc0e24769922e24d429b8768928f1d84392843f8a6e10fa4a2c02f0062282a348c1330d2110fe0188033099610fa49fc6fb015e1b02280c4d50a011d4e01880330ea524d6018803318e61da2491c0050e21245e347891704c20cca48bc917005a00c44918171180e072438b81950d12133c26686950e0e3734388492382f6094c48bc17b180e0ccc347859504c21c6c489c6890d1a2c7c384490d805a00cc4dd8af7065a2c3a2b6c56d165523ae20285b88f0711843af421b83f207dc10d4769980e1d82347c26d066505ee0bd8b670d1d0a2e25d828a8d1f1a3c36347538a6e31ca347c68f02e2) (ReplayFast.packedGroup 6 0x1b8e2798dda8427010c2128021020a084a327c03d0c9d180617e86008dbf2fe40e7820c8dbb05b43c346db8652352a0a5c34f131610bc10d41478db6052c0a9814714e9052e36d8a6b02962a2a36dc14902aa054453746d794ee051c54646cd82aa37a2365c48b0622312a336c159027118960b986848ad3214c4408279100906060c0802080030d54000454585da0d34000432d961626dc1968af28a4f20e41a8834d13ed0f061b681cc83c7078c3d8854503c614cc0f281f107821eec293869f0b4e127431245458a66078c0f281f107821eec293869f0b4e1abc2a287b319f21edc2b4845b08da193636381cc8ad3078c2a283c90f6515160f1853303ca07c41e087bb1056149e2a58e0d0c9a1abc20186dd0f5d0f0614386cb0d5e078c0f881e5179613bc0e68141190907c60f182730d9a1b5c3db81f10d5e09ec3dd8c9f17d21ee446781cc83e31b340f187b10d9a078c36d87af0a4e1ee42a286d70f6e14b41ef86df16ba1eec33686a103e218d4321812d08b615a40e682210782312a36fc40316ba1eea36dc1e30d9a309c3dd86db0f611b7661387bb0d6e10143d6847316611b6e0f186cd0a961b5c3db86b703ca066433087af080a10ec23987ac8a4f078c36686d70f6e12ec5b387bb09aa08fc139852d0a4e15e464b845b06221ec436d81c117451b6e5b387bb0a960a9413086691c261eb42028d308daf1b340f1853103ca14b41398bff0f7609ec35786b703ce14cc21d845707ea363a366c52d0d9a09cc2cf46cd84e21b32368c307071911fe29685270af211fc24080588d9b09dc13a87950d9209cc02680f108751b2e29688cc8a7314e401045d98bb223aa335c76f163e077c13b866a840b04cc10246c799262f12003c03f000d1b0604c82f9018f1264063468f88ee0162345c3071a9d19de6638c47191516260ee80af0b12145a332c3db0cda100c5a744f989f21992319c4170a9a0f6c1c882cd0cee18cc5cb413d821a04f2338ca13141a088c50146698086057402c4665810630d232dc37706de1f4a32cc7e90f820dc43e7465784f61aba017c02f196e22f2017c02f112a0dd4448463181de0ff2302c083041917f62fe88c104ea20ea2fec27704f620522fdc01d003e07b22f8c05707d117b60ed885e8bcb13ac6a145d98d4a16ac24945cf84ca1fba2d4c2630cb1111608784b4864f0e5c70d424f82da09e41274325864a0c9a0e3c2f1038d0ec62a1865b0c8632bc22283b10ac9168e11a85450ad111262fd83b9089116760b98afc81a7017407380d28b33250c13b827b100115de0b8878887cb08440f28138868b26fc1a240c7818e0f942e78030867312942558339167515ae04c80d48acf13346ba45599ba617022a7c0ab046208022a0c319056900a601280290056009c50489a5068e281a283c4170a9a141c6634513897631343364507872236d2282c5530af5140e23c83c889cb117433f8bad174d0a5e13d8296897b38a43444007800e2342070c00701c1120e00384828923001c4114327800e0c9a245c0070b450dce00383728913001c2f24473800e1662235c0070a2506c600381b08837001c20d4323800e0c8a232c00716a9117e0038b0888af001c6cb4453800e36da21fc00708ad10f60038b568877001c5da4429800e3552212c0071acd0fb6003868a87bb001c67f439b800e0e6a1d0c0070be10e66003865683af001c0eb4387800e2ec21acc00709110b960038b7a85bf001c5b84021800e008202cc00700b10a5e0978296856309ec318429d897e20f46304297851e2eb4235400b85f2002a142c265181504060148100831713240c542818806315a0bdc09702f5086e17588e883d70e640f54217850a141a10ac13318cd08460998210842704cc10b42018266084a0fcc1d504da364a098c14b0261071625e8dba82cf001c188816700b100060618095077200043ac400b8816002a0d6c267183906a62ae8dda83430edc2ec419f808a01041cb8d68833728fc1a78a42833333e42d4866c82f703944ab416f82660852004c4c706da305420f8c111a6a00240a282b10a0904ee23a8c0e8197001c5964085800e1c52000c5c50c3601f400082ce80bf001c29585771a8e357a02ac4051c91014e2a183df1a3d01360e48cab036a2e246b54033800e14b4299817903d60082018c0c7017900be1bb8371114100b60038b1d0cae15e2006c4c508f235d2005c0cb076a09342e786728013131c273838308e61422003c0070012076409982711c290026026802f097e05ec02f80090dd209d40b6860504ce1b1a004c0090066098400381331c2a14b40168031001a0a5c2ce84a1095a0662004c04d005e307c346876f00121a4c32180330462014c02f800b027230242a2845f0acd0026004805f18121b8a026c04d18c200ba026c04d00121c6c2a2805f0d9a05ec39080330462014c0058139005e12fc20a86950d2619545f186430cf236440e6845308b610a41d0856a8067001c018816e805f01340038033005e310c388402f800e05ec02f802f005a002c018803300a601540428c430ed609c40068139041e19c40e08275046208fc248876108a613640d6875e822b30245f08b26810b001c02f803318861b6a026c201000d003600382711b5500261f68007884a071402f802f006200240068be9009a04ec08a80070dba))))) (q (q (q (ReplayFast.packedGroup 6 0xd064e281a514590cbe2758368840f0c441868510829b131c0a64013802612bc21184210256067c24440a7807e01141b040138026067c05341ff963e165a0f6c4c71c1d05361b3850e81a30b6c0684013999e09b4009814d040e0ffc650401384e205342638c1103fe155c1f38261040e144446c8c631a0a0cbc2b98243019629b400981ed19e90cbe197855707b215e429b836b068217f41b78379106612fc68d83a286f305b41bc888303be2eea1bcc1dd04d618242fa8517172a34640898d6d03290dbe0e688551172205405781db025e307c34a869317c618ac2fa867b075a109c28b434197ba161a197c3e7065e1fec065432f8aae15e43f7806a840f05340cf848283ff09b4138814d04c207fc1ff8ca107ce11e4242845b09061dac329872883ff09841f3814d040e13242ab832f033e120c28888d918c62fe406580590ec217b40ff8887101a12fc0b682750a7507fe0578d19172a35b46f081fe865f13242ab872310be120c28888d918c634645ca80cb00b235b43b081951192044c60f85ed0d2617d428b420789920f9c3dd87a90d92155c1038bf90f2a032c02c87610da61fd2103c6c909050536136814d065e09c40008206865f0ffc000826111da130c2c586950c4223b449b8557167202ec1c4890b065e0dec1b782b71282286c6218c3a829b09b40a6425583b633020a6c27100020534103c0b9040e09843f7420790b61edc057802314450536136800111a6346c13887fd04c230ec44681dd01d6177c2f1876f0d32147208cc4bb0cb904061108a12814f0f9c1d040018542000201dc3ff07f500de25d8d610d1100060008529006e1aac20e841f0a4609841ec899d029a119a01bc4fb00021ab4019c4230842117c7054029967e068c0d389d2800304640008d7d040e155c2b889cb0aea0c441ff842f0aae0e5c12a80a7033e33d41ff831b052a167c27d83af01de036c1eb866908fe016408083cb036a050c01480330e9a00ec3988457006e1c9433842e9945e0b061108a9280670d040198cec840b1f5c3ea82530f5901a668c8068820308144fe4037806e1cc408082c10ce6174c2eb8d5d0b6a183c57a8379081104065018a31147a289c51682f3020100ce1ae844500650b0650982231419081e08c80739a320ffa000c073000205be18683f0800300040b7406999be01a20b7c3ff0231000600080ef1a31016e57d8b0309fa2a5a01dc73d0965000602d811900e60fc41818767075e1c5c37e86730ba6030c01382e9053e0d1c01c8b931a321484296855d01e20634160816f0076000439e85b480b701cc3808717075e0fc418183091a32338407886fd0dde149c339800100b6174c27e85c51a8a276a039c11909f60f9c2ab807319de23f41c6829f067615e40f588bb09121c4402c407382320ffc08c8073078603bc457407380e6155c1eb8525029b0a7c2bc40738e2e04642178557040e1bf41f383af008a1d4c0618039004e01cc54c8aa113b60d4439e82fb0ce6174c2e285b51a8a050c4b3870080e7030c01c8329004e1c9c04480730ce61c042e986f5029a2c3a393c72713f110be0788d1880b726ec5818af71402086c02d842f00f901a603b8069165105361a38af71aba05340c68a688deb054c27e864f0b6a2bec17b872f068e3542103c207017111ce2398b2a8bdb077c2f6455b89763872248c2710de90c6618c8e2c81a313ac06844818a5602ea18fc55b0921048e240812283d70c7c0f5402d861a00b2229c13308a51d9e13880b88e2b1c5456d411982322e1a3b1ce310b191d8629b84810af11d7e33481b689672aa456d82211489115e1ba83510bfa27b208ccd7b19be2ce46bd80d7023213ec1c48d7d0df504665ca84b3094a0e5c1f3819f08ae065408c80588eb72ab4524822315091d665498a2f04422a32039c6730ba216ec039472f95ee1cbc54a456b80c215aa3a9cb0d16362a7a3a6ca4b155e0884573474b85621d2c13a88d48e970ac4426474790861b22250c4a1094e06da2b3ca8f159a13f455f41238246159a342c01702161a12293c527109220e2378cc9f07d5000637889f915f629145868a990112000239ec08b0122276a388c1190e21023e046808f15311bbe04686ee8e6b17fc1f54731948a2a0c1118aa88e5f13f4578472789fa2802392c0c3019228c2390c0e301ca26b238dc4cf032d1c5e5268a2f09fa291238ac4fd15d11c462678173032915de2bb8ce703291c1e51d8a2d043e28c2380c9ab137613f44d946fd941e289427e8a1c840f04cc10385788df72c2c54e84fd1631127e27d841f083a240439c41bb8376083424f413d96d604f40b7418182fe037c0c0465b82e60dca32cc17306b1121e212820088cf119c25d8bdd0b19118e3cf82650f61080e3dc82650f4d07de2528c80831f128471a418789f6196432d83750f7905560c3818e820307dc080414f894a37620a3c4bb1a521a2201dc4fb090e051c2318a8b028e00ea023c3b90132011a01bc039006d051e0a9814d02a2051c532403b8076051e10181468077053c0aa8a62806f00ec01b89c08ddb010c0ac80588c03351466889a888d3055430044678dda04a2231c46908ce118c49d46f98086016237ac121047a083a378c6f1161e0bc457d46f185f60bb458146ef810e023c4eb4241826609042be46ed88c224a2374c31107dd) (q (ReplayFast.packedGroup 6 0x246c15b82ba8207040c30342558976093e6328ba68497169c2c3421d815e2fc20e9c26904ce21420ddcdc3043a0ec20c9c61d09fd016e02d80a98bfe03f202dc05b1186074a02dc0a903a6016c0c986bd03760eb20c9c0a90f62074c3f687d90a9209c4127878b1afe167c2cb86a30caa064c125424f81521fa43f687d90a9209e40818e0c8327133c0b8849d03921c340c987e50d523672125c7e90fda185434f85a718521f020fcc279049d074e0fc884503a507e606e81d381521fb43ec8463084d042613f8c5f03f207541368cb1054a14b40e98109183609120edc0dd16fe14bc59841cf84e6243a09bcac714720ed456740a9920a02a209ac0830c0a0de2054c13500b6073c46088ad0e1e092c07e81db0b0e1a3458f8ba71142020c19087131b722b641c0876507fe1494299852b073a0dcc32d82b3026e02a2125c1cf118222b42a4870f026a016c40a80fd03b6161c3468b1f0bfa38320edc463037708fc0dd41cf83722454133813503be154407e8391123a2b742fe892d09da073c69f41c18d262d620ddc4830afd06e613387ee826b04d40dc8283126e230413384bd107506e609a8273037222f445684d50a92040c2c941b984ce04d414181ba826b04d407e41b788b61b1a09ac135038208fc0db88c103b622120dbc1c10a9608fc2318135036e092c47f87ef037222f425d8d308497090c15184f8838304d40e084630496099c460424b84ce22f445681cd049635fc24e88a109ca22e2125c5fd0b41070609a81c1122a2304499855103be105c1c88c8916b1076e49b8933082e12ec48a8551072233da0e0c56f03b6116c09a81c1036d076e09a805b036e076c09984d50976152c67d87ef039a0704698845d0e4a22e43898ccd0ec9076e34486930fde22b442a81cd03b636320dbc5fd036e06ec48a88c1126e20ec499855103be05b426c824b025e182c5f1827108922aca0ddc54b037622f42438836836f17f42ef84bb036e2ddc46041b78976152c2358d88826b15cc09a823f08c6185c11f8463046206dc44286890d2617d412a41b789aa152c25d823f08c634c46bf8724826b15cc27985550dc6016c1c98463039205c409981b70afa04d434743938726185e49b856f8fde22f21c9c57300b615bc1c98915118224b41c8855103be2b721c9c4d50a9612ec2aa86e30d120704698869508b61c943318c4b19f60e4c16e850188be2cc20e0c4d50a9612ec3448d310e4a1a54331850109fe07041b58e3a8bbf118c37745738bfa15cc2d0c267117a396c46045738dde06ee2fe81ba8adf155429b8d0a8acf077436e44f78aa2077c33c443d887a2e4224fc391015e1d8a243c1df19b912162968ca888d7135465d443d86c6075a127ce0d166a093a213c4f70f61106e2a581df194906ee344868d163e34e448a891d118106e645681bb1181016e1f5805b0aea0a6415182430916327c20d82070a22318c46c81b906da032c00384270d55106e02d8243091608fc1518299053e15cc2ba856f07d202e41868779087a118c55a86ef0ace17f424f86fd1c76167c2ef8ca90e2e0ee455e405b80b609fc02d829b07d6106c10383e888371bd402d828701e60fa41888727090e1fa463e86ee80b71bd402d42598e4e318c1fe405b80b62f2412c846b0dd20c44242841a88d713ac05384a50b4211aa12cc05b0c2e037469d825909061ba212cc511094a11ac15081810ebe096230bc61707d5129625284ab0a11185e02d86f101e2185c24180450e8a1d74396870f04ee101c4f446f180b634ec241872e80b71bc4369805a890f22bc37d405b87d6016c39380a7166203c42f881b080b71d5c06e805a88a704cc100852d0af1016e1f4875719c21de402d80d701b6114c1528ab5039217f2229c4630402121c229875f8a663032392c7ef115a06ee20388a080b71d5c06e82a10eae03c4077805b07d217c46a6830301e203bc13086ef0ebe1bec2cf83ff09761d841b38ddf06ce06ec3924761819e098403780ed0bc6320a02dc3ef0606149c47888fb0e2e1d4c1dc805a8d57010c0da86aa8ebf1d4c49b88fb117a09dc4f4475787d61cbe3938729915e0fe2393c5250a5615e2392c13f0bfa1c5651d8aa5044629fa333c20d0ccd1c0655a8aa3044228e237ac30d07d11bbe49b891109ee22f236cc71515251b4e18883e88d5b2b94524822115591aae3ab87450eba1cb414b86d88d331294255831b167519ee1f188f6829305240a88a708ce30f8c1ed887e88f711f423d80588cb70cbc23882b28cb30c1c62942ad860e0ab22e4ca8f13c2069453c40b1812e1724058456b8ad634cc668465386421964213459f8b3e1fb2307c43b0401177e05788788b3f1f6420387ce8b2f23fc2c8446388c6099c13488548b17099c08c43ad875a04a22b8c265023114ee0ee87868a4307c41004241968202b429682408a3b0b1c3f044b386360c841c444af8522099c42f446998f61e9413287b6819b03342344489992e14b45a0447f860e0c0415a44678642196c21343838706016222bc1730041054e0a985b4866f046c19b444582260032217c4c30bdd109e2648bc286f70dec3ff4409894a12ac28740e1896214c40708ba887af101463588ea8787297c4dc80e314450dbe0ea828306dd0eb63f683a384a61ec21bdc0050f750de62768e6086df05c468284ed0ebd) (ReplayFast.packedGroup 6 0x474029805b19161a3458f815502d713842028b4882ab09a43f7889e823b19dc02d411580a6016c08e88f9120a22dc25781151242105c0aa892502d622dc25781dd00ca147c418848d181212fc304891b0bea109a0b5c06511ca2e640a7883082ab13740ee8375028e116c22e891b0a6e097c34985f50d2a198c3108517022610e40e284cb11c9045608a805311f2097c34985f50d2a198c31081dd0a2e044c0e288e509761c342468830823b2414257805b023a05ac0aa414f83aa0a0c2768bed1a46363c69f814e82d705ac1c981dd07b60e4466385890c5618bc0898693097a003460f854d127905ae0328cc70c5a18ac5f186930a2a30f444e84b703aa147c608881f0d6a07320aac11d00b624140b5815503ba0a2c2838cf282d7016c08e8905095e05541ed828b0722331c2c4862b02261a4c17f8c1f1281055614588d2823b241402988ab03ba016c08e890b0726141c483411d920a014c455805b023a27ea08cc17504da332c66f8740821309fc0ba826d03aa04243a082a5040e090c4b3411587262492081cc7b10b62024070cd831811014e381805281030f7c42c405f8a7e1982029c10300a613ac02f805b03aa35fc08c836303da116c0708081022a214c28c8804822b322c349868d0c861dbc08a853f0b6d045645a826b105d02061bf85e501020fac1b184030cee19c44ca8114823b139434940e181c22ef208ccd7f00b60c840ed867d023a033c1f68bd102d604640aa88530ad206b20aac67d019e055429f83b103ba098c2d4882109861e1a0aac8b511c610bc417411981b60c8408e83ed17a205cc25c80cf03b635fc0ea84eb0a92046410e815507be100c2a484eb04ce05f46278b4b17b61034403836b1b35055620185491002138c0be85908233100c2a48321023a0fb45e8816b019e076c6bf81d5099213ac0aa811882fb0f7c35086a50c8616ac0fe87c3081905561ef84030a92322c6278693081a190c1b58df303f904661348c8b0d1a2c7c3b7859109c631bc40e410380a6017c081837f06c601945e885e502ee04560788652820724142578d7f0206220447288b71062130c0ee816d0f0e033c33e410380b624142578d7f00ca2f4433e80cf022a05ac08183df023207746c182508233227459386930c86168a081c8ef11aa130c29d40538206014c02f805b120a04646bf8155090e22ca0aaccf90d1a0554133866a82ab33e434985f510a6260445a411988060b4c4cd85e680a7040c02f890506a60fac4cb8053111a24940be88d280a7016c1f58353095e2b1c03285e700a6220445b83331061014e2578065062e075c08c858710b21a4c445862b0c8613c464c805303fa055415b82bb110d075e47384bb07221d8a08cc4bb093d040e0eb811900be19f40678d7f05ae07e443f88530ad214fc08141f9863214fc15988b308d207e441642b3856620842b888928567094c15943198b2a22d42b8882e85af0b4c02d421d90ba202c13381f883af037433e417d843a165208cc90500be35fc257805b0cfa033c08c8881124a22dc41884bb0acd04662578119022b217c43681151019046664586930d1a190c3b7817d03ba388408c884c82fb235408cc3df0b45017e0eb8e4305ae017c482811904d2099c42941199afe24140be887d10a60464402417d920a35fc0be87ef102505f60be8c8a85af016c02f89051afe0b4e16982d705bb09a4133880085af144c33b880885a7100c2a484e30b221a7c2d382d319f231ea169c5490806138c664859083af075c190811d09d6120c17041d780be016c33e80dd1afe075c169887d10a6162c40242d38cfa037406782d3033231ea169c5490a26216c0fc880883af017c0eb826919161a343358d7f0cfa03741d842b38bee204a0ebcd7f00b619f406e80cf080615241348c8b03321a3458f876f0b22126c2718c6f103506360eb82a480db0ecc1dc8a3480bf241425789051afe017c45b8881106201b472188e509861232036cd7f10620ccc492405f8642017c036811d807e0114197406d9c8601941ff846680bf241416b8d7f00b60dcc2798123027e0acc02d89051afe017c16b84f3024614dc1b9806d07e6063408e845f06320b4c02c418d920a01b41f982d71afe016c02f84f3024604fc29b837300ca0634280859d0a5a0b720c6c321057e0c6469e8155031a0d741b342dd8246133c21b805880bf35fc16b837300b60ffc59b805f0a5613cc266843685af155403682d709e2376c16e805f8eca14941f4805e80db0c846bf805b0cfa0ff4295839d06be01b41fe853306e613cc1ac8123027e1672036c08100d90dce391877d0e0a0ccc375411d82e60474653435f899e0c842788b7d1bb605dc0b984b885672cdc159837285bb133c06d80d7064213c45be817306e6117c1f982dd0a720cec1af44f38bda13cc34985ac89e713946c6888a89cb18ac663414f9a2608640a744bd8d2e30f424a85e888cb037423244a586c20c142524477936e2b2c0748a2085af13c416b84771bbd12e622f8358890f14644164103820637c40ee887c88d7094c47b444989da13240b88d231956344c62d8194888b222c0ea88250cfd109e22285168763204c2fb8892875b33242dc421d83ba08721c9c4e708e20b821bcc82904a6209a1b8cabb15720ed451942b38a6616720e2c4d709760dc425c81c509fe))) (q (ReplayFast.packedGroup 6 0x252a0ffc2a3047e07a425184b11271074e29484a9083a128c20f85230a1e074c2bc41f987da1bfa0edc0090a6207a411f8b410a52148c0ed8579035a120a0edc1e903a214a4298841d083e148c0ed857883d3074400986f503a2004c294852303d21b4c2bc41e9895214a425181d10542143c2cd8013083e108417384230aea350439c844319e5076e10881d382c624020e8c9310e3a08fc05c41c58806101439541bd80a20e320d6c01101650606028804f0ee905f6383822102f905d609984848293052436b40af958e287c0728a5a813b005c007801502ee0c8a019c3430709000600087348013002405780b9013a0a7c121817508ee0024057809d048605d45ca819f006505d603980ef03b607420aac18101b20082081c1ad02a902be04e8245037a02bc04e8009038a35ec66f81fe815f02740f48009013a0a7c14c81750546333c122816902b602e40398d6d01e214440da81030dfa1b64057859882eb05d40778b4c83a3155c12a41b188162aa20bec22b14ed05d61e7804508c90276482817d03a2002404e81db02fa087404e83d90392074407880ef05420a6c0048ccf07e201440d881f90e0102760be81c903a2087407782a1053602740048ccf0b020f3c10680fd05be05d413e81d3095e31ec1ba8b5a843b00240be82a1017201cc0ee420d879e011416a83a083db2b9c570840b15b5038e52d89b501c6287a0bec0b900120834152817d0aae004c12f86750af603bc59080731c2105f610681ed01de1ab40f680dd03da03c4067820d054a098410e829702f9087610682a503da03bc04e800902060ffc1cb83f50002133c1e783d1008a1574159821d05aa0b6c02c871108bd087610e81750691092e20584fd1629083607981ed9c1600220eeca2114ba0394565419584d62a620bec20d03b9040e0be8102813b0654077809c829b011416f80590602144204ec1d5013905061bc8810813b053400482a504a2027410383f0827700a45498a710356276a04ec195013a050466f83ff02760a8423b413b829a00240ca814107fe112409d875a828307540ca80dd029a0a9413081950012131c2c08ccf04c604ec12582bb02820dac07e87150e9607b424c8412857705340ca82a505670984067829780de03b42f18d8083b7067c0ed414d81e6065209dc4c9029a04ec6b68d7b19bd097e00985808283097c0a0427d956a158c3a5419583aa0654004426b952e276c54a814b14a1098e5fc8e3f061e0dba12fc4a71801092e273824b192109462ab80131abe0f4c2bf80450905065668c8b291656102472b8c62829b0534287413b899204ea0a6c51109ce39420a0c511099205342258194827709442bb813b028109561f983d084a3042c6fd40fb82b603ea125c55d08a2376c23a8058835b068c0d6421d975614f20ffcb29006700cc34c41f9895e118c0e9840508c612bc0e9840f07ae19143a581fe83db092c32341dd82e207740ca41e9990e09120eeccab171206d20edc3e700b107160278244835b069c4e64105820a1a120bec8350b2905d6180838a82d72b141db8a3682ab07a44ea414f86020e320a3c4ed196504762a6827c8233046446b837711e904661ba8cbe82130fac1ef84011625020620083751af1014e1c48abe801300240848053010104562308cf91742156a040cc5110f60a1c11b8c9f10fa18ec43f40538212002402d805318a217fc1458401045e08dc63d85951112161c2a183df059a1a4c31a8b9680a7014c02d8109001231444388287046e327c439808110e904260048053023a042402d8115050e046411b8c8b0d26190c2ca8cb90b4504665f48119045e09a426b8375028e118445a81dd04be1a5c2f08693191e0e3c39480af019e03aa08cc91f045e229208ac5ff0011042602d85ff11ee0a1c11b8be911ea23cc33d88588013014c02d8115021221bc4408405023224144298267075a21fc0a7887d001221ec6648bda829f214c13389131101046608a810910c6042408a88810986241442982670389042608a805300b604640a78109174e1a7c2d38155120a161c133885d07be0f5a0aac905174e1a7c2d38c6104aa05542c3826104ce215c5fb847903aa0b84320833f031d05565ac885a8213014c02d81150232053c2008109111e150c1ef8613111a131c48284af10be161c349868d0d2e190c3b785ab02aa3024406410980b6053c145888d098e042442f8b590d2e16ac34a8be308022d141b58d3508890426145888d0e0a04220a7c8770a92100c0b58873029e05d443a414f82fa21440e981ad16b10466029805b022a053c0ed840103da2e9c35285ab092621ac1d6819904ce21a408c884e83db1004436851b111d076e43b85f310e9075e201817587be31520a7c05b02ea053c5d3869f0d4a169c2d58c61092621940eb84c517ee11e45c58bf906da200c14b886683af016c0ba814f174e1a942d58493120a21a442782670a25053e43684c302ea0c54382806503ae04240a781d5099212bc42f880d182216340b68e191115075e0ba805b051622320bac87710c2130c0ba885103a6071667e81ad8cd61a320bac05b02ea05f6379810882eb21cc0b5c513120a074a0aac40d0aca0dac22d88ca822b014c08a811d120a055402d8c8b0d1a2c7c0b5846b113d05561f58353015e02e450f411984fe046208ac115120a) (q (ReplayFast.packedGroup 6 0x28bc012830d0df208ac538400b812e28bc1da800b14a2026401885d10bb6011c54c802b05322a4c07f829f15222a7412480d3125626aa015ca8d012e28bc0058a51008e2a641da80990062174c30d83d9004a00ac54882a5153a03e44ed8033060e0c0454a8a9706aa086a019c05900660c8c35d80e71355011e1da840b0d8100ae04b8a2f052a0b02005cce101e62a4c07889db012e28bc1da83d9004a283c0058a9902ba016437c832314e206d40d586d4804b00940238a50804b019c1728025012e28bc06280990092016c1d780bd0bae18fc0158a9b0d82093454c82f5055100ae04b8a2f01320b94062804900b60ebc05e85d10b9601bc0154049812e28bc04c82e5018a0094033802b00960ebc05e85d10b962a7c0248a9b00df0f141748295152205ec05d8a0e8097009403385f115362a7c024c40b153a0d0c54c4025809226ac02e802500ce0ca417281430146276c0438097145e031403785b30b7a08840388a9301ce012a037c097145e015c0378a9905f609ac550406f80de2a5419d8a9c80df0c4417b40678092276c05180cf00560b940a18057012e28bc062809900de26ac03b801900ce023c54c873d04ba0b8c1d780bd0ba635741a2425d85ca025c517823104461d645388295118e2e02047c38d070a0d7412e406f85ca025c51780c50056050c02b8025010e01bc54c8385069635446a28a950b860c4417b85b280df021c037802505ca025c51780c50056050c04785af0b7e0cdc300408f85e60d12024c2e50462025c07c87588057015c54b802b008e29441728097145e026419f85d30b8a01244d58a9d1a2600cc4ed898b153101260238a51004a0b9454b8097145e026419f85d30c360314015805705920124047838506962a7c1dc82cf04360a9c1618a94859300f40a180570c9e16d455082ef05d60bb454d8a9515320b2423e838c867f025c51780c5017a0ee454f42e985d20b92154c33f152900ae0158a9c80970a54548402b952e00f41728143005626ac0128097145e03140258a99011e0bb42d780470b7e29444c582a880970b9404b8a2f018a00ac4d58025152e0cec54a804714a2026402580870553276c07c82c080970bac01e81430b6a174c4b180bd15360ebc2f8404785ca025c11880f30eb100ae1948343068e2a6454a8a9705520b9404b8a2f018a012c015873d01e22a7c0238a5080972a5c1a68a9e805700f4179802b028616bc30c80571a920df4025868685cb0b9454643358d161b94275833485cb025c517805705ca29c41158b6c8623025c517805704d719a41118a70812f01044a88097153203bc0ae805904d62a7403985f084d7057454e83a506760e1432c8b3082bb0c3418383a4812f25445078097053e2a340648295152603bc5288027008203d454f80a313b61cf41a88cd10b861b34550826b02ba087c538426b80b2180c16f831104d62a5c1d98a9a812f03dc4a88a0f01de294454880e5012e2a4c12480f513b61cf454f806106a21564668435f8c1a01f21a4c30f0cd10d166a88a9486733384507433786a22a7a17bc2f715410cd619f825c8067045c6778033002313240084333870212920cdc19b1385064e26c84610326393a056c311015a0162193c9d304462712173c15905cd0c8e0208c1886332ecc0044119872e0c94594405391ba1efc00488c31126099c029832311ca0a1c11b85ff17d2161c47088e311be1a5425d84d310b21184331840b09fd014e3df80091186224c13388dd0232033c33e8271063208dc02943198632239208cc7bf0012230c449826704e22b2452a83f5023208cc11b88211696239208cc7bf001209c4461889304ce237447086890d1a1dbc0298d7f0ca22082029c11900a50c8e3df80091186224c18cc54b04ee077c6f887be82d70c643c8816b0f2a380c3574319863205ac3ca86af04ca1e140ea84c903b6094c3c9850318221e341d4878e863305ac3ca87ef0d5d06361f38013031905ae2ff816b0f250c560ea82a485cf339c1f2417782ee115a16dc3b7076a2a9a08ec63702390b5e0ed879504ea1eea10ac5570736085211cc45b08c208e216ac0050f5905ae00286ae813b1f8400287ae80db0dc4036816a8023004404e42d380220d120bac01102e90afe00885a48577004419b42b380222f42156c01116750a5e00883268527004419c41838022060a13ec0111c35098e00884808177004405d425d802216c212ac01119e90946008851e848b00445ba42338022363a10ec0111ac908560088214842700446ac420d8022272a0ffc01119e1027e008809e83f3004425a41eb802214d20f4c2bf03d5076e13b865682ab05fc0aa41d3898a14320ddccf90d26190c269846103762062088c213022104b6384812d039907462018bd883030cd4156404b8056012a05cc0570d95019600b8624805b0e8c094401183f214bc294802d002201440bc83ee805b07e41df8011030201140218041083e10d43a7401183d200b400880b303b614c420e81ff16822b5441f402d80ca07440ff830d00b207a425185290962148c01682330af101960e885290a46083403281670af101960f481d1041a076c29484a90a62128c20f85230af2074c28782a508b6084448180b904ba24bc14387a30f0a1b1c032420d854615d425484a30a12076c14982b7083a1ce43f8823f0bd6) (ReplayFast.packedGroup 6 0xf240bd412b872e019c475881109d62cc4190856d039a035c14e8817098a07e43b280d102cd019e033881b103a04ac3468c611852205c024880e825720742ff881f004a04cc033881b0256204c2ab8b1f0232095404780db009e05e42a580d10662164a033c81d0bfe207c72d812b1026205440e85ff00ce207a095c16b001220742ff881f102a066440d818d18c204aa0c6c4030a921a4c3468635163e1fdc5ed82cb078105ee16e816a8257140c40b40678a9633e4349868d0cc2076c1cb8b1f080a0024705881101b61d942b6812d103a155c03381e9001d019e0bc881b0a96163c2ab88170256004c2fe8cf90d2a19840ed8655080a00241068811047e083c2b6811300cd04ae64e812a82f3163c13985570bfa05ec60d817882f705dc1f3802882f30e5c2ab8c971a4e0f441e58447016e2424408412b8012076a022c0750089025e170830f0459023e1cb808f0255003e0078096815b003c0564049801e012208cc00f023105de007818c82cf003c0bb415d801e08520aac00f02a9048e007860e810b003c04240ed801e12e2075c00f08f5034e0078382819b003c29c40cb801e120a05dc00f12cd028e0078166811f003c1924081801e11ca036c00f08bd0166007843e80a3003c21d404f801e1092022c00f07b9010e00786028083003c1cd403f801e0e6201bc00f070d00d600783588043003c0104033801e0162014c0cb001f048c02d8029006617e401f8045001e0d840918081006a17fc3a84035807e01140078361024617e40408035080200da01ac1230e6a00fc022800f06c200d401bc5ff0e7500d60078045007e01041ba80a3033500ce019803f008a003c1b0812302f61d54200873e806700a401f8045001e0d8409180350e561cfc2a88660805300fc022800f06c200a40194035801e0572019c5270e6d003e01480510716023c0bc800f0efa1c640148033008a1c4c069400f80a200a41c5808f02f20dac0228041001e1fec391870f079e1994385400f8066099c047802900a20e2c0bc84bb032a00cc00481ef037a0c5c1b58045008600d401f80410d121a5434b86630b56178400780cf06d2048c268805b017600dc27f80eb01da104c0368027011a013c06686eb0eaa08fc16d81a31451003e0078d3a832b0144014838b008a1c4a0bcc045007e0e52047c02900a20e2c0078033008a00fc0048d6f1709003e1b5802900a2003c1c581bd0052023c18b804511b6033c13980dd024602ee014803301761df438c80d38a321b8205dc03300b601b439186eb0976308a036c0330cca1c2c28c86d4801f00a4022800f007e01441c5838d062e0a6c14a83691b7a045c0c74029846e00cc00480290eba01b4094825311861c3a036c0330052016c004823f193a004c0bc4029806600241388237008600fc03680bb05460a640da80071a7600a437586e704a6037436740bb846e01b4019831504fe034c13380ba81a71c8c3fd871f06460744385406d8066002411f806d01e60c52036c033001208fc022836d046e2ecc69d8283032a15fc22d806d04ce1c8c32686ce80db06540198d3b05060a6c004823f02f208dc0228043007e010403687550daa034c0bd85c8832b00cc004823f0ef205e62ab8179035a14cc10040d3808a00fc069417b838a016a0aec045007e149a0a4c2710011048e022804100a2067c1f883ce81cf230c00440d39ade0aca062cb130eee2c0205dc043008228e4053ca7b04462a8a040ccf90d2e16ac0408749022a1caa040c3df0102216439940a383422be2027c49907b61d42019c033009e037435b404f814600cc067804f0d9200fc2e78b650d661ac4138804c814700cc067804f014e1b22019c8450d6e013c36480a30d86010c01f80411a760a6c14186bd000e05ac01981c306822d940d28a87080a15aa051c04f0d921a9c0218035007e010427d86bd01461afc2a384db017634ec139829905360a0c2c98149000e05ac01986a306821b1c097808917c610b40e38a768177241406786b7009e1b240288b6506de1ac2053c27f05061adc5b2816a8147013c3648045008611541b684e708b2116c3a386c5035214b435d81fd0d020a2458f8bc502d5013e143804f17921b0a027c043009e085c358404f81461b142fc86bf08c2013c27d8051091e010c0978a88814713ec2fc86bf0086014435e8b6702d604bc05186b7167a13d435c838b06ea2a0a051c5f90d7e2d9c0b5812f008609d41438a7e813f130c337858281330abc6214097826610940f5408f807e011405386f7037901e61338e2919f901c622d8dc080df13a412240678c7a10aa025c0090f4d012609183830c8100ce01989df0086274c02089c504560a644f6403380860104193402b8b8e3342003c007153d0096004816a801700243fe4007812e28bc012800b153600ac4ed803f000e03e4245805915322a4c54b830907722a5464a861f0bae08843398a8d141e08ac059820b14e2006c109809f1a8215741f5402b80162a6c04b8a2f00560ebc1dc8a9706060fa2015c0790056002c54d8033061a0c2418181948067009402c802b012e01e407f8a2f14a202640228a9706aa00cc2e9833f05322a32019c5c50c3635144c5821b13562a6419a8a9480570ce407889db00562a6439e800b1536025c51780250a8a122c54b402b81e62a4c0058a9b012e)))) (q (q (ReplayFast.packedGroup 6 0xa6c05989510d5a006c0af803107fe19b43868b6a806305f438a402b807a0a84151829b000600ac018817d01de00fc0728a4f043e294a01fc29b054600ac018817d01de0a8466582a3054200ac2908003007a0a6c02e8be9039207540b5846904ea01ac3cb81cd007e07d40978bcd040500c601582a105360514018804f04ae01a402ec1c905ad013e086804080630a84151800903920b9a015c2a1000600f4151829b154a07d402e8159006203bc51d8ae7009e142c00481890055013e1da83b915c2122c56b403180ba00f4150800305460a6c55281f500622964047804f1476142c03480ff15ce06cc201806080d30a6c5f481c916d1013e151829b154a0a8400181f5019203d4027406185ce1ea202ec03d0542000c151829b154a07d4064871501de03d40188a59009f27b403080b080830724336403f8aa614140518578807b00f402082a3043e284a01eca0d007a0a84151829b009e00fc50b404f8dda056400482e7040204f4296853302ea0b6405c83cc807f00fc1508003007a03bc50282490546284c14d814504b6083c50581f30f2d010614d8a16807f0724673403d8536285c50182a3020100e600287aa806329640728a16805726c40748a16804f33247064015809e003c15d80408007009c00189e5011600ac5604003807a005400180631596354c7044003804e26b40468a91000628e41518aa30536088455a402b807a00540158aca804f00f4563803f159e102c5608003026e28e400a8a15012a030c01380390062174c03485b51c120c1c02e4069807a0f84563405d828600ca01fc03d000604dc01f803d158e000c51c8015142a0254063403f807a2b1c17c82f505fa0bbc5608ab715a22af40428aa3000628e411180dd14f500f601e80031472005450a803f06120c0c55e805d0ce60ee4567405d956e2b040018a390ba6186c64a8ace807f00f456080031472005450a809501860fa41f883af0ac202f42ea85d3045200fc551805d044629ec376800702a208ea01fc0031472005450a80c3004e00e401f8575000e2b4404882fb02a501760f780031472005450a80c3004e00e45518c170216001c04881510b6a357417d8ab701762b4201ec6f5075e0c34019800314720054053816102ad00566708acb01660284457400392a2005450a800301de295c03487208007000c563803d15822b3c205808e807b0054001803d01ea02fc059802a807b03bc5c38014805738240c0830706761b441c28d51065d000e00a80bf00ba0c3421480ef14ae00541e383af159e03d407b89e5156a045c00180b31429000e4f28061061a2af4055802b000e069c044807b0006170c17885cd15a202140568163154600244aa8a66805705943768aa3043e29ea001c02713ca01840a1803d00fa00ac2e180030b660324551816902ca056c5688103026229ea02ec0ef14ae00541e38abd075e2b3c56082ed01ea02fc4f2808b1316052c01585c1156e0a9c2dd8acb0166041c50a89ad0db60c2a00ac0c101de295c00a89ad00ba026c50a872101262b3c07a80f701be279404380d4822f2b3c1a58355037e2af206ac08f013a10041af4015814a024c00a80ef14ae2b3c07a80f701be2794030816d01aa17742e283f9022e023c04e8ac10802022c668416d814a026c07781dd052618c20b0c15b14f6015c01f8007053208f40048ab5034605ac250841882af285460b820f0012142a053c16102ae029a0afc1e70421046627d8cec8217057c0194107868e0ffa06ec2ab063a0cf4681844d02160d6c0fc40bb8612028c2198163003e041c05d871b058900ae1aa802a811f02a4016c02d02d605b4047849d0fc9023e04787e90fda03743d8882b0e1100b606e87b10fda05b402d802d16ca155c067811882db03743d8808f0fd212ec231816d02d602a432e87ec82db05b406e84630f621fbc3f6416d96ce03f206ec05b01ba023c3f48b3902d9037606e83fe82db061c3e080dd86360f52047c0fd18561fb402d83970e5203743d8827700b60e5c39480dd0f62155c0b6805b072e1ca406e87b1019e1f0404783bb0f3d05b618d8233009205ac3f2816d097e0a143cf80f30aae04cc11f81770af5061e27d81870652063202fc40500bd06361c488c4830f0ca40c3417b839e164a04ec09d0fbe05c411b87e2813b027425d81710fc61cd43d7817b02d6326c246879c82f72d9c3f14179873e00820b8c17b0fbe1ebc0b884c703aa14747218c110fb21f343ee84e1080a151c2c8869f0b4e05e42e7879c82f3140c63087da82e305ec3ef8053032a05ac0c684c30a3a072c0b884c909da38fc60887dd05a6151c26d819702f2098413882191b1209cc691419582f61f7c3d782790992075416387e118222dbc3ee418d898605ec3ef87af031a11e428e418d898a06345fc816a831b17bc1e4879c82ab037c0aa417b9c061eba0bcc1cb02e238ca0b3c3750a8e10143a1412b88f2074a033c3df08022ee2012c025102a01c44098401080604aa012c025102a019c038881307be103a012c81500ce009403888130c92191c32185a703fa318422d83c9102d04ae0b3881e80e30ebc033812b103612ec40a85830c761a4c3468643163e333c40f853f11d601c42db412b902a04ac687881e82cf1c0c408412b80ce14fc09586a10d3e190c2d3806718c216dc2c3881708b6) (q (ReplayFast.packedGroup 6 0x1a0c1fb87ac8023152c016868d163e00441ff8b3900aa1eb2008c54b002100b62a58c29004b0094008c0110f7200b404e840303320e441ed80690f6e0e9c12882b702d62fdc27187b310560caa016c01100261ee2008c53f002212643db84bb0332017c697809d04721eb2008c31b1bae1eb410e801102e600b406880ec805b17cc04e400d811e00b400681330072078c3d68297009900e601c802d001a04cc451816b00fa0a5c18f81d903e2033c67c8be10d3901f604782d5009b0a2c04e40398ac200e4002802d001a04cc13081e30f5630a43f986930d1a1ecc3158643163e01f404e804d013209f203ecdaf0a9e36a2026c7bb0a7e13540268592805b099403e81cd01060a4401687ad0a7e12ec0478499033234bc11c8170805b099403e81cd01060a4402f802c810713bc3818bcf0f5a0274145808e80fb12ec11a8e5d1b8500f603e803d025200241388703004e018404182670005020e25d88a906ea1004208864b0c8e198c2d38e1d18c2374203ec00911860024138800304ce23541588e5a80c31f84030822f116a099c03e88b1105d01f645a828304ce30b43f7892680c3249c03081b91169018600480610d3e169c630844f123101864938bc5191a20ba01ec28d18be002200ac26f002900be0ef83910bea00bc27b8d8d082a1fe43fa846f05fe14dc0898579046207ec348800c805f155404987f8804b00bc44e802500fa396a012c02f113a009444d854b007a014c0eb8894807b009444d8061112e00f4017889d0ada0232012c899007a00bc44e809f178a00940ea8283010604d423886de813f0184415889680c3018444d803d013e226427581d51a7d027e01e802f113a22540cc8e1700a5018603083c900fa00bc44e809f039a11b472d889880fb00f4017889d04f601f2030c895109e00f4030889901421a843218d850b4608e41ef805280c3213c11a8060814300f4017889d178a01f66bf802480c300bc44e803d0a9622fc66b832104f608cc012403d8f5600f40e6889100fa0984134884f00c2226444a84bb005e22740938dbf02cd027e24e83c9036e0092030c1cd005e22740928cdb112e2dac0c5802500c2110444d407d912200f40e6807d11322254017889d080a02845ed889b0d3e169c6458c1f109e140c44b407d912200bc44e854b0d121a3458f8bd5080a225201ec891005e227401e889900fa225201ec7ab007a00bc44e889109c2152c04f826104d2213c0a3849d04e6225c2c986a30caa367a04fc02f113a224404f84710145027e017889d112200f42a5809f0147226c44a80a1880a0eb204fc02f113a2244270836d0596225420285910d46188c119861106260d5a01ec02f113a009413d803d113200bc72d889c807b00bc44e802504f62244270854b09ce164c350869f0c86169c630889708da189c1e4889b033a213a017c03d0e06309c0128237113200bc25d85ff113631440c981cc807b1c0c02985ff113622541ef823700a6224444a8401005e0e2439a8b048037338401e400f82f2003a00bc0170036044204dcb2907aa17ec036409587020d92049c1df1b1902465d980d902b9005600f80170029021e08e828e80f701ec01f4081848e018426f4071880218ca026c56d0259008e00280228073061c01c87c8807b098c3944027804e00f4040803e807b004c013802b0532024401e800905a201c201ec00318be0134043813b007a01c2043c0fb19ce021a048c09101e201ca048c0f1170d02060798e0a804f00ac14f808904be052404782951a5a0244049890504c20dec2a58405040a0204013816a8127097c0478d2d120a0b5c049840501020812049cd2d06f5024614f8089052a1d32045c1b501161b7a046c29d0399022e1a48666811303bc70580c1014a1ca2043c105032102160048271000502060408605057d01ee11e803280e306d409d816a80d318a43158b1f0d263112025caab03622aba024c14f06d20e22009ce0b072e004c034400d811e003403d87a90a7e01240eb879c809301ec3d48049001a0c841ea8846801b012c024807b0f52003402587a5011e012403d87a9033201c43ce4049810a021c3ce80890636012402583d5000a1e5a044c0870f3a021404480490095022603d87a90f36138429f80890d1a2c7c0bd8846810f1e6c03d87a9174e1a7c2d38087011330a43cc408780f61ea43cd808f174e1a942d586a10c6a1a8c5c784070a9202142708087092e1254128816b168a0e443fb83bd0cf20d3c11381ae810f01ec3d4824f0f3502163d2879b011e01ec3d4807d880a152c330407b80f61c0c3cd407b811e30bc0b58ccf0f3a10042a88c510f460b3435a865f0c721fda006c4eb011e01243ce83db0a92100c6278321168a0dac721879908621e8400681830255012661587a9009201c43cd4049811e01243cc809f056e0ae45fb87a08093023c3d48405098e075460887a317b61a7c2d38c6100921e82038c0710ada1e8c03d83e716de06143cc843d0f4901ee0388557072e0f4472d84470f4901c6139890f04ee1e5a009c0130aae01c2034c0030aae0e5c130806900e303bc1e8406987ce03cc014803e80c309c411f803f03aa03cc065825880bb0e7415a404f80560532020c28d18ed00fe01582a4807b099c038402b807a00ac151829b016e02d4018801b008100f601582a10546) (ReplayFast.packedGroup 5 0xfc10880f9050604846738033000e1cc2017c01f00a2002200fc02f003e009c02d401f803e03cc0e781ec803f03c4077801501fa00bc048802b004e001c5228b0d00862c1a003c00706ea007c182808a8123021c047401f8102007a047c0f300f60022039c3e300e60182021c3b50932018200fc36101190056043801b004e00540168042802f007c00b401180221c5c11086d8808700a400482010482048c29981e703ca377402180db05be0332046c89f037223e2045c24b0ea500a60138028810302040628a41076a2bfa023cae115ce2b6c52c80471475021e138826d0019021624c874a81070a4c0fb400d80120032040c2cb0eee291c062404989f60122002c08b000901f604b80048017002c002407783aa0012027c04f000901c65e4800480df03ac002406b89f612ca034c7410009019e069800480bf032c002405d83c2001202ac9c70009013611b8004808b2b64002404197da001201bc4e70009008e26480048027131c00240118a220012005c33301290016008800b050e327c2ca8005045e1f12008c01100160a1c64f8595000a0ebc00983eb07b61c0c11788a717d22b7c0e68071044a021a008c00b050e327c01185948017004c0058281004e00dc00888c31166099c3ef4011810a002c3f789050021002e00588c311a61ff40e08027124a0e4413888c311a61ff4133897d09ed004e07e808f00b602a40048937002606e445e403780121f7a006c027001900be013802d803200a6482800c80330fac0048019003600a4138803e804b149c012402980320a540568452803300641868033048605bc00cc02700320faa012c13b0281006601282990056090c0148015053e081c02d800d09160c2406f817f02aa006401783ff00ee0cb4016402f806e0172016c7c700a606643e5402587d6005414f80410019005611f8008802702442ab8014801b0274012800d06f60044006802500261ff4016816b01963412016c08101c1004e0098cf88043133c62e8045004100960088277083500362ff8287046e1c0c1d7808f001a165408487d2801b023c381800d05161f52006c4bb011e2fa4381854307be00342c286930c861594230828b0fa1004e01786928023023c00887bb0e0600943dc87ad005a1edc1458013013900b601287b9002230ac3dd40258f5a00443dd80250f56061c03387b71a1e0272012c7ad00221eec035831b005a100404e829703c6009400887bb0f6e314401cc115039900b6016809d07be158434d402d863600443dd806b052e078c24c86130f6e0096037810f013500462a5802500220274201854b075618d43fb82cb189e2d141b581990f6e))) (q (ReplayFast.packedGroup 4 0x1dc006807b000a015c00380f1004e03bc07e80010066013c005808100c2014c04685d9123622dc41884c100f1002600380db001a0004004801d1b2a01bc02c83fe801300340998007000201b408f806f00a9001e00080230022021c0348009000e0ab4255803a800f000400d84910066001c15e839d009e1502003c00100361244033805d004e021c00c8489004600440348075000e07e401b855f002e003a003c4ab0922001a008c01b120a00342488001095a001e03e80328007017c2bf4001800e000c14f8295185e31445c18001023204fc044803080030054001829f000e000407e804b052a30bc628802b0112004472880308007000c14380068007001c00a8003185a00f2001c003000e1c0c003822f04ce007c5f48ccf039a06ec44f401f800e2fa400a8007045e03f41338038800f00ac0438007003e03c4035802f01ae00240478021073a11fa017ccdf009200ac043818e803f005407e8007001204cc03583fb16520ffc1fe834316e614ac0ff83c301c60d4c2018072800f0224015801f0012021c003829901fe00bc08d820903ba020c01f807f006900fe043802b002a007c003800906320224013802d053200bc10480af010a011a017c0ff032233a403180650069001e0178087002a009c01680890056007c18c80fd0012) (q (ReplayFast.packedGroup 1 0x3cc03880770082021c62e8ce1092204e4033804f00490016000800d004e00640028003847e000a002c001009a00240438027005a001c07880f30002) (ReplayFast.packedGroup 0 0xa4073800701e2000400280450026003401380190006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21609 : (runProg 6 (evenMask 217) (s21609,get4 s21609 0) p21609).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h42 h46 h62 h64 h78 h79 h80 h86 h91 h96 h106 h109 h111 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u80 Z758 80)
  have u76 := (R u96 (R u80 (R u79 Z790 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z792 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z794 79) 80) 96)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s21609 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z5194,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1316,(R (R Z7036 u64 64) u128 128),Z1316,Z1316⟩,Z2406,Z3585⟩,⟨⟨(R u79 Z322 79),Z5389,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u96 Z1583 96),(R Z7615 u111 111),(R u96 Z1583 96),(R u96 Z1583 96)⟩,Z2707,Z3858⟩,⟨⟨(R u1 Z814 1),Z5740,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1851 68),(R (R (R Z7831 u64 64) u111 111) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R Z2881 u64 64),Z4310⟩,⟨⟨(R u117 Z1069 117),Z6581,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2062,(R Z3104 u128 128),Z4727⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5249,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u27 Z1347 27),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u27 Z1347 27),(R u27 Z1347 27)⟩,(R u121 (R u117 Z2550 117) 121),Z3675⟩,⟨⟨(R u65 Z422 65),(R Z5535 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u80 Z1646 80) 96),(R (R Z7687 u64 64) u128 128),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,(R u117 Z2737 117),Z3883⟩,⟨⟨(R u86 Z901 86),Z5810,(R u86 Z901 86),(R u86 Z901 86)⟩,(R u117 (R u109 Z1911 109) 117),(R u121 Z2930 121),Z4418⟩,⟨⟨Z1132,Z6724,Z1132,Z1132⟩,(R u42 Z2138 42),(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z4793 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5300,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1435,(R (R Z7277 u64 64) u128 128),Z1435,Z1435⟩,Z2613,Z3756⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z5571 u112 112),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1750,(R (R Z7758 u64 64) u128 128),Z1750,Z1750⟩,(R u53 Z2759 53),(R Z4034 u78 78)⟩,⟨⟨(R Z969 u91 91),Z5859,(R Z969 u91 91),(R Z969 u91 91)⟩,Z1964,(R u57 Z3001 57),(R Z4593 u112 112)⟩,⟨⟨Z1182,Z6904,Z1182,Z1182⟩,Z2214,Z3384,(R (R Z4842 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5352,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1500,Z7490,Z1500,Z1500⟩,Z2671,Z3793⟩,⟨⟨(R u109 Z645 109),Z5676,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1808,(R (R Z7790 u64 64) u128 128),Z1808,Z1808⟩,(R u53 Z2820 53),Z4240⟩,⟨⟨(R u68 Z1010 68),Z6214,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R Z2025 u111 111),Z3052,Z4678⟩,⟨⟨(R u57 (R u27 Z1250 27) 57),(R Z6998 u111 111),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,(R u42 Z2253 42),Z3456,(R Z4873 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5204,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1328,(R Z7091 u46 46),Z1328,Z1328⟩,(R (R Z2423 u15 15) u45 45),Z3593⟩,⟨⟨(R u4 Z340 4),Z5408,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u79 Z1593 79),(R (R Z7632 u64 64) u128 128),(R u79 Z1593 79),(R u79 Z1593 79)⟩,Z2714,Z3866⟩,⟨⟨(R u65 Z845 65),Z5747,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1859 68),(R (R Z7837 u46 46) u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R Z2906 u128 128),Z4378⟩,⟨⟨(R u86 Z1114 86),Z6634,(R u86 Z1114 86),(R u86 Z1114 86)⟩,(R (R Z2080 u72 72) u112 112),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z4772 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5267,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u27 Z1355 27),Z7216,(R u27 Z1355 27),(R u27 Z1355 27)⟩,(R Z2581 u58 58),Z3707⟩,⟨⟨(R u65 Z431 65),Z5539,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1663 1),(R (R Z7722 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2742 117),(R Z3895 u78 78)⟩,⟨⟨Z917,(R Z5838 u112 112),Z917,Z917⟩,Z1924,(R u121 Z2936 121),Z4512⟩,⟨⟨Z1143,Z6767,Z1143,Z1143⟩,(R (R (R u42 Z2159 42) u46 46) u58 58),Z3335,(R Z4798 u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z5307,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1450,(R (R (R Z7289 u46 46) u64 64) u128 128),Z1450,Z1450⟩,Z2639,Z3760⟩,⟨⟨(R u4 Z560 4),Z5576,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1764 u106 106),(R (R Z7763 u46 46) u111 111),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u117 (R u86 Z2783 86) 117),(R Z4048 u78 78)⟩,⟨⟨(R u4 Z978 4),Z5867,(R u4 Z978 4),(R u4 Z978 4)⟩,Z1973,(R u57 Z3011 57),Z4604⟩,⟨⟨(R u96 (R u86 Z1210 86) 96),Z6957,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,Z2230,Z3412,(R Z4846 u78 78)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5359,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u62 Z1519 62),(R (R Z7566 u64 64) u128 128),(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2684,Z3823⟩,⟨⟨Z669,Z5698,Z669,Z669⟩,⟨Z1818,(R (R Z7796 u64 64) u128 128),Z1818,Z1818⟩,(R u117 Z2834 117),Z4250⟩,⟨⟨(R u68 Z1016 68),(R (R Z6398 u64 64) u128 128),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R Z2029 u111 111),(R (R Z3075 u58 58) u64 64),Z4691⟩,⟨⟨(R u121 Z1279 121),(R Z7006 u111 111),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R (R Z2290 u76 76) u106 106) u112 112),Z3517,(R (R Z4885 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5224,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1336,Z7123,Z1336,Z1336⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),Z3620⟩,⟨⟨(R u4 Z353 4),Z5521,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1633 96),(R (R Z7651 u64 64) u128 128),(R u96 Z1633 96),(R u96 Z1633 96)⟩,Z2718,Z3875⟩,⟨⟨Z859,(R Z5798 u112 112),Z859,Z859⟩,⟨(R u68 Z1864 68),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R Z2910 u128 128),Z4398⟩,⟨⟨(R u86 Z1123 86),(R (R Z6670 u64 64) u128 128),(R u86 Z1123 86),(R u86 Z1123 86)⟩,(R u57 (R u42 Z2086 42) 57),(R (R Z3232 u61 61) u64 64),(R Z4780 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5284,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1394,(R (R Z7247 u64 64) u128 128),Z1394,Z1394⟩,Z2600,Z3716⟩,⟨⟨Z461,Z5554,Z461,Z461⟩,⟨(R u65 Z1698 65),Z7735,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2748 117),(R Z3984 u78 78)⟩,⟨⟨Z940,(R Z5844 u112 112),Z940,Z940⟩,(R Z1949 u46 46),(R u121 Z2943 121),Z4534⟩,⟨⟨Z1156,(R (R Z6855 u64 64) u128 128),Z1156,Z1156⟩,Z2191,Z3352,(R (R Z4819 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5329,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1472 u61 61),(R (R Z7342 u64 64) u128 128),(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2660,Z3776⟩,⟨⟨Z607,Z5581,Z607,Z607⟩,⟨Z1790,(R (R Z7768 u64 64) u128 128),Z1790,Z1790⟩,Z2806,Z4210⟩,⟨⟨(R u4 Z987 4),(R (R Z6098 u64 64) u128 128),(R u4 Z987 4),(R u4 Z987 4)⟩,Z1986,(R u57 (R u27 Z3015 27) 57),Z4612⟩,⟨⟨(R u96 (R u86 Z1219 86) 96),Z6969,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,(R Z2238 u111 111),Z3424,(R Z4854 u78 78)⟩⟩,⟨⟨⟨Z250,Z5368,Z250,Z250⟩,⟨(R u96 (R u86 Z1537 86) 96),(R (R Z7577 u64 64) u128 128),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,Z2697,Z3829⟩,⟨⟨(R u80 (R u79 Z733 79) 80),(R Z5718 u112 112),(R u80 (R u79 Z733 79) 80),(R u80 (R u79 Z733 79) 80)⟩,⟨(R u4 Z1828 4),(R (R Z7807 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2844 117),Z4270⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R Z6438 u111 111),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,Z2033,Z3092,Z4698⟩,⟨⟨Z1296,Z7010,Z1296,Z1296⟩,(R (R (R Z2294 u76 76) u106 106) u112 112),Z3550,(R Z4890 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5230,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1340,(R (R Z7151 u64 64) u128 128),Z1340,Z1340⟩,(R u57 (R u53 Z2524 53) 57),Z3642⟩,⟨⟨(R u1 Z398 1),Z5528,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R (R Z7677 u64 64) u128 128),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,(R u53 Z2726 53),Z3879⟩,⟨⟨(R u86 Z891 86),Z5804,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u117 Z1903 117),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2922 57),Z4408⟩,⟨⟨(R u86 Z1127 86),(R (R Z6686 u64 64) u128 128),(R u86 Z1127 86),(R u86 Z1127 86)⟩,(R u121 Z2123 121),(R Z3237 u61 61),(R Z4787 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5295 u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u27 Z1404 27),(R (R Z7256 u64 64) u128 128),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2608,Z3722⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u106 106),(R Z5566 u112 112),(R (R (R Z492 u76 76) u78 78) u106 106),(R (R (R Z492 u76 76) u78 78) u106 106)⟩,⟨(R u42 Z1729 42),Z7749,(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R u53 Z2754 53),(R Z4008 u78 78)⟩,⟨⟨(R Z964 u91 91),(R Z5851 u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,Z1959,(R u121 Z2976 121),Z4543⟩,⟨⟨Z1178,(R (R (R Z6882 u64 64) u111 111) u128 128),Z1178,Z1178⟩,Z2207,Z3359,(R Z4823 u78 78)⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u76 76),Z5335,(R (R (R u68 Z174 68) u72 72) u76 76),(R (R (R u68 Z174 68) u72 72) u76 76)⟩,⟨(R Z1496 u125 125),(R (R Z7369 u64 64) u128 128),(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2665,Z3786⟩,⟨⟨(R u79 Z639 79),Z5660,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1799,(R Z7784 u111 111),Z1799,Z1799⟩,(R u53 Z2810 53),(R Z4228 u112 112)⟩,⟨⟨(R u68 Z1002 68),(R (R Z6165 u64 64) u128 128),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2000,(R u121 Z3036 121),(R Z4663 u112 112)⟩,⟨⟨Z1235,Z6980,Z1235,Z1235⟩,Z2242,Z3441,(R (R Z4869 u78 78) u112 112)⟩⟩,⟨⟨⟨Z281,(R Z5383 u112 112),Z281,Z281⟩,⟨Z1568,(R Z7594 u111 111),Z1568,Z1568⟩,Z2703,Z3837⟩,⟨⟨(R u80 (R u79 Z739 79) 80),Z5724,(R u80 (R u79 Z739 79) 80),(R u80 (R u79 Z739 79) 80)⟩,⟨(R u4 Z1836 4),(R Z7820 u111 111),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2848 117),Z4294⟩,⟨⟨(R u117 Z1062 117),(R (R Z6530 u64 64) u128 128),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2047,(R Z3100 u128 128),Z4712⟩,⟨⟨Z1305,(R (R Z7026 u64 64) u128 128),Z1305,Z1305⟩,(R (R (R u109 Z2344 109) u111 111) u125 125),Z3570,(R Z4897 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z5196,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1317,(R (R Z7052 u64 64) u128 128),Z1317,Z1317⟩,Z2407,Z3586⟩,⟨⟨(R u79 Z327 79),(R Z5397 u112 112),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R (R Z7622 u64 64) u128 128),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,Z2709,Z3859⟩,⟨⟨(R u1 Z817 1),Z5742,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1853 68),(R (R Z7832 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R Z2883 u64 64),Z4311⟩,⟨⟨(R u86 Z1103 86),Z6594,(R u86 Z1103 86),(R u86 Z1103 86)⟩,Z2068,(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),Z4728⟩⟩,⟨⟨⟨Z35,Z5257,Z35,Z35⟩,⟨(R u27 Z1349 27),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u27 Z1349 27),(R u27 Z1349 27)⟩,(R u121 (R u117 Z2551 117) 121),Z3684⟩,⟨⟨(R u65 Z427 65),Z5536,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R (R Z7696 u64 64) u128 128),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,(R u117 Z2738 117),Z3884⟩,⟨⟨(R u86 Z903 86),Z5811,(R u86 Z903 86),(R u86 Z903 86)⟩,(R u117 Z1913 117),(R u121 Z2932 121),Z4420⟩,⟨⟨Z1134,(R Z6728 u111 111),Z1134,Z1134⟩,(R u42 Z2140 42),(R (R Z3263 u111 111) u125 125),(R Z4794 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5302,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u96 Z1438 96),(R Z7280 u111 111),(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2623,Z3757⟩,⟨⟨(R u4 Z548 4),Z5572,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1760 u106 106),(R Z7759 u46 46),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u62 (R u53 Z2761 53) 62),(R Z4036 u78 78)⟩,⟨⟨Z970,Z5861,Z970,Z970⟩,Z1965,(R u57 Z3002 57),(R Z4595 u112 112)⟩,⟨⟨Z1192,(R Z6914 u111 111),Z1192,Z1192⟩,Z2219,Z3385,(R Z4843 u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5354,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1506,Z7510,Z1506,Z1506⟩,Z2673,Z3799⟩,⟨⟨Z657,Z5677,Z657,Z657⟩,⟨Z1813,(R (R Z7791 u46 46) u111 111),Z1813,Z1813⟩,(R u53 Z2821 53),Z4242⟩,⟨⟨(R u68 Z1012 68),(R Z6222 u111 111),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2026,Z3072,Z4682⟩,⟨⟨(R u121 Z1268 121),Z6999,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u42 Z2254 42),Z3458,(R Z4875 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5205,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1330,(R (R Z7094 u64 64) u128 128),Z1330,Z1330⟩,Z2459,Z3594⟩,⟨⟨(R u4 Z341 4),Z5411,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1594,Z7641,Z1594,Z1594⟩,Z2715,Z3868⟩,⟨⟨(R u65 Z849 65),Z5749,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1860 68),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R Z2907 u128 128),Z4388⟩,⟨⟨(R u86 Z1115 86),(R Z6642 u111 111),(R u86 Z1115 86),(R u86 Z1115 86)⟩,(R (R Z2081 u72 72) u112 112),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R (R Z4777 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5278 u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u27 Z1358 27),Z7225,(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R Z2582 u58 58),Z3710⟩,⟨⟨Z440,Z5541,Z440,Z440⟩,⟨(R u65 Z1689 65),(R (R Z7726 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2744 117),Z3959⟩,⟨⟨(R u27 Z926 27),(R Z5839 u112 112),(R u27 Z926 27),(R u27 Z926 27)⟩,Z1931,(R u121 Z2937 121),Z4520⟩,⟨⟨Z1146,(R (R Z6828 u64 64) u128 128),Z1146,Z1146⟩,(R (R (R u42 Z2161 42) u46 46) u58 58),Z3337,(R Z4814 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5309,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1469 u61 61),(R (R (R Z7291 u64 64) u111 111) u128 128),(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2645,Z3761⟩,⟨⟨(R u4 Z561 4),Z5577,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1765,(R (R (R Z7765 u46 46) u64 64) u128 128),Z1765,Z1765⟩,(R u117 Z2785 117),Z4190⟩,⟨⟨(R u4 Z980 4),Z5870,(R u4 Z980 4),(R u4 Z980 4)⟩,Z1977,(R u57 (R u27 Z3012 27) 57),Z4606⟩,⟨⟨(R u86 Z1212 86),(R (R Z6958 u64 64) u128 128),(R u86 Z1212 86),(R u86 Z1212 86)⟩,Z2235,Z3413,(R Z4848 u78 78)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5360,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1527 96),Z7567,(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2689,Z3826⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z5701,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u4 Z1822 4),Z7797,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2835 117),Z4252⟩,⟨⟨Z1023,Z6410,Z1023,Z1023⟩,Z2030,(R Z3076 u58 58),Z4692⟩,⟨⟨(R u121 Z1280 121),Z7007,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R (R Z2291 u76 76) u106 106) u112 112),Z3538,(R (R Z4886 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5226,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1337,(R (R Z7127 u64 64) u128 128),Z1337,Z1337⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3632⟩,⟨⟨Z387,Z5523,Z387,Z387⟩,⟨(R u96 Z1634 96),(R (R Z7659 u64 64) u128 128),(R u96 Z1634 96),(R u96 Z1634 96)⟩,(R u53 Z2721 53),Z3876⟩,⟨⟨Z864,(R Z5799 u112 112),Z864,Z864⟩,⟨Z1871,(R (R (R Z7847 u64 64) u111 111) u128 128),Z1871,Z1871⟩,(R Z2911 u128 128),Z4402⟩,⟨⟨(R u86 Z1124 86),(R Z6673 u46 46),(R u86 Z1124 86),(R u86 Z1124 86)⟩,(R u57 (R u42 Z2091 42) 57),(R (R Z3233 u61 61) u64 64),(R Z4781 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5292 u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u27 Z1397 27),Z7250,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2602,Z3718⟩,⟨⟨(R (R (R Z488 u76 76) u78 78) u106 106),Z5555,(R (R (R Z488 u76 76) u78 78) u106 106),(R (R (R Z488 u76 76) u78 78) u106 106)⟩,⟨(R u65 Z1700 65),(R Z7738 u111 111),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2751 117),(R Z3988 u78 78)⟩,⟨⟨Z944,(R Z5846 u112 112),Z944,Z944⟩,(R Z1950 u46 46),(R u121 Z2944 121),Z4536⟩,⟨⟨Z1161,(R (R Z6873 u64 64) u128 128),Z1161,Z1161⟩,Z2194,Z3353,(R Z4820 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5331,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1473 u61 61),(R (R Z7352 u64 64) u128 128),(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2661,Z3778⟩,⟨⟨(R Z620 u15 15),Z5583,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1792,(R Z7773 u111 111),Z1792,Z1792⟩,(R u53 Z2807 53),Z4218⟩,⟨⟨(R u4 Z989 4),Z6114,(R u4 Z989 4),(R u4 Z989 4)⟩,Z1990,(R u121 Z3026 121),Z4618⟩,⟨⟨(R u86 Z1221 86),(R (R Z6970 u64 64) u128 128),(R u86 Z1221 86),(R u86 Z1221 86)⟩,Z2239,Z3427,(R Z4855 u78 78)⟩⟩,⟨⟨⟨(R Z251 u22 22),Z5369,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1553,Z7580,Z1553,Z1553⟩,Z2698,Z3830⟩,⟨⟨(R u80 (R u79 Z734 79) 80),Z5720,(R u80 (R u79 Z734 79) 80),(R u80 (R u79 Z734 79) 80)⟩,⟨(R u4 Z1831 4),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2845 117),Z4272⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R (R Z6446 u64 64) u128 128),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,Z2034,Z3094,Z4706⟩,⟨⟨Z1299,(R Z7013 u111 111),Z1299,Z1299⟩,(R u109 Z2328 109),Z3564,(R Z4891 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5231,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z1342 27),(R Z7159 u46 46),(R u27 Z1342 27),(R u27 Z1342 27)⟩,(R u57 (R u53 Z2525 53) 57),Z3645⟩,⟨⟨(R u65 Z415 65),Z5529,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R (R Z7681 u64 64) u128 128),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,(R u53 Z2729 53),Z3880⟩,⟨⟨(R u86 Z895 86),Z5806,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R (R Z7852 u64 64) u111 111) u128 128),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,(R u57 Z2926 57),Z4410⟩,⟨⟨(R u86 Z1128 86),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u86 Z1128 86),(R u86 Z1128 86)⟩,(R u121 Z2125 121),(R (R (R Z3258 u111 111) u125 125) u128 128),(R Z4788 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5297 u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1420 u32 32),(R (R Z7264 u64 64) u128 128),(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2609,Z3725⟩,⟨⟨Z493,(R Z5567 u112 112),Z493,Z493⟩,⟨Z1735,(R Z7751 u111 111),Z1735,Z1735⟩,(R u62 (R u53 Z2755 53) 62),(R Z4016 u78 78)⟩,⟨⟨Z966,Z5854,Z966,Z966⟩,Z1961,(R u121 Z2981 121),Z4544⟩,⟨⟨Z1179,(R (R Z6883 u64 64) u128 128),Z1179,Z1179⟩,Z2210,Z3373,(R Z4825 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5336,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1497 u125 125),(R (R Z7391 u64 64) u128 128),(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2666,Z3787⟩,⟨⟨(R u109 (R u79 Z640 79) 109),Z5662,(R u109 (R u79 Z640 79) 109),(R u109 (R u79 Z640 79) 109)⟩,⟨Z1802,(R (R Z7786 u64 64) u128 128),Z1802,Z1802⟩,(R u53 Z2817 53),Z4230⟩,⟨⟨(R u68 Z1004 68),(R (R Z6166 u64 64) u128 128),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2004,(R u121 Z3037 121),(R Z4670 u112 112)⟩,⟨⟨(R u57 (R u27 Z1239 27) 57),(R (R Z6981 u64 64) u128 128),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,(R u42 Z2243 42),Z3443,(R Z4870 u78 78)⟩⟩,⟨⟨⟨(R Z302 u15 15),Z5385,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u27 Z1571 27),(R (R Z7596 u64 64) u128 128),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2704,Z3840⟩,⟨⟨(R u79 Z742 79),(R Z5734 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u4 Z1837 4),(R (R Z7822 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2859,Z4298⟩,⟨⟨(R u117 Z1064 117),Z6534,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2050,(R Z3101 u128 128),Z4718⟩,⟨⟨(R Z1310 u58 58),(R Z7028 u111 111),(R Z1310 u58 58),(R Z1310 u58 58)⟩,(R (R (R u109 Z2345 109) u111 111) u125 125),Z3574,(R Z4898 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5199,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1319,(R (R Z7067 u64 64) u128 128),Z1319,Z1319⟩,Z2409,Z3589⟩,⟨⟨(R Z330 u72 72),(R Z5402 u112 112),(R Z330 u72 72),(R Z330 u72 72)⟩,⟨(R u96 Z1588 96),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u96 Z1588 96),(R u96 Z1588 96)⟩,Z2710,Z3860⟩,⟨⟨(R u65 Z840 65),Z5743,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1854 68),(R Z7834 u111 111),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2895,Z4312⟩,⟨⟨(R u86 Z1105 86),(R (R Z6598 u64 64) u128 128),(R u86 Z1105 86),(R u86 Z1105 86)⟩,(R (R Z2078 u72 72) u112 112),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R Z4768 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5261 u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u27 Z1352 27),(R (R Z7172 u64 64) u128 128),(R u27 Z1352 27),(R u27 Z1352 27)⟩,Z2560,Z3691⟩,⟨⟨(R u65 Z428 65),Z5537,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z7704 u64 64) u128 128),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,(R u117 Z2740 117),Z3885⟩,⟨⟨(R u86 Z908 86),Z5813,(R u86 Z908 86),(R u86 Z908 86)⟩,(R u117 (R u109 Z1914 109) 117),(R u121 Z2933 121),Z4498⟩,⟨⟨Z1135,Z6734,Z1135,Z1135⟩,(R u42 Z2151 42),Z3317,(R Z4795 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5303,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1444 u76 76) u91 91),(R (R Z7282 u64 64) u128 128),(R (R Z1444 u76 76) u91 91),(R (R Z1444 u76 76) u91 91)⟩,Z2634,Z3758⟩,⟨⟨(R u4 Z554 4),Z5573,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1761,(R Z7760 u111 111),Z1761,Z1761⟩,(R u117 Z2780 117),(R Z4040 u78 78)⟩,⟨⟨(R u4 Z973 4),Z5863,(R u4 Z973 4),(R u4 Z973 4)⟩,Z1966,(R u57 (R u27 Z3003 27) 57),(R Z4596 u112 112)⟩,⟨⟨(R (R Z1203 u22 22) u32 32),(R (R Z6916 u64 64) u128 128),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,Z2223,Z3386,(R Z4844 u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5357,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u62 Z1507 62),Z7520,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2677,Z3801⟩,⟨⟨Z658,Z5679,Z658,Z658⟩,⟨Z1814,(R (R (R Z7793 u46 46) u64 64) u128 128),Z1814,Z1814⟩,(R u53 Z2822 53),Z4243⟩,⟨⟨(R u68 Z1013 68),Z6358,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R Z2027 u111 111),(R (R Z3073 u58 58) u64 64),Z4683⟩,⟨⟨(R u121 Z1270 121),(R (R Z7000 u64 64) u128 128),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2267,Z3489,(R (R Z4883 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5207,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1334,(R (R Z7106 u64 64) u128 128),Z1334,Z1334⟩,(R (R Z2475 u46 46) u64 64),Z3596⟩,⟨⟨(R u4 Z346 4),Z5414,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u79 Z1595 79),(R (R Z7642 u64 64) u128 128),(R u79 Z1595 79),(R u79 Z1595 79)⟩,Z2716,Z3873⟩,⟨⟨(R u65 Z851 65),Z5751,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1862 68),(R (R (R Z7841 u64 64) u111 111) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2908,(R Z4394 u112 112)⟩,⟨⟨(R u86 Z1119 86),(R (R Z6650 u64 64) u128 128),(R u86 Z1119 86),(R u86 Z1119 86)⟩,(R (R Z2082 u72 72) u112 112),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R Z4778 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5281,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u27 Z1363 27),(R (R Z7226 u64 64) u128 128),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R Z2585 u58 58),Z3712⟩,⟨⟨(R u42 Z447 42),(R Z5552 u112 112),(R u42 Z447 42),(R u42 Z447 42)⟩,⟨(R u65 Z1692 65),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2745 117),Z3963⟩,⟨⟨(R u27 Z932 27),(R Z5842 u112 112),(R u27 Z932 27),(R u27 Z932 27)⟩,Z1937,(R u121 Z2938 121),(R Z4528 u112 112)⟩,⟨⟨Z1151,(R (R Z6847 u64 64) u128 128),Z1151,Z1151⟩,(R (R (R u42 Z2162 42) u46 46) u58 58),Z3341,(R Z4815 u78 78)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z5311,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1470 u61 61),(R (R Z7292 u64 64) u128 128),(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2649,Z3762⟩,⟨⟨(R u4 Z566 4),Z5578,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1782,(R Z7766 u111 111),Z1782,Z1782⟩,(R u117 (R u86 Z2786 86) 117),Z4198⟩,⟨⟨(R u4 Z982 4),Z6050,(R u4 Z982 4),(R u4 Z982 4)⟩,Z1982,(R u57 Z3013 57),Z4608⟩,⟨⟨Z1215,Z6961,Z1215,Z1215⟩,(R Z2236 u111 111),Z3415,(R Z4850 u78 78)⟩⟩,⟨⟨⟨Z225,Z5362,Z225,Z225⟩,⟨(R u96 (R u86 Z1528 86) 96),Z7568,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,Z2693,Z3827⟩,⟨⟨(R (R Z676 u16 16) u46 46),Z5704,(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R u4 Z1825 4),(R Z7800 u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2836 117),Z4258⟩,⟨⟨(R u53 Z1038 53),Z6422,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2031,(R (R Z3078 u58 58) u64 64),Z4694⟩,⟨⟨(R Z1282 u91 91),(R (R Z7008 u64 64) u128 128),(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R (R Z2292 u76 76) u106 106),Z3540,(R (R Z4888 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5228 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1338,(R (R Z7136 u64 64) u128 128),Z1338,Z1338⟩,(R u57 (R u53 Z2512 53) 57),Z3633⟩,⟨⟨(R u1 Z389 1),(R Z5525 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 (R u80 Z1635 80) 96),(R (R Z7666 u64 64) u128 128),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,(R u53 Z2722 53),Z3877⟩,⟨⟨Z879,(R Z5801 u112 112),Z879,Z879⟩,⟨(R u53 Z1874 53),(R (R Z7848 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2920 57),Z4404⟩,⟨⟨(R u86 Z1125 86),(R Z6678 u111 111),(R u86 Z1125 86),(R u86 Z1125 86)⟩,(R u57 (R u42 Z2093 42) 57),(R (R Z3234 u61 61) u64 64),(R Z4783 u78 78)⟩⟩,⟨⟨⟨Z88,(R Z5293 u112 112),Z88,Z88⟩,⟨(R u27 Z1398 27),Z7252,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2606,Z3719⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z5556,(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1706,(R (R Z7740 u64 64) u128 128),Z1706,Z1706⟩,(R (R u117 Z2752 117) u125 125),(R Z3994 u78 78)⟩,⟨⟨Z950,(R Z5847 u112 112),Z950,Z950⟩,Z1951,(R (R u121 Z2945 121) u125 125),Z4538⟩,⟨⟨Z1176,(R (R Z6877 u64 64) u128 128),Z1176,Z1176⟩,Z2196,Z3355,(R Z4821 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5333 u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1479,(R Z7359 u111 111),Z1479,Z1479⟩,Z2662,Z3780⟩,⟨⟨(R (R Z621 u15 15) u45 45),Z5585,(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨Z1796,(R Z7779 u111 111),Z1796,Z1796⟩,(R u53 Z2808 53),Z4220⟩,⟨⟨(R u4 Z990 4),Z6126,(R u4 Z990 4),(R u4 Z990 4)⟩,Z1995,(R u121 Z3027 121),Z4620⟩,⟨⟨(R u96 (R u86 Z1223 86) 96),Z6972,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,(R Z2240 u111 111),Z3428,(R Z4856 u78 78)⟩⟩,⟨⟨⟨(R u86 Z264 86),Z5370,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u27 Z1564 27),Z7586,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2699,Z3833⟩,⟨⟨(R u80 (R u79 Z736 79) 80),Z5721,(R u80 (R u79 Z736 79) 80),(R u80 (R u79 Z736 79) 80)⟩,⟨(R u4 Z1833 4),(R (R (R Z7816 u64 64) u111 111) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2846 117),Z4290⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),(R (R Z6490 u64 64) u128 128),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,Z2038,Z3098,Z4708⟩,⟨⟨Z1300,(R (R Z7015 u64 64) u128 128),Z1300,Z1300⟩,(R u109 Z2330 109),Z3566,(R Z4893 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5232,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z1343 27),(R (R Z7162 u64 64) u128 128),(R u27 Z1343 27),(R u27 Z1343 27)⟩,(R u121 (R u117 Z2538 117) 121),Z3647⟩,⟨⟨(R u65 Z418 65),Z5531,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1643 96),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u53 Z2732 53),Z3881⟩,⟨⟨(R u86 Z897 86),Z5807,(R u86 Z897 86),(R u86 Z897 86)⟩,(R u117 Z1907 117),(R u57 Z2927 57),Z4411⟩,⟨⟨Z1129,(R (R Z6710 u64 64) u128 128),Z1129,Z1129⟩,(R u121 (R u109 Z2126 109) 121),(R (R Z3259 u125 125) u128 128),(R Z4790 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5298,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u96 Z1431 96),(R (R Z7271 u64 64) u128 128),(R u96 Z1431 96),(R u96 Z1431 96)⟩,Z2610,Z3729⟩,⟨⟨(R Z515 u15 15),(R Z5568 u112 112),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1739,(R (R Z7753 u64 64) u128 128),Z1739,Z1739⟩,(R u53 Z2756 53),(R (R Z4024 u78 78) u112 112)⟩,⟨⟨(R Z967 u91 91),Z5856,(R Z967 u91 91),(R Z967 u91 91)⟩,Z1962,Z2999,Z4550⟩,⟨⟨Z1180,Z6899,Z1180,Z1180⟩,Z2212,Z3375,(R Z4838 u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5337,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1498 u125 125),(R (R (R Z7394 u46 46) u64 64) u128 128),(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2667,Z3789⟩,⟨⟨(R u109 (R u79 Z641 79) 109),(R Z5673 u112 112),(R u109 (R u79 Z641 79) 109),(R u109 (R u79 Z641 79) 109)⟩,⟨Z1803,(R Z7787 u46 46),Z1803,Z1803⟩,(R u53 Z2818 53),Z4234⟩,⟨⟨(R u68 Z1006 68),Z6194,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2009,(R u121 Z3039 121),(R Z4672 u112 112)⟩,⟨⟨(R u57 Z1242 57),Z6990,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u42 Z2245 42),Z3446,(R Z4871 u78 78)⟩⟩,⟨⟨⟨(R Z303 u15 15),Z5386,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u96 Z1581 96),Z7603,(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2705,Z3841⟩,⟨⟨(R u79 Z745 79),(R Z5735 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u4 Z1838 4),(R Z7824 u111 111),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2878,Z4302⟩,⟨⟨(R u117 Z1065 117),(R (R Z6565 u64 64) u128 128),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2052,Z3102,Z4720⟩,⟨⟨(R Z1311 u58 58),(R (R Z7030 u64 64) u128 128),(R Z1311 u58 58),(R Z1311 u58 58)⟩,(R (R (R u109 Z2347 109) u111 111) u125 125),Z3575,(R Z4900 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5203,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1326,Z7087,Z1326,Z1326⟩,Z2418,Z3591⟩,⟨⟨(R u4 Z335 4),Z5407,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R (R (R Z7631 u64 64) u111 111) u128 128),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,Z2713,Z3861⟩,⟨⟨(R u65 Z843 65),Z5746,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1857 68),(R (R Z7836 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2901,Z4374⟩,⟨⟨(R u86 Z1107 86),(R (R Z6626 u64 64) u128 128),(R u86 Z1107 86),(R u86 Z1107 86)⟩,(R Z2079 u72 72),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R Z4770 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5265,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u27 Z1353 27),(R (R Z7214 u64 64) u128 128),(R u27 Z1353 27),(R u27 Z1353 27)⟩,Z2576,Z3696⟩,⟨⟨(R u65 Z430 65),Z5538,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1659,(R Z7715 u111 111),Z1659,Z1659⟩,(R u117 Z2741 117),(R Z3894 u78 78)⟩,⟨⟨Z914,Z5815,Z914,Z914⟩,(R u117 (R u109 Z1917 109) 117),(R u121 Z2934 121),Z4510⟩,⟨⟨Z1137,(R (R Z6747 u64 64) u128 128),Z1137,Z1137⟩,(R (R (R u42 Z2157 42) u46 46) u58 58),Z3331,(R Z4796 u78 78)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z5306,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1447,(R (R Z7286 u64 64) u128 128),Z1447,Z1447⟩,Z2635,Z3759⟩,⟨⟨(R u4 Z555 4),Z5574,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1762 u106 106),(R (R Z7762 u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 Z2782 117),(R Z4046 u78 78)⟩,⟨⟨(R u4 Z976 4),Z5865,(R u4 Z976 4),(R u4 Z976 4)⟩,Z1968,(R u57 Z3010 57),Z4599⟩,⟨⟨(R (R Z1208 u22 22) u32 32),(R (R Z6931 u64 64) u128 128),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,Z2224,Z3390,(R Z4845 u78 78)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5358,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u62 Z1510 62),(R (R Z7530 u64 64) u128 128),(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2679,Z3806⟩,⟨⟨Z660,(R Z5690 u112 112),Z660,Z660⟩,⟨Z1815,(R (R (R Z7795 u64 64) u111 111) u128 128),Z1815,Z1815⟩,(R u117 Z2833 117),Z4244⟩,⟨⟨(R u68 Z1015 68),Z6362,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R Z2028 u111 111),(R (R Z3074 u58 58) u64 64),Z4690⟩,⟨⟨(R u121 Z1271 121),Z7001,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2276,Z3506,(R (R Z4884 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5223,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1335,(R (R Z7117 u64 64) u128 128),Z1335,Z1335⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3613⟩,⟨⟨(R u4 Z347 4),Z5416,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u79 Z1599 79),(R Z7649 u111 111),(R u79 Z1599 79),(R u79 Z1599 79)⟩,Z2717,Z3874⟩,⟨⟨(R u65 Z854 65),(R Z5797 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1863 68),(R (R Z7842 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R Z2909 u128 128),(R Z4396 u112 112)⟩,⟨⟨(R u86 Z1120 86),(R (R Z6669 u64 64) u128 128),(R u86 Z1120 86),(R u86 Z1120 86)⟩,Z2083,Z3211,(R Z4779 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5282,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u27 Z1367 27),(R (R Z7237 u64 64) u128 128),(R u27 Z1367 27),(R u27 Z1367 27)⟩,Z2598,Z3713⟩,⟨⟨(R u42 Z459 42),Z5553,(R u42 Z459 42),(R u42 Z459 42)⟩,⟨(R u65 Z1694 65),(R (R (R Z7731 u64 64) u111 111) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2747 117),(R Z3982 u78 78)⟩,⟨⟨(R u27 Z935 27),(R Z5843 u112 112),(R u27 Z935 27),(R u27 Z935 27)⟩,(R Z1945 u46 46),(R u121 Z2942 121),Z4530⟩,⟨⟨Z1155,(R Z6853 u111 111),Z1155,Z1155⟩,Z2189,Z3351,(R Z4817 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5328,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1471 u61 61),(R (R Z7331 u64 64) u128 128),(R Z1471 u61 61),(R Z1471 u61 61)⟩,Z2659,Z3763⟩,⟨⟨Z599,Z5580,Z599,Z599⟩,⟨Z1787,(R (R (R Z7767 u64 64) u111 111) u128 128),Z1787,Z1787⟩,(R u117 (R u86 Z2789 86) 117),Z4200⟩,⟨⟨(R u4 Z984 4),Z6077,(R u4 Z984 4),(R u4 Z984 4)⟩,Z1984,(R u57 (R u27 Z3014 27) 57),Z4611⟩,⟨⟨(R u96 Z1217 96),Z6965,(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R Z2237 u111 111),Z3422,(R (R Z4852 u78 78) u112 112)⟩⟩,⟨⟨⟨Z228,Z5364,Z228,Z228⟩,⟨(R u86 Z1531 86),Z7576,(R u86 Z1531 86),(R u86 Z1531 86)⟩,Z2694,Z3828⟩,⟨⟨(R u80 (R u79 Z732 79) 80),Z5706,(R u80 (R u79 Z732 79) 80),(R u80 (R u79 Z732 79) 80)⟩,⟨(R u4 Z1827 4),(R Z7805 u111 111),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2843 117),Z4266⟩,⟨⟨(R Z1044 u22 22),Z6425,(R Z1044 u22 22),(R Z1044 u22 22)⟩,Z2032,Z3088,Z4696⟩,⟨⟨Z1288,Z7009,Z1288,Z1288⟩,(R (R Z2293 u76 76) u112 112),Z3545,(R Z4889 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5229,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1339,(R (R Z7144 u64 64) u128 128),Z1339,Z1339⟩,(R u57 (R u53 Z2518 53) 57),Z3639⟩,⟨⟨(R u1 Z392 1),Z5526,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1637 96),(R (R Z7672 u64 64) u128 128),(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u53 Z2725 53),Z3878⟩,⟨⟨(R Z885 u22 22),Z5802,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u117 Z1900 117),(R (R (R (R Z7850 u46 46) u64 64) u111 111) u128 128),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2921 57),Z4406⟩,⟨⟨(R u86 Z1126 86),(R (R Z6685 u64 64) u128 128),(R u86 Z1126 86),(R u86 Z1126 86)⟩,(R u121 (R u109 Z2121 109) 121),(R (R Z3235 u61 61) u64 64),(R Z4785 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5294 u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u27 Z1403 27),(R Z7254 u111 111),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2607,Z3721⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5558,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1712,(R (R Z7747 u64 64) u128 128),Z1712,Z1712⟩,Z2753,(R Z3996 u78 78)⟩,⟨⟨Z956,(R Z5849 u112 112),Z956,Z956⟩,Z1954,(R u121 Z2974 121),Z4540⟩,⟨⟨Z1177,(R (R (R Z6880 u46 46) u64 64) u128 128),Z1177,Z1177⟩,Z2198,Z3357,(R Z4822 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5334,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1495 u125 125),(R (R Z7361 u64 64) u128 128),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2663,Z3784⟩,⟨⟨(R u109 (R u79 Z638 79) 109),Z5654,(R u109 (R u79 Z638 79) 109),(R u109 (R u79 Z638 79) 109)⟩,⟨Z1797,(R (R Z7781 u64 64) u128 128),Z1797,Z1797⟩,(R u53 Z2809 53),(R Z4226 u112 112)⟩,⟨⟨(R u68 Z999 68),Z6130,(R u68 Z999 68),(R u68 Z999 68)⟩,Z1998,(R u121 Z3028 121),(R Z4656 u112 112)⟩,⟨⟨(R u96 Z1226 96),Z6976,(R u96 Z1226 96),(R u96 Z1226 96)⟩,(R Z2241 u111 111),Z3430,(R Z4858 u78 78)⟩⟩,⟨⟨⟨(R (R Z276 u72 72) u78 78),Z5372,(R (R Z276 u72 72) u78 78),(R (R Z276 u72 72) u78 78)⟩,⟨(R u27 Z1566 27),(R (R Z7587 u64 64) u128 128),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2700,Z3835⟩,⟨⟨(R u80 (R u79 Z737 79) 80),Z5722,(R u80 (R u79 Z737 79) 80),(R u80 (R u79 Z737 79) 80)⟩,⟨(R u4 Z1834 4),(R (R Z7817 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2847 117),Z4291⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),Z6494,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,Z2044,(R Z3099 u128 128),Z4710⟩,⟨⟨Z1302,(R (R Z7021 u64 64) u128 128),Z1302,Z1302⟩,(R (R (R u109 Z2342 109) u111 111) u125 125),Z3569,(R Z4894 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5234,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z1346 27),(R (R Z7166 u64 64) u128 128),(R u27 Z1346 27),(R u27 Z1346 27)⟩,(R u121 (R u117 Z2544 117) 121),Z3651⟩,⟨⟨(R u65 Z421 65),Z5533,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u80 Z1644 80) 96),(R (R (R Z7686 u64 64) u111 111) u128 128),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,(R (R u53 Z2736 53) u61 61),Z3882⟩,⟨⟨Z899,Z5808,Z899,Z899⟩,(R u117 Z1909 117),(R (R (R u57 Z2929 57) u58 58) u61 61),Z4412⟩,⟨⟨Z1130,Z6722,Z1130,Z1130⟩,(R u121 (R u109 Z2128 109) 121),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R Z4792 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5299,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u96 Z1433 96),(R Z7275 u111 111),(R u96 Z1433 96),(R u96 Z1433 96)⟩,Z2611,Z3732⟩,⟨⟨(R u79 Z532 79),(R Z5569 u112 112),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1744,(R Z7756 u111 111),Z1744,Z1744⟩,(R u62 (R u53 Z2758 53) 62),(R Z4032 u78 78)⟩,⟨⟨(R Z968 u91 91),Z5857,(R Z968 u91 91),(R Z968 u91 91)⟩,Z1963,(R u57 Z3000 57),Z4552⟩,⟨⟨Z1181,(R (R Z6900 u64 64) u128 128),Z1181,Z1181⟩,Z2213,Z3382,(R Z4840 u78 78)⟩⟩,⟨⟨⟨(R u1 Z181 1),Z5339,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1499 u125 125),(R (R (R Z7396 u64 64) u111 111) u128 128),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2668,Z3791⟩,⟨⟨(R u109 Z644 109),Z5675,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1805,(R Z7788 u111 111),Z1805,Z1805⟩,(R u53 Z2819 53),Z4238⟩,⟨⟨(R u68 Z1008 68),Z6206,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R Z2024 u111 111),(R Z3050 u91 91),Z4674⟩,⟨⟨(R u57 (R u27 Z1248 27) 57),(R (R Z6991 u64 64) u128 128),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,Z2248,Z3451,(R Z4872 u78 78)⟩⟩,⟨⟨⟨(R u79 Z321 79),Z5387,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R (R Z7604 u64 64) u128 128),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,Z2706,Z3854⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5737 u112 112),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u68 Z1848 68),(R (R Z7826 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R Z2880 u64 64),Z4303⟩,⟨⟨(R u117 Z1067 117),(R (R Z6566 u64 64) u128 128),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2059,(R Z3103 u128 128),Z4726⟩,⟨⟨(R Z1313 u58 58),(R (R (R Z7035 u64 64) u111 111) u128 128),(R Z1313 u58 58),(R Z1313 u58 58)⟩,(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),Z3577,(R Z4902 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21609 ok21609)
