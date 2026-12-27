import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s25609 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1105964) (lf 90117) (lf 90117)) (node (lf 11068262641749675245580) (lf 139652607492186) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698569875) (lf 1153009475603660822) (lf 14698569875) (lf 14698569875)) (lf 2056371)) (node (node (lf 1138699) (lf 139646432804871) (lf 1138699) (lf 1138699)) (node (lf 6936804533563976614036) (lf 9298194940028278063156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610379350227) (lf 1153042461892509732) (lf 122610379350227) (lf 122610379350227)) (lf 14020088513050675347548)) (node (node (lf 1237015) (lf 117653516222469) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 8412724223781565628506) (lf 1564735) (lf 1564735)) (lf 6510288929) (lf 3227927)) (node (node (lf 990879889287708812) (lf 16107044908) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1646789) (lf 6051198665889813790732) (lf 1646789) (lf 1646789)) (lf 2056429) (lf 3359067))) (node (node (node (lf 1335431) (lf 14362386518) (lf 1335431) (lf 1335431)) (node (lf 16040583335) (lf 837768490630152236) (lf 16040583335) (lf 16040583335)) (node (lf 48934106488855) (lf 1153018271965249562) (lf 48934106488855) (lf 48934106488855)) (lf 2023543)) (node (node (lf 1206988890464952324) (lf 1144013270325116980) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 135802102669479) (lf 8043708259921224646714) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305051) (lf 8117423173124600873008) (lf 15101305051) (lf 15101305051)) (lf 141304358756543)) (node (node (lf 5972893717) (lf 1026938371710943318) (lf 5972893717) (lf 5972893717)) (node (lf 175926021586976) (lf 140754333827084) (lf 175926021586976) (lf 175926021586976)) (lf 1876195) (lf 3309863)) (node (node (lf 12013838499) (lf 12214501430) (lf 12013838499) (lf 12013838499)) (node (lf 13624713357) (lf 1153006176531857422) (lf 13624713357) (lf 13624713357)) (lf 7584194605) (lf 3391845))) (node (node (node (lf 1613957) (lf 16107233392) (lf 1613957) (lf 1613957)) (node (lf 3959857203) (lf 1144027563506122796) (lf 3959857203) (lf 3959857203)) (node (lf 118211661586583) (lf 846777895753285664) (lf 118211661586583) (lf 118211661586583)) (lf 16577650871)) (node (node (lf 139277) (lf 1135007170716205110) (lf 139277) (lf 139277)) (node (lf 3825655849) (lf 8855446063959214129210) (lf 3825655849) (lf 3825655849)) (node (lf 52232909938767) (lf 1153025970560024632) (lf 52232909938767) (lf 52232909938767)) (lf 3162371)) (node (node (lf 50031738707979) (lf 1144034160575987717) (lf 50031738707979) (lf 50031738707979)) (node (lf 11953940565910847266820) (lf 140752723410980) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 16040911047) (lf 3473723)) (node (node (lf 12282290339) (lf 131953878499386) (lf 12282290339) (lf 12282290339)) (node (lf 52232104501263) (lf 1153042460416114702) (lf 52232104501263) (lf 52232104501263)) (lf 16175194319) (lf 3539313))) (node (node (node (lf 79791760605869320014184452) (lf 5637505029) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 6863008549520194945170) (lf 1144052852273938476) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12691792317210438467608) (lf 1153040262600785952) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1153056760913395896)) (node (node (lf 12013707411) (lf 113255335444485) (lf 12013707411) (lf 12013707411)) (node (lf 105016045559987) (lf 9298194954321929224270) (lf 105016045559987) (lf 105016045559987)) (node (lf 9371954918371161194702) (lf 999917877149286488) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3195149)) (node (node (lf 12684845205) (lf 1080990363332509798) (lf 12684845205) (lf 12684845205)) (node (lf 7896134315035445444742) (lf 138003608993886) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1974441) (lf 3211601)) (node (node (lf 11879653541) (lf 15435874388) (lf 11879653541) (lf 11879653541)) (node (lf 7584096329) (lf 7010555462912068419604) (lf 7584096329) (lf 7584096329)) (lf 974947) (lf 3506557)))) (node (node (node (node (lf 155659) (lf 12080701492) (lf 155659) (lf 155659)) (node (lf 11068532859376786243596) (lf 138553498501216) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 51133264076821) (lf 1153018271696814102) (lf 51133264076821) (lf 51133264076821)) (lf 9224480056518695862450)) (node (node (lf 5033271307) (lf 927840488210939956) (lf 5033271307) (lf 5033271307)) (node (lf 9002857884217955877012) (lf 8855274924974350483510) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956933029675210) (lf 990895283255345190) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 9445872513900345000124)) (node (node (lf 118209782145171) (lf 125351037140997) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823216705591) (lf 9371972930014716657754) (lf 69823216705591) (lf 69823216705591)) (lf 123710025179297) (lf 3162395)) (node (node (lf 990895282853150860) (lf 102266661453876) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 6107521091) (lf 1153009474932572172) (lf 6107521091) (lf 6107521091)) (lf 2056431) (lf 3490139))) (node (node (node (lf 1335443) (lf 14630821978) (lf 1335443) (lf 1335443)) (node (lf 1071961176328683662) (lf 1008905279020367916) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 103367511432038939215151126) (lf 1153030366593335322) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7986798679)) (node (node (lf 9961593089371192508422) (lf 100061195714565) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 100617327796375) (lf 9371873833230728282170) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353243) (lf 1153030368069730352) (lf 16980353243) (lf 16980353243)) (lf 9445881521099734106302)) (node (node (lf 10268893333) (lf 1135024762768031830) (lf 10268893333) (lf 10268893333)) (node (lf 13356277955) (lf 140752723279892) (lf 13356277955) (lf 13356277955)) (lf 1876069) (lf 3457325)) (node (node (lf 55528357437477) (lf 125356540198966) (lf 55528357437477) (lf 55528357437477)) (node (lf 15906414733) (lf 1153012773601722382) (lf 15906414733) (lf 15906414733)) (lf 16980517101) (lf 3408231))) (node (node (node (lf 319495) (lf 16912539772) (lf 319495) (lf 319495)) (node (lf 3691405347) (lf 138546787287084) (lf 3691405347) (lf 3691405347)) (node (lf 9076798002144061571270) (lf 855787294031331360) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2023641)) (node (node (lf 10805715087) (lf 927843786880041018) (lf 10805715087) (lf 10805715087)) (node (lf 12416639145) (lf 9298185936127558189114) (lf 12416639145) (lf 12416639145)) (node (lf 12913153249393756520526) (lf 1153042463234687032) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3293443)) (node (node (lf 1270064576834265098) (lf 1026943869403299936) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 1630279) (lf 124807187660848) (lf 1630279) (lf 1630279)) (lf 9076870067985174806694) (lf 3375425)) (node (node (lf 8486322021408760414342) (lf 117661569302606) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131406606491847) (lf 1153003977911222292) (lf 131406606491847) (lf 131406606491847)) (lf 1958119) (lf 3473779))) (node (node (node (lf 1646727) (lf 119855693643820) (lf 1646727) (lf 1646727)) (node (lf 11363716797751741530148) (lf 8855274923874838855732) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14564384969) (lf 846773497975144484) (lf 14564384969) (lf 14564384969)) (lf 1007707)) (node (node (lf 14161207443) (lf 981897977390645326) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648923) (lf 1080981565829988436) (lf 103916399648923) (lf 103916399648923)) (node (lf 1144037465621446862) (lf 140752388063326) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3162383)) (node (node (lf 14832607387) (lf 1144046255808168048) (lf 14832607387) (lf 14832607387)) (node (lf 8486466157489704943750) (lf 140754334285892) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1007725) (lf 3375445)) (node (node (lf 1450153) (lf 119861129461846) (lf 1450153) (lf 1450153)) (node (lf 12396716473472877395984) (lf 882808890990297108) (lf 12396716473472877395984) (lf 12396716473472877395984)) (lf 679987) (lf 3408255)))) (node (node (node (node (lf 548883) (lf 12483338298) (lf 548883) (lf 548883)) (node (lf 12819243175) (lf 138553766936676) (lf 12819243175) (lf 12819243175)) (node (lf 102762089264516544363790356) (lf 140750106050582) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 7852564565)) (node (node (lf 10403045515) (lf 98965106884660) (lf 10403045515) (lf 10403045515)) (node (lf 34638441930775) (lf 9371873831031705026614) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224371956382669815962) (lf 7969822198936891752496) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 69826975096895)) (node (node (lf 963870386017198214) (lf 138547525812308) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 17114325175) (lf 9371972933313251541088) (lf 17114325175) (lf 17114325175)) (lf 1153045214564942040) (lf 3178785)) (node (node (lf 1297089471455625232) (lf 119858847760436) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1794251) (lf 8117423153333391573004) (lf 1794251) (lf 1794251)) (lf 1859755) (lf 3162463))) (node (node (node (lf 1089541) (lf 15301910628) (lf 1089541) (lf 1089541)) (node (lf 3288702993) (lf 1144014369366392876) (lf 3288702993) (lf 3288702993)) (node (lf 119311441748167) (lf 1153011675298037792) (lf 119311441748167) (lf 119311441748167)) (lf 2023655)) (node (node (lf 927820697673220230) (lf 1008906381015384118) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9076653869361651925158) (lf 8855401027962940342330) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2072797) (lf 1153042462697816112) (lf 2072797) (lf 2072797)) (lf 141304359002353)) (node (node (lf 10805780629) (lf 1008926172224684122) (lf 10805780629) (lf 10805780629)) (node (lf 14161600707) (lf 140752723329050) (lf 14161600707) (lf 14161600707)) (lf 15906676901) (lf 3473717)) (node (node (lf 810740302977712260) (lf 139650191573046) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 129755929673868) (lf 140750105985038) (lf 129755929673868) (lf 129755929673868)) (lf 2072813) (lf 3391851))) (node (node (node (lf 1368199) (lf 17046757502) (lf 1368199) (lf 1368199)) (node (lf 12550840499) (lf 1144031961552699436) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061472918) (lf 140750106132512) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17248985273)) (node (node (lf 11879587985) (lf 981886982274367546) (lf 11879587985) (lf 11879587985)) (node (lf 833265998702641304) (lf 1080977167783460942) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 140202833862875) (lf 140750240579646) (lf 140202833862875) (lf 140202833862875)) (lf 3383707)) (node (node (lf 14698111115) (lf 1144037459715145824) (lf 14698111115) (lf 14698111115)) (node (lf 98531217785703672605851654) (lf 140754334122032) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1892553) (lf 3178821)) (node (node (lf 3825541159) (lf 126457662455886) (lf 3825541159) (lf 3825541159)) (node (lf 999912930287337614) (lf 1153009475469443092) (lf 999912930287337614) (lf 999912930287337614)) (lf 1974385) (lf 3449251))) (node (node (node (lf 1646725) (lf 125351036813317) (lf 1646725) (lf 1646725)) (node (lf 101716973740181) (lf 1144013269855010868) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008925627905540248) (lf 1153018272636338212) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 2056411)) (node (node (lf 1220629) (lf 1026933971449659397) (lf 1220629) (lf 1220629)) (node (lf 9224227824150619963546) (lf 1144046255204073556) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510338141) (lf 8191327255104513048646) (lf 6510338141) (lf 6510338141)) (lf 3326223)) (node (node (lf 12684894349) (lf 12482723884) (lf 12684894349) (lf 12684894349)) (node (lf 5973286983) (lf 140752723837016) (lf 5973286983) (lf 5973286983)) (lf 909387) (lf 3408215)) (node (node (lf 3959775267) (lf 131955757547606) (lf 3959775267) (lf 3959775267)) (node (lf 6107603027) (lf 140750106034196) (lf 6107603027) (lf 6107603027)) (lf 2007267) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 13825531982) (lf 1204357) (lf 1204357)) (node (lf 16040468623) (lf 139653412798566) (lf 16040468623) (lf 16040468623)) (node (lf 102762974726248130400518164) (lf 1153042460952985622) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2007269)) (node (node (lf 7453250302387237781643) (lf 1035926879268028468) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407757334) (lf 9371927874227233570870) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605909) (lf 972880885416919088) (lf 68725718605909) (lf 68725718605909)) (lf 14093884496544902398014)) (node (node (lf 3825410071) (lf 981902375437156438) (lf 3825410071) (lf 3825410071)) (node (lf 4228259873) (lf 9372081019704308629600) (lf 4228259873) (lf 4228259873)) (lf 1153045214564909216) (lf 3326241)) (node (node (lf 1335331) (lf 138550545711156) (lf 1335331) (lf 1335331)) (node (lf 13893197963) (lf 1153002877996924942) (lf 13893197963) (lf 13893197963)) (lf 9224444023323630321834) (lf 3408225))) (node (node (node (lf 565253) (lf 15436144742) (lf 565253) (lf 565253)) (node (lf 16174686353) (lf 1080966172666970156) (lf 16174686353) (lf 16174686353)) (node (lf 122610110881943) (lf 7969786161343779700768) (lf 122610110881943) (lf 122610110881943)) (lf 17114783959)) (node (node (lf 3288473615) (lf 1035927978913873974) (lf 3288473615) (lf 3288473615)) (node (lf 9076653868811560468630) (lf 8855419042361449857082) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701915) (lf 990895284463304760) (lf 69825498701915) (lf 69825498701915)) (lf 17249050865)) (node (node (lf 14563942553) (lf 1035947769988956250) (lf 14563942553) (lf 14563942553)) (node (lf 55531042021443) (lf 1130525562998865952) (lf 55531042021443) (lf 55531042021443)) (lf 1892455) (lf 3277113)) (node (node (lf 1368103) (lf 119859250413626) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 1153030365788028942) (lf 1695823) (lf 1695823)) (lf 8523735143) (lf 3408241))) (node (node (node (lf 598023) (lf 102258474057733) (lf 598023) (lf 598023)) (node (lf 12282388643) (lf 1135030259721961516) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348809) (lf 1153029267484344352) (lf 53332287348809) (lf 53332287348809)) (lf 2105561)) (node (node (lf 1812111379) (lf 1035930177802911802) (lf 1812111379) (lf 1812111379)) (node (lf 11585104751532957909018) (lf 8412697195586731589710) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610245099727) (lf 140750643232836) (lf 122610245099727) (lf 122610245099727)) (lf 3260681)) (node (node (lf 10805797005) (lf 1135032459349426276) (lf 10805797005) (lf 10805797005)) (node (lf 127007486189767) (lf 124807724630084) (lf 127007486189767) (lf 127007486189767)) (lf 16175112361) (lf 3162439)) (node (node (lf 11342766245) (lf 14362001492) (lf 11342766245) (lf 11342766245)) (node (lf 8781650092016033906830) (lf 8117306064141126238228) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1153054011731837104) (lf 3391869))) (node (node (node (lf 1384601) (lf 131950321729580) (lf 1384601) (lf 1384601)) (node (lf 103916265447589) (lf 8855446060660679245876) (lf 103916265447589) (lf 103916265447589)) (node (lf 104576584825608357357961242) (lf 1153025969217847332) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 14020088513050675347548)) (node (node (lf 10182981044251920580612) (lf 1080977169327194190) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 139100906021045) (lf 9298167937122211463254) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510338081) (lf 8191345279398627213400) (lf 6510338081) (lf 6510338081)) (lf 3277077)) (node (node (lf 14832279693) (lf 14630469676) (lf 14832279693) (lf 14832279693)) (node (lf 13490512069) (lf 140754334498910) (lf 13490512069) (lf 13490512069)) (lf 614443) (lf 3211609)) (node (node (lf 1400971) (lf 125358956118106) (lf 1400971) (lf 1400971)) (node (lf 14698602707) (lf 1153042460818767892) (lf 14698602707) (lf 14698602707)) (lf 2023651) (lf 119855827861509))))) (node (node (node (node (node (lf 90119) (lf 12080021509) (lf 90119) (lf 90119)) (node (lf 11068532859376786292772) (lf 125359358771296) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 981902380672499858) (lf 1153011674626949142) (lf 981902380672499858) (lf 981902380672499858)) (lf 1859795)) (node (node (lf 1006739467) (lf 139647037456428) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424759972) (lf 9371981916323250487348) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610379350171) (lf 1153043561404153892) (lf 122610379350171) (lf 122610379350171)) (lf 141304224522429)) (node (node (lf 10256632912558071889926) (lf 117656804573268) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4228341815) (lf 8855446081551400173658) (lf 4228341815) (lf 4228341815)) (lf 12986944728738600517664) (lf 3277079)) (node (node (lf 990895282853200020) (lf 16912449580) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1777865) (lf 7231790286609372577804) (lf 1777865) (lf 1777865)) (lf 1941707) (lf 3391835))) (node (node (node (lf 1597575) (lf 14362001415) (lf 1597575) (lf 1597575)) (node (lf 1071961176731369638) (lf 927840484519739436) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 52232641372183) (lf 1153022670011826202) (lf 52232641372183) (lf 52232641372183)) (lf 8523800679)) (node (node (lf 1155211) (lf 837769595174993974) (lf 1155211) (lf 1155211)) (node (lf 135802102669463) (lf 8265069188806141919290) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305051) (lf 1153029268558086192) (lf 15101305051) (lf 15101305051)) (lf 140204310257855)) (node (node (lf 3825475609) (lf 1026938371845161046) (lf 3825475609) (lf 3825475609)) (node (lf 175925618933792) (lf 140752723230734) (lf 175925618933792) (lf 175925618933792)) (lf 1892579) (lf 3326247)) (node (node (lf 12013854883) (lf 117659958689846) (lf 12013854883) (lf 12013854883)) (node (lf 14832722061) (lf 6493974567954688507918) (lf 14832722061) (lf 14832722061)) (lf 8389501029) (lf 3424613))) (node (node (node (lf 1105927) (lf 16912449541) (lf 1105927) (lf 1105927)) (node (lf 3557187619) (lf 119852807913516) (lf 3557187619) (lf 3557187619)) (node (lf 122609976533143) (lf 7969822190140798730272) (lf 122609976533143) (lf 122609976533143)) (lf 2105591)) (node (node (lf 270353) (lf 1144014369836744758) (lf 270353) (lf 270353)) (node (lf 11511025036863824265240) (lf 9298167921729048674362) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 69825364451415) (lf 1153029269094957112) (lf 69825364451415) (lf 69825364451415)) (lf 3187075)) (node (node (lf 1270046982567772170) (lf 1144034161180262490) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 15369543875) (lf 140754334023716) (lf 15369543875) (lf 15369543875)) (lf 16577781927) (lf 3506491)) (node (node (lf 15503515811) (lf 138550948364346) (lf 15503515811) (lf 15503515811)) (node (lf 122609439695047) (lf 1153043559927758862) (lf 122609439695047) (lf 122609439695047)) (lf 1974511) (lf 3359091))) (node (node (node (lf 1187975) (lf 9060384812) (lf 1187975) (lf 1187975)) (node (lf 1482805) (lf 7600896326860307644468) (lf 1482805) (lf 1482805)) (node (lf 12691792317210304249880) (lf 8191345248612301635616) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 2056315)) (node (node (lf 14161191059) (lf 113258758045774) (lf 14161191059) (lf 14161191059)) (node (lf 105016045559979) (lf 9371981930616901648462) (lf 105016045559979) (lf 105016045559979)) (node (lf 1008928926708973774) (lf 140751985410136) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3244301)) (node (node (lf 14832328853) (lf 1135033558861054054) (lf 14832328853) (lf 14832328853)) (node (lf 8486430125394151096454) (lf 17181728956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1080990369708572840) (lf 3244369)) (node (node (lf 12416524453) (lf 16107044948) (lf 12416524453) (lf 12416524453)) (node (lf 7584096273) (lf 1153018271562596372) (lf 7584096273) (lf 7584096273)) (lf 974931) (lf 3539325)))) (node (node (node (node (lf 286731) (lf 12214902838) (lf 286731) (lf 286731)) (node (lf 11879669927) (lf 139653010145376) (lf 11879669927) (lf 11879669927)) (node (lf 48933972254741) (lf 1153022669743390742) (lf 48933972254741) (lf 48933972254741)) (lf 8389566565)) (node (node (lf 1812062219) (lf 927840488345157684) (lf 1812062219) (lf 1812062219)) (node (lf 9002857885867424645268) (lf 9297996782744185028662) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956933029675162) (lf 140750106181670) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445872513899808129212)) (node (node (lf 819738705199775878) (lf 125353386082388) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12819325111) (lf 9371981937213971415130) (lf 12819325111) (lf 12819325111)) (lf 141302345490593) (lf 3195163)) (node (node (lf 1318945) (lf 113261777895476) (lf 1318945) (lf 1318945)) (node (lf 6107521035) (lf 1153018271025725452) (lf 6107521035) (lf 6107521035)) (lf 1958091) (lf 3539291))) (node (node (node (lf 1597587) (lf 14630838362) (lf 1597587) (lf 1597587)) (node (lf 1450033) (lf 1080962874132037676) (lf 1450033) (lf 1450033)) (node (lf 103367511405016791359471638) (lf 1153042461221421082) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 7986798647)) (node (node (lf 9731956875) (lf 963870384875814966) (lf 9731956875) (lf 9731956875)) (node (lf 105015642742935) (lf 1026922976333430842) (lf 105015642742935) (lf 105015642742935)) (node (lf 16980386013) (lf 8117540266714912718896) (lf 16980386013) (lf 16980386013)) (lf 9445881521099733975230)) (node (node (lf 10805780631) (lf 1135024762902249558) (lf 10805780631) (lf 10805780631)) (node (lf 13624713411) (lf 140754333892628) (lf 13624713411) (lf 13624713411)) (lf 13134604257418382426180) (lf 3522861)) (node (node (lf 55528894341157) (lf 126456051843126) (lf 55528894341157) (lf 55528894341157)) (node (lf 15906611341) (lf 8191147080333092323342) (lf 15906611341) (lf 15906611341)) (lf 1974509) (lf 3424615))) (node (node (node (lf 581639) (lf 17046683653) (lf 581639) (lf 581639)) (node (lf 3959840803) (lf 139646433132588) (lf 3959840803) (lf 3959840803)) (node (lf 8191327264458147414166) (lf 972880884343177248) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16577667257)) (node (node (lf 11879456911) (lf 102263641767994) (lf 11879456911) (lf 11879456911)) (node (lf 12416639129) (lf 9371972912422530613306) (lf 12416639129) (lf 12416639129)) (node (lf 12913288357932669026382) (lf 1153043562746331192) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3416479)) (node (node (lf 12550627475) (lf 1080987064931844192) (lf 12550627475) (lf 12550627475)) (node (lf 47834057990211) (lf 140749300326448) (lf 47834057990211) (lf 47834057990211)) (lf 16175128805) (lf 3408193)) (node (node (lf 1384489) (lf 119860592590926) (lf 1384489) (lf 1384489)) (node (lf 122609439662223) (lf 1153006176934510612) (lf 122609439662223) (lf 122609439662223)) (lf 17114718415) (lf 3506547))) (node (node (node (lf 1187973) (lf 119855827861548) (lf 1187973) (lf 1187973)) (node (lf 11363716796102272647188) (lf 9371783757939645825076) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14564384921) (lf 7231916400593078714404) (lf 14564384921) (lf 14564384921)) (lf 1007675)) (node (node (lf 12013756563) (lf 981897977524863054) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 1026943867054456916) (lf 105015911276699) (lf 105015911276699)) (node (lf 1144036915530088654) (lf 1153030369009254462) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3211535)) (node (node (lf 10805747853) (lf 1144052852877934716) (lf 10805747853) (lf 10805747853)) (node (lf 1646665) (lf 140754334302278) (lf 1646665) (lf 1646665)) (lf 893003) (lf 3424597)) (node (node (lf 1515689) (lf 123159664394326) (lf 1515689) (lf 1515689)) (node (lf 1513271053890682896) (lf 972880883537870868) (lf 1513271053890682896) (lf 1513271053890682896)) (lf 111830139851395718072385586) (lf 3441023)))) (node (node (node (node (lf 548899) (lf 12482723847) (lf 548899) (lf 548899)) (node (lf 11879637135) (lf 139653278580836) (lf 11879637135) (lf 11879637135)) (node (lf 102762974726248130400632852) (lf 1153025968278323222) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7852564533)) (node (node (lf 13624270987) (lf 963869282075574277) (lf 13624270987) (lf 13624270987)) (node (lf 31339772698647) (lf 1080963973643927606) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810525) (lf 8117396151526836600880) (lf 1810525) (lf 1810525)) (lf 69826438225983)) (node (node (lf 963870385950048390) (lf 139646433132549) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 139650796044470) (lf 9298194964217533874272) (lf 139650796044470) (lf 139650796044470)) (lf 1013431976714764448) (lf 3211553)) (node (node (lf 15100813465) (lf 123157382692916) (lf 15100813465) (lf 15100813465)) (node (lf 1663115) (lf 1153025967607234572) (lf 1663115) (lf 1663115)) (lf 2056395) (lf 3277151))) (node (node (node (lf 106501) (lf 15301927012) (lf 106501) (lf 106501)) (node (lf 7583703085) (lf 927843783054671916) (lf 7583703085) (lf 7583703085)) (node (lf 119311441748119) (lf 1153012774809681952) (lf 119311441748119) (lf 119311441748119)) (lf 2023639)) (node (node (lf 1187857) (lf 1008906381149601846) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 9298122885732774887482) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 1153043562209460272) (lf 1826911) (lf 1826911)) (lf 17249067249)) (node (node (lf 12416393365) (lf 1008926172358901850) (lf 12416393365) (lf 12416393365)) (node (lf 14161633475) (lf 140754333941786) (lf 14161633475) (lf 14161633475)) (lf 16443547813) (lf 3522869)) (node (node (lf 1026913085091496068) (lf 113262180548666) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 129757137682572) (lf 8117423154432903200782) (lf 129757137682572) (lf 129757137682572)) (lf 7584211047) (lf 3457387))) (node (node (node (lf 1630343) (lf 98959536521221) (lf 1630343) (lf 1630343)) (node (lf 12148170915) (lf 1008926169741606956) (lf 12148170915) (lf 12148170915)) (node (lf 9076798001593970114710) (lf 7969849211738563002400) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2007257)) (node (node (lf 792721505079378060) (lf 1008908580038639674) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1531963) (lf 8412679181188222074958) (lf 1531963) (lf 1531963)) (node (lf 123710025162959) (lf 972885284268736580) (lf 123710025162959) (lf 123710025162959)) (lf 3178761)) (node (node (lf 14698373275) (lf 1035953267547095140) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821732469624815622) (lf 124807187726392) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1892521) (lf 3227973)) (node (node (lf 3288670245) (lf 131955220676686) (lf 3288670245) (lf 3288670245)) (node (lf 1071970524325265550) (lf 6493992585651732906004) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 7584194609) (lf 3187075))) (node (node (node (lf 1253521) (lf 125353251864620) (lf 1253521) (lf 1253521)) (node (lf 103915996995749) (lf 9298122882434240004148) (lf 103915996995749) (lf 103915996995749)) (node (lf 1794139) (lf 7231952429390097743908) (lf 1794139) (lf 1794139)) (lf 2056379)) (node (node (lf 46732801122323) (lf 1026933973664432206) (lf 46732801122323) (lf 46732801122323)) (node (lf 9224218816401005428890) (lf 1144052852273938516) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690051105) (lf 8191345269503022563398) (lf 53332690051105) (lf 53332690051105)) (lf 3178773)) (node (node (lf 14832377997) (lf 13825065004) (lf 14832377997) (lf 14832377997)) (node (lf 598085) (lf 140754334449752) (lf 598085) (lf 598085)) (lf 909355) (lf 3424599)) (node (node (lf 3959775243) (lf 138552827412566) (lf 3959775243) (lf 3959775243)) (node (lf 5704933443) (lf 8117423157731438084116) (lf 5704933443) (lf 5704933443)) (lf 2007251) (lf 1105925)))) (node (node (node (node (lf 1335429) (lf 688133) (lf 1335429) (lf 1335429)) (node (lf 12819194023) (lf 138554572243056) (lf 12819194023) (lf 12819194023)) (node (lf 1761367) (lf 1153043560464629782) (lf 1761367) (lf 1761367)) (lf 2007221)) (node (node (lf 1155085) (lf 1080962874132037637) (lf 1155085) (lf 1155085)) (node (lf 101717107957911) (lf 9298167919530025418806) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057749) (lf 990895283926433840) (lf 68725987057749) (lf 68725987057749)) (lf 14093884496544365527102)) (node (node (lf 5972893719) (lf 981902375571374166) (lf 5972893719) (lf 5972893719)) (node (lf 3825606689) (lf 9372026978707803340900) (lf 3825606689) (lf 3825606689)) (lf 1153045214430691488) (lf 3178789)) (node (node (lf 2617548835) (lf 139650057355316) (lf 2617548835) (lf 2617548835)) (node (lf 14698504387) (lf 6124994650483552600078) (lf 14698504387) (lf 14698504387)) (lf 1941613) (lf 3490145))) (node (node (node (lf 1155205) (lf 16107044869) (lf 1155205) (lf 1155205)) (node (lf 131953274978448) (lf 1144016568389681196) (lf 131953274978448) (lf 131953274978448)) (node (lf 119311441649815) (lf 8117360113933724549152) (lf 119311441649815) (lf 119311441649815)) (lf 17114783927)) (node (node (lf 139279) (lf 1080963975053443126) (lf 139279) (lf 139279)) (node (lf 1515577) (lf 9298140900131284402234) (lf 1515577) (lf 1515577)) (node (lf 53332690001999) (lf 140750106329144) (lf 53332690001999) (lf 53332690001999)) (lf 17249050849)) (node (node (lf 14564139161) (lf 1080983766262743130) (lf 14564139161) (lf 14564139161)) (node (lf 55531042054213) (lf 140752723378208) (lf 55531042054213) (lf 55531042054213)) (lf 13208400242012121219142) (lf 3359035)) (node (node (lf 10846928731713944436742) (lf 123157785346106) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 6375989319) (lf 8191327224318187470862) (lf 6375989319) (lf 6375989319)) (lf 7449927759) (lf 3441009))) (node (node (node (lf 204817) (lf 102263507337260) (lf 204817) (lf 204817)) (node (lf 12282388627) (lf 1144037459110920236) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348761) (lf 1153030366995988512) (lf 53332287348761) (lf 53332287348761)) (lf 2105529)) (node (node (lf 1812127763) (lf 1080966174076698682) (lf 1812127763) (lf 1812127763)) (node (lf 11585104751532957843482) (lf 9298140911126400680014) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140202699612375) (lf 999907981544636486) (lf 140202699612375) (lf 140202699612375)) (lf 3293449)) (node (node (lf 12684894363) (lf 1144039658134208517) (lf 12684894363) (lf 12684894363)) (node (lf 118211393151171) (lf 124809066807384) (lf 118211393151171) (lf 118211393151171)) (lf 1876169) (lf 3260743)) (node (node (lf 11879653543) (lf 14630469716) (lf 11879653543) (lf 11879653543)) (node (lf 7583948873) (lf 1153011674492731412) (lf 7583948873) (lf 7583948873)) (lf 974965) (lf 3416479))) (node (node (node (lf 1646745) (lf 138547391594540) (lf 1646745) (lf 1646745)) (node (lf 103916265447573) (lf 9371954894725486215220) (lf 103916265447573) (lf 103916265447573)) (node (lf 104576584825608357357895706) (lf 1153029267752779812) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1711436586065756268)) (node (node (lf 83418980840614172431630340) (lf 1135020364855738446) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16980091067) (lf 9371972927815693402198) (lf 16980091067) (lf 16980091067)) (node (lf 6510321753) (lf 1153042465382170712) (lf 6510321753) (lf 6510321753)) (lf 3326229)) (node (node (lf 14832607381) (lf 15033172012) (lf 14832607381) (lf 14832607381)) (node (lf 14564270279) (lf 5903597691702104670220) (lf 14564270279) (lf 14564270279)) (lf 109412288176133264657432618) (lf 3227993)) (node (node (lf 12550758563) (lf 126458467762266) (lf 12550758563) (lf 12550758563)) (node (lf 14430134467) (lf 1153043560330412052) (lf 14430134467) (lf 14430134467)) (lf 2023635) (lf 360453))))) (node (node (node (node (node (lf 155655) (lf 12080685108) (lf 155655) (lf 155655)) (node (lf 11068532859376786292748) (lf 126458870415456) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 46734814781461) (lf 7305658333195195957270) (lf 46734814781461) (lf 46734814781461)) (lf 1859763)) (node (node (lf 1812045835) (lf 819754097153851444) (lf 1812045835) (lf 1812045835)) (node (lf 9002857885867424759956) (lf 9372026952319524274228) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610245066907) (lf 1153018272770555942) (lf 122610245066907) (lf 122610245066907)) (lf 9445872513900345131228)) (node (node (lf 10256777027746147745798) (lf 119855827861588) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8523341883) (lf 9298167939321234718810) (lf 8523341883) (lf 8523341883)) (lf 123710025212121) (lf 3293463)) (node (node (lf 990895282853200012) (lf 17046683692) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1663051) (lf 6493974566855176880140) (lf 1663051) (lf 1663051)) (lf 1941675) (lf 3440987))) (node (node (node (lf 1204363) (lf 14362402902) (lf 1204363) (lf 1204363)) (node (lf 1071953479747289230) (lf 98961684070444) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 103367511432038939215151174) (lf 140750106083354) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8523800663)) (node (node (lf 1187981) (lf 927841587722567734) (lf 1187981) (lf 1187981)) (node (lf 105015642841255) (lf 8855364999165921312826) (lf 105015642841255) (lf 105015642841255)) (node (lf 16980353243) (lf 8117459201921619902512) (lf 16980353243) (lf 16980353243)) (lf 140203773386943)) (node (node (lf 5972959257) (lf 1035945571099918422) (lf 5972959257) (lf 5972959257)) (node (lf 1597507) (lf 140754333843470) (lf 1597507) (lf 1597507)) (lf 1859779) (lf 3375405)) (node (node (lf 8338730055520019054755) (lf 119858981978166) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15906611397) (lf 1153009475066789902) (lf 15906611397) (lf 15906611397)) (lf 7315693613) (lf 3457381))) (node (node (node (lf 122887) (lf 16912523388) (lf 122887) (lf 122887)) (node (lf 3557187603) (lf 123151745450028) (lf 3557187603) (lf 3557187603)) (node (lf 135804653068439) (lf 8117396142730743578656) (lf 135804653068439) (lf 135804653068439)) (lf 17249001689)) (node (node (lf 401425) (lf 1144014369970962486) (lf 401425) (lf 401425)) (node (lf 101717107974297) (lf 9371954898024021098554) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825364451407) (lf 8117540271112959230008) (lf 69825364451407) (lf 69825364451407)) (lf 3195139)) (node (node (lf 1270064574753816586) (lf 1026943867054456837) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 15369576645) (lf 1130524463889874982) (lf 15369576645) (lf 15369576645)) (lf 15503777959) (lf 3522875)) (node (node (lf 127005875298467) (lf 139650460008506) (lf 127005875298467) (lf 127005875298467)) (node (lf 113813078204559) (lf 5903633724897170210836) (lf 113813078204559) (lf 113813078204559)) (lf 17114718439) (lf 3391859))) (node (node (node (lf 1253511) (lf 117656670355500) (lf 1253511) (lf 1253511)) (node (lf 31339638579221) (lf 8264979113515059462196) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709622509769) (lf 1153042461624074272) (lf 123709622509769) (lf 123709622509769)) (lf 1024123)) (node (node (lf 10403111059) (lf 963883578881130574) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559963) (lf 9298239990318203011150) (lf 105016045559963) (lf 105016045559963)) (node (lf 1144037465621479638) (lf 999920076172542044) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3260685)) (node (node (lf 12684845197) (lf 1135033558995271782) (lf 12684845197) (lf 12684845197)) (node (lf 8486466154191170060422) (lf 17181925564) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 909421) (lf 3260753)) (node (node (lf 1384613) (lf 16912449620) (lf 1384613) (lf 1384613)) (node (lf 1513262256589701136) (lf 7010591491709087449108) (lf 1513262256589701136) (lf 1513262256589701136)) (lf 974899) (lf 3359103)))) (node (node (node (node (lf 548875) (lf 12214919222) (lf 548875) (lf 548875)) (node (lf 12819243179) (lf 126459138850916) (lf 12819243179) (lf 12819243179)) (node (lf 51132995510293) (lf 990895282181603350) (lf 51132995510293) (lf 51132995510293)) (lf 8389566549)) (node (node (lf 9597722763) (lf 98961684070405) (lf 9597722763) (lf 9597722763)) (node (lf 1499191) (lf 8486430115492035936310) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 1153025969352065062) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9335178535360133824700)) (node (node (lf 963853893275631750) (lf 131948912214021) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 140200551866551) (lf 9372026973210245202010) (lf 140200551866551) (lf 140200551866551)) (lf 141302345474265) (lf 3244315)) (node (node (lf 6509830169) (lf 12080283700) (lf 6509830169) (lf 6509830169)) (node (lf 1695947) (lf 1153022669072302092) (lf 1695947) (lf 1695947)) (lf 1958059) (lf 3195229))) (node (node (node (lf 1597603) (lf 15033475168) (lf 1597603) (lf 1597603)) (node (lf 3288703017) (lf 1144013269854748716) (lf 3288703017) (lf 3288703017)) (node (lf 103367511432038389123694614) (lf 1153043560733065242) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 7986667575)) (node (node (lf 13892722831) (lf 981884783251111990) (lf 13892722831) (lf 13892722831)) (node (lf 135801968320663) (lf 1080966172667183162) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843421) (lf 1153040263674527792) (lf 1843421) (lf 1843421)) (lf 9408965512754617893054)) (node (node (lf 12416393367) (lf 1144031961552699397) (lf 12416393367) (lf 12416393367)) (node (lf 14161584323) (lf 140754333909014) (lf 14161584323) (lf 14161584323)) (lf 13134604257418382426148) (lf 3375413)) (node (node (lf 88255274414891845003001860) (lf 131953610063926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 129757137682628) (lf 1153018271159943182) (lf 129757137682628) (lf 129757137682628)) (lf 16980484325) (lf 3457383))) (node (node (node (lf 1171591) (lf 17046741118) (lf 1171591) (lf 1171591)) (node (lf 3959840787) (lf 1080981565829988396) (lf 3959840787) (lf 3959840787)) (node (lf 9076798002144061571222) (lf 990895282852692000) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105589)) (node (node (lf 10805715085) (lf 963872580610506757) (lf 10805715085) (lf 10805715085)) (node (lf 12416622761) (lf 9298239979323086733370) (lf 12416622761) (lf 12416622761)) (node (lf 123710025195735) (lf 972881985733853246) (lf 123710025195735) (lf 123710025195735)) (lf 3514795)) (node (node (lf 14698111123) (lf 1135030260326170720) (lf 14698111123) (lf 14698111123)) (node (lf 56630687948871) (lf 140752723509296) (lf 56630687948871) (lf 56630687948871)) (lf 1892581) (lf 3522881)) (node (node (lf 2751782949) (lf 123159127523406) (lf 2751782949) (lf 2751782949)) (node (lf 131406606491791) (lf 6493974571253223391252) (lf 131406606491791) (lf 131406606491791)) (lf 2089199) (lf 3539315))) (node (node (node (lf 1253509) (lf 123154228576300) (lf 1253509) (lf 1253509)) (node (lf 11363716797751741415444) (lf 9371873829932193398836) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 15101272265) (lf 7969786163542802956324) (lf 15101272265) (lf 15101272265)) (lf 2072827)) (node (node (lf 14161240211) (lf 1008919575154917454) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029098) (lf 1135030259721961556) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 8117540274411494113342) (lf 1843297) (lf 1843297)) (lf 3244303)) (node (node (lf 12684894357) (lf 12080021548) (lf 12684894357) (lf 12684894357)) (node (lf 4899528773) (lf 990910671921840216) (lf 4899528773) (lf 4899528773)) (lf 892971) (lf 3473749)) (node (node (lf 1400875) (lf 125358687682646) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 990895282047385620) (lf 1728595) (lf 1728595)) (lf 2023669) (lf 3473791)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12483354682) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819243151) (lf 131956831289446) (lf 12819243151) (lf 12819243151)) (node (lf 102762974708232082422267924) (lf 1153030366324899862) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 7852433461)) (node (node (lf 11476885643) (lf 981883680853491717) (lf 11476885643) (lf 11476885643)) (node (lf 30239992635415) (lf 8486466144289054965814) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555817045) (lf 1153022671488221232) (lf 53332555817045) (lf 53332555817045)) (lf 14093884496544902529118)) (node (node (lf 1677910037) (lf 139647037456468) (lf 1677910037) (lf 1677910037)) (node (lf 4228325425) (lf 9371981940512506298464) (lf 4228325425) (lf 4228325425)) (lf 9445746397716005191840) (lf 3244321)) (node (node (lf 15100813457) (lf 126455917625396) (lf 15100813457) (lf 15100813457)) (node (lf 13893198019) (lf 1153042460281896972) (lf 13893198019) (lf 13893198019)) (lf 2056363) (lf 3318163))) (node (node (node (lf 172037) (lf 15435874309) (lf 172037) (lf 172037)) (node (lf 7583703081) (lf 981886979388424236) (lf 7583703081) (lf 7583703081)) (node (lf 122610110881991) (lf 846773497706709024) (lf 122610110881991) (lf 122610110881991)) (lf 2023607)) (node (node (lf 1140973581) (lf 1026920779524898870) (lf 1140973581) (lf 1140973581)) (node (lf 9076626847213796245654) (lf 8265123232001670463546) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034775) (lf 855787295641944120) (lf 53332690034775) (lf 53332690034775)) (lf 17249067233)) (node (node (lf 14563877013) (lf 1026940570734198874) (lf 14563877013) (lf 14563877013)) (node (lf 8338874188302428700867) (lf 124807187529760) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15369543845) (lf 3424567)) (node (node (lf 8412526037914533249156) (lf 12482936890) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1062970471896088716) (lf 1153029266276384782) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 8523751535) (lf 3285391))) (node (node (node (lf 204807) (lf 98964972404780) (lf 204807) (lf 204807)) (node (lf 12148170899) (lf 1135026961187029036) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 8117423164328507850784) (lf 1777753) (lf 1777753)) (lf 2007225)) (node (node (lf 1204243) (lf 1026922976333217797) (lf 1204243) (lf 1204243)) (node (lf 32439015923739) (lf 9298122896727891165262) (lf 32439015923739) (lf 32439015923739)) (node (lf 140202833862871) (lf 990899682778251332) (lf 140202833862871) (lf 140202833862871)) (lf 3211529)) (node (node (lf 981886983751221386) (lf 1035953267681312868) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 98531217821735768226848774) (lf 140752723574840) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1974501) (lf 3260741)) (node (node (lf 3825541157) (lf 138552290541646) (lf 3825541157) (lf 3825541157)) (node (lf 1071978770998050958) (lf 6789140490831622602772) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 1657386792662171696) (lf 3219847))) (node (node (node (lf 1384593) (lf 126452763508780) (lf 1384593) (lf 1384593)) (node (lf 103915996995733) (lf 8855419039062914973748) (lf 103915996995733) (lf 103915996995733)) (node (lf 52233044189211) (lf 1153022670682914852) (lf 52233044189211) (lf 52233044189211)) (lf 2072701)) (node (node (lf 46732801155093) (lf 1026933973798649934) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227823600260169882) (lf 8265123247394833252438) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510338137) (lf 1153042464174211142) (lf 6510338137) (lf 6510338137)) (lf 3195157)) (node (node (lf 14832607393) (lf 688172) (lf 14832607393) (lf 14832607393)) (node (lf 5973286981) (lf 1130525567025397852) (lf 5973286981) (lf 5973286981)) (lf 811083) (lf 3473751)) (node (node (lf 1400995) (lf 139652339056726) (lf 1400995) (lf 1400995)) (node (lf 5704933395) (lf 1153025968144105492) (lf 5704933395) (lf 5704933395)) (lf 2007219) (lf 98965106622469)))) (node (node (node (node (lf 1597573) (lf 1089620) (lf 1597573) (lf 1597573)) (node (lf 12819193999) (lf 139654083887216) (lf 12819193999) (lf 12819193999)) (node (lf 52232775721031) (lf 1153009475872096282) (lf 52232775721031) (lf 52232775721031)) (lf 16980549861)) (node (node (lf 9887652990688889487364) (lf 1080962875541815348) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015777091735) (lf 9298194941127789690934) (lf 105015777091735) (lf 105015777091735)) (node (lf 1567305453124927572) (lf 140750106263600) (lf 1567305453124927572) (lf 1567305453124927572)) (lf 115457101795695841518534718)) (node (node (lf 2214797333) (lf 1008923973201428566) (lf 2214797333) (lf 2214797333)) (node (lf 175926021652528) (lf 9372026979807314968678) (lf 175926021652528) (lf 175926021652528)) (lf 827491) (lf 3162407)) (node (node (lf 11208532131) (lf 102266795671606) (lf 11208532131) (lf 11208532131)) (node (lf 14698504331) (lf 7305586271203111387150) (lf 14698504331) (lf 14698504331)) (lf 7584194661) (lf 3514795))) (node (node (node (lf 1220741) (lf 16107217008) (lf 1220741) (lf 1220741)) (node (lf 1466419) (lf 113255335444524) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 8191147090228696973344) (lf 135804250415255) (lf 135804250415255)) (lf 16577781975)) (node (node (lf 2214731789) (lf 1080963975187660854) (lf 2214731789) (lf 2214731789)) (node (lf 3825655861) (lf 9371927876426256826426) (lf 3825655861) (lf 3825655861)) (node (lf 69825498701911) (lf 7969849224932702535736) (lf 69825498701911) (lf 69825498701911)) (lf 17248952545)) (node (node (lf 1269787) (lf 1135026961791287386) (lf 1269787) (lf 1269787)) (node (lf 11953868501719538221060) (lf 140754333990944) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 13208400242012121219110) (lf 3391803)) (node (node (lf 10847144904496058220550) (lf 125356808634426) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302181903) (lf 1153040261392826382) (lf 5302181903) (lf 5302181903)) (lf 8523735119) (lf 3457393))) (node (node (node (lf 598033) (lf 113254932512773) (lf 598033) (lf 598033)) (node (lf 12550824099) (lf 1135033558256893996) (lf 12550824099) (lf 12550824099)) (node (lf 103971162662587912732344344) (lf 8117540257918819696672) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 17248755897)) (node (node (lf 10134659219) (lf 1135009369605242938) (lf 10134659219) (lf 10134659219)) (node (lf 11585104749883086422042) (lf 8486511193479468286030) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140202699612367) (lf 140750777450566) (lf 140202699612367) (lf 140202699612367)) (lf 3326217)) (node (node (lf 14832378011) (lf 1144039658604183652) (lf 14832378011) (lf 14832378011)) (node (lf 127007486173379) (lf 124809335242844) (lf 127007486173379) (lf 127007486173379)) (lf 1876137) (lf 3342663)) (node (node (lf 12416524455) (lf 15033172052) (lf 12416524455) (lf 12416524455)) (node (lf 7584096335) (lf 1153012774004375572) (lf 7584096335) (lf 7584096335)) (lf 958547) (lf 3441021))) (node (node (node (lf 1646761) (lf 139646432804869) (lf 1646761) (lf 1646761)) (node (lf 134702591025301) (lf 8855464075059188760628) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584816600607743361050) (lf 1153030367264423972) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1711436586065756252)) (node (node (lf 12147957909) (lf 1144027563976278094) (lf 12147957909) (lf 12147957909)) (node (lf 16980091061) (lf 9298239994716249522262) (lf 16980091061) (lf 16980091061)) (node (lf 53332555800609) (lf 1153043564893814872) (lf 53332555800609) (lf 53332555800609)) (lf 3162391)) (node (node (lf 14832607373) (lf 15301640236) (lf 14832607373) (lf 14832607373)) (node (lf 1646791) (lf 1152999579327774732) (lf 1646791) (lf 1646791)) (lf 1958125) (lf 3277145)) (node (node (lf 12550758539) (lf 131956025983066) (lf 12550758539) (lf 12550758539)) (node (lf 14430134419) (lf 1153006177068728342) (lf 14430134419) (lf 14430134419)) (lf 2023603) (lf 1089580))))) (node (node (node (node (node (lf 548871) (lf 12080021511) (lf 548871) (lf 548871)) (node (lf 11068532857727317475340) (lf 131956428636256) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 51133264076869) (lf 8117360108436166410262) (lf 51133264076869) (lf 51133264076869)) (lf 1728691)) (node (node (lf 2885787659) (lf 837768495663366196) (lf 2885787659) (lf 2885787659)) (node (lf 9002839869819446395028) (lf 9372080995515052818484) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610245001371) (lf 1153022670817132582) (lf 122610245001371) (lf 122610245001371)) (lf 9445872513900345131196)) (node (node (lf 84023517546404981246148614) (lf 123154362794068) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8523341879) (lf 9371954915616207143002) (lf 8523341879) (lf 8523341879)) (lf 123710025212065) (lf 3326231)) (node (node (lf 990895282450497676) (lf 100067638165556) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 6107553867) (lf 7010483400919983849484) (lf 6107553867) (lf 6107553867)) (lf 1958115) (lf 3473755))) (node (node (node (lf 1597579) (lf 14630469637) (lf 1597579) (lf 1597579)) (node (lf 1071961176731369614) (lf 981883680853491756) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 103366625961301253300994070) (lf 1153025968546758682) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 8523800631)) (node (node (lf 1215980696489771014) (lf 927841587856785462) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 105015642841239) (lf 9298086856935755857978) (lf 105015642841239) (lf 105015642841239)) (node (lf 1810651) (lf 8191246178216592326704) (lf 1810651) (lf 1810651)) (lf 9445881521099734106334)) (node (node (lf 5973155865) (lf 1080981567373705302) (lf 5973155865) (lf 5973155865)) (node (lf 4765294659) (lf 124807187431444) (lf 4765294659) (lf 4765294659)) (lf 1859747) (lf 3440941)) (node (node (lf 1351717) (lf 123157516910646) (lf 1351717) (lf 1351717)) (node (lf 14832672909) (lf 1153011674090078222) (lf 14832672909) (lf 14832672909)) (lf 8389500973) (lf 3359079))) (node (node (node (lf 188423) (lf 16912449543) (lf 188423) (lf 188423)) (node (lf 3959873587) (lf 131948912214060) (lf 3959873587) (lf 3959873587)) (node (lf 135804116066455) (lf 1153022670414479392) (lf 135804116066455) (lf 135804116066455)) (lf 17249001657)) (node (node (lf 9731956877) (lf 927843786745823290) (lf 9731956877) (lf 9731956877)) (node (lf 12416639157) (lf 8855464078357723643962) (lf 12416639157) (lf 12416639157)) (node (lf 69825364418639) (lf 8191345261806441168952) (lf 69825364418639) (lf 69825364418639)) (lf 3260675)) (node (node (lf 1270064576834265106) (lf 1026943869269082208) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1026930679425286276) (lf 140754334040102) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 135805189808295) (lf 3350935)) (node (node (lf 15503646887) (lf 13825114190) (lf 15503646887) (lf 15503646887)) (node (lf 122609439694991) (lf 6789077440436839301140) (lf 122609439694991) (lf 122609439694991)) (lf 16040911055) (lf 3424627))) (node (node (node (lf 1384583) (lf 117656804573228) (lf 1384583) (lf 1384583)) (node (lf 31339638464533) (lf 8412553066105004310580) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101272279) (lf 1153043561135718432) (lf 15101272279) (lf 15101272279)) (lf 1040507)) (node (node (lf 12013723795) (lf 963883579015348302) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648939) (lf 9372081009808703979598) (lf 103916399648939) (lf 103916399648939)) (node (lf 1144037465621479630) (lf 140752253845596) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3326221)) (node (node (lf 14832328845) (lf 1135039056419192944) (lf 14832328845) (lf 14832328845)) (node (lf 8486466157489772093574) (lf 140754334236734) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 893027) (lf 3342673)) (node (node (lf 12416589993) (lf 17046683732) (lf 12416589993) (lf 12416589993)) (node (lf 1513271052682723344) (lf 1153022669609173012) (lf 1513271052682723344) (lf 1513271052682723344)) (lf 811059) (lf 3383707)))) (node (node (node (node (lf 286739) (lf 12482723845) (lf 286739) (lf 286739)) (node (lf 11879669903) (lf 131956697071716) (lf 11879669903) (lf 11879669903)) (node (lf 102762974726248130400632900) (lf 999902481436360726) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8389566517)) (node (node (lf 10403029131) (lf 98961684070407) (lf 10403029131) (lf 10403029131)) (node (lf 34638441930803) (lf 9298086854736732602422) (lf 34638441930803) (lf 34638441930803)) (node (lf 9224362949183415074970) (lf 846777896827027504) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2089087)) (node (node (lf 7896026202252887867526) (lf 131950455947348) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 17114325179) (lf 9372081016405773746266) (lf 17114325179) (lf 17114325179)) (lf 123709890961569) (lf 3277083)) (node (node (lf 6509830161) (lf 117659824472116) (lf 6509830161) (lf 6509830161)) (node (lf 1663171) (lf 140750105968652) (lf 1663171) (lf 1663171)) (lf 1859787) (lf 3342685))) (node (node (node (lf 7158066364012550996100) (lf 15033491552) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 62125695672361) (lf 837769590141796396) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110882003) (lf 7010501426313609642016) (lf 122610110882003) (lf 122610110882003)) (lf 2089207)) (node (node (lf 13892706443) (lf 981884783385329718) (lf 13892706443) (lf 13892706443)) (node (lf 7010591510958326464662) (lf 1144016568389894202) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980386013) (lf 8191345257408394657840) (lf 16980386013) (lf 16980386013)) (lf 17249067261)) (node (node (lf 14563877015) (lf 1144031962022789206) (lf 14563877015) (lf 14563877015)) (node (lf 13624729795) (lf 124807187480602) (lf 13624729795) (lf 13624729795)) (lf 107598678076771388835266596) (lf 3424565)) (node (node (lf 125906229436579) (lf 138550679928886) (lf 125906229436579) (lf 125906229436579)) (node (lf 120959836651660) (lf 1153022669206519822) (lf 120959836651660) (lf 120959836651660)) (lf 1941733) (lf 3359083))) (node (node (node (lf 1237127) (lf 17046683655) (lf 1237127) (lf 1237127)) (node (lf 12282405043) (lf 1135024762163740716) (lf 12282405043) (lf 12282405043)) (node (lf 9076770979996205891734) (lf 999902482107449376) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17248985305)) (node (node (lf 11879456909) (lf 981886979388424197) (lf 11879456909) (lf 11879456909)) (node (lf 12416622745) (lf 9372026955618059157562) (lf 12416622745) (lf 12416622745)) (node (lf 123710025195727) (lf 990896384243367998) (lf 123710025195727) (lf 123710025195727)) (lf 3547567)) (node (node (lf 12550627467) (lf 1135030260460388448) (lf 12550627467) (lf 12550627467)) (node (lf 98530627489893313900199942) (lf 140749300523056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1974503) (lf 3547567)) (node (node (lf 3288670247) (lf 125358150811726) (lf 3288670247) (lf 3288670247)) (node (lf 1071978770998051014) (lf 6789122476433113088020) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1958095) (lf 3252619))) (node (node (node (lf 1384581) (lf 123154362794028) (lf 1384581) (lf 1384581)) (node (lf 103916265447603) (lf 1080962874132299828) (lf 103916265447603) (lf 103916265447603)) (node (lf 15101272217) (lf 8117360116132747804708) (lf 15101272217) (lf 15101272217)) (lf 2089211)) (node (node (lf 7748434236364146507923) (lf 1008919575289135182) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 1144039658134208596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690051161) (lf 1153043563148984382) (lf 53332690051161) (lf 53332690051161)) (lf 3260687)) (node (node (lf 14832378005) (lf 12214255660) (lf 14832378005) (lf 14832378005)) (node (lf 598087) (lf 1130525566756962392) (lf 598087) (lf 598087)) (lf 909411) (lf 3490133)) (node (node (lf 3959791659) (lf 126458199326806) (lf 3959791659) (lf 3959791659)) (node (lf 5839167571) (lf 999902481302142996) (lf 5839167571) (lf 5839167571)) (lf 2056437) (lf 3506559)))) (node (node (node (node (lf 1138821) (lf 13825515598) (lf 1138821) (lf 1138821)) (node (lf 16040583345) (lf 138553901154406) (lf 16040583345) (lf 16040583345)) (node (lf 102762974726246480931749908) (lf 1153040261929697302) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2072821)) (node (node (lf 13624369291) (lf 1026919680013271092) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407855638) (lf 9371909859828724056118) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 855787295105073200) (lf 68725987057755) (lf 68725987057755)) (lf 14093884496544902529086)) (node (node (lf 2214797335) (lf 981902372551442437) (lf 2214797335) (lf 2214797335)) (node (lf 4228325409) (lf 9372026976508780085344) (lf 4228325409) (lf 4228325409)) (lf 1153045214564941984) (lf 3277089)) (node (node (lf 123156108083344) (lf 131953475846196) (lf 123156108083344) (lf 123156108083344)) (node (lf 14698537163) (lf 1153043559793541132) (lf 14698537163) (lf 14698537163)) (lf 1663147) (lf 3375457))) (node (node (node (lf 303109) (lf 15436128358) (lf 303109) (lf 303109)) (node (lf 16174686377) (lf 1008908577555300396) (lf 16174686377) (lf 16174686377)) (node (lf 135804653084887) (lf 7010555469509138186272) (lf 135804653084887) (lf 135804653084887)) (lf 17114783975)) (node (node (lf 2214731791) (lf 1035927978779656246) (lf 2214731791) (lf 2214731791)) (node (lf 9076653869361651826838) (lf 8412697184591615311930) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690034767) (lf 972880885953790008) (lf 53332690034767) (lf 53332690034767)) (lf 141304358904033)) (node (node (lf 12416458905) (lf 1026940570868416602) (lf 12416458905) (lf 12416458905)) (node (lf 1613893) (lf 1130522264463933472) (lf 1613893) (lf 1613893)) (lf 9003074083391570215076) (lf 3227961)) (node (node (lf 1026919682362613892) (lf 117660227125306) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 129757137633420) (lf 8117459183229922230286) (lf 129757137633420) (lf 129757137633420)) (lf 7584211023) (lf 3375473))) (node (node (node (lf 335879) (lf 100064484048940) (lf 335879) (lf 335879)) (node (lf 12550856883) (lf 1144034160575987756) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348821) (lf 1153025968949411872) (lf 53332287348821) (lf 53332287348821)) (lf 16443449529)) (node (node (lf 1543675923) (lf 1026922978548154426) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751532957909034) (lf 8265123242996786741326) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202833862863) (lf 999906882033008708) (lf 140202833862863) (lf 140202833862863)) (lf 3227913)) (node (node (lf 10805797013) (lf 1080989263820882020) (lf 10805797013) (lf 10805797013)) (node (lf 118211393167559) (lf 140754334187576) (lf 118211393167559) (lf 118211393167559)) (lf 16175112393) (lf 3342661)) (node (node (lf 3825606697) (lf 139651802185806) (lf 3825606697) (lf 3825606697)) (node (lf 1071978770998018190) (lf 7231862348601457147924) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 17248952497) (lf 3375485))) (node (node (node (lf 1646737) (lf 131948911886341) (lf 1646737) (lf 1646737)) (node (lf 99517816152213) (lf 9371927873127721943092) (lf 99517816152213) (lf 99517816152213)) (node (lf 104576584825608357357961290) (lf 140750106165284) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 68727329366109)) (node (node (lf 10182836929063844724740) (lf 1035941173053407310) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12685107381) (lf 9298140915524447191126) (lf 12685107381) (lf 12685107381)) (node (lf 53332690018337) (lf 1153043563685855302) (lf 53332690018337) (lf 53332690018337)) (lf 3227925)) (node (node (lf 12684796045) (lf 14362001452) (lf 12684796045) (lf 12684796045)) (node (lf 729161) (lf 140754334482524) (lf 729161) (lf 729161)) (lf 811051) (lf 3178841)) (node (node (lf 1532075) (lf 123159932829786) (lf 1532075) (lf 1532075)) (node (lf 6107619411) (lf 1153030366190682132) (lf 6107619411) (lf 6107619411)) (lf 2056439) (lf 100064618266629)))) (node (node (node (node (lf 1204359) (lf 1106004) (lf 1204359) (lf 1204359)) (node (lf 12819161231) (lf 139654889193596) (lf 12819161231) (lf 12819161231)) (node (lf 52232775720983) (lf 8117360110635189665818) (lf 52232775720983) (lf 52232775720983)) (lf 16980549813)) (node (node (lf 1206973497100812292) (lf 1135006071070359604) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 101717107859607) (lf 9298239977124063477814) (lf 101717107859607) (lf 101717107859607)) (node (lf 1567320846489067610) (lf 7969849220534656024624) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 141304358887647)) (node (node (lf 3825410069) (lf 1008923973335646294) (lf 3825410069) (lf 3825410069)) (node (lf 175926021652512) (lf 140752723214348) (lf 175926021652512) (lf 175926021652512)) (lf 843875) (lf 3227943)) (node (node (lf 11476967587) (lf 113261912113206) (lf 11476967587) (lf 11476967587)) (node (lf 14832722117) (lf 1153003977508569102) (lf 14832722117) (lf 14832722117)) (lf 8389533805) (lf 3375461))) (node (node (node (lf 1351813) (lf 16107044871) (lf 1351813) (lf 1351813)) (node (lf 3691421747) (lf 1135020364117164076) (lf 3691421747) (lf 3691421747)) (node (lf 122609976631447) (lf 1153018272367902752) (lf 122609976631447) (lf 122609976631447)) (lf 16577781943)) (node (node (lf 3288473613) (lf 1135007170581987382) (lf 3288473613) (lf 3288473613)) (node (lf 31339772813353) (lf 8412724206189379584058) (lf 31339772813353) (lf 31339772813353)) (node (lf 69825498701903) (lf 8117423177522647384120) (lf 69825498701903) (lf 69825498701903)) (lf 1157564759124345056)) (node (node (lf 50031738707987) (lf 1135026961925505114) (lf 50031738707987) (lf 50031738707987)) (node (lf 97926681115941660810297348) (lf 138001327095844) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 108203214782563297027211302) (lf 3440955)) (node (node (lf 12282306727) (lf 126456320278586) (lf 12282306727) (lf 12282306727)) (node (lf 6375989263) (lf 8191345238716696985614) (lf 6375989263) (lf 6375989263)) (lf 17114734831) (lf 3482023))) (node (node (node (lf 598057) (lf 113258757996588) (lf 598057) (lf 598057)) (node (lf 12550824083) (lf 1144046255204073516) (lf 12550824083) (lf 12550824083)) (node (lf 12691760790363645214744) (lf 8191327234213792120864) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 1777849)) (node (node (lf 10403094675) (lf 1135009369739460666) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124557991190806554) (lf 9298167932724164952142) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140202699579599) (lf 990910677894529112) (lf 140202699579599) (lf 140202699579599)) (lf 3178765)) (node (node (lf 10403094669) (lf 1144039658738401380) (lf 10403094669) (lf 10403094669)) (node (lf 127008023109831) (lf 138003474776156) (lf 127008023109831) (lf 127008023109831)) (lf 1974473) (lf 3178833)) (node (node (lf 1384615) (lf 15301640276) (lf 1384615) (lf 1384615)) (node (lf 6510206993) (lf 6789194534027151147028) (lf 6510206993) (lf 6510206993)) (lf 958515) (lf 3473789))) (node (node (node (lf 7379454317793767374980) (lf 139646903238700) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915996881045) (lf 9371972909123995729972) (lf 103915996881045) (lf 103915996881045)) (node (lf 104576584825607806998102042) (lf 1153040262869221412) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1711436586065690716)) (node (node (lf 810731505810817156) (lf 1144027564110495822) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 138551150198964) (lf 9372081014206750490710) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510321697) (lf 1153043565162250332) (lf 6510321697) (lf 6510321697)) (lf 3211543)) (node (node (lf 846764701211852940) (lf 15435874348) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 14564270277) (lf 5903624713299868942348) (lf 14564270277) (lf 14564270277)) (lf 1941731) (lf 3342681)) (node (node (lf 26941055082509) (lf 138553095848026) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 6789122477532624715798) (lf 14698569923) (lf 14698569923)) (lf 2056403) (lf 360455))))))
set_option maxRecDepth 524288 in
private def p25609 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf541df832315b1387e2c983b29c3b030c5ab81230bde17dc2af866109da13fc27c8b7716f23856238817d02f605a420d843916422cac5998b2d0066021406c8047013e0414707c6e10faa1bfa580c5ef0bee09e42a7855f0cc2155450885d100da0194237846b026a2cac01a86710cde030c5758b7715f60ee4270836716f20eec5b54aeb89fe2c0424c8aea95f7164c0b4817d16662c841d88085068e027c19486e116d61f541b7876107cd2b4e2fb85ef04f2198422a8555142219c433786630b262c24569846f08d62c4457d8aef092e0fbc3068b770cfa1f740be87d107621dac6abc337081d2b4e13c85550cde2d5c2af85611c1e0c6c11c8b50926f24dc49a807e8647130c2628ad284f3157c2aa8673064638545a88e1305fe0b3c13c8b43039a2d1c11c8d569c2b073c0e98b47168609e414543238b120c8c2ec46d98db203e43da86f89aeb118c0308d750ef90c8e32f8b730aaa0c8c0be817102ee2ddc59e851b165613f42048aea86471554709865f16e60ddc115855f0576284433185930ba22c8401980c11c2a0ecc2498e1d0c1a0d1c33e83290fb22dac3ed804b0e960c8c092850100c20fac70bce170dad387670e8175167938761bb81250a02118c70dc3eb1c331dec70bc7cf0ec538562c983b09c27164c020803b076116562ca85891aae01fc708c04d0451383e4ae895f00fd38361f8849508ed382e11c807e9a23344418e4e098fda37d46cc4e0783de0b6a702c119024e10a233ccd150c1a15ac33c4e0385720ac4072812d021938060ad816918a937fe12f825d1b4136be33785cd1b5d37f633786370b8a1aa26fdc66b061236fa6fcc0d1032d1dce3e887729bef1d3c3a24df58f7e1eb26bfc66b061235fa6f9c7e50e761a5e33386970bca0b5a6f8c7990a0537be69a87d69bdb19ac1818d7e9bd70fdc25a84769bd318142cc4de78fb61e626c1c51f1b05379631185b90d29378e06580b09bc3163c301848e9b330d3429d479b8f3636626efc38d075937761c0807e9b4b19cc68482f31a16097412f8da48e131f4c3844ddb9aea0182684c6730b2e07ec0fe8d088e6f064416187150f9e1cda6ecc3f708511b4636887248f6716d434a457b8f6615ea6ebc5bf0d4d375631c86a69ba7199431286989b4719cc303825d04be368c2484dcf8ce6373c2454dd18ce6128c0a9848d0916165c6e7c60705e91b2e36587d89b9b1b443eb867a9b9707dc2cc4dc98ce607dc18785cd0d5a17f417a4dc78ce607dc18785cd05da17f435647818fce1e026ccc66908f611e42b88d988d37199c34d4dc586be34126e1c5bd0d3537063ec87db0e9536fe31386988f3719943f287e90da21b2c3eb87831b7d1b36366879a9b7f11ec23c856b0bba19e26dec0e5022536ee22b842888a3190415c444b88a217ec2254db987320e540174db79b0a36ca6dac35f0c7a152410f83d89b67199c31185b90d2d14fe28f853e9b63148c2e3835f0c7a15226d7c30f0d5136b618886a88f5f1b443d7857a8f131b343c44d8d8ce636326d5c4c50cce36a433c87d70da21e043f28d269b5313141c385bd0cce176c2ee86951a6611da6d3c7db0f0536961ce8da3873600ba6d0c393071e00ba699cd330f05367e04b833301da00ba6cec2330ba9366e3d587ea9b33178c34a4d978a4a149c0174d958c4a131c34a4d938baa36463ec87db0f711b0e36186e90151363e68787b69b1b0bec3464d8b8b6a362633386969b0f07dc1134d859af21f923d5c7d10f551ec63d8857a9b070d3429f4d818f5a1efc3ba4d7f848e0b5a6bec3ef08491a5633386949af71e046bcc7e70fad35de06e80fe9aeb1ed436c4d7384b6182407482b29ae30ca41b1428b807e07640ce81b485030a042fa828a9adf1bd40a4c7d50e25051e1fc848a81c70524004814681c3038c07086089adb09441764d6b821619040864d69849e0aca682c63f1a09359e21784370c11359607684850805358e01e813300fd35462a2837d1aa135860ce81b29abf186c1424d5d80a60cbc1c68360878716bc2d5856286d30f0c1b44d5b8b8e35661c6859880030034000840d067935460288d509aaf01440ee807e9aab17341894d53872216626a8c1c9005a0d926a7c05306fa01fa61ecc3d0d4230fa6a6c61b0511352e0b581710511351e0ec8d469a9304dc0cb4d4780a206740e44d45801a000c0008061069e1b4c3acc7d30eb1350e69f86811a831f5c368873b0f860b5c2bb85ea9a7f159c2b685eb05ae34f63e387d10e7d34ee03984709a730fbc22b84249a6f173c1ec4d358fce1cea699c6cb0fd1341e68384909a6309441444d2f8cda12c43464d2d8e021f3c3764d2b8c821822694c6710722123a693c6670b7a0e1c34a85e308ed1d36258866d0b62185c34646cf8d9e1d32692c67107f213641cb84889a4719c41fc84d9072e1242690c60f0b4e19ea68dc6671a361b443eb8d190e7a1b2c3f486990d36176c2b2867a9a330b642ef8d189a3f1fa468ec7db0e79346e333873b0fca0b642f286989a330b6c2b6867a9a2f199c3c087830da21b2c3eb87e90cf2159434a47b18fb61ec268ac66907e2126423b4d1386520de430c83469a231d24687c7e70fc934362d3867e9a17123c30382f29a13123c683c3ff080200ba682c5230b92071c2a44369865e0da2681c63b0d59340603980790475) (q (ReplayFast.packedGroup 6 0x1b4131806f05a2230a5abc30f0602183c2aa854f16ae2bde4ae8af710e52d5e46188b78c1e168c543803f10ea2d5c45b4b69807a00fc5b3cc7717e2099c65d48c3807e230c43f8b57857a06ac63a4b4783ee155413c825706160bb417a816910622d0e01e803f00821ff40d58c7b17b63204206881c967f00ec02083b696270e1c68a4b0585ee2c0601e803f0c3634c257fc8b50c1622da57dc709028522de45a88b70b462a1a33ec6650cf92be62d38a8695ef169c543895295db06ac63b4aeb87ee130c23c4ae78cf635e46f94adb89861a5256ac03d0076006400b818902fe120c0aa4ad39b9a1cea543c6651b6e19ea530c40b14c12a06218860884c3098430448ab8c3622aa539c7f11b6528fe13487318f4a1efc398494983de37b24a2c7a30fa21c9a462cd3d0bd522ae01e803f049e0b1c143477b947e01823a4c061147e028238cc5bf0d511ba669a874884f3384c13c46e18f7e1e9236bcb51168607fc59046c3808a1b0a29dc5b90a75198e3e786d700c118063b381910e8e1c621f4c3e90647385c0304279918a17bc2fb855f0ac216242ec8279064622ac457854f0cc618042e88b3d0dc2197c374807f026a1dec30585a30a3a0a1c0d3852d0cf623d63d187d10fb91dee33989488dd32d5c09180c300e6033c0658b21164a020c02280a90dd21f4c388894503211b862f785f7115e2cf4061866116e60ddc092850107d21d8c3af87610f9e1f4c3ea877b0dd21b842318461083623d41b2832916d200e4205840716562ddc6b1817901962c845928083013d23d65b5804b08422cb4096807f019e032c5908b25010602a2462c5ef0bee157c2b085890bb209e419188ab115e153c2e883b9167a030c539866116e60ddc092850115020d9c4628b6b0196012c03f8d63025a2cac47a8b2c95032dcc1bb841b1c361182539ca7308d601fc0658b25118a0efc21a8b7894e70ee4338866f06ce23145b580cb077601fc5bc846f09c11c5638a8460915f248c457866091eb035c2108461020a1dde3bb86fd8fa61bf245cc46f00fd22be09b88f4915716242d1854f0a3a164c026805307a622ac32f88af118a22e23e2c7db0f8a17aa462cb6b077a2c9245cc5ff009e014c2fb844f11ce2dcc2108b6a915f013c59648ab8b2601342c4805307a6014402786710cde18042fb85ef0cc20ad44558b2d115e0a4c5ab48af80a22d1a455c455118a22bc45c88a70b721314539846711560fdc1a68ad894e7231445984971b551b6636c80608b2b06442ca870094c3293c07c8a5d8ef21bd63ea86f4949f0dd42314a3f95361b524aac0d702090c8e2c483230bb124ae097810a8293052437047358fa21cd246fc6130f8f1f443e385ea91831f3c3bd47ad8e221cf63e986e88e2b1dec2cac7cf0e290c8e2a7856104f2157c2fb85ef064619844aa8595059e04dc09682cb0ce6230429481b70e7a1eb2460c305060e2a2a39ecb67042a1cf23d6c67305fe297446f8a808e7b147433185ff0bee164c2c48673118224ac39e87ac9183188c2dc844f11821132495c6230b720f541e988c189660d2434e8d9b0a751eb633982ff14e6237c527473d8c4616e4460869d0fda1fa43df87db0f5a1cf46cc8aa7147e2a3c0f78d7e918312cc25e84c70a322b7a2cac5610a9e17dc2f7866112aa147433886630bfe164c2c482390b2a01fc6a78301042a013c4b2844f07a616e431188c115aa24aa4aac66f12d619cc294823900fe298416782ff036e2a1c46fc1ab167d0c8e2b083230abe19bc4b588df1632255411c807f08d62b4a56cc629084a360429d4ad38cde19c427249558cde19c458785930b122de425b84b515ce2bfc1e783d508d6032c6a748df8abe1584337832312d619c458785930b1211bc233807f15fe033c0658e1f0a0a0f545bc84c115cd0c8e2a7856104f214742af86710b261624191846f08ce23044aa8ad30c4a198c2c985890ce6013402988df12ca0c141e985b915ab1a7470488fa95a701fc0678b790a0a0eca561c76115371f5437049559256382a460c4b31182130c262892b15aa01fc06583d4918312cc49f8af700fe131c06583d515b50c8e2b0855f0ce2164c2c48323160a24fc46084b3097e12f456d8af707aa11ac065807e8647197c2a7856104f214742af86630c0217dc339832315862c4c2dc862312aa11ac0978af915da130c1fb8611060a1a743f687eb0f7e1f443d687c70a7a17ac0dc8247056a2a6a4aac94f1c15251670e8b648647153c33984b90b12164c2fb86010cc6197c19188c18abe09e42948b790ac2197c2a786710cde180433985ef128a13844608365005a382c09a81b3050e252617f8b64928b11ac7054923827223d6068807e918319c433785930b120f3c1e980cb00fe11ac27243238972013c026805100a6237c4b282b507a616e431188c111f60c241c3869d0fd21f6c3c18e0d122109e65b285f70bde09e4330832311ea04e459e48f58646157c2b08555167a164c2c485d91c26034403f8d4f009a2dac1e98b25077a23d2191c5ef0bee09e42a7855f0ac219842aa8a110ce216242e88b5702462b4c58085d91c26030c70e832308ce25144a48aeb00fe2ddc0658e1515f62c941df8b788647384c2c9858908e20c8c03f8d4f009a25544918b6b07a60d3447a43238ce2164c2c480cb019e2c9470f850516f2) (ReplayFast.packedGroup 6 0xca41b04e298cf637bc16c44ab895637aa713c4af0d09389662d83bd1749388e6d384769c430d241e74e1d867a1d5c0304e1b8b5a18743424e178f8a1fa23e1c7890f85385630b8dac9be3125c22b86791be1384e17b82f283cf079c1684e0d8e4206ea705c1f705d90b2e1658cb29c13169c3404e07895a146a33ccda70d9619e2701c1070dfa1b1a6f9c2fb095e1a226f5c5b10d09379e0488d809bc702440584de1871a0f3a6ebc5cd1bab18bc3534dcd8b9a35da6e1c5b1094a1a126dfc5b10d0d36f62e58d769b6b12c4345c5b10d1536b62d884b10d0936662e584d70d4d359625184889a8707a42b14d3f87e2349e1c384769a33103c3b587849a1b13341fc84889a17172c35344258ee610921e8c58b07a1341e19483649187184c4614b578b8e36d23a4c0330e912bae3328d4295b3147c56c495595a6380a33cc6650cf11f9e3388d068ad315a469f47db8cca34623eac6291b311f4e3398d0a8fa3131469347cf8a3e2d5a3e6c66f1b591f2e02389548a77147c29d47c98cce2baa3dfc66b1c0d1ef63348dea8f6b199468647a78cce36fa3d1c42f1ac91e86067823a85b719ac16d452b8a3a14aa07bc03501ed06b601b81ac867b00e419e433f80720cfa04ec0330139027e019809e814300cc0504107808e041a082c0470209040e023810281f700d407d40a7808a029a054c045015106f602481bc837701240dd434180720d0207cc03501f10d46025835086a7012c1a9434f80960d3a1aac04b06a91a6633386988a7b147c29e479d8fb61e8236dc7e70db51d963f387a6802b1ed400a47558f6a1d52372c7b50dc91bbe3da86ee8eb71ed43b247538f6a1d6a3a7c7cf0ea51c7e3e7871e8e031f3c38046f78f9e1bda399c74f0e651cae3a7872a8edf1e743b7457b8f7e15ea3cac7bf0f791cbe3e8872e8ed71f443b5478f8fa21e8a3a3c7470f1d1d5e3a387568eff1d1c3bf47678e8e1d9a3aec7470eb91c863ca87208d8b1f54362478d8faa1e32385c7d50e151b063e986c08f231f4c3c8471d8fa61c722f5c7cd0bd51f0e3e585ea8dbb1f242f546db8f8617aa030c6dd00c11b5636d80608da71b5403046c78da6018200ac6c700291b2636480148d8b1b1400a47838fd21f6c3c1847e9b2b199c6e142d78cd60b5a16fc66b05bd0b6633582d885bb19ac16e46818cca1a0233fc6650cfd1a76333869c88f719a423d447f8cd211fa23bc66908ed11e6334847888fb19a423e452d8a3a14b2297c51d0a5d0cbe029832e81270134049492b809e24aa443c66f110d1c6633787189b0301346f14a738b5629ca59fc5ab167d09e633682789af319bc6eb4d778cde37526b5c04f1ad535c601e8d769adb014c6b84d63809e36f26b0c5bd1b29051e33881469aa319cc6b6436980a60da269ec1d91ac134c60ef8d50839301440e4436580a60d921b1c05306c50d86029836086cf014c1b346ab8cde1aaa354c66f0d511a9e33786a68d5b19bc3564d038cde340a0d9c03f03651236338848c891719c424542f58ce60bd2248c671092112263388488891f19c424746898cda1a220d2c52703490cd629283348a93148c2a4410d809e0432087c04f021d044e02781128223013c08840b1809a02c207fc03d01fd042e027810a836300fc0d841b7807e06da0dac03f03690d1e020834685db19cc17642ef8ce60bba178c67305e10bce33982f29a43199469045378a4214da346c66d0d191a2e336868a8d0f19b434346858cda1a1255dc6651575344e3388de09903010468946c18d82005263ac50908e10cc61b28525066218225b9c59103fa07ec30483fb07fa00ba5b5cc510a02338a530c121007229825b4cc5119760c6c64e4b578b7214f2197c32f06c5024e04980b0968f07dc1858226957719a43358aba968716940d5820295ff282425c89fe95f3014c22542cb99960c6c63342c985960b2257bc51b117311b445c4aed8b822b9e1c683d485930b2403f4ad3809e014415c4a738b8217623a2c7450e9e29ca4aec66515a52366687879e8fb3379c3ec473b8cca2b9a368c6d10e751f963f387e51b65230e28e879f0a59228630585a30cf7199433d48878c5e1c623d2c7a50aaa2574450888711ae225c43981ef060a22ac45a8d7f0e8a1d3c3f88db31147153c4a94887908a22844ae86650aaa168c305867b0fae1f9c44388ab11860c1c18288a2918719942d1860b0cf61f5c3f3873b150e153c57f887512922362443c7e5114225743d2888705fe0c144618cd091431554418884512ba09e42aa87a5114222ac33285a30c1619ec3eb87e70e76202c3fe8949102122862e18665112e221c42a88a10b46182c3178dad110a2b4c4a4495d960a1e9440248c3860236cc2a78898916f18bc6d747a5908a098c036806f04f21e9417f88b705a22da245bc5c30aaa18d46d688c3116e257446b830519a122de01f88b718ee33440d5830510b51ca63df87289187183c2aa83010a9e2bdc307803f0b4622dc5438c77035621d245bc03f15da21fa3d2c8450c1e098c2aa806d00de09e40fb8b4705a22d5c3d285fd0c5e18c417682f502d22d0c4ae88b510e6254c1838af88f4b01b4131806f05a215546d787a512ba22d415e830719811e966d7806d04c601bc16888450aaa230c2d186650c1e19ec3ef87bf0f4a14742a7852d116e06ac18388569187))) (q (ReplayFast.packedGroup 6 0xca41a342a9800e015402c845d067e1d543be41a380922ea40258d31177101f60248ba900962ee45928b2300fa04bc21d837b0346043c0158f430a8e0d920d1c04f055a0aa42a2833080fb068c5d280491752012c5dc84470a8a01245d4804b17722c945918e53005600a407381c903ba01f41b2444783462e9409580491752012c5dc8b2516460aac15682a9053e35cc0ee810c8347012c5dc8b251646068c7ca81dd8882111c30441a380922ea40ee804b17720aa40d18f9b8a8a07220eec1db03ba3e665d6831b175d3e5e38986f501ed3e560248ba900962ee469882ad053e1982788cd6b1e22042a6b8c1291ae13e4e0ce81b09f2309740fd82ec9f1f079429b4f8d819e0ec2323c6471f1719443044da582a6129c6d24da38722128424647e78c0e368a0fec59703f607f43f34e3187e213147184f898c4e36227c3c39109113e160f181b69f071bbc3874d178c4a0fdc68b4f819c5e1a527bfc1ab0e65345e24b8d168fab147c3ea4f7d82560432240c6070902121468482f49ef71a046bd8d269b2338e46c88d9c9ef308fc31686da9eef136c3564dc38c2e1abc6e14f75825a04426d1c491073a368a7b9c35f0c7a112256dc62515b53a6631a8e989ab7148c6ad4f71866e14aa74cc6731d313dbe6878de49edb37dc3f88d889ed713340a34f69860e36227b3c5b31b393d962668d649ec736242b982d69ec308cc1014f5f84ae0bb26cec5a11b393d762df8d768e673bbc11f87329eb713443534f5983ca06da77cc5b5060a3be27abc30503de3bda7aac6e906393d4e337863b1ea3093c3044f4f84660c727a6c1ef05ad3d2e3ce87b89e93343c6c44e7b8b5e0eb252cc635058e35a252ac15314a70fe47224a498ce639ea522c49b0c1a1a02521ca4514a6290c24b8a4894a7125424d8a548f4b15843d2807e948b2914529849914b13d1e07380e91e8b194c32486089d7f0d941b08d5d1d7d3d0e07480e70c113d060088009077a02a41a786f18eba1bc279fc5c904453cf606b80fa9cd715f42c583b0876f39ac2b143ab876e160c1d743a387560e8c2cc4601818618041f24f3b84ba07ec1794f3986da0c9c07c8f379e460cf2391c75d0e4535661a385af1ab13cd601980c10d8d3cce2c2859707653cc63ae870687af102c193833c87a30f441eb4f2f8b8a1ab23abc33d0eae1b9a796c07d00f211c2007c103001e06ea795cf2301f13ca6371809e9e4f0df41b34f258afa162c1d94f238eae1bea790c6df0e7a029a361c08b0d853bc62cf8ef09e3f167c78ec60f0cf53c6e1278eec8bfb187c34642b783aa00dc02381191bb50abe15b85fd055d3c662e783d49e2f03ac3044f158a6606d2789c2a305361822788c2a90c113c3e75b80f89e1b14d41a34f0b81b203e2784c6ff0dea03e2783c009013d3c1606b80f90de61bf43e54f038652341c2a683469dfb020c77e4f0181ee3b040824eff8652114a77ec0a91dfa1baa386c0db028a0414380870c9dfb2a6c04f4efb828a1c2436f408d811a031c05846979a1e34d434b4ef98cd617842bd87410fda1a5a2f0c5e10bce3bde6c48ef59a3e0b5a779c1e103693bc66c986809ddf08fc15e82689ddb18d41584eeb8c1a126c33e4d4981a235226eec0411bb93ba61fc844c9dcf100c3044ee599c213e46254ee38aca3622770c8f50a553b7e2f282d696c313d45b04edd81b6040a76dc08b01512e8e06180bb17453b6620480f89daf0a740884ed58b4e183433d4ed3895a144a768c21d0b31341e1bc8d069d9f0d1c1d64de98ce607dc2e78de905e53b361a4842c9d9719cc12b8d2a9d67095c7594ec987de104a763c12b02213b162e381c50a913b0e07b8ec18dea1bfa75fc5c70b313af611f8e649d77095c1594eb9861e07dc6d785fd05e93a763068e089d37095c1868e9b1d390bbe12b830d05dd3ade37286f89d6b090416c4eb386163ac60fb82f488bf1ddc22f4eaf96e60bb2745c6351d153ab612b830b1cd93aae31286989d53071c15c4ea781ca0432752c5e30ae211da736c1f71cd93a8e1638e929d431a6c34c85651d3f176c3404e9d8c760c343544e9b8b1a0bd274cc2570c113a2e30d8e8a9d2f06ac309852c9d2b08fc3e342df8d3215cc2f282de9d27093c6af4e919b2a2a92747c60d0cf93a3630c85368f9b18ec2e687cc9d170b1c3304e89849e0b1c1414e87835609a2742c3f108f13a0e2e6830f0d593a0617b82511c8139fe17b8d509cfb0bdc7314e7b84a22dcc6a84e7985d2182273bc6811b0a1a6273ac63d0c1139ce1c68e3b8b8e38ea738c57508ed39be3078e089cdb0bd40b482ec9cd718c42a44e69847e183c7324e678252042a732c51f0c561f1a731c25105dd39861d285988f87147c31587c29b770fbc6dd4e5f848e0b6272ec12f0221396e06683b08e671ccc2f54e59871a138a72bc56f0d29395612882849ca704ac0854e51875e0ecc1ad83571c9f16bc1a34e4d8ad61a02725c1531b4939260a98e449c8f173c2cc4e458722129c2474e4384a218223ecc60d08ae19f43ec85029c8307dc179432386460f9a71fc5a30c161a0271ec3f11c6135961c88d649c770d7c1e74e398b4e19ea68bcd1708ee15ac2b886811b0a1a5271bc6150f8d38c630684990cf2345c23b87e91c6138d62b286949c67343c23b8e318ae21a52717cd850cf538b63b787e09c57) (q (ReplayFast.packedGroup 6 0x71c79f4ea983d208ea621c63f1d5130e66218315062e30e2835d06b0911324611d82269887324418c8c42a11b0fc423e4dcf9b9e165c246508b8c0e0ba42474d81844636041144e1180a23842844cf5f0b1a340a843c5a10409421633483f10f891f9e065823a83fb07f43f382f4a10714dc7c781b0a1031ad450f507f860e3e2283ecadb07ee130c71187e8a0f704b4086507989aa373283bc6271a1e34d46c485731bd941d60fa81c1034938a645087d71a6a343c30585a31c520b6c2f285731b1141ce2d1860b0a5941c6251906fa0da0534245848d08020e74017506d87fe0e6c244506b8c061662834c59d20c61b4482d4fc38b6a08cc7e150678d6a419631786a8a0c706ac0f78f60a0c319ec3eb8d35060a189c6f685731c5d41463eb857320a10df61be8360a0bf128c7254f6587f23d9282ec72b0fc538be7178d88a0b709047a65053802a1c3c0a247a58abe1e92757c6731d5d2d5e2918b56812f164c04b50138b3e414a138c379202504ce09982709adf04746b747d989361f625b9c67316e53db63138f6c8b2b036c2ca5059822e06427a0c0bb1e8117862b785e09be312d46f84f898b6a3e22824c6392091410e1b890428413047c1044fd581763f527c9c0bb1f253efe08d8fbe9dfb02d477e43d786e20f5a781c3811e0519e624c8678a08f033c823503b83ca40ea2fec2fd0bf93c560f28f14a0af04a47ed4f9b83be3e6a7e2c6391f893c6e1638f1a8fab16ec3ea4ec58c7e3b1282ac1e103652e8e0628ba29daf04b476b47cf8c461f3a3e5c1150f9514ee311853a8f470cb43d144ab8d7612aa002c04500090cc61bc8330a0670dfc4474f2f8c6e3cba715c3791c5509e62c082789adb0de46b64d3d807e34f27b6c3091eda35fa04bcf17012e055212ac255206537fe6d08dff02960bca829ce2f1f1129760908a5ca05718bc81550519a6a0b5a827c391094e1232826c4b11c353bde2b2856d1ded412e31f8548a093171479784430a91411e0f0823aa08b173c0465043883a0eec1a75041869e0034054503f88ce112a81ec5cf07a540ee29a81b49db303640908ed8a073049c331400780721d3c3318007067940de0118346a06b18cc229503384a600ba818c43509c540be01681b2a05b17041c685ab0b3140ae3598d789c8719cc72145fd896217f2576c14f0296365a10cc5ab071a086457644ab8c2e12aa814c5f30bf61982813c9f513ae13045004ffb9db6036c7fd502583ee0bc2811c4d509ae27220a8c5ad02a14086246848f07f213a280fce4f07650ebe1d783b30b5e0cc280ec2571c15406e2ce852aa03303246f14cf187f2136c2444bbb97760ef46784ad9869a2b627cfc0d71f3d405e6b58fb70c114056221810c9abb0f446838d5d0b8e0f52809ce2b065235627faca9b1fd93c5e0768f169c1b020c7fa47059c1a1c127f4c3271fd140460cd81baa01f00e41b98ddaa01b0ee476d4fd581163f523bdc0850066030c08b80470ef5402e325865701c140260a4809ea00f0f2c04650059bb61df423050039bb6400638b81908c8b193c3228f4298eb0dec09c843518e93ffe0428ffd81821dee3bd8ff086a7041c79883529ff734b40814fcf82723f3a7cbcf9703213fe61c0834680b3186c02c4ff78106029a7fac0b5013d3fce1bf84709fe3030404f4fef81823fb6042809e9fd718e426f8fca9fd30dbc1a74595822e16540824fe782723f9606481969f3f04547848f9e9fc702d41df8efc9fc3020c05a80a89fbf3d0c08648878d66221a7eec37b06c13f6e06e810c9fb307946a7427d90a2213403f427181fe09c413e86089faf04747854fd188723f427c9c3bf01513c361c08f0c83b307647c94fd5877a02a236cc0350db13f4e01a812106ee1b627e8c12f1d4d3f3e01d80cd00fd3f36386814500b61c3c372809e9f97172c3564fc9871a3f1e2e783ce9f8b137c7414697860a07bc34b4dbd89be36f27e1c627060e0af46888d888433083c10c85989f8303642068f389f7f1084082420981b2099c07b4201840215b41044fbd825e10e40864fbb822e036c2ca81029f730364090840914bb03e452e845c9f6f10fc074810c9f6b0f1c0494fb381ca24aa7d8c3cb06c134ee03b8d3a9f5f07340cd81ac9f5b0f2c6f14f05822a3c127d5c5ab076935be0c88d6f01f13ea61bc83cb1c552d4e04580a696932d2418d8b529f4f08541098eec9f4b3e944e2830313613e96182830713393e8e6878698814303040504fa1822a3e7e06b8102813b021404e4ef38a42149c7794f9d8a022d6a7cac70302093cde06c8a608eef04143bb845c829305240c84e53822e0412592c4b516470fdc23c488f8a4214941a346e996e2140459d45478e3a1b1a22fc4c71399111e59d8b5506362d32154c1eb05a10a2e290852300f601e42b141a386021ab20a8c61d0d1905360a8814d005d01f618189490dd20c8202ac2d1051a117c0834005808e2e7c03e861b00fa00143298bbc800b35c45cc80491752001414f8baf00fa068c20580551769068e0248ba9111e099c5d380598c320a2a02ac07d009632045dc400580fa012c5dc800519022ed2002c4471732012c5dc81a308762ef42218bc3083601f40248ba90816001444784f5055214a41458ba704ce19545d740058816001c002805500b2098c79b80fa888f01f430d8d708663) (ReplayFast.packedGroup 6 0x131469f50e5894a1a32871c7c71b4e39c22f5c6670bd5438677b9060a1bf130c71e50dd82a63aca22fc45f13d5436e2da859f1c5d3d267a487d6a1af435c4dd4f639a66349a2f0c73f0bc117ae2bb85eb0f8e37dc2f0c7eb1ec515de2bb85e0a1b305941d950d7860a282a86aca0b13ee13144e64dcb8b86372a869cce319b2102c5f850d18b4e38ba867c381111d43366328cc9063632c2864c17516c939f60a98e7ca18f18e426d86aa9a17137468550b18a3a42c2861c4db1aed42ce1f78568a14b0e442538d139c8a344c1ff84012166166284bc5ab213d42364e684df13d53bb612882f71dd942061c683b0a0c7035c08a90c29fb70bec80e4f8b8272065a776c30f1c15384e24a8e12858b0f7477e4285849e03f416282849dd30c447f54e95808200fc29b4e7f827a03c40c5817e9c2712dc69f42f18d7a0bc2700c391076535060a98e80992717fc301902c97671bdc3b145698cca0c0c123862d0ad2350433d4a99848e183454c4a9785ee4072178c6b505e228723a4c6330c3609445b98b0a8643095430442f1952e4204306859f05e219ec3ef87290fba1ad419083010606214442689b10e9227d44c281ef1ec2069c5f9899b0482418c5af8bb297e7186c12782c714b20a1c07e8fda8e93128c2668f6b1a1a41c42c7874896bf18343328b5d87de42922f3c5770bce0b5a575c39709192a661f78aea952f420433a86b5152e18d4306859f05e219ec3eb8d350fbe1ca416983210602280424c8a99133609042568985212e0bfc0f7906319362d7c5ae820505ba284c680809b027a18640c380e101fd2ece5098b918a9a286254cd0810c1a167c33d87df0f2a1ad478d81c7130a3d9c50c4321a1020bc4306859f0cf61f5c69a86b50642266c82d89848e6f1b0436f4321952e098c14690810c1a167c178867b0fc61b3c3ef87290d6a13b44c2909703de0a5c19082050e6e080a54bd0810d6a0bc4306859f0cf61f5c69a89b11292261243fc4670c663ba23a4c6350ce209640e089551dda0fe47c542f185e21ad44e2450b89822c4a178c2f10e91133e61d8c9285e30c0443f8dd102a6128c28584cf14a207dc17a82f104ba097c845858b073a0e6c6c08051005d294601d803d030121fe84086b514a221fa548c4991d092946259859f0c1a280424c86810fae1e0468a8571212e3bc243fc6b5210221fc75990810d6a21fc180825702964074756815b14a2144a536c4992119294631a865d08de119c08682b290ff0c042cf860d0cca28040fb849907e239fc34087dd0e5e425c43f860d0b3e126434087d70f020fc409e847d0ae23bc2518c619210521fe17a89b1130a266c11e8e651dde28640d5854d14251d2635a89c510fe420435a8749099e167c30681530cf61f7c3f187950d9e3acc0a981f71616425c18e8a3114a216dc6ce4a5195220af45364a3194620af4516474990fe12cc840859f0d6a18343328a9709320fc433c86810f721d243ef87dd0fae1e0469f8e851a2a04f42b8857503ee2a642698b0b1b3a28c45288a2d0c5a3a52585c2511c252a664408a40952f295c14b8b0b1c721f7c3ca87290576167c54b861b04a20bdc14181a71ec215cc6ce487f8d6a21fc8634a9795320af453b487f8d6a21fc4e248818f2a370243fca9721921d2684086b51942095c31a860d0b3e1a041f887d70f021f7c3ca847d1e9e15c41c58ead1d664074185815b02c205947008ad317e62e4408e80bd013e1b7c39e80a917661754119823518aa21fc4408a410e9232fc056836b0591432e15e8296952f432c840860d0b3e432434087e30d9e1ad418e83210246433415e8a31095a062c306859f0d021f743b583f10fae1e043ef879509da144c6e0845508ce34542078a9706e6130430050cd8c1a167c34087e30d9e0c844c284ad031618342cf86810fba1dac1f887d70f021f7c3ca84ed0186144c6e0845508fa3e5c20950cb84661ad44c24e5182b23942361c0bb07ca1b0c3af50c9a1021ad424c90c69617167c55e8257061619ec52b87df052e1e5415d8eed038e3d9c58550c7940227140a98da2a14737bc71c4aeb8c5a2baa82fc05100a615227a7c3f1214537062b88d9c994304f47594c3b98763282561cac307c9151e0ce82b485330bdc82f42979c7237047a742498946431a0dec2970532092402485470379431e0a98f6aa18b1eb40c85009810a02f48044c55862a0c6c62a50c39d86040a860c0d901ed3e5e06c811d1f2d42fe01a8039082d42f625990a0a17709447585089861a422285cc51f0c521b6a39bc1d5024602f439b50a58a3e4292364c7210d9142de09e90b4a0eb096483a50b5872e133c24650b383f207d401750b18cd6091c4a4862d11893a2630d8e8898770c5c61d452b8b4a1b84394852b040a0cdc04d83aa8a57169429550af87f21822856c02d0686420a12dc25b005d41ae2e78397099e41bc0fa906aa15711f42bc82daa1530d1c1d550a78c7e071c15a45fd8b6217f27aacf5520b5429631487c6a1470e1c23e407d846601f2850c5cd0622340a84fc38d0765427601581549aa716ac6a95025861e40921d4c3a107521662758c30f1d61426e2be858b075942661bf8346a03b0c2c80e5097943a08cc4c2509580c21d9c1f250818d764202849c13501fd42462ce8f671e963a5a3b2c7650f6d423e097810c9e7f)))) (q (q (ReplayFast.packedGroup 6 0x14c02783f92069474631c83f923910f661cb83d8a39f37944df51cd80d2019423851cb8b82014c0269189871a0f4a358c61709621ac2876c5c50c6e417a6f5c6171bd53f6601f8fd89ba327046e89189049243b28e4c04f00a6114a876ca1d140e12fc87689d2a313374450e9189238f27c425e8a06a31337444e08153143a46244f884c713a5471625083aa9ba327041878dd0a387054c8c4c4a3216937464e08dd102a643c26e8d189238612cc6e88a06a38712ec4f8518993a612cc7e583970bf646228e0c31919a1399e06e8e66a1e343c42c58f769f670fe47d94cd5825a3a9a5f6ccd517da102c66f51bf8fd234741a8c30520b501861a8806087b3172c1ec51bd871a3c628ddc2410c1e37ba8dcc5df0cf516ee31485ba8643186c338858f073a0c82825c3ef0c4a17aa71bc6230d3907160e2904a92bb0fc471b42dd92ba0b72830c60b20c13bd60f783050e771cec8dc85df1de946e66c485db0e7546de2cf867aa36b1e243f7878b1bee46428d9c1e5036546c612e81fb05e9360e1c7917688f71e04687847b08f215c42f1869c8b7716ec6c150af8ce242ba8d7c5e90bc61774895c30520a33bdc89590510cf546b630d803f007a0a1a5abc38d16ad35e64dc84b5136d1ade35b8d7899a72fac2068cd2a3572694709899ea3531adc38c51a798ca1a8463151a5866e46728ccc5a31dc246628ced19d0759468e2d18f7aa34316ac8cfc39109420eb28cec17d0761466e2cb83ac9a1b128c6864e7d861e39f28ccc4991c7d465e1828e2e954312fc5504cbd860e32f205fc207017e080a8b8c0c501820812719c7811c6534ce7098d3322e1465609e8e80a1df0d6c1e74b0b8946054c8778b0aa3270c1c3d35191860a3b7a8c7cd850d3546362d18a449d93115c764518b860e36cc4df4ec58c7a0d7c71d8ec5021236e276fc69b0d3215cc76f518982a612428bcc6b722f135fe1f78d7e9d87035c08a8ec2a30f13146ca4d7f88ae103a462c667048e23146bf4e29860a38a26fdc6271bf5437e31290dea30b16d434d4f7b87e212647bd50fda1fa29128c1c3f1092a12dc7bd518189ba45f2870c62721c145fe2e18d52a2fb0e5c248517b8b3e291287bd0f71da9393624c8e4c95f72bec37951798b7e3d6a8bbc5ab1b9545d62508d28a2e70c146c48d851dd545c62de84c50d2945ae1c3916aa2df129c692516d872e1374244516b8b7a41f28b4c5b520f9459e25e86250f65459625c8e3ca2c708fc30a87c4a2c312e434d86790fd13da63138f68a2bf0e44878515d89ca0f3a8adc62f0d59003e380871f001d4566088810b0c663d0a8abc6170d09455632b84330c111eb605b90590f5a2d4a893ccad17c6102c6514cc18632330207dc6f901f5050e00a870f028539be73781ab224e1f728a9c51902de1442723c1f71c8d454683988f51c7d453e2d585d8a273035c36c50a3a1462522846c3f70ad1372e3398dcaa047408c84650ad8b5e42b26a9c6711aa5345e25c8d169e830dbc7a04e978c4a44e273ac6711ce914fe311853e90ff133443f47d38b5642022fac5a51d2d160e25482fb02a60bcc2fa85830fa5015608d8054947f169474b81ab147d453626a8d768f0b27a45af89fa8acf0fc424c8e710d02159c2b587c70f0a34528a5c3b307560e3c7fc514989aa18e48a3510b89a2442a8a3c6a71aaa1aaa30fc2fd095e187a8a2cda70f79450e2d68e9499e3430c2c584a919e1160e2c1868ca27b022c3864f5d8d6e3d72289c4d30a253c0608a8f009ebb13547ae4f0181ae3c0231ec63d2279332666484ff188d3dc62e083d28eef3dc41d6468982361dda1a8c75d06a1187e30f86888af719ac0f785a10af537ee123866b092a12e41f88dfaa283169453e513b897e36527b1d13b098a3d8a89fc597044944f61af8452a27716f4262869ca27316f4263869ca1c3091c18490e0a26f037c8495135895a145a899c5b50b7a274a898c4d31ce50d0e2d78da1068600ba087c129021d0d0e1a183aca25f09046f7512d87f2442a895cef71c5d3d261f88f489ceb148c73a5123803e448a894c0e7022537be16b8def0d013d2624c8ee39dc6159c2b78f490d01404e2da9012a24f1cbc13451258b3e1a02891c06501fd34be2d88d2ea2430d6c19a4e7587f239d288fc1ef1ed92bd61f883ef15e939c63ee87d70f8e1e04738511d9e86044a88dc12d021d37ee6fd8b430fd615bc3e3511983de3b546f782d69f6718f41af8f731f66114a771c6650f8a1f1c3f487dd1dc51f263e48d3315b5438e2da8ada968719a434a87eb21c61fa24a2c94516851cc6398826aa1cb16c48724ecb87f23b2a88bc7c70f0a11da88acd350f3d444e2e186710b564292888d0f71d39443e31d910d8d521aac2e584e2884b10943f5510b894e3e1a884c1c105613b8e7718680a20f0d0c19a51058ae60b6a881c1c11b0114fe2dc853ea203130c4f54e4d9b4e1b2c7268a6ca1ff0e4467850fd9af62a4287dc1830312023c0aa50f9819202c212dc25904b5346e1828d1aa1630fbc85850c7a18e355486147258d2e1c92358c5a90d621a1287bcdef0f7d32f62de90d08f6330e465e427384e618222f3cd1d0bce1ec287ac48902d21242879c4db214143c61fc84db092143be2cb848ea1db054c6914289807e00f414450eb89523492874c4dd1f953dde31c8f76a1cf) (q (ReplayFast.packedGroup 6 0x1047098e8508ee23cc09e83850b9e1f4c6f483b50b3208ec3418b4c8bd7006425c881d07e2185418282411bf646d482585eb116a384c490862311e637144a948b18032450c468884c8ad300fc0208e950ad234843ef8795003223444ab45699a421f5c687801900da01ac03780710aaa22c445a88050a9e15a2468c5b51b390c261848ea8918f01bc036806b00e2201400c8de50d2a258c2da854f12cd22c600c83070b4e183c54388a2909b25642aa8966908b21cc2aa8878907b011c89c401b803601042c281f71462235a41bc5b51b3a363c83f482d8966464a414c8790a9e21d2410c03b00820e442538faa902f16c401d8041072212941da4811808e380a3fec1ab22a1187e75982571b8a071c31f89548ad337944a942618a3a237a00ec59f0cfd0066426881d0032007413088b71021098631786b304c23a0c40842618b9a2514350881100d601bc0fb8c90803b173400c801d0d6615a43fe861f102e126c8ad8301225a098240bc6af10891ff6850861f89ba205c1ee883c8ad317347ad882c803b0b4c036806b0b9a00647ad81970c5e01c43e68dd721861aa456a8471060200742b4894d1162247430690b28ad32114405882109362a6200ec06d00de185c17e82d10cc1006600c80170ffa22dc0aa806d00d60074276819714a2124c6eb84b30f9a15a4306867d0fae1e0469a882907e211dc2bc88c7102115a63fe88b700da01ac00e84ed032e006400b815514a212c4422401d8ffa007446988b70f9a18342b48931127622b446890790aaa246443490b1126915a6416862f0b9a1aa418088b70f9a41e4408849904c3202c54c8820803b1ff445b87cd0c5e19bc00c801d0c3e24c445688d120f2100c48c826107de24f430685688c3f1ff46eb84b3116e1f34317883711a5098600c801b0c2e389c30f826091a722dc3e6862f0cde006400d801d105a211483c86171c4e187c2018260906f0fc430684990b3e44947bd87d70f0234d423b8579106e231e6f6880a906f234c6cc88c68ffb1ad441686b3107a1acc3578e8d102e01b4035862f0b9a01bc03887fd096620148ad8e83157620a41f884b5108a202c40888210c1a45ec1238b570fba399441b47fd9052211424a83f122f619e43eb87b90f0211dc2b88d9d0ff93a3601f804123423a348b991a1896e20a28b9c8450c1a167c7bd88289d1b24ec4b3860d2346460c4ab859b1d19455e2d48b01896223b22c1c1f70b050be617c8b00a1d7418c2144d7d8c1a42321a6c34d1af93d7e46b914311b937be45a9143117d2516035801709ba02c2497c60d0b4e37ba476c6b922ad23a601d80410fa612f426388e9234223b247ec9450be92396497803b00821f4c47e88e5123212fc8d0891c9d2b18642d785369a1b16bc74a48fd9a1a130c26088fc9a1b34344974e958c323a52686c4c511c92016903807f09664284402827d23de343441084bd1ebe20b2686c39721d62114686882d1b8a20dc2dc86231a46349440e920d22e62042906d01d06160ba473651ef902e12fc41684c71eca20828e2c6410c36093c8574f5f807601048e24805900a12cc850920700fe483441491ef0076010413e84c5102e483c40881f71d663d7c0b483aaa41f20746e288370b72188c422920b860a483a402c4b32142481c03f882923de09f42628817240e01fc7ed882909663714850827d103a20dc40883f1241620128a1c61d2285201618288048e8b1d1482d520da40e01fc414830b0602481c03f84b321424834262881123de205c6e28837103a0fc490588058c4617ac1208804a41f12646c48d851d1d483625990a11099482e30a880591562012903c4b32142481c13e458b80a201342cb858b0451481e903920b104b20942638818a417014c02784b30c82114c1fc920990321314415520780a6013402784b31a6e0e5c903882b097240fc4175207904a130c41551ef84fa20a42618820a31b37946c2918c95db163c5ac833723dd0d3e5ac833715d9016e02d805d069e0412382c70502050d3e3818753069d481623a89da9d6f3adc7f6520381b235ba867c36f1bb52d668678b589feb3fd4369520181b21b626eec1eb1bb938661bb83e51c3211725a9d0c516a547fe06d8688a3fb0ee425f90d4a273045489c470d88ea108c38651fb8256065a81cc371207147e61f78416a3ef168c3058a86a3eb04ac75351f3820a1c1c3bf84608293052470651f18b1e47be2bf83aca0b313cc82c51ed953602725acd11516b1479e06c91e6a3d70a347d04ff7816a3fda8f4c0c30321479e08e80f6a3cb074414981ba8baf17e42f88661026a33ca03bc5d700ed350e2fc85210a4617c46a151e3a06644528f0c60b21453aa61238def83de37ba03bc0771d5107260ef81c8a3bf12b435f51158b1e15fc8ce45918b1e15fc0bc83ac85e7164430282f29f3b17d488a905a95db163c2bf83b085e72bb41794b359f3a2cd229ec6290a790ede1c183b695c716cc2db8ae29c4f15fc2f88e2684d309041344b4d96822d340ff8b1e80ef1484291807700ea158a8eec5b31b21476e17d89be96932d2459a4d438cc20e0c6a151d98706158a524c61b051229226d5c59f1b55475e6188b8903fe30fa8eacc6509f233fa695c25b1a553d6e31786b51eb533ce2af856100fd2efe5df83bd19e5474e67b83bd17853e1e1fc8f86a06b) (ReplayFast.packedGroup 6 0x20ba436c06500c6065a434c82b2412206442d8495103d21962738951128623fc25b885b092a245242dc053009a2efa42bcde107a2411479246e98b562d6419b8f8d002e17e42f881e90abe33cc457846b0dd121562d5838d075a0cdc5ac8dca854f0a9c304484d879a0f1c2cc42878c360a1a422c4391cb911160968fb71e26042c08884451e8520c61dc91fd21aa12dc500482980663fd2410c0b716a51d4e377875320810cfe193836d067d1b5601980c10da920761b980390186048c369464b82721424238864b201610bc0994817a21e1392405c4c713d11f4e05e8fec8e6b00d40198b7e8e672bbc38ac2410e291cb60eb811f24011c5630981ef11fa28fc18a8f9c8bd715a462b8315188d15a618d8cc08a1b0dd419e40b182ba056c09580e5021647d404880c9203a02c469281548833046c082441183f202bc04c44058832177420843538e8637dc3c487e308fa0cee2b5867e85f30b9407282b8851307dc1114231802e07a403f422d80720dcc70e41bd8afa1aa2079c62f0d6a3662038c6131d0d01be38a819080db0bec01ec5a90c2e00f2020c26717c500f635c868680631894018403b8c4a12f47c04031897a1a5200dc60d098a3dea00cc7b31b0a449200bc01b002e22ac40e8019006218443068def00763d7c17c8251109a46b415d80408077005c00c88ab1bde0c1c88f90770b6a16e43db88b1007500c600d8017007a09444188031002e22ac00c88bf11ba447c2da85b912ce153c4b1403d803600c400b861b103a0064144803d0c4e0c1c58282fd11ba07bc2bb911f048e23142dc904b07e2258c4948e751279010618382331a2241fa01ec01711560bf445f40318062005c455880a806300f471c87d71a1e169c00b80190c4e0c1c85190130d322a1c2598dd100620104128806b8a9e26fa020c3f90c66186c14490af0b1e43d2018c0190c4e0c1c8519013007a38e43eb8d0f0d323744018868f11d2239201ec0310b4e005c4558019115a0c1c8098a871276153c49c40319a1a169c00b88ab003200c445a830720262a1c01dc8a312ad00c671c87d700321f7c3ca8017115600c401d88d1117500ee00b88ab103a12643c0801921ce229401d80410fa500c640e84990032437c1f88e390fc61b3c3eb87810fba1cd43b585a7002e098c0188627060e38bc7a49165150e15c411e847d235a0aec18e831f046208b47cb841708260cec09281bd008e401200dc0171156207400c8857060e006c43d860d20261014422401b8032005c45588570c4e207433a914305f221cc42d851d0c22091c00d80f310f241fc3f49085102e21a200dc01705f2216c45588570ad220748a188730c2200646fd84af10d9005e40e801900361474308803d0bd6143442a887b002e215c3138307047e12a443490850fd241fc6d98828802f00f442a881d0036184400c806d00d6005c0378071100a0d4c11d88790e66216c1828241230a412c3f488651a3a0b5c0f6872d10ea17240e38dc501620892396c06f00da01ac0388805007a0d4c43c80190e66216c18291850fd2006c286887b0bd62074308851d0c461cb2399c03d0a1a3f6c43d4353807a143443d85eb103a006c308851d00320d4c2a787e910ea188c3968ead10b51cb642a8241210a15a625488688a1b006c01e85eb092638fc3eb8d0f0a1a0064036806b00de01c411d887920fe215c4028de5230a21d4182889710b5143600c85d106a6215c1838405a3ee20a21a9c01900da01ac0378071100a153c6f2887481eb16d42ea40f390f600fe2d488ec807b006c036806b00de01c42d2856903561434202828d100a153c01e8b3f003201bc036806b00e220142d2881d0c22124c01f8de512c63ab44df81ef060a44ba01fc81d00321fa48df86cb1daa3ab446e403d903a0064036803d007e010403886b90b5223b463d8bdb19060cec19c840b01ea03cc63f850508e2106c21a843918fa300c1a98f6f1185101600d85690a1a06ac40e86110a3a0064036803b008201bc16884050b561f4c452872d104222b48d18b01117d1cb601d80410fa6208445284c51159101640e80190cce00f401f8041080914362b4801b0356143440e86110a3a0064333806d00d600f401f804100de01c411d872d100a0b4445d84058c4e0af43998bd5080a31ca396c1ab103a184400c888911760c1c77787a71a1e1cb2444c81d11123b544b38019113225846f291bf1fb6236a44cc0190bea1e7c69a835111b6225e0fb830b1e7d22263ef88858dc217d2286c81d00321a3c035803d007e010403785d1046608ec6388c6b18d22f4c206840b18de31b4341850d0d7d15a62b4889f106312c42f5c03b00820eaa2b4c01b0b4a207430880190076010471c87d71a1e15a444e85eb110a189c1838e2f0b7a1f4c44445eb803201b4035806f00e220142a78de5113115a640e86110ad2006200dc81d0032006c44b91430aaa227c44e88550c1a15a62da8d908037006c6868872803700642b488310f6e343c00d91430a9a21344b18fc30c46231c45f401b803220c43dc8d1d06a215a44ac861711ae006c4a386bb1be5006e2b48959003220c43dc8d1d06a2235c00d85831269006e2b4895910621ee46d385eb11ae006c2d888d2906315a4458883091a701b4038806f00d6205c49b881d0956251c24a801909720fc4336803b007e))) (q (q (ReplayFast.packedGroup 6 0x26b43fcc9f11b8a274a374ca9f1b8a2bf2179d1610aca291216fc2f30fc23bac16f813d09721fbc3f987431dbe1a643d38625103601ac25c87f3071a472c3fc8eb322ee2a7454a86830dd229ca40dc3b9097246143f98a150ff2209a179c7e11dd612e43f791850e860bcc40d8edf1d21206e25c87f3230a1fe450a42f38fc23bac16f813d09721fbc3f987431dbe36543d3806b0ff23acc54642df89721fbc3f082df05e63bac40d8673097246143f981f70ff228542d58835205a0e3442ad1a516b120d63fc84b90fe60bec1f8849315c23ab47b1862715391fe625c91851b2a1e9c17d87f890371fbc3f989bf230a365434c87a70c4a153c413480f8fe626fc8c2881a85e70b7c3f7880f05e5206e2a78acc901f12e48c28d950d321a6c3d386250aca203c40d883515662a9c6e28a8a906b00f4413caa515123714558481b8ff2407401e89ac8ff3148c3398ead03ee2a3c8168a9e85e712e43f787f305be26fc33987f90aca16d42de8a15007a203c4b28ae103ee0bcc816480f897243f2401cead15391fe625c869a8fe716e471b42df89721fbc3a182df09721fbc34d472583de16d41198725210d1f066968fe08f5318fc2e3905f16011b2602486c911bd150e2a18d468f3b341c1e9472b81460d0a19ac38f06691ade0198037007200d45ec8b81074e2f5a135c1ef040d0806601826b106a08043e0872b0d6e188c3ce8e310f511e7635b85b90c461e743d4c8f512111e7601c8921241623c446a84ad10a91ade35b87a901e61fca35bc3870f3a1adc4898f5d12011ade01b860d09320fc45bf876d0ed21b843c0907308ee256c259862f0d6d1ea64708c3b10b91e7601b87d50f52369c3ce850b20e62422395c2010e551fce4898c3b10f91f062aa872b921a30ec43b4201840220d220ac62f0cc108062d98033006e105411982010e561f046ce441590c2183424c8b7f1c5a4492135c81b180609ac401860d007200d420a8e8f0fba1dac85f91f907da1fcc8d782f1125a245c83c8940882b183401c80350ff247e43b584148ff3183474787dd0ed642fc1f6880f0ff2245c44a863305ee2512407c2491616224a401c60d082a00dc01a8b728fe7233c7b288cc882b1f74747426b904e20d4135880f09261fcc31185b9060a36cc3f587e90fe21dac68e86cb0d9e1f6c20a85df0c1a0b5c0f78860882b04f482784b31c8a46bc18290d11276105440186bd10ed105601c803508aa10544304803a0520aec18f818b0a351fce40d884b05e209b62688dd684d71fcc14c8153111a200c3fd860d006600dc01c80350b4e3b543ef87dd0e521dac3978201040e09ac13685730bd2179415d8315082a434422a82f120523922446c03710c222343078d210fba1cbc7598eef115124b67b2910b125930ee306849916fe38b474e4c038956210a5edc3071ec52f561838db290e344fc81e485981c2424a429c53518611cc601b803510a621c442c861304821cc45e9c0370072184c2974b7f87e242fa5b9c76b0e5e42fc2f4826a91eb168c45088f5006e00e4305852e96a70a4c83145d78df208b200bc0170bad0bce00b82f2969b005c6794321802e0c8259fc0171a5507f600b81fc960b005c7254b01802e3b1214cc01705310d0e00b834284b7005c12d4af7802e344a577c01722252b5600b90a48e93005c3a44abb802e41c2528c01720d5292600b906e947f005c6ff4255802e09524b4c0171b49053600b814c8903005c2404967802e3aba4b1c01716e5258600b8d9e92bb005c57b42c9802e0b2245cc0171171248e00b892292b3005c6844957802e36e24aac0171b41254e00b8d96929b005c6a7402f802e00ba03fc01700fd251e5c781ff18ed251600b82f311ad16ee2dd8d9b1d2d1f1628e8613047e1f1249ec6030bf617fc2f9911c9277463c8db49398c6645522b3c6650acd227e025889e926f19a44ae4935817a4162498c04b207124a61288a489243182c8cc491d8c22468a48cc60f1cdd24163068f7a91fb18348c148f38ce6391a476c5a320c109a6307826891d31a3c8fe48e589b23eca208c60d1c9908b608a822c87330e64208461f8616187a46fc1cd202114962928d8291bb0fec89043d989ba0f62142c61b0509236e30d8e5491af186c72148d38c363d4a141c61b0505231e26d91d08bdf186c78a45ed8bde17c42f985ed02651dde2d58776918b16ac8a548c38c1a3d2245fc6691ce122ee4478d58916b186c6a548b18b423d82457cc55187522b61839076812f163c04b48ab802e0e0c0f48922914b3e4c27c90c4845b035c07b4007800e1b8c04f8003001a08b2451cfb71e21227e06190ce913b045406b842311331d4c7ca488998a20c5c65d487b8d9634741208f1d0ada0b5a43cc625225521d615c82b101d241ea439c5b11ab5219630b8d8c8d1b185c346415185f6054242dc85b092e1254488485b920a126c49f4309809a014c1848851871a40f2404c55512d10c264288819105e21cc18488650722008c03485ab1d9d152e20680d7022a3ce2184c819105e12fc18488751012183c40f849b07ba21042a588391bca1fa43658e0910010c2640c887910ea14844178865097e205440f849b0c1a216c40084e90b4e0c248e2880c90f321941c88153204121d641788191092386c35c887387ba2102434c1651c012196273886510d2) (ReplayFast.packedGroup 6 0x103465143c78cde0f1c3e68ab08a471744291852123b12f5e0248b431716328c64a8c2103a2251a5e3c38308e12f1624d849513fd2e761d58f33071a0dfc45d8329079d2e6e1c68b858b620eca5c1c61b05fd2dd608c8b74970340cc7304b7fa06647c2013c3ab004e0e4c80f460387ba267a140c3151869094e6af8253050103be302860301dd2dee12a8d5e821f03740874b758526002a40ec0471039133e26788af063232fa566c3db07c22732454c1e911512a365468acc86cf0dec1b347e783d21f9a571c5b515c52dce2e6822496030c3475d4a8f96022a3a5b7c11d24012d862d69082968700d401c803317052076025881c959b2b345e28119179d2a7e0628a9e967b00d401b803317012ce6013909c92a716148cd40ef81de254a59bc0c3008e045c8079000961708cc4bd4ae5808e2b92574c04715d12c0618d831917c92a3608e8a8c95fb198c0418f2895d3012c0248c0495cb01240228b9a95b316cc56c4ae1819247ea569c5fb1f952b467538c208c430dcc3104acd823e047408a8bfe9153013445442c598421f4c5c54149858a0522559c97b141226ec50191e1134d2ac66aa8ed085870a4c1614aa5975a3bf45c54a9f818603045c24a9d92ae34da54ac0c3018202ec5bd4a8f951e2f7a484c47509392256484889495272ff45cf8fd518292a3e18b8be0951b048c08b8bc695170134063807e9513064c0ca807e94c322843058ee0948b02b406949678b92417a4adc05306f201fa4a2c7cd1cb920760228b9c820f035c08346458c8a04322fbc6f5103911362fb84f90bee11344ad85010cb22dba2fbc44d12b619644a2444d889a19c433784ed10c2113427685f70b122dbc27d8b7502ea2d822fbc5f70b2616041d645f78b2616040b983b08b1304e47f9444d92ce19b4276866f0d7e162422685ff0bee47242c985810cb211242a78b4d1ada396a51cc5811c3d28c637f8a9b1fdd259e8648a3116ed16262c4844d8bfe17dc0958139089916262c9858912ce0f52518c4f116f1259e2768fe492b72cf427c8b78928f0dcc7ff42a786e60c9c310410b854e042a4a2cb3909ea2cda378c3bd1faa1bc47f442778c3609dc3044941990e073c64a493d853a446a19fcf23067d24b621f893c86ab10847df8f3106a900b60169082854f10cc153401194c2102c00480110c4122761b783bb1139245e5d683bd1951244e8e983bf07762ee2486c4b10d5e37aa484cb99077a2fda480c1d503ae31c2003c373000d23d64a38c9c912b2f9c5cc8bcb17922f7408c88948da307bc4a486d1116115be2b78b4291e307bc2d391b905ad1f1625c91930c4e1f143f4463f8c36148c31f8f508e7707bc39d42738c3609ca3a7c4bd0d3100061b980c107ca1d8c3b0874f1536000404f48e5833e06c2374c0db06ee1ba23aec75d0dcd238629a8d3c8d233d0c7be42f9827211c215cd01d1d66095c0fb83110c76173415882b9044608a417c812d01961a446f148798482183c43c431f9c0a0c7c08b8125085123562908537146200a40d08ee6919f173c8ae48cd8afe1a12454c0cb00fd22561498ffa90c3209c4308a0a912714d47ac488d871a171c1e9487d809e014415747978f2e140a43bc05103be01fa33bc4ed0ced218688089f690bb1844296483599ae2fbc2058ce08e6729c45258733155d209e4138a01096a27d2413c4bd097227a240dc5850afa384225dc45f13ae282c25d89f488bf117c25f84bd139119de47484b9139517762b585dd0cee11da407c60f21c1200e0e38f1a8ff33c6c69e87f284a7094c0d9439b84820b5a190c39b06411fce12782c7050d1fbe0b188da8f530c1c3138247115a3bdc3eb867e8eaf1854120904a812317240fb830b038e3acc30f8d81012208a23a6c1e503d60a1a3a1c0c91f591c1608d837108421182374c11b23e51a761fc8d2309b21ea4472469b8d5e36f22b7c5710ade445a348cfeb021918863ab8ff08bc7036c0a241fd82a607f2208c5210c321822053ceb30c46029c0a989fb0822285c23dc2fb0e99104631189e1027a18944f785db0bc6104424c87e90cfa003c3eb8a050f0211ec23384ad0fa211f425989d1070a144c7288856814f189431182570c420c0456980a70c2e27bc17d8966814f1a443118eb312fe188c50b85db1c721f5c3c0813d02a627ec54889e0801f12e401e86990d361e24752400b839e003c37680a70012002c3824575826a3fca179c43920ad052605a814885bf189c01e87890972199c24a83f108ee15c42ba869d22c61fa201ec4b90fde1a6425c87ef0d3612e43f7918505be00f431389ad09721fbc3f9918505be00f450a85bd0c4a1fe216fc7ef0fc212e424b8ea0807b00f425c87ef0fe6153c50b403d807e0b7c179803d09721fbc3f987431dbe153c8ed42df85be12e43f786e8807b0bcc16f84b90fde00f4374c7f3230a28546ca86990f4e2b443128a931b8a2ba22b2ca69147217d456342d98bd20b62179c49309721fbc8c287e105e6200c4078d950d321a6c2ed85650d02153c3748ae4901f12e43f78eaa900712e43f787a685e712e43f7869b09261fbc3f084b90aca0bcc74f869885e712e43f787f3142d0b7e24984b90fde1fcc3f083f105e6206c34d87a70ae211dc16f854f100646d440742df90360b7c01e481b8fde12e48c287f3142a365434c87a70c4a)) (q (ReplayFast.packedGroup 6 0xb966f58273811a2e8c8668a43046630846598c95187e2eb4091808b114903ae04b842f01d6059469440eb812e059404b8435087219646f5817108d611a420d80eb1b7a02348668a43046615f2075cdeb02e20c24052807f10ee07945748041018a2c2c664831b18ca2f1426840b986260e6459f40978c66174420d8b7f14720eac04b8c0b1c023e1c87f85b108721afc52a815b05fe471407583130b0d025e7928469012e3f9c05c838d075e0f4a05cc3ab14722dfc319846b05ca02e4219827305fe194c74c915884e7186c1399158817319642358097032e018c7f383ab147211a40138f2516fe18cc17486a7103a2a041fd836301720f1c27890d485d3196404b815b0c662b546d782e5170618cc32c8097086a10bc25982e508d6065c03183ab147211a40138b7f0836359c17f80eb04aa0cac8838041046625f44c1897912e624744ba42e58cb237aa04bc653012d055627990d4812f17445bf8f2508d2009c51c809703020ba41d5863308363c5c0aa82f705ca1e8444984330b0d0ba6319864f0d7e3c5c0aa82e505d2359c8ad40978c66185c2d883b305f6025c0c045eb85fe2ce403f82550e99161e2f5804198e2161c0208c949673019c59c4b0f88d62c3a59cc27d00fe20543928800961f013c8ac8433167d2b562178d2909cd233656a85f111992b563368bd8920f194c48346d79ae210cc30d827f04ea18245bb86d71485241e7a2827510b1114e70787d287f7426419883fb08a5216e42d8907129e12644994a818c6603ac14386071dfe09523e0cb9517f22f043e08c188b3b167426b47c18f821f2a40ec6330be63204229458798123c045f143638a9a42b41b143d587a22a042c7858707a91e863398e788f3b125458741ff970e07fc617457d922e15f22f1c08b0bc51cb684f8f250b022e72351ce1505fd16767cc831b1dfa2e322beca8d174630845d68c9517c6302460282bd1ff5135e5d28efd1711134662d8bd1188e30741b7872c890b13fc8f443e181823ada05ccbf9178233d46588c1919fe02e444e43c792262e5c77e8bc2829304740a443c39b16363c07a43b78afa16141114347911a0d1a0dbc1e1036d094e2ce85a112f906de12981b6868f0e34792879d07550bae47a809c854b35f4473428b817603145d642738fe603ae139832d1e19038608e81171791018603086591bad0186070806102be0384030816301be04d407f80eb04df15d41d540eb8c5e134423683ab004e2dfc3d188d702a90186070866f00c21344282826f011e0a940aa80ed01d62dfc7a2426f80c211b428284d10c5e0384337828b0cae0a945bf826e854b196445b428b8b9a018428485050312038403084d120ce0b9459c85050516186484c83aa8517018428285090312196403085090ba20a2c6a184468517018407084d120ce0b9423685050c5e19bc137cf17004e05520f4c13b08e102de05b80bd16f9018632c806101c205942e8838308e20be432f834680c3038433785d1070611c4145865f1fa20be45468d3b1e5a1964137848509ba120c2438f451bc62a540f486a505d6370c70083ab075e16bc1e19099076e340429c8325054a34f459e881d1566332448083c707ba0f8403043c799520c6c62d41e98c5e07a2137c62f01c219bc2e8838308e20be432f865909c644342e5826f02d20d1e6808b6884df0e0c1d58f3304de2ce445d426f85ca0622005cc3f174a0d9c600800b186508063178200844b09bc17f42018b9a1aa20f4d10d0d52120c79240e189660f1c26884d70a12141411283470d4619bc5bf81e9011a194c070885883d307a43378b7f21da194c2a988591172029407041e98cde2dfc2e882010ca607a442c87a101c10d9e6238c01052630ca100d05706ce08043378b7f08da12ac09a86590cbe194c42c80e1014a21dc56a8ba3103a13b45f281910e221c5c39e8b531172072c801889f07b630a476d8bb896a7207c415884909322f7a56ac65f174630f45d28c4718022dd461940e181c20eac0c282750c120cb4201434797ba0f1a112c3c708de11b4255862f0a0a142432c866f044a3ef472e8fb70056039c208834723e2234c5ff422596a6174411285d383d21e82112c3c70a0a142425984d109ae2d4c255846d08de2f74352808d1746196405288b717ce098c32f8877044a254c715889515aa174c1198975130625e44828972875340cc1d44b73875616c470d83b3071e0d1a5a9c3c70a0a14240c04ad5990a30245a98c948a470e4472c43c78cbe34ec79685d1180608ec05185cd239a19bc1e384dd1c8a2b5404683ff080216142d7802f16e60e0c0e18562878f19647968d3b0ba2300c11d85230c5e173435487cd116e3e2c27183c710a22da40be8f031a62254c1124c039a763e2c60184a709c6124c32c8e150c5e173435483010f9a22dc79685d10476148c61183c78796087c1e385af076d308e1dc8aa5046625d44c1897712de2a644b84c15857a1bdc8f34c0b9a520eac70083ff06fe393a602ccb1187e308427f8f968acf18342b34bd797ae08d418d8b8d1986251c6114bd797ae3212601c3ab0aea06025ffd0571cba3a6c5f34bf789fe339a5f3c2ff03052f9608b812318151b260cd86c897c3033c11846379d720bfa2a4cdfd0c6e087c2a44bdf978220846154bdd8b9a419a5ecc61705fa2162558ccb117c6) (ReplayFast.packedGroup 6 0x2792035c56905ca455c03589f708a6161e174839f141101ae035843793fe26e4775854f060a1f5c3f289fa80d710dc22a844700d515a64f382e522ae0b941fdc3fb088e275a1fdca0b07f6280470987890fc23a3c50f45638cfe177433e455d892e0e7a2a4c62717b50cbe22a84b9195e33fc32e832e8a6f12641cf44d78cce188c70b8de489a316a42ec433ba35e0c1425c800f236a1fa423b86cb067510de2a7843688a7111c56f8ad71546126474783050fae343c6d9854f15b901ae2d584b9007a2a9c71e862300d500f624a84b907e20c148da803d001e11dc3b787e90af20e1468e82d7233a177c6ab44478cb229ca085c5ab0aaa2d34052810a886f12fc7098d33236a188c4df43fb89361e721edc2cd00fd0f361f88d191c250e7e6d4867d0fae1e0468787d0871f0c141a88d1f001d0b9632c82e4865f331c18d8315065d0b960058e1505ca29541b3ca1b13c628745038eeb0fae1e044fe84b922ca2a44313813d1d6626b2197c5030d9a00f216fc30705bd0b9670a800b05ca034c52984b3027a286c50e8d1b13810b9670a800b13c60b8650d82e5143627f450e89c1140e0c1425c82e085cb126424d8b0285c319e4165c7e9001d08c62d1897c844b12e44fe421d8aaa40dc5a6420d8b4e24120d0c49b2221002e00581498b1e15fc42a400b8cb2002a085c2cb0765002e70a800a80eb17443f3400b801601d4065804d00161744680823080eb01d4085843510a1042e085800b01960134170410ba37a01d2070c38d233901d600581490ba2106c03a80e107f243fc1c88a551f0e123c35f8439086a0bfc0b28de702c2471470085af1566083427f810a81c3196403a800b0292106c07084b3087210dc21a84e70b9a1aa410a82e91782469c60c8cf5159a02ec08b83bd1e822262070cdcd01c1052609c8df881c30ba40d040758cb201d205cc90513ed01d60be817b02d2002c0ba841b029219bc31c8dcd1d7217342178439086a1aa410a8211152a02e403a80e10c6e1bcc131861b043a18241128894829305a40bd817d094e002c0ba8149042a139c20d86a716f2319c6778c2d172e2fec18b845319960b9460d4149894e05ec0be817509ce1a9c6338bc3172e05245fd42e188d608c6234823085970e3c854421d9e0243045fe421787f243d2106cbc119ea0ef43e041dfa3aa13c427f8c6683431a9c67f410b9c4a135a075c59f1b260072069c3f9072243d2055c20d042e166204bc5b50b662862005d1e3012e05d4005407581c21cf437e8a93020a1f2c06d8bca80830e34049400b801602ac2e883830ac6025c0be84a70cbe1964235804100ea10d4069888d00fe43b427340b997a22e2460e872d180101d61c1846b009a01fc2e88563012e129c0be865f0cb2010421a8a4509ce17142a440419ce60b2a005c09702fa002c21c843b1f9218cc32c86530216129c0b4817b065e1a9c633400b812e124c0bd81e50d6e077c0e5817d0cbe1964546804115ca2a7c00580eb07b60f7480140418cb2025c0be81df02d2197c0f2817b083601d4355804080eb2f446238c0118620d9c13390628083077c05c843500ea3ed420d809702f6196432f81e5008205f40b484930d6e129c10e839f079a068210ecae9151a2f5a0d0cb81043a15a205cc659012e05f431980ab07f639ac6bb865f03be05a403384a70ca60b2c1c68395079e46742188609076e0b8405c40ab812e129c0b4817d02f61574329865908d618cc1c1880b0342013c2198439087601fc26880d3021602ac3538b78815702ac587432f8d4e2b34197410b8872042a197cbfb19662e5c67b8c2d0096111a0d0c55d0cbe19642358383065e068406980eb00fe0f74417432f951a1cd461f8bd1188e2e2460e8c011fde075c02386e3128e1bdc62c820910a5068602685af0a9a194c1c185870a6e0ec42c9838f07260cbc5a1865f151a194c32c82cb085e359c59f81a103922ba45eb45878cbe196429a839f873e106c16584e70cde161c10e86a517010b2e1658dcd0d4d202e2ae83b9012e05f432f865901d6025c0be846b07060134522807e8d572c845998b2b08a62cb2085c10b0d55111e08e8235088d1f4e38887130dfa2a6c783810488a7114c3e5474d95361f4a396c7cb1c1e3fb236bc0db1ca50ace4dc84b71365096e12d82b2821718e4337812f1e86042a353c83121aa19dc4eb40078182001a327c0c3114917fe2da893a8be7181c43a43c789460f1a2f5cdcd128916762d18a608b2f13144054581822a3cf2083c115020d15f631d8b0089a30e3c8834395872a2372223c0bd10510f563388af6878f19c452843638b2e28fa1adc8491056207c41c86231c79025e32f809685d3055450489f709322772172c65708d624e414d915882ab2f144ed849713c9025e04b816102aa09ce1fc8d2882ab025c0bb80970cb205b42238633012e19640aa866f120e10bc6eb4155812e19640b684470c66025c32c88cd02da09cc17290cd07561cb41fd8a430a6a475c0aa82ca85cb18cc2178a39120d09ce31980970cb2233436b40eb8b3a2a9204bc09702ca03ac0a38659012e05c43198deb05ca17cc2ff8607086209cc1c683d5208a0f3a172c6591bd611a42358633012e05c4075814723920b946de838d16fe026c05180a51f9201fc21d835b0aba0fec1d6858110ee17ac7a282e1076d))))) (q (q (q (ReplayFast.packedGroup 6 0x195422245218bba373a1b3c49706cd0f3624a83cc816f026c05b40ef823203ba252c5fb0be50ec62528568808b01147fe43558cd21f12037c12500dd0d3e01a894685870e9c395420986e20d520a4c5a70e7503be0e882c2802f00dc364401196b20cdc8f8801102e60d3a008c0110cb217dc2c881490c0a1484293801720aa0a0a00bc0170022007c84985911de617dc00b8b59066e47c45ac83370b1e15fc1d880430411005e57685910be217dc6a181490afe1a1c0088b59066e163c7c683b1002e1e9409780a302ce03ba2fbc011029219745b1420982ce08222c8c0110b22052432e8b488b2305245b1403d88ce00f2104cb5916762d045948b3116aa07542fb820880ef00f40f44011829200445a480110be217e403b866080232d6419b858f0afe0ec40088b59066e1642008cb59066e47c40088b59066e163c2bf81670761004600881491669004632d801110d121c613d912290d32d645ad8b271e6e2cba008c17d16b22dc41ba8b5916e22ca40088b1e8e33173c438443f8c8213cc21f8d6886470ef419145819d821602274c7191281139e273827309d10f4e29183d290b7339c27d8ce290ab002c03048538c6640a42274851824e047c5f548299dca13d4414483187760efc5db482d88d611a403f434d8c520d323cbce330f2d20a62808c4e903b0fdc25a88be86470dbc19147658eca3672016c6190059135e28f84d690170c143ab47e59df2026c1c283b285cf186c17386608fc7230423047c183723c6a1a9cd050f82310a16cd1af060a0d4c3ed8d7b05b11f46306860b15550b6616c90aa8f83040476647b181362e6a3cecce31822107c674476f914219ec2d3897c8e6b37dc3f1801c8e5b2224668425b90fa096a38cc1d103ae321205bc0b7016a2e920cfc19f0bdd1ade00e8e8f13c51ac668086a48bbb120424741e383c606c22acc5dd189500b601688d48aaf15642ab807e8d570e0443b46a58f6230e4629831b193d113622683a2850331241408c408d37470464e46378bc63e0c76d45dd999a0c5c65b441d883a0dc423045a981ae1a222b7c56f17d90d1e1d783468adf334c203840917d10b76307824105b915a62d88e0089ef19343218608882318d420842af838e0aba279c61b1ea1103e2e183d48463169c118433b8676103a277c3051381134630691b687f7167c2da8ef485cb0b941fd44cf8b72114e2d38ef4886f374c3f483db9a3a1b2c47842e7859e0f6a170c2e705c1103e21b84f9081d10de62e84f518c50cee278833a85cf13fc173440f8a0233e21fdcc6519f613dc67f433b89fe13ec62f42e585ca0cea1b3cda91a2d0d6e22b8bba8677319c27e8cfc843b157c10e42e789f6312a172c4ef09e63182170ccdf0a023132085c55f021508e64108bb0846f22bc2678c44844712e424a83f10add08661bf83aa807b00f4234888f2229034e26d902a80d7189c183823f118500f601e882f08d211ac03585a909a200f606982fb0079034e01e8a5501a600f42c3803d01a6088c10c842f0ce640b41738f448433034c111803d00d619cc10c422380d611a423580d30a9e08dc11c807f0d4e0d6c13e40d3807a0bec01e8a55007a002c0698fc50446278a069c03d00160d9a01ec03d01a61ac401e863301a61acc38c806b08d640ac2df8301218619bc23482ff0c36359c11e8237047201fc40a885b103e2124497880081a700f4486803d0c660b8426d88c701a50b8601e800b07f6278a0dfc5c1231100f6170915705c2177417f803d238a1554172863305c2177417f861b007a42bc11e91c5037e126c77587d71f4a343c19d91190f5225ba19dc815133a20b406941bf9092034c26c81be807b114c22a803d0936103c19d8436881f3bac3ee876b0c1a126c4dc83f1073e103c2d58569136500f64f289c313fe16ac01e45dd85c201ac2358469046e08e413e45a9846e08e403f4569866e0382170c00b13c60b842b484a90b6221a4529456985c2002c22a8a1d0b62270401e89fc85c3002c4f1800b14360b843068569138243844d691c505fd15a60058a1c8643125c19d40d387f20c8417f406b80d615a406984d18016281a069c4d105f6034a2c3c6b3116d088e2a48a1b13fa274c5898d7b044515264fe84b713a5134603580d309a2152400589e28a9301ac06986af19e201ac069854909a31abc2df84d08a9301ac06986330d361abc00589c113fa1734354830113a6384c17e878b132e26046fb905a81a701ac00580d30a9215a44f140d380d6136c069454980d615242b4c5bf0d66453a2a4c06b00160fea223c31114b10fee50d8eeb0fae27f43c08e1313a619646de43218642085a197c60d21450b964da89e5134223b44ef41ff83fe30da0dfc9c313aa0c1425f8d950fd23474529813d0f7e260a035c06b05ca16ac1c884a721b2294a035c2e500d60fec0df82fb13b627744f2855d088e271a0dfc06b05f60b9403583fb065e06fc4fb42239d1e3b5452141bf88d611a44ff8eeb0fae343c2a489cb0b82153c4fd8de51b660c0418389a503ee361c11180ad037e20122a4c8e91bca464c4fd889713490cbe172806b07f60cbc2c3844713990cbe2a48447092a139c4ea832f22ca189c756899e8a9312541f883b90aba152427389af1d5a0cba1fdc9e705f60fea035c2e50ad201ac8ab89dd08a7276c17489b50676) (q (ReplayFast.packedGroup 6 0x2f8c65880011842036c2848cb308ea121c1e2c16b171501e665880011842036c03c8409195a1424659847503d7121c5c58171193901e60008c211962045406d84ed01f21be437283c5195a14441bb8a5d084232a47f78b8b019a401c145807903d5141e7d48e2b09d72eb4145900c878b04540008c2101b603e437d874709da14244848cb2800300040c9c15717c500060008bad0326045406b855e8003064c276815920322e2c1dc815701822f8c08a80d7000232a41b783e5176603e2000c15920320f140008ca306f205741d741938002328c0ab8be302ba32c42048cad0a120dfc0c9815920320e341d788568327055c5f1815d19621024656850919662eb4145889d19520004651815717c605746588409195a0dfc28483290326106c6ae8fdc8327055c5f18bad0f961bfc54d8e0d09d5000619b81570002449c2878ab08003055c5f180d7022a13b42b08159171603040008cb10a0e143c6598193195915861dc9019175a157e27585159e1e3832275c1591715021e043851a893f3f6447a449d9c1a2e2a043cc3f022e32c428b84850e262a6c28a8c21010e2eb47068b8b0113059464e4087822e32c424287170eb61c4c3c68a9b018613b45a78b4b054a157c0468b8b01421f4c04f860107d6106c044808700c216dc2d087af09d61f5c239849d1daa127a2afc2a5022e32c424287170eb6030c276854b87720f9228acc3f022e13b48048b8b187e045c65884850e2e1d6c388873d0186145c276851507720f9476d82a51759145661f84ed0f5a02345d644878182021477d809e874314442378c09195a106c269851b06ee0e840ab8ca91842036c20c86ff0e062a6c3a98bad21f202340408ff1171511be5a880dd025235c430d846f1cce093c43a446f8a2a0eb60b68c9c87430ddc2218c09083613b465883ad17c6055c1d08c211946113e20391fe875b10242d443a186f20ddc2218c090236011c029841b02ae308406d84190dfa05ac5448b8b03963cd205ec0bd0fa624d2154c4fd05350a961bb836f06e632b46548ca3079610d4715429b8812277213cc21f09d108765a881250246045c08e8cad192a30245f18e6701ba415c151829b0bda10cc304407980ca01e403d8a8881f7035c15b826701f507ae08a80d7107a03e40e586fb12b61dfc5278ca28327107c70c40cf83d62532055c21116d1007e05583ad0abe158435e801f0bf618cc32484ad1c0e05642888a8922ea472c275401f875a007c2af85610aaa1af4067821d1c0e2a240c9804f0042014c429844f23660aa430388b4843b12b406780ab075a157c2b085ab0d7a146c28880cd1512064c8e584eb043a467a067c3ad0b5611bc067919f014a0872067c3ad0ac2033c05288b8819f02ac1d685610abe11bc54584670d7a472c275881900a6244a055c3ad003e15842aa86bd095618bc2df902b1eba45e4079914f0966033c0558805109208c46d782a5103e241441540ab8c5e46a435e85bf229e0eb481582790b56157c2b085070a122a240b5817101560e842b7881e854b229c47588c9054a238a00fc01f075b155425688c4803f18d42aa85ab09561af413c854b1122013c011801f00a212b470391350cbe194c84c82b5075a095c127885905fe121a448c54b0ac21af40528805895a25722a5c0cd0abe15842aa85ab02b22a24256819302d605c4759804f0046014c4028ea30a96008c7fc83ad0ade162c43188911216232c1808f9c8a9714247fc8cd719ca303c5f7854b19b510c6218842f1bc11176204845c94c301740c845c98b9e17246b64a53893625d2528cba905262e7a522c4ad0a29121e87d8487030528fe06b840d01f116062c087ca9473169c71c905d0405255e0278af8928f379429d84b31c41139e82784a709cd229631988a488ff05ec14342d585aa11fa122c5a10466090e3ca85d4828709141218142920f251c2ef82d68227044c07389068f2f0fc425c8796928f12d41fb8dbb08ae1254831841289870c1c4b744258c4a2b6c26183f708491d4e05d83bd0ea525162498d2905d1250608d80d70f961024784493b9fba337249cd05702fd24be1818a9891ab18d430d88cd14b1165e81388d5204e165c26189c88bb302ac2ec49079cce3dd46af48f3847e159a478c95721de00ba476c307134923a617b88da91bb130448241c58b8e38ec7b9835f038a0ff44ab48d78c1e2632016c66d0b5a00b246ac597139510fe26289d48023004421f444d8022113213bc01104ed234e008917e89ef004427b44f3802213ca323c0110c8d02ae00880aa8f4300443d048cd80223f7a322c0110c891a46008869090b3004442c48a38022228a222c01108892136008884c918f004447948c3802245da45fc0111e25192e008864a915f00448e248a5802242ba44cc01122b1225e0088dca912b0044765488f8022354a446c011205921f600888d690ef004478b4271802209c2099c011026521d6008901683bb00440ee486980223d0a3e2c0111d7d1f0600888d28f4b00447a343a380220e8a39dc0111ae51cae0088d668b3300442cc460980221822173c63305cd1b262dc920a8d0f267c11f898a8c0b36cc3e783010f8117e66c291848bef0e5c7e345f38f52462a2f8c9f3098627fa2eec9fb012226922c8c3051371163e1cb8f188aff41fc4cf456992ee131c4b945278022) (ReplayFast.packedGroup 6 0x294403c8b992246098c7d7871b0e3a479203cc26700bb3b0c083401583a20a4c40840038cbe2ef2000c003187e01746048015195a046c072808717c6028c6598079084232a40448cb10812000461081590e862e2c28a8bac8003000c61f805d18120054656811b01ca021c5f180891962102407c86f30e121cf403c84211952106c0518cb3000204b42718473028a178c04090f9175904b61e584ea80f3021c5f18003187e0054656805d1812250403c8cb08147021c5f18015195a000c61f805d1812107c4a08cb102ba04cc61040878006021a00ac015196202260018079187d01de0668f8a802b32742498003187e0004072815b02e230845c5848708e608645b982e8800732740018c21011200540f58cad000205a410c8076811300540f58cad0002022465884ff04320eac5b983371412167450185af1c020ba2044c18b16d2000c0b48c20802b000c0448c208007327400a817d0005005600a8279000500565c5813d03d632b410e8be301b204b460480a3002a0dac162877b0dc61c041548102802b07ac6568001002a07a2051cc9517c62e2c061812d18123fb437180a30e02064a096c13d03d632b40c58001025e04b40f58383195904b6238803d02fd028e60a86e2802b07ac656803d1939000e0618003027a07ac656821d03162d4465880151716060409d8c0901b6021404f86df20121c2424a8144802b37ac0968bad0116001465880c3000604f40f58cad043a0004174894508e609cc051840107fe423c8e6802f1812066406d913d0c6e178c1dc870f0e163f743898ca903220d2c24d8843002904b6658813d043a000404683b9071a37ac174848d09fe04b2001c0c3000632c400084ff13b9000e001827982f6327209dc13520ae399c06e8d711ad610cc279400397c603646b7800309f232ca001c18b17c603646b78fd70de61cf437e870909fe32c437c803503d632b41458279000602140458b8b175a031c02682a502fa2dbc5b481cb02760e0c03f427983d632b410e8001028a11cc13d8bad09c60f2c654889f0552064c6048845102e3b5c13c42a98582197c64a428b83d632b420d84391e0a302213dc1eb195a00047ea80a919520ee481841eb993a030c14581eb04f630840be817719622f8c27e9202851707ac0bb8be3081205f465841eb971609ec610850103d509ee000816902c232c41548be284eb15041e48f2683d70874804419f8e0e1bf43bf871114c211820cbc2750c11064e08b8edc8267107c27a86e88223098c2c0410d810a1c32072c05d1812036c06b8193184102ce01e82f880bb00045708bad025600040cb80b3019a2e2c0418f211c19000602e8001195a04845f18125010f0eb461f400180ba00046048b51010e30fc091811d192a2f8c06e810d00ba021c61f8123192a0004604811d17c6037449e8d7104f61a6a043c4ad196203946108509196611d40008c09010e3dac21d8ca907760442072c13301ca30fa099c21d00b9043621e84330265039602e80011812055c058815917c62eb45c58121195a3f447f18cb280bb0004604805d195a04346108fd1095a039428b410d895a039461f805d195a000460484ed0a2e402421c8b8b033e0ee4097810d011a00ac7ee8916833f12b40728c3f19621214388873d09da030c28b8edb175a04b6152860081cb017465685091966000460480e5087632a41dd836f009611942568cb1009e13b409684751842055c0f58be3203200d45d6828b07ca42543b081cb15363f3c24e412d80ba32b40008c0901ca10ec20d812d033e30820f5c0b107a1067e2848cb319520eec1b784ed09921e4c3a98bad01923f246f1412d80ba32b42848cb300023024072843b19520eec256813d1ed6044642b89ca81cb01746568509010f32cc0008c09095a32c48fa8c2108ea021c5f180d903d5021e0009057181101762568001181201745f1845508dd017622a84ad0a3612b422a85110002302402e812d095a32c420484ed16a211141bb80e518423b6406c8fb90de6021c20d871d17163b5c7be811100520a3414f8c850092067c36c81cd0bde31c20cfcc8516a20a2c1db808d11be21340cf8c7081cb0004604805d095a32c42048cd501ca134c194405d895a32c402e8ed918420c941564329a0320a2a192c15b193903960008c0923ea106c09580e509da40542699019122e3862156c4ad08aa146a02ec4ed0dea1c4c02e91e9187d017602e8001181204ac64a8087171612b465884ed0df61dfc37c875b006a2d441bb845d08363df40888325000a376c274890105560164156873a864b13b42a5808c80bb021c5c580cd0002302409584ad196213b437d877f0de61c74078845500ba117420d91f518421444145900719523df408881711f8200a41468e93194640ec3558c7111be3212043c6fb0efe1be43728455095a32c40008c0909da146c1bb812b08ba3fbc20d8ad08003000425680868003000403cc1751939000603c8be3000203041e2400189da00042af8cad00f22f8c6108325195205ac5c58085013e1b8c4608704864b13b40008cb10abe32b4288807917c60c941be8ca306f20ca46568377184213b41d08fb106c22eb41dc86c286fb0ddc2278c20864b0ddc610841b084232a40b58b8b0182021404f86df0dce1cf43b3850707ca328c1dc84070c420c941be455f80f2))) (q (q (ReplayFast.packedGroup 6 0x1acc420805d07ba2062141c1930d3e099c10c86b30506014c026881909be0f4a141c8410b3e017441588fd103d09e62c58f7084cf212410c86af09620c2210ec91112d6153c4b28623129e472c47d8d3304e624fa10cc193043a086435d86bd108221242cf84b31bca1fa436587ed0f2a37d42dc85d511a209e43ea84b310c6219c266826684f3217c115805300a2013438c42678c1a241471c886a84331ad410c421d843a20e20dfc6970f6e23420c9c1930d6a013402983d11032064c02e83dd0d6621020c9c19304aa099c42481bf04f20a0c1b390df13b90a0e260895108360194029804d00d211c41ad891484f306fc0c982671092095413c8951096e245448e83dd1012257a13cc1bf0326099c424825504f2247c24b8dab124e240c2a78e310c4624920dfc19304ce212412a8053009e0a0c81f8053009a12b40df849912050a0e0c982671092086486f881e84f7124c18442678326212440f825500ca014c026806904ce13b424d81bf094e250c25f8279123611c41ad42798cb2255a133c267126609ce253830884cf20ac10c8053009a0f441338f651049099e827813d02a6346c40a4255809a014c1e888188327064c357806500c6019c034827c843b18c44b341938d76013402983d1032623bc35c88f9043a185c13391cc843b013402983d1009e112c47391670fd2347425885b10bfa2194445885f06a223220c9c6b90c2e08740c9825512ae099e01e8d2e84ab0134029806500d211c45dd886f07ba099a0c9c21d00c6014c02780670476064c12a8455089609cc119894a84e708cc133c92708ae243a12ac21d00a6013432c8bba843b12fc26384c5123e40d4499419380a601340c98ca684330bc448a41fb8b7a114a0f5c397091205748be41c5896e349a0dfc831177d06260c29137031106f62e381bd0c7a04bc6e28653079e164c44c41bd8b8e10c20cdc9570389064e1de8baa82ef0c0c7aa41758c1a126c77587dd0ed63b243b98171a0c636ea0b6c61b04aa18220a2c1ef0e6a0b5a099c4590d8d04b624b881c823711fc141410d8c2a2d72083c5bf111d03be1c688c681cb16840f787e50e4902e618189c0816f06f434240b3843e0262044c5791c4501b62e6830f22b50176036805d22ae281a02ec06d00ba2434505405d811201744dd83050b6a36243f6879511a225ea044c089141601b43118a050a9e281c02e89bb12f6028e0f787250b423be404d838509622e12044c90d00db28244ee860d00ba26ec0368993048202244bd81ef0b4e428c4d383110146221c5038e3916161f7451c8b5f035628142a68a028147428425989eb204643cc05c408980ba26ec0368993048228244ee860d1416435c870887920a2269c4f58623140a153c2a68dc5140e280c2ff8e2909664354043c13d209d01b602e89bb14122774306806d1416435c4bd85a702922a1c2da8a050a9e281a036ca0913ba183402e89bb00da1f34043406d94122774306805d137601b45028081010f269c851897a81030c44401406d941227743598a0709a21f7c3ca8f6712f50176036890d010e01742c38a0680db282c0368a0708f60202036c5ab00da021c50480891e7620bc1b188968113054c4fb8a0b13ba19d424c8a0913ba054c4fb90df13d6053c0a58673105e3a3c1cf87d7139a1e0444685c1011207ec25988f0810f28244ee860d105e0bdc4bd8087141602045038ed50fba1f5c3978781014602cc0b481530112059484b90d4816725ec4c98555140606ac7778eb3134d028e339849305d2054c4ac888d09cd021e043849305d2054c1c8908b1d61021e317897b05ee264c50489dd0c1a199474e87dd010e269c11f82bd1232280c2a686190aaa2814503851f0c563af45af8297126e0fb44f5830113ee1e848784087941225ec4ee8e9d0fae1e04317830d1d6604f40a9808913ee12cc7a78fcb139901760408a0b14122774306882f00ba44943eb8781010e422417784b30111021e504830f0c1a44943eb8781010e281479784b3204a022609e81531d0a27da043c9a70c56371c8128eed0966054c4c988f313ed02062da8a0913ba18346c8897a80bb124c58282e88047077422840039762008c0b68b9900ba0a34001405d80a62ee45d8817116fa056c5d0804f173e05b45cc811502ea2f040868bc300d23e7c2048bbd0a1202ca011cbb100462ebc5d280c300ba21c45cc405d809e2e7c06b8035022e000c1468f9f20c6040c131805d0e05000e0118baf00a62ee40278b9f00ca019c16882631e0210840014079867e03e202ec023175e01445d4802100ba197c0e68bbd174e102c044405d80a62ee40278b9f022a008c5d780051bb60dc4001402380a2013c5cf8a510102021c011805d1731008e0518b7d006602040298bb90046039405b80ef06da2ed47868ff9174e14a403c40ef810201440278ba9173e046400a80db174205845d840e582da2ec2051c1771761022681d8bb481030204043c2630042019c8918b9904ce06c45d340818102013c5cf80511752021c39c80ee810f014c5dc836f00a2013c52887f7173e108c5e18421177a2ea40e88119000a227c6ed8ba50a1222cc1ef83e3114e06fc45e408180a62ee4027805105762e7c2118bc308422ef45d481d1023218d407782b50e72093c3fa889f174a1424436407980a22ea40cd804f173e) (ReplayFast.packedGroup 6 0x1e0948c51019633740038cd5184a015c0f28bb1104204745f8829d021d015e6288129000e335461280cb19ba338c09282390796023449c4007819633740948c51018632ec09182a919c60ddc15b83cb1f52023482b8cd921a62e3c1088057000d0ade1548ce306ee314409480c3000a415c10842a998a232ec09180cb19ba04a47e88c25047207961bd8fb100563ef2065c2eb19760aa47e88c25056e2fc4628811d025e030c7cb819116ce1c4439e838303ca3f54033831b1762032c64e42eb8cbe0aa215bc12920ad0aa6094905719c60dc46288125009604a40618bf10422335461280d903221c4c37a8d6f1db2434c67383a702fd08465f88ce30422434c15481db997607540ed42a999c62fc401a8c51024a400a108cc51006a32ec18d8c9d024a35d465d81d11916084439641db83b631da094c43919c6110c66e837118a2106c0618b6b00dd016609480dd16ca07440ea8c8b18ee016445141e183c2411c47285c307450a86116828b9822314465d8123057a040a0edccbb03a223846454037809600147d48cdc802b046402381d5006e069c0ab816b184a2e3c06d80c1002a1b4c6458a9b03b60baa09bc03706fe04dc62880c3008e045c145857509da197c65d81d520050a2e1bf813718a2030c32f8bf1034e32ec5b382b70bad04de28482f881a3106c6748157184a05bc0b580db19ce2e3c23a80851f99033e09b80d10eaa033c145828319ba336467183d7064e2fc40dac40702de339a088cfe11761037e1dc83bd20322ec206ac5312365015606a8059066e07845b280d10506338c1ba80df17e2434c0da8cbb026e033c66e82a110d23044210811100a90a86150854281bf0a0c67180d10262037406f8fd91822309466e821308421bc45d841b58506338c09382bb06ea0354012802b033a0cdc0f08bf10552434c0da85291e560d021e7c3770506338a19ec3e11e150c9e193836d067903ae0f080ea879318cc23841db83b603aa14ec29d053e3c6c6b84011858e00421e3c5cf0b310f162d780ee876f119c76943ad88ea03642434379880200ba1b1c367003e0d9c1bc83a113360d8c4e243a18b560e3444b437993ae0eb44f38367074211cc35383791a7d0eb68ab83668743124c24c8495007e2c621bec99b035626121bcc7890fc238fc50f436786f211ec1bc866d13360d9c5678a3b074207b484889bf10e60df455443a1835622c439383938f1e17d21bec4ab07ba2b121bcca1f1336279c24c87fd13090d9e4cd83638e2a2612101c31504050c2e461852503ee3acc2e1830b0726052c881802e86c30e241c586c0869b0d34579435fa3da1b4a1adc4950f7906ee0dd87210da90d3623d87328697278404889a0844b0d0c1128b02868712e402e433f9eb6017219dc4970ac50ca66e28860855f196c15742a3849e186c82b88cd0546357a192c77306990c8e1888886837f16d40df43138b661d9429e43098b9a0c4483342ef8bbe176c7ab419b89a6066c26981bd86be06f2173c1a711610b46097864482db091c16b4003800605b2164c0030aad0b1600182e68587000c41642c180061482156c003081d042e001810a8553000c5bd42a580062f8214cc00315110a5e00182c283fb000c0fe428b80063772141c003115509f6001829884f7000c1a1427980060f52139c00315dd099e001874884ab000c55d421d80060f1a10cc003149107360018968829b000c0a641c3800612020d8c0031251064e0018962831b000c4b0417580060b22075c0031245021e001895880ff000c4aa402f800600ba033c00300fd0196226833a80a7305c2808c0080a3014448689ae80a319d42e580f300ba18bc032805322b63754028806900ce268a034c0031b620d7c10f81c30cb211241fe8a9c80cf03cc02e80530b3e172c33a806522b60c3c4ce867f0fae34d41808067096a2694034808705b5019e079805d00a6172c33a806522b60c3c4ce830100ce01a60f7896e80cf167c33f87d71a6a0b5c8dd85e502ea2682032c4dd134a137c4d189af01e60174029896f04661ed43eb87810f7a15c4075406388b60634281405389362682028c96f046626ac2d980ea809f16fc2cc404d8d1e0c4a021c5b101c9008664582931975005608c80148007064c001884100c6019c11d800104662002001c21900ca000c4438053009a09e447f858b1036225c18288c88007019410c85d10326014c026800319d60dbc010806917e9008601082630432064c0298ceb06de013400180bb009e304c03285d1045a1be43ad83e6804308640c9805319d6013400180bb00a232340278c130ba2010c010806722462fd401a8115064607340d88c7880d302ec1f3875f0ec21cf454d8edb1c1a309c0af8b9280cb08640c9804d0006014c10e888700ca018c033806904fa162c40d8897060a205210ec3bd19d508660c982191c2a212210cc21900ca018c033806904fa064c2aa821d1066182c3e6880d2146200210ec30f102908660c98053009a0864489825484331a3c0c98e15003e0874347801f04e609ec180854f0966472c10c82670fd237946ca88f684cf1b2c13387b510c5099e365860d0cf238244354219928623fc48a820d1105064e0c9821904ce0a0c33a86bf09660c24249854f00ca018c033806904fa20e46f287e90d961ed440042838432014c026828307b2)) (q (ReplayFast.packedGroup 6 0x304408b9008809300146088ce3022e13f44ee840719b201240cf86d68093338c0028c11083610847818cdc806700246718c510066058c67384fd00b900ce0b1851b0013015466c837f0012012428281350066061432f82a516d100ce02a8cd900120124282815f0f4606240198649000a30445b282771e0631dc66e836f026d00ce62880c309da00ca02acc510092030c27680051822015c20d8595184a057c02a405780920dcc62880c309da04d40028c11022e01540af8c251f76180459b81cb004233741de80571761015600480490a0a314406184ed171e06141b980051822045c0c88601166e1c4c38b83b915361d6c0508e0d07d62ec41178de71939012609a8bc718a2030c0248033883600ca024cc5117ee04d45e38c51000a30440b180488013314467484f900110126612841b0dae05e437f874d171d00ce0028c11022e0122004cc5101860014608811703221c4438986fd153600cc7dd8009020500ce0198055083633a40028c1108463374010c28d000a304432f8d31004101560028c1118a2045c061804983221c4c54d87110dfa16547298009984a00240af809f171d01161498cd10156322a019c0050f3a338c6288ce9000a304408b819f0dae30940b1815f19ce02f45c74005800a00ca003c0c318a100160248045000a11b44ee40058cbe00146288cbb02460c6c64e812f000a31440038ce911520a945d88b8f0106193a024c00518a2001c27c8ce8808b0014628800719d213e4024804519c604bc5e3804500aa338a02bc383151501560028c51018604bc236865f1976048c18d8191193a1c4445482a50e7a015c5c74045800a31440928455009201140038ce900de434c7818cdd06e210743be875b00a901be0878e8b1ae1015e022811080ab030c1f24049800a31440038ce909f2017401bc00518a200dc5f8811d000e146421d8cdd09da0dbc02280050c02314201bc007000a00dc28c4033800a00cc0038a44808b01140198005000e33a428c83bb08763372022c033077200140038ce9148a423c0158fdd07763372019c00518a2001c014cce909f20172009c0c306ee01ba002c00719d200a4671800509ea004c0ab803307720eec1df8cdd1762110406480930922399c3e6915321a900ce0098157184a00a46718377000e33a427a816b171e03045618fec802700a46718bf102420ddc0038ce909ea001420d84610ef22a6c0098c2502b202c45c78e0d1761004e6718bf10242106c1bb8ce909ea11843bc8a9b027a004c0b98fef171d004e5f88c2519c633a4673813d028e10249024005806600a4671905717e2048401a8ec7051a3df407491f5184a001c6748b650a220ddc00980051762022c05d83bf01521bb4331817300aa2e3c45f829f0252322a009c007008a33440198ec7203a1f34014851116ca04ac15184af02e62e3c0098807109e208c4098879108d004e06080331d8e47d47be802521f20ee40148ce306ee13b482b8bf1024200d4612801300020c540248cbb07d20a7c0e78c8a80273df401290f91d8e173c82b8bf116ca0a3407491f5184a00a4671800719d2084c1078c8b0026015432a88be80270ddc0908b65069e3cd40dd8cd90eb2004c138904319b9012611a823306bd01168fa8f7d0066009487c83b91d8e001c0148ce306ee1444276905717e2048401a8c251dae0aac10a80551916000402480c502e60fa43698b8f046647b2019c02919c6001c67484f500b900a6014850f19ce001c674803323ea309423a8e5d1efa415c01580e701d22fc42458b6513b6103466c8411213100ce2338029805224ac5b287a4805301dc02b8c25171e0214014843b19ba106c0038ce9077600cc66c8fe90eba3fc2019c029086610ec66e8b8f00ae309401b8bf106de02145b280330cae22fa019c0331976076c08f80451fce2ec202bc05702ba339a02bc00719d213c402e403796ca04ea014cf7d23ea3094095800719d22d9401280e901ba2fc403b8e5d054600a487c85eb03d62182014cb8f00562ec40148fe107720f0449d4029971e2ec405a800500521bb43758037153632ec04e8d4903c623d201bc0350576047c02a866306d611c2003c007019632ec06f8c25006e142421c82f31f7a2fc408f8c7519ba012c02a805700ee2e3a02accbb03a2075c0ea81db1916327463b805519b1015e1a7858919b100de01b805700b303045c74057806e016402b8cdc80b3401c05d8bb080af015c66c8007019632ec06f817302d630945f88ce319ce049c7e04057800e00dc0628c9d025602ec5d88381115100de6718007006e2e3c0b5800702e6339c5f8840901be30945f880d9019632ec093805719ba012c1b886d903ae07540ed8c9d18ee33640db852900f1015e06f8c2501b2001c06680cb1976049c095900706ee001436c81cb129900de0658cbb19c6049c06f8c2500ae3374221837720ae2fc419e80331976338c09390d3006e3ea40ed8afd1761015e06f8c25010a00cc0658cbb19c6015c4988f2880af037c6128085019632ec02c805681bf032c65d800723ea3f440ab841b0886338c4288bf119ba05645c780b102ba2ec467380b50812338c42d80df1c31015e0ed80568253186c7fb86ed0e3e237c63b85331f09032e5b2852680af336486982a6800f001c5b5800709da04a40978fd1108a3edc3e68e4509c9) (ReplayFast.packedGroup 6 0x17d2004c68f01be2a8c53188af0011037e44a802681af035c06e80a3046616840df80f50f721b2c06f901d0fa238e206fd01d1591037630b8d2f0147028c2da8d910c1a277a06bc8371351028e50882fb12fa028c4de40d581aa11ec56540d585a602a6067890d00fe2434509407f846607bc3418b910b6602a43a0839b06023e9413186170b6219b431a865b00ae2d8439d829700fe0eca068c6830e5202a484387b115c5033e30b82630d4636fa066c2bd02ed032e31185f511b21eca064c6671a1e395c36d40c788f62aba062c5c30bb1030e17886b513cd03063f680bd8f2a234205dd01d12e102d61f8878281630c143a24023849e18fc68281c700461292055c04314cd02a62d0824281431abc53b409f93fe10fc50f409d860207f2049c395005d023e2e68d86811b0a0465a8319191d022e30d8196810717347d24079915e0a8a03bc39d005d01be17a816505d9019e16780fd11b5017e31786b31a15016e1cb8671094216bc6d18d651bbe215c1d9906d011e03b41a287c503ea09ea02cc4fb0535015e12c9108809f19bc0274055a38e2872026c5f1143d01260e1887c808b0a8c0894041871a0f1a01ec3371bbd00e605f809f040d00d622b8625097234e421287710ae24512019c2ff0009002e00582e48053189c65e402786521a9a010c1bd1ee500561c68346802719a4111400d86c6284a004c4b91541001e319803d0cc100160098007001a338c0028c1100121e742108cdd00422ec48038014804302ec009401580b2004a004c013001a338c0028c1100122fc44a08ce702e60162009c00d19c60014608800917e2035c0098b6b10b6005422b815d02e6309402a8b8e802b0014608800917e2035c08a80f9001a338c0028c110042108466e841b002613d4674837700122fc408a8035008e2d9437c8ddb002a32ec07d81d103ae31dc6458c9d033a151413a80d506d2082c2cc4015800a3044023800917e200d408a800d19c60ddc37c8ddb0de61bf4010842119ba106c0098b6b019e00040e78c8b23d634c2009c00d19c600245f880150042102467390d3000a30441d38b8f06ee004c0138c2500521b8c3b18e0d07ca2ec41dc9018805300346718005182200245f881150fc5009e06b8fed1c1e1062009c00d19c6004c6284021800a30440048f0517e100560068ce3000a30440048bf101ae011c00a8fd3000a30440048bf101ae045400a80f90df61dfc0068ce300be118a00ac00d19c60014608842119ba106c0048f0321a500360028c1100122fc408a801509da003462880c30042064438887130dfa1bd47d0822d057e009a010c015001a314406184ed000a30440048bf1022a00d40239003002a003462880c309da0014608800917e204541b78cdd03221c4437e87cb1f42106c010400d802a143c2848ce902720014608800917e2045401a8047001a1bcc37c86fd0e121e4437287cb1f42108c66e837b032a0a640e5802902b22e3c06080a11bb60f3c24f4029851a339c67484ed001200146088c25030e11d42f180e317620b4c04683b90606132c0268cd0801b00542878ce70a1233a409c8005182200245f880d7022a03e451f819519b20dfc03381cb005230940198cdd06de1c341dd8423001a016c6a2403380122fc400a850919d2143c6738029184a0eb423a8187032a04e45b283311b6a368c4ff89790b4e3b543ef87290b920ea416481ed13fa08cc102402986fe00540ca850f0a1233a40ac8b8f1fc62ec480c85cf1bc201041d740278cbe32ea00ac383000a30440048bf101ae045400a82f908360414381865f1e02098c0028c1100122fc408a804719762d9c0758001018a075c807889319b100560028c1100122fc406b811518a2005467384850e221c4c37e86f50f9608b420d81e90515005600a8c2518a20014608800917e2035c0b38b8f0052120c32f888916d2334410a8bb1004e138c1dc8fe10dda1bdc38082a0804f0014608800917e2035c08a841b086a041466e870306de1d4a00ac009027a060c004813d02fe31440048bf10186001460880d7022a00d400a841b020a165438184f90dde33a421a8cdd1faa227c5d881cb018e0b0a00ac00917e200146088b6503d200548318b6904c607845b34015800a30446288cbb062e0112004c027002a00240b780330a1205ac137403399ce0014608806f184a036c0048ce908ea01da013c00902de01246718377171e030442d806f184a3fb4373876707ca0ee40028c110dc61c0406d80151f7e337471583aa802b00240ab80051822309406d8015004e336420d80330072338c1ba80051822216c344403982de0022019c01519c6009c66c81b500110056234800902ae30940138cd90072106c0028c11008e2d940b78ce702d62e3c02b8ce90c9600cc0608cbb002a3fb408c8c770dc6198c07581d70001015e04280db08ea3f32013c00900ae055c612816f19ce009c2848ce908ea001460880db00ef05ac2438b8e804f2d94004805706fe05bc67381570262001460883c90d1603440b5842f004e00ac1959093091e09dc14188f51485009e0b5837f02de426430c8859004e000a037c1570011015e0028c110012055c61280db00922e3c671841b00ab28c420c404982d60022019c37506da338c21a8cdc801300247038c51001200cc612804919ce05e45c78b6b000a)))) (q (q (ReplayFast.packedGroup 6 0x429a03bc333080201da032c2590a8d014e0048a1a808710e416840418c721ad426a9146807f1ad483c403d8c461772019c009006500c600489ff140226e43d489a48027287c004c90d0062004c00489768063004c4ba8013016e25e40188013095601741f883430bfa11ec4b689710c2a0b7c12091b512de135c709897f1b8a25ca018c985002717f40098031121a031c1698675069a29c430e9157019e2bc403f8d2e8063004c01e80310bfa010405b89db060a010c6fb87f1001e124c01f89e280870d448ab8a6e808311ec8ab8aac807b004c0df847b136900c600984ab13b9004e70a84ab00ba11ec2fe84b10d721abc05b8031007a29dc0098040807b16c405b89b901ca27f2018c6171a5e11ec2fe84b10d721abc01884950d7200f44cb838f138100f625c849507e216c40728233131200f407a80dc807b1abc2a689bf1bca1fb43f4808901a100c630b8d2f08f617f41b3899b138a02a450e402d98361cac0294013807a004a004d1570c2e037c0048043121a00b4131803108f634bc0328363014102ae28e80e8814303544be406594be2b3c38a8b1a805b098c01883f70cd2106c30e904d08f634bc2a6802d01420cdc5788acf163a125430a8d7f04820192050c41b04c6156c30e90ad0a9a0d9401683370142031c03f8a4a8143106c05b84ab08ae125430a8d7f079a1db43b4878106b60e142b88245119e2902032d0b90ed1011e1738e88808712c40238e1b0bfa002420d890d0a9a2a0c0168a71066e12c402380df08ae002401881510bfa29ac24a8a2d00860fdc25a86290b6609143a0876d0eea25248758404808f17f40048047121a29fa023c5fd001200c44868362808717f42588009121a00fc5424031816e00c42fe8041121a29da020c0b708f638543578a5716121c5455e4031802600c401ec2d30c3a14a405b8d2f1b5a1abc52b86b901522c32018c61d016e17f40508dac8027187405b84b11b5a05443578abc8013037c05b80090bfa004c01884b102a226e2018c61d083600c42588dad02a200b419b89b507ee189425e84950c2a38cc3b48d7e8063455c23d8a69144216d48b382450fd9004e2fe800901be0c140098031101600f2018c61d1b5a42b42588625097a0c1434c87e91a3a1a3c20d866d00620d441cd81ed22ae00b42ad80e707ba28f42e788ba806328948ab804314dd004e05b89db01be17f405b880b0026455c53a400988f6002406f8625097a00c402091670d3237944df854f09dd01062fe87ed0f2a185c51084b11a5e00fc5348f6701c500c600480df0c4a12f433683050d321fa468e80310b6212c42fe803f00ca011c6f6894903da28ac1ee80411445011e02385b5132d01964be80ab14f9011e1828625097a1a643f48d1d1b4e0fdc2bb86670fd61fb43ca80650f8e032c16d80f90bce0e240a0824b049a00f43b987f10d9e0c7c02387290dc203ec468873106c21b143a886ff02063764286901a81f70e241fb8047113628ac1b086c522e21b7c37f8039020606a40998dd881f3094c8a08a2a819715e416a406585de25b201ec625097a1a643f48d1d1b4e1fac3b9876b06b615e42b88f6d120d00c630b80f9002602dc2fe8a748027189425e83050d321fb43ca80b711a217f4513400981be189425e8667016e004c0048241060a178434c87e91a3a0d444be826107ee276a004c0df01f612c42d8801308f600fc3468105006213ec55683f706aa16c42da90e3084a1fb41a486e1007a26fc0048d05145d00f630984bd15b2032c80d803d146500c606f80fb07ee11ec258803f020a098c31284bd1c661e7c01885b50ac900c606f84bd0c4a0fdc03280471c661e7c333803120fa1f243f5856b07120e2c5e9814304c104164be80dd158d01963b887731b4e1fac3de85710061004e31284bd0d1e106c05b84ab08ae0fbc30a880b0b6212c407d849500261e5c719818b0ed235fc764833704ca254c1d58ddf2136138403281df0cba331a07dc4b10b6202dc23d803f0d1a28d455b8ab901eb4244071c009137d037e255861713ba17f448680e301ea037c07cc6b91b59037e07c85b101bd03e625580b708f6202c55f8ab5146e2b0487188850fd903d605b84ab160e0d8c58840e3921a17f425589dd0b5a455c06f847b01ea2b142a680e281eb12ac4ee80b710162ad451b8ac10182438a06fc4ab14f612c423d80de81c7185420d84ab016e2bd433582411016296c58a851f0c521b7458b85a101c500b605b86430059038e2558a5b04661e542a680e30ba903a6316804b8c263dfa023c04b008e10b2046c281011a0c5c18d8c9681bf299451480e514f102de6e184a90b06037c01f80f5016e26cc4e9804312e502de255805d01be02dc2c180e905fa03d425f8d950fd234741ee89811382416c4cb40f5895603e402e40b78956017406f80b70b0612a401f80f5060a03e650e83dd13ad03d6255805d01db26cc075c3dd138102de18086170d5e18bc25480b681d3185c87240b9817226b2073ca5f149a1d5c52340e38b662c5206fc5cf072e12a430b85b11a5e0ec40b2827881af40744d5400985f6037c06b84ab0b6a185c00480e303de3db483482fd130d038e4ce8fc305fa2622004c2330b4206fc07a83c30f761edc312878f1a1e26dc2fa91851b8a12fc00440df85f6035c11985a1060a0bf44c480f51e96) (q (ReplayFast.packedGroup 6 0x26d418283210fb6276c09e83f9115e040c3d489a0801f0174347802101f6027400780271b8a04ac3eb8d35232226e41cf89b2801f1a3c7d2800f0061008602e8021060a02ec8b789b2817712fc6f289bf0a9e03aa010cdb3227602ec3068eeb09361f5c69a8021136643844cf88af13160d444b9402187f213646918021027a26fc2f98eb5135622bc4ca40bb93c21a744e340a58d963bac4da898d060a21ea04ec09d13b616444fd8db71dd5027625c811f06421fa48e7408d823e0b2a02dc09113dd00fe2b885b90d2634541a540378cde40ac35988870b56148c062401b92ea00dc00d89770032261409984990c1a08c434087d70f02142c4b987e10d9a1f743b5897d0a3a0fdc3ff87fb0cca03cc02e87bd096a37c47648d7f164a018c1c4838b031e0dcc09e803f12da3de44b7805b1d6625c202dc97d0a3a199400c89850266006c4bb83f70932183411886810fae1fec3ff87810a1625cc079805d0fba1dac7648b25096a1f8436680630f7a0e241c58df1031e35fc1b9803f12da3de44b785710af234d41cd832306323bc44c0403f81b203c413180f7022e1bcc37c908d0d82376c4b78199039606cc3f940378032261409984990c1a006c4bb85af0aaa18644c0859f00c246dc46e87dd12e61dac079805d096a37c47648d7f031603c419b80e121023e3c00288350cb6029411d86a10119006e00d859f046215544c0401b8032261400d803f00b9006e4ba8019130a04cc24b867f0fba18e4332860d07e223f44b98dbd09be3fac00d896f006e01a44bf40379cca01b41238970803700648508984803300dc00c897322de25e402d8343226225fc04e897d23ee006c261409d806e00644b9916f12f2016c1a1913112fe16e431185af12ea482c077897080b700dc00c897322de25e402d854d12fe188c71e897480b700dc118897d0c16228402d87d70b72343c4bf91931b8a25ba00cc037003201747b28979073e12644ba405b806e3e04313801b12dd006634780190aba25e201bc97700b600dc4bc405b8d1e0064253805d013a25b413e8971017612cc2b48aeb00b604f4714897c81771a3c00c805d013a25b413e8971060a129c1c889771a36374c09e87e90d9625d408784d10b5e0ab44c0409d8d1e006402e897710f225c48e189730b7a1a3c01b897900320174312801f1302167c4ba860d1f02465c86d84b3013a25c201bd0df12e9006e00d897f0c4600dc4bc813112e225d4718916512e6017423380bb02733ab4759815b0a2504c62dc8623241625d201bc68f00323d9402e401b8262006c4bc8671115e0fe4266887f04aa092405b803704b213da00dc131003e26042cf819b12e6006c4ba41318d1e017400c8979064215744b8861f12e500664c2801912de130c098896d12ea203c4b8823f0c1e189c24d8ee307da3922098c985003225bc6a0897114a61ea200cc4ed130a04e40718981000a006425984bf097a25cc4bb8397042d00664ba860d0262126c00c83050c4625c4048897e8273261409d912d096604e209dc98512ee12f409cc54f12fe37943f486cb1dd625d2099c979027204cc1918980826704e409983dd12e613748504139827644b409c413b89b604e64b78137026625c44bb8975093624ba09bc153026b18bc2e68e831d660c3c26e81228267173419f411591b60b3408a41318bf245ea03cc671050a01e2097cfeb024504ae33e867f0bb638d2094c5850d3e1a841d28169029e01647368f9100de05a47c881290fce3e6c114412982d23e447cd828880f7196c3f7407380f601cc23582c4824f1264747402b9a421f7c3ee87d70e521cbc69a802b20b5049626e8ad32301048e44380ec823f369c365833a81ff26b402989e313e202e454c40ed97ba01748ad84b301da03fc25380ed20ca2f7402e811f1eee196c0308603024603744e489c70cca115c31683ef0c1a126c8bd8cc519da2db43eb828f0db5048e0768bdd02430f7402e411f81da456c2598bdd00ba03fe07f83dd01b903fe1ee89c7139625cc306917b0fae1e0468a80f58ae23642076d15b096626b402989d313c603b44fe820d130103b60298bdd00ba278c24d8f7713e224bc07681c31c91022e0c08185011603fa037c60704be0cd401740598cde0c3412b87cd03ee3ab475982b900de053c0a581c1005e01642be8647065a0eaa02cceb305721f3408e901d1dda0c3412b81d902a6056c0b081f700de3ab4850866f1fa2047c0908fa7046e03d43528059151e2f3c5e6831503fd0486759866f0f9a42840a582570b9a2d1c680864d10e9047e3288444823b18bc35a8dae8213358c75840bf87721f7c6fa86e1083637144df901b0a761f3c8398fe90e46237a042c5a70c1a081c05f852f010a3fb419c8736805707bc2d3820304d1009601580250212096a08cc54900b9045e06c8afb218104563038403205e3532089c87d04a2064c649411183ea43a40d2821f0b1d000e33883790005043e306876e813f199473440098012027a026c0090099041600491de820700244a240fb80120ba207cc00902a903d60048a4281d3002457f40e78012211a072c0091085038e00486be81bf00244f940dd8012275206ac009135d034600489fe819f00244f240cb8012270a063c009142d02de00482fe815300244cc40a18012260a044c009142101fe1278e9320ae) (ReplayFast.packedGroup 6 0x13c06884a722da009c029805d00bf0f74005404f80ba11cc20d802700a6033c07d8457009e03541ee800b00be0284054806b0f1637dc4a48eed019501ae013805307ba002c05082330b42017c05487bd164a15c409e90bb01962524121874080bf0fdc334802700a6028411980ab019a02241e280ca809f009c02980610f9a0c440148059007b009c02980a1046602dc64c8d011bf2196c2ac4029862218bc337861b058e111c46a86910d61009e013801f006d009e81584df0016161c065802701a2007c2aa808906460354123866900ba033c2a783f11c2618443e180c6804f161c359801f00ba033c06980df08ae032c3e680a101aa153c4a4902b00be031c39f84b3064a002a00bc1f503f2000a005c00b0052275a005c0dd004e017401e89c722f61f5c687800b08be005c2bf4029938e00f42e88029004e017403589c900c2115c02c804f05ee39f44e584e3096a3382027c9c707de013c4b9406b805201ac26d806c80d7271c4e583f112e600a401e85d100b23bb4027c99f01ba009c02e803d138e45ec3ee849b13161a1c15e8919013e273c2a689d0807b00a4013805d01ba274c01e89c70936003c01089d70fae034c44386b320561e044e580050966345417183850b56013a01ec9d3138e009c02e803d13ae117c06e85550a9e273c8c689d0807b009c01488870d6640ac00284e305c6041a014c0dd004e01744e38eeb0fba1dcc3b5849b0c1a00a44eb866f007a262c30d806b051a0c4485080230966274404689c91d9218a40b8408d8cde0c4400890a080d703744e3860d00d626ca01ec0dd138e183401489d7136600f4035c99f214625ca01ec9c701ba183419189d3007a274401fd1dd003500f62a689cf0e2a25ca018c7cd038e4124157402993660c1406e802700ba271c0058eeb1392117c3eb86251f45009e06e8027133e00a44d9803d13ae00c4870403d804e267c01489b3048e037435a8bdd229235544e48dd50c5a3d6c25989cb0ace271a014c9c7004e267c06e801f13a618348db87d71a1e41fc08e89d6804f037400f89d30b3e009c01489d72266024475980a7138e003c3068f8102a6165a018c60d138d00a61868bdc804f009c18489d6804f007c4e980dd13660fec4b940179a1e34d46f2919113a202444d9400f8016003c7b28017004e00a44d08307138e00fc8c340298016003c7b28017004e1264093839f0fae267c3c08d0f115a0c1c03586271b1226cc4c58571232a29b2013c9a513b6272c306802912f1005e005800f1eca009c00b89a50062276c3f4860d0d96438433d89b90b3603ba00bc0270016003c00b803d13422f5401fc01f0033278c0608018807b188c28f868f0cce183424c83f1024e1f7c3ee87d71bea1f1c3c08d0f047a36cc1808fa50b9e07dc17a813d08fa0e144a34027a262002a00bc00f1356278418386270c1a436c8708a15074226fa007c00f004e002c0cd828d002e285401e8ead1d6600fc06b403d8b6a003c013800b03360ee40468305029225fa00bc01f0015003e007803d002e274429b89e0802f00f4007828d013a153400b409d873e028c24c834a811b26fc0cd89b2804f002c00786670a3e188c013808d136a18341f881270fbe1f743eb8df50f8e343c11e8db30602173c269864115ce3784056834906ae14fc0dc8175056102360058eb3203a3ab401fc15b08ce144a01ec00f007a0e7c29c800b138e027409387df0fae1e04759813d14da007c4e98881003100f600780270b72188c24c89b50032169c01e89c7098a3e043078a97131900f60078027093226d41e2803c804f16e418281490031005e007800b004e005c4ef808d017d005e013830523ee005a013c03d007e26ca00bc00b002e066c01e802713c1005e45087df0dc2182c2d1800f051a002c4e389d1007e12644d982d9028204fc0e38d05124214b419c8017095a2d1464480b70c36093c0ee82c7214d009e00781270fae343c1828db30016066c00c83fb004d02fe4e7819b1419027604e80a3873e12644da81fb003102764d989c713a2023631186c8807f003c0058091003e44cc053803f1142168c30587df1f021e5426289d313a23d9c00c403f93be38c44e7403d801600f44de801f203a00640518a0e807b002c14688a10c1600f405f801f138100f6005819b11421f5c6878257007a0c0423381391c1500f6053800b1b66362c013c01f1429003e01e800f0b22009c259800b011a00fc4fc408d807a276c306800f0b22002c00f854d13fa27ec31190da807f47dc4fd85510aa60a641db403d9eca002a013c00b1eca002c4ed85910c1a17fc01f400f851a002c007802713b6183401e803f803e27f201ec5b50b3e00f47c040278492002a007c00b09663acc80e815b076d002e347805d001e19cc01380fb00421f5c687803f051a023404e80a5096607dc7598ead203a056c446805d01c6002c4fe40a59bca177204ec05d001e009c07d80210fae1e0401f84b919421e6a046c28d0cee37941a585dd1c7a0244053403f80ba009c07d80210fae343c3c0800f013a006405284b9011a37948c9834b007e26b405dc60d1b21029647689a51f1227f204ec0210fae343c04e854f0061027601087d71a1e12e46f291930a9e26aa018c9fb17aa2692013ca55001d008677587b512e9003e02e800f0fd2347436580a51dd6))) (q (q (ReplayFast.packedGroup 6 0x1401c8027006a002400980671eca037c40580ce807300d40098059018e02c40184035819600240a98eb3006d00260098009003e03a401b8059018e37943f48d1d1b4e1fb439486e10b72028402e80d101ce039401a80cb060a07bc17783511e9a1efc05485e9047a09341258141058e03ec0e2800b071a11dc2b5836122e21b7c38d8fed007208140d381d3035a046c0454035808603bc0514009809a004c2da802701a200dc0508035060a012406580090122029c7598695019e04f405a4035814200d406880130096002c0609186809b00d4068838700160284024804b806e004c6e280c7018236ca024c03700260c14065809101de031c2d780891ece42443dd87b701521eac6878604806b004c06880df004e01248b5800b019e012c02e803506920e34467404b8142004c06880df0092007c871916911021fb2024c0df01a2004c07d801f21c61fb43ca88d1014100de06a8037015a022428e807b019e184402580df07de004c18386270cce010c02687eb0ee61f1c00f805d08ae12f4214829500b2031c2dd80488097033c03d80370ce60354025861b04a2010c02687e91b4e02bc02e8633114a064c068806d1c26002a057c07b003d012e06780ad011200dc06a80a900960fb41f88e4901a1012e00986270cce012c01840ad80d601ee0508013106e0352026c013060e3da43d385bd001601ec1cb80e9004e004c18387a71b6601340049131018d00de06a8013060e189c01b8d8b0fda1e544688030806f004c06a80cb00b2031c2dc911f0061006e2e8801a8033174400c4029806e00a2055c1130051028e1858028812b17440824093864600a2047c8d300510236085802881171ddc014401f803e00a203dc897005101c6139802880db2234014406b8aaa00a2033c5d101c501662a7802880a71acc01440438b5600a200ec5d11a01006e2e68eed00b20c3c09b811d00e21a3c014801300ba048c0468031003a03bc02887dd0fae16bc3978781003604f40218b2513da0e4c4c74043932227e415e8042803718bc18785cd00da047400d802910aa01640918067006208cc04680ab077201c43398eb12362181c12f807b00a60a2460f8cab180e0f2c0e480db194a14e4104406781de07dc0b48e6d02fa0e948d8825f073201ac033802e80e304dc03880f301f501ee68085d31bf2022a038c11d061e01b427180591fd6173407640698c1e432a033c3cb06ba024a00dd0250b9a2f7431780290d521ab400d812900ba0f74024c0ef0015006e0a9862f0d5a01245ee868f00524074009808d09c603ec00d8ccf015601441198c0d19360a4468081e7197101267c8862f0ce6186c43e81b11aa2398c43b818d0b0a163404a86a90d5a00bc024832d00f60ed40af8e7b022900d624a80348047186c01140258c82009202ac2f700cd014e187808e809f18cc034404b8a3a012a021c23f00e100a64f18053015e126c01087d71a6a1f7441d883f009e0b4c3068665008602e44d68e5f02da091c0f881f30052285473283f107ea0fcc829402980aa00a42e68043011a014c057849b00421f5c69a89ad009e0b4c05c816d0ada397c09e80ad001623f48af89fc811b3fac07640438052015402980af093600843eb878121e60c444fe8feb07e20714005402980aa014c057849b00421f743b9804f05a627c407f83ef08ae42f43e683110052265c1208b5f142a341415783490202109a014d0a10f9a19bc22380430051015602980af093600843eb8d351a1e013c2768a1d001e01548c8404f809e04f404680a3026a2702051c9c1011a013c09e80531d663ac46e4830f0b9a27f411e84b30ace26b4091862d1f8a27c2046c053015e126c306867d0fba1f5c05f80af09da023405140bf9ba2014c057849b0c1a19f43eb87dd01471dcc05f8a1c809f028c6e88053015e126c4e086b70fba1f5c3b980bf143a18bc18785cd21d2013a05fc0530c1a003c4f883ef017d028e4fe8053015e126c27689c10d6e1f5c3c08b25152227c40518fc5011902fe687862500a6374c06491931bca0c0411e89ad06a62852057c05d017e1ad4057907913e102be05780bf023a270435a841b0f9a03fa05fc0af00a6183450e800f1d1e27c43eb90df0c4a343c69a89fd1ac2128c005821d238642d42cd89c109de04f48829196815f014c3068493093227f47b2839113e202fc08e80af2386287418091330036189486840bf80a612644fe80bf0d6a09b205fc9c100a612644fe8f6513e2124c3068a1d0c4a13bc00d90d121ee42dc89940af82a60b02056c4df16ad02ae89481088147374408c409f86321f6204ec5cb1a05024e0e48228811b089450e406f80ba279c24d801280d70974037403d815e024a009c027002500c600d80a0804f00c45ee86b5023a0c442e6914d01960354013805300c2028403e818b1c0d00c601e80df00d6032c01880d50c72009c029808d001636f426f8feb00d2028406389490b6609143a0408d804e04840294031807a037c03580cb00ba009c02990a121e60c4426f80d100160e1c2db8031018e147c0678e130f0e15ec050406b8b9a009c1878fc5009f0164076403d809e0344050805d004e014c2538137019601ac30385fb007a035436883dd034e002c26e8111043100f602780d100ba033c22b8137004e014c20d80610f9a0c44014803c80d7) (ReplayFast.packedGroup 6 0x174001800913123c7c3eb87810c1e0f7400584dd09be26e44db849701ea1ef200bc003001200444c48f1f0fae343c00b899d20fe271435a8032802f004418489c5000600244c480311e3e02f43ef40098062000c0088009005226f400c8017046622843ef860b0a5615cc6c84029802200240018019136a18342a6803f137d00660088009003227140018023004f003c4db402380461f5c687801f00ba004425e8de500b226fa011c003003e01740088eeb1369006600b801f00a600a4039808c8013008c00182f7000a030c00480271a8219cc02a80450032276c4f4860d0c4a436c1808a5911d9006600182f7000a009c01180c3001200ac09389d90032438a015c5b50fae343c56d907f203a268a013c01f0045009602d89a280473bb417b800500ba35041288673002e186c01182e1004a03ec67284f91899009639584e480470bdc1288e4102ae196c4744017804a3504001802300ba009400b8eed0926186c17b80050042003c4f380950c66099c3eb8a0107e204f405587810d4e11e2012c02300ba005c0088003004a009c25389b9005636f400582b3006208344da402b8022009402e8493000600ac4df85c5025e1a8401089b50fae0fc43c081c5009e002a015c011004a000c4da860d007e014a013c0170046009402e84930022000c3e088af07da26e401087d70f020714774800a804b0044001800f1389008e00b80230022000c004800f138a1f340204023802e0bdc0048004802f12b425380170926098c008800300ba008c4db89b9023e1e640318021136a1f743eb860d0ed61e047648b230f7a0e2c08b402385ee001477684e51d02058c0ae88e90cba20a200bc011094e12b402e88611dda35e200ac0030cca28644fa810d13cd004600880308027000c30688d680230044001801300ba0b4c00b8fa507b61fa4011800f002a183488c90a30bca1d3c4d140238006279c19789b0802f0044001801300ba07bc00b800f109e212c4f38eeb0fbe1b84394802b00460c0488c81a1049a092c01281a7116202140134025858e093c30d8e890fe6046c00380fd00ce0232011c00300ba003c4f38eeb0fae1e043ee876b0fbe1ca4306806f115e280470983f10016008c19b841701e21fcc29a87f880470b1c012864100ae173c2d38395007a00bc0fc8227045628e410281a701363a243f981610731005e14680110006004c02e81ef05a600543068eeb09361f743b58773002e0c0418289f507de3b2422b802d096612ec41386710bee0d240158263004628643149063085500ae008800300260b4c019899b00ce00ac0d58026805b000c02e860d13ea0c0404f8a39034e2fcc019837d00ce009e0358a12802f000c009805d0022005477587dd0ee61dac24d860d051a07bc2d39119034246ec2f485e5027a005c4fa8ec908ae43ac008801300ba12cc8278826802f004c02e80030022005488c85e50b4e126c30683fb099e39dc25e805913dd005600189e713b20c1425e84368023005c00a801300ba009c0168011134100b6001807d0606091c27f8144802318bc337824f058e0c448508081056200444f081b906262762013c003012601ac4d091e113bd005e00b80030026017477587d71a6a1e0430690a3002a186c131866f03de0b4c01a80271bae080431784b306020b5c11e85e50c1224b401684571346431c6de91aa805b000c77587e10d9a1f743b9876b09361834209850320c6062c6dd802d134500d601a8017002600540f7800300ba3bac3ee876b0fbe1ca424d860d012608cc4589087034e1fcc04d80f102f6105c19b83aa806b000c009805d1dd61f7c394860d214600540f78005004e011c029402780a6014402f401780061834851801505a60fb42f483f107de1f0488c89a51346020c1808f76802b004c00a898d05a6017401980b700a6000c30690a3130e18ec77587dd0ed61f7c394849b03de169c119908707ba026c005831121423fac87484b3131e264487e8df11cfe3b2200ac2d30006004c02e803303de169c3078d210056090416e81ab21461f743eb813d1a6a416c180801500a60f74005809d1fd604942598017004e27e42a687850005009e0018d210fbe1f5c3c087951b82345200bc00313b2276c4ef812d0a9a18a44f0401586020b4c041812300a2014a009c01f00262f7418086b505a6000c11987cd00660f6c020861b0e96018418e82bb0829004e0f78003002e007c11983fb1432004c4f380c30c1a3b5400090a30fbe26c4394819b1a0a421c256807506b2026c00a4013803e002c2db8003003e0fec0094017803e000c2678539012e004e00180bb13cd0026001800f0185000e01a82d3004e02dc01a8009006e004c45780a100063c6c5f98d3d037e01aa001c009002600d41828017094e000a00bc035014207bc01b86350012033c33884f307fe04f40a682db20ea06bc3a081a701121b842d2885c8007002401b86350ce213cc1ff8017049e0b1c457802700720124143907520ae01dc00180b30569012633884f307fe005c200824f115e09fc0c08f7d056a019410f80770132000a01cc03501420024009809b0e4a01c2013c035001219c401b86350026009c05488af058e093c27980791d120ad41ff8d69034e01940a68003060201dc03f80c70442087c10d8db30b3202643f6859b01361ca413580a0804f)) (q (ReplayFast.packedGroup 3 0xc000801f00ba03e401087d71a1e001400480130022003c43091931bca002c0118d170149002e01289b6800f0014004800d14010016000800900a600cc0008053116d0006005801b0032000406180668003000c004800b003600644cd860f1e3e1f74397801713623bbc11f800500620df41198a13000218642a6801d002a079c003401780320024005801b004e280400680031336183c2a68097002d009e86e800a803316d400180090026005e6c880308017000c2cf800900222624307801700ba002c4e285b50076009a005c00900222624001862f0b9a00644ce803100d2002c0d14019a14200c4005c011002e) (ReplayFast.packedGroup 2 0x80110016000c0028023136d001600380050002007c0a98671094e139c043806c8007002c00380050012004c0008003003e017400889c513ce01bc4fa8eeb0fba1dac6bf833702a6010c0e680e109cd002e0018001000a003c00889c5000e07dc04740078002002c03580068017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25609 : (runProg 6 (evenMask 217) (s25609,get4 s25609 0) p25609).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h40 h64 h78 h79 h86 h87 h96 h102 h104 h106 h116 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u38 := (R u102 Z1924 102)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s25609 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4052 u15 15) u79 79) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1097 u30 30),(R (R Z5035 u15 15) u79 79),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2128 121),(R Z7201 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2941 121)⟩,⟨⟨Z175,(R Z4187 u86 86),Z175,Z175⟩,⟨Z1335,Z5410,Z1335,Z1335⟩,⟨Z2322,(R Z7563 u64 64),Z2322,Z2322⟩,(R Z3183 u30 30)⟩,⟨⟨Z493,(R Z4553 u106 106),Z493,Z493⟩,⟨Z1553,Z5817,Z1553,Z1553⟩,(R u40 Z2472 40),Z3425⟩,⟨⟨(R u78 Z700 78),(R (R (R Z4917 u15 15) u79 79) u86 86),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u116 (R u68 Z1860 68) 116),Z6734,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,(R u117 Z2739 117),Z3733⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4086 u15 15) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1173 87),(R Z5074 u86 86),(R u87 Z1173 87),(R u87 Z1173 87)⟩,⟨Z2198,(R Z7342 u64 64),Z2198,Z2198⟩,Z2999⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z4310,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1376,Z5534,Z1376,Z1376⟩,⟨(R u102 Z2376 102),Z7656,(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3247⟩,⟨⟨(R u4 Z561 4),Z4598,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z6028 u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u121 (R u117 Z2538 117) 121),Z3505⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4956 u15 15) u79 79) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1957 102),(R Z6931 u64 64),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u53 Z2757 53),Z3776⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4108 u15 15) u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u57 Z1242 57),(R Z5147 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2230,(R Z7434 u30 30),Z2230,Z2230⟩,(R u121 Z3041 121)⟩,⟨⟨(R u40 (R u4 Z347 4) 40),Z4364,(R u40 (R u4 Z347 4) 40),(R u40 (R u4 Z347 4) 40)⟩,⟨(R u32 Z1399 32),Z5568,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2412,(R Z7704 u64 64),Z2412,Z2412⟩,Z3317⟩,⟨⟨Z619,Z4645,Z619,Z619⟩,⟨(R Z1738 u38 38),(R Z6398 u64 64),(R Z1738 u38 38),(R Z1738 u38 38)⟩,(R u116 Z2645 116),Z3594⟩,⟨⟨(R u87 Z954 87),(R (R Z4975 u15 15) u79 79),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1995,(R Z7033 u64 64),Z1995,Z1995⟩,(R u117 Z2835 117),Z3832⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4149 u86 86) u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1282,(R Z5192 u86 86),Z1282,Z1282⟩,⟨(R Z2267 u60 60),(R Z7482 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u124 Z3101 124)⟩,⟨⟨(R u65 Z421 65),(R Z4513 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1474,Z5745,Z1474,Z1474⟩,⟨Z2448,(R Z7760 u30 30),Z2448,Z2448⟩,Z3373⟩,⟨⟨(R u78 Z684 78),Z4694,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1813,(R Z6560 u30 30),Z1813,Z1813⟩,(R u124 (R u116 Z2710 116) 124),Z3690⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u40 Z2047 40),Z7109,(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u57 Z2920 57),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4060 u15 15) u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1102 u30 30),(R (R Z5040 u15 15) u79 79),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2149,(R Z7237 u64 64),Z2149,Z2149⟩,(R u121 Z2945 121)⟩,⟨⟨(R u1 Z182 1),Z4270,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1339,Z5427,Z1339,Z1339⟩,⟨Z2342,(R Z7593 u30 30),Z2342,Z2342⟩,Z3207⟩,⟨⟨Z535,(R Z4565 u106 106),Z535,Z535⟩,⟨Z1566,Z5827,Z1566,Z1566⟩,Z2487,Z3441⟩,⟨⟨(R u78 Z704 78),(R (R Z4938 u15 15) u79 79),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u53 Z1888 53),(R Z6792 u64 64),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u117 Z2743 117),Z3739⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4090 u15 15) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1181 87),(R Z5081 u86 86),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2212,(R Z7382 u64 64),Z2212,Z2212⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z303 u15 15),(R Z4329 u106 106),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1381,Z5541,Z1381,Z1381⟩,⟨(R u78 Z2384 78),(R Z7672 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3259⟩,⟨⟨(R u68 Z574 68),Z4614,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1689 65),(R Z6166 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2560,Z3531⟩,⟨⟨Z877,(R (R Z4960 u15 15) u79 79),Z877,Z877⟩,⟨(R u102 Z1969 102),(R Z6970 u64 64),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u117 Z2781 117),Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4116 u15 15) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u57 Z1250 57),(R (R Z5155 u86 86) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2236,(R Z7444 u30 30),Z2236,Z2236⟩,(R u124 (R u116 Z3086 116) 124)⟩,⟨⟨(R u68 Z365 68),Z4380,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u124 Z1429 124),Z5575,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2423 u15 15),(R Z7729 u64 64),(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3325⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4652,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1765,(R Z6454 u30 30),Z1765,Z1765⟩,Z2665,Z3614⟩,⟨⟨Z967,(R (R Z5003 u15 15) u79 79),Z967,Z967⟩,⟨Z2020,(R Z7052 u64 64),Z2020,Z2020⟩,(R u117 (R u87 Z2845 87) 117),Z3839⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4158 u86 86),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1310 u30 30),Z5336,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u124 Z2276 124),(R Z7502 u30 30),(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u65 Z428 65),Z4522,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1479,(R Z5757 u106 106),Z1479,Z1479⟩,⟨(R Z2452 u79 79),(R (R Z7767 u30 30) u64 64),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3382⟩,⟨⟨(R u78 Z688 78),Z4720,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1817,(R Z6628 u64 64),Z1817,Z1817⟩,(R u53 Z2723 53),Z3707⟩,⟨⟨(R u116 (R u68 Z1015 68) 116),(R (R Z5021 u15 15) u79 79),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨(R u40 Z2055 40),(R Z7129 u30 30),(R u40 Z2055 40),(R u40 Z2055 40)⟩,(R u57 Z2928 57),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4066 u15 15) u79 79),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u87 Z1160 87),(R (R Z5045 u15 15) u79 79),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2158,(R (R Z7256 u30 30) u64 64),Z2158,Z2158⟩,(R u57 Z2954 57)⟩,⟨⟨(R u65 Z212 65),(R Z4276 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1347,Z5463,Z1347,Z1347⟩,⟨Z2347,Z7638,Z2347,Z2347⟩,Z3230⟩,⟨⟨(R Z544 u79 79),(R Z4584 u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u87 Z1597 87),Z5842,(R u87 Z1597 87),(R u87 Z1597 87)⟩,(R Z2501 u104 104),Z3469⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4944 u15 15) u79 79),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6852,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,(R u117 Z2748 117),Z3750⟩⟩,⟨⟨⟨Z35,(R (R Z4098 u15 15) u79 79),Z35,Z35⟩,⟨(R u32 Z1196 32),(R Z5101 u86 86),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2217,(R Z7410 u64 64),Z2217,Z2217⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R Z329 u79 79),Z4342,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1389,Z5555,Z1389,Z1389⟩,⟨(R u102 (R u78 Z2394 78) 102),(R Z7684 u64 64),(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩,Z3292⟩,⟨⟨(R u68 Z583 68),Z4622,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1700 65),(R Z6290 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u116 Z2599 116),Z3568⟩,⟨⟨(R Z911 u86 86),(R (R Z4965 u15 15) u79 79),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z7000 u30 30) u64 64),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,(R u117 (R u102 Z2787 102) 117),Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4120 u15 15) u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 Z1268 121),(R Z5164 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2240,(R (R Z7452 u30 30) u64 64),Z2240,Z2240⟩,(R u124 Z3091 124)⟩,⟨⟨(R u68 Z377 68),Z4390,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1441 u96 96),(R Z5713 u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2430,(R (R Z7740 u30 30) u64 64),Z2430,Z2430⟩,Z3341⟩,⟨⟨(R u78 Z634 78),Z4672,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1788,(R Z6492 u64 64),Z1788,Z1788⟩,(R u124 (R u116 Z2700 116) 124),Z3632⟩,⟨⟨(R u4 Z978 4),(R (R Z5007 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2025 u104 104),(R Z7081 u64 64),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z2859,Z3861⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4165 u86 86),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1317,(R Z5381 u106 106),Z1317,Z1317⟩,⟨(R Z2290 u106 106),(R Z7511 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z440,Z4529,Z440,Z440⟩,⟨Z1497,(R Z5785 u106 106),Z1497,Z1497⟩,⟨(R u40 Z2456 40),Z7824,(R u40 Z2456 40),(R u40 Z2456 40)⟩,Z3390⟩,⟨⟨(R u78 Z692 78),(R (R (R Z4907 u15 15) u79 79) u86 86),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u4 Z1827 4),(R Z6686 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2728 53),Z3718⟩,⟨⟨(R u53 Z1041 53),(R (R Z5025 u15 15) u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u57 Z2089 57),(R (R Z7136 u30 30) u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2932 121),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4080 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1165 87),(R (R Z5050 u15 15) u79 79),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2162,(R Z7289 u64 64),Z2162,Z2162⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨Z225,Z4294,Z225,Z225⟩,⟨Z1366,Z5487,Z1366,Z1366⟩,⟨Z2354,(R Z7647 u30 30),Z2354,Z2354⟩,(R Z3234 u64 64)⟩,⟨⟨(R u4 Z554 4),Z4590,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1614 32),Z5852,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R Z2505 u104 104),Z3475⟩,⟨⟨Z811,(R (R Z4950 u15 15) u79 79),Z811,Z811⟩,⟨(R u117 Z1913 117),(R Z6900 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2752 117),Z3759⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4104 u15 15) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u87 Z1218 87),(R Z5111 u86 86),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2222,Z7429,Z2222,Z2222⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z340 4),Z4352,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1393,Z5562,Z1393,Z1393⟩,⟨Z2404,(R Z7693 u30 30),Z2404,Z2404⟩,(R u124 Z3301 124)⟩,⟨⟨(R u68 Z590 68),Z4630,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1720,Z6340,Z1720,Z1720⟩,Z2613,Z3585⟩,⟨⟨Z917,(R (R Z4971 u15 15) u79 79),Z917,Z917⟩,⟨Z1977,(R Z7021 u64 64),Z1977,Z1977⟩,(R u53 Z2817 53),Z3827⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4133 u86 86),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u121 Z1276 121),(R Z5176 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2247,(R Z7467 u64 64),Z2247,Z2247⟩,(R u124 (R u116 Z3095 116) 124)⟩,⟨⟨(R u1 Z392 1),Z4402,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1470 u30 30),Z5726,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2438,(R (R Z7747 u30 30) u64 64),Z2438,Z2438⟩,Z3355⟩,⟨⟨(R u78 Z680 78),Z4686,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1797,(R Z6538 u30 30),Z1797,Z1797⟩,(R u116 Z2705 116),Z3642⟩,⟨⟨(R u68 Z999 68),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2029,Z7091,Z2029,Z2029⟩,(R Z2909 u104 104),Z3874⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4174 u86 86),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1325,Z5399,Z1325,Z1325⟩,⟨Z2318,(R Z7538 u64 64),Z2318,Z2318⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z462 u14 14),Z4540,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1533,Z5800,Z1533,Z1533⟩,⟨(R u40 Z2463 40),Z7843,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3417⟩,⟨⟨(R u78 Z696 78),(R (R (R Z4913 u15 15) u79 79) u86 86),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u68 Z1848 68),(R Z6708 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2735 53),Z3726⟩,⟨⟨(R u117 (R u87 Z1065 87) 117),(R (R Z5030 u15 15) u79 79),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u121 Z2121 121),(R Z7169 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2936 121),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4057 u15 15) u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1098 u30 30),(R (R Z5036 u15 15) u79 79),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2131 u106 106),(R Z7214 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z176 1),(R Z4188 u86 86),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1336,Z5411,Z1336,Z1336⟩,⟨Z2325,(R Z7565 u64 64),Z2325,Z2325⟩,Z3200⟩,⟨⟨(R Z514 u15 15),(R Z4556 u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 Z1554 32),Z5819,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R Z2477 u64 64),Z3427⟩,⟨⟨(R u78 Z701 78),(R (R (R Z4919 u15 15) u79 79) u86 86),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u116 (R u68 Z1864 68) 116),Z6740,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,(R u117 Z2740 117),Z3735⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4087 u15 15) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1177 87),(R Z5077 u86 86),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2207,(R Z7352 u64 64),Z2207,Z2207⟩,(R u57 Z3010 57)⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z4314,(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1377,Z5535,Z1377,Z1377⟩,⟨(R u78 Z2378 78),(R Z7666 u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3256⟩,⟨⟨(R u4 Z563 4),Z4600,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z6098 u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,(R u121 (R u117 Z2544 117) 121),Z3506⟩,⟨⟨(R u65 Z851 65),(R (R Z4957 u15 15) u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1959 102),Z6934,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u53 Z2758 53),Z3778⟩⟩,⟨⟨⟨Z88,(R (R Z4113 u15 15) u79 79),Z88,Z88⟩,⟨(R u57 Z1244 57),(R (R Z5149 u86 86) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2233,Z7439,Z2233,Z2233⟩,(R u124 (R u116 Z3083 116) 124)⟩,⟨⟨(R u40 (R u4 Z352 4) 40),Z4366,(R u40 (R u4 Z352 4) 40),(R u40 (R u4 Z352 4) 40)⟩,⟨(R Z1418 u60 60),Z5570,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2413,(R Z7711 u64 64),Z2413,Z2413⟩,Z3318⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4648,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u102 Z1744 102),(R Z6400 u64 64),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u116 Z2648 116),Z3595⟩,⟨⟨(R u87 Z956 87),(R (R Z4977 u15 15) u79 79),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z2014,(R Z7035 u64 64),Z2014,Z2014⟩,(R u117 (R u87 Z2836 87) 117),Z3833⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4152 u86 86) u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1288,Z5329,Z1288,Z1288⟩,⟨(R Z2268 u60 60),Z7483,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3105⟩,⟨⟨(R u65 Z422 65),(R Z4516 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1475,Z5746,Z1475,Z1475⟩,⟨(R Z2449 u79 79),(R (R Z7762 u30 30) u64 64),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3375⟩,⟨⟨(R u78 Z685 78),Z4702,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1814,(R (R Z6566 u30 30) u64 64),Z1814,Z1814⟩,(R u116 Z2715 116),Z3691⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u40 Z2050 40),(R Z7117 u64 64),(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u57 Z2921 57),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4062 u15 15) u79 79),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u87 Z1156 87),(R (R Z5041 u15 15) u79 79),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2151,(R Z7247 u64 64),Z2151,Z2151⟩,(R u57 Z2951 57)⟩,⟨⟨(R u1 Z186 1),Z4272,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1340,Z5429,Z1340,Z1340⟩,⟨Z2344,(R (R Z7596 u30 30) u64 64),Z2344,Z2344⟩,Z3208⟩,⟨⟨(R Z540 u79 79),(R Z4568 u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u87 Z1590 87),Z5831,(R u87 Z1590 87),(R u87 Z1590 87)⟩,Z2490,Z3443⟩,⟨⟨Z758,(R (R Z4941 u15 15) u79 79),Z758,Z758⟩,⟨(R u53 Z1891 53),(R Z6828 u64 64),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u117 Z2744 117),Z3741⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4092 u15 15) u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1182,(R Z5084 u86 86),Z1182,Z1182⟩,⟨Z2213,(R Z7394 u64 64),Z2213,Z2213⟩,(R u57 Z3014 57)⟩,⟨⟨(R u87 Z310 87),Z4336,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨Z1384,(R Z5545 u106 106),Z1384,Z1384⟩,⟨(R u102 Z2388 102),Z7678,(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3260⟩,⟨⟨(R u68 Z577 68),Z4616,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1692 65),(R Z6168 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2581 u52 52),Z3534⟩,⟨⟨Z882,(R (R Z4961 u15 15) u79 79),Z882,Z882⟩,⟨(R u102 Z1970 102),Z6979,(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u117 (R u102 Z2782 102) 117),Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4117 u15 15) u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u57 Z1253 57),(R (R Z5156 u86 86) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2237,(R Z7448 u30 30),Z2237,Z2237⟩,(R u124 Z3088 124)⟩,⟨⟨(R u68 Z366 68),(R Z4384 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u124 Z1430 124),Z5576,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R Z2425 u15 15),(R Z7731 u64 64),(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3331⟩,⟨⟨(R u78 Z631 78),Z4660,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1776,(R Z6489 u64 64),Z1776,Z1776⟩,(R u116 Z2693 116),Z3615⟩,⟨⟨Z970,(R (R Z5004 u15 15) u79 79),Z970,Z970⟩,⟨Z2021,(R Z7067 u64 64),Z2021,Z2021⟩,(R u117 Z2846 117),Z3840⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4160 u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1313 u30 30),Z5339,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u124 Z2278 124),Z7504,(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z430 65),Z4524,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1485,(R Z5768 u106 106),Z1485,Z1485⟩,⟨(R Z2453 u79 79),(R Z7781 u64 64),(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3384⟩,⟨⟨(R u78 Z689 78),Z4732,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1818,(R Z6652 u64 64),Z1818,Z1818⟩,(R u53 Z2724 53),Z3710⟩,⟨⟨(R u116 (R u68 Z1016 68) 116),(R (R Z5022 u15 15) u79 79),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨(R u40 (R Z2056 u38 38) 40),(R Z7132 u30 30),(R u40 (R Z2056 u38 38) 40),(R u40 (R Z2056 u38 38) 40)⟩,(R u57 Z2929 57),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4067 u15 15) u79 79),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u87 Z1161 87),(R (R Z5046 u15 15) u79 79),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2159,(R Z7264 u64 64),Z2159,Z2159⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z214 65),Z4277,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1349,(R Z5469 u106 106),Z1349,Z1349⟩,⟨Z2348,Z7639,Z2348,Z2348⟩,Z3231⟩,⟨⟨(R Z545 u79 79),(R Z4585 u106 106),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5845,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R Z2502 u104 104),Z3470⟩,⟨⟨(R u78 Z797 78),(R (R Z4945 u15 15) u79 79),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z6855 u64 64),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,(R u117 Z2749 117),Z3754⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4100 u15 15) u79 79),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u32 Z1197 32),(R Z5104 u86 86),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2219,(R Z7422 u64 64),Z2219,Z2219⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z334,Z4344,Z334,Z334⟩,⟨Z1390,Z5557,Z1390,Z1390⟩,⟨Z2401,(R Z7686 u64 64),Z2401,Z2401⟩,(R u124 Z3295 124)⟩,⟨⟨(R u68 Z586 68),Z4624,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1703 65),(R Z6292 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 Z2601 116),Z3570⟩,⟨⟨(R Z913 u86 86),(R (R Z4968 u15 15) u79 79),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R (R u102 Z1974 102) u104 104),Z7005,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,(R u53 Z2807 53),Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4125 u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1270 121),(R Z5165 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2241,Z7456,Z2241,Z2241⟩,(R u124 (R u116 Z3092 116) 124)⟩,⟨⟨(R Z384 u104 104),Z4394,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1447,Z5719,Z1447,Z1447⟩,⟨Z2432,(R Z7743 u30 30),Z2432,Z2432⟩,Z3351⟩,⟨⟨(R u78 Z635 78),Z4674,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1789,(R Z6494 u30 30),Z1789,Z1789⟩,(R u124 (R u116 Z2701 116) 124),Z3635⟩,⟨⟨(R u4 Z982 4),(R (R Z5008 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2026 u104 104),Z7083,(R Z2026 u104 104),(R Z2026 u104 104)⟩,(R u40 Z2875 40),Z3866⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4166 u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1319,Z5388,Z1319,Z1319⟩,⟨Z2295,Z7514,Z2295,Z2295⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z450,Z4530,Z450,Z450⟩,⟨Z1498,(R Z5788 u106 106),Z1498,Z1498⟩,⟨Z2458,Z7827,Z2458,Z2458⟩,Z3412⟩,⟨⟨(R u78 Z693 78),(R (R (R Z4910 u15 15) u79 79) u86 86),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u40 (R u4 Z1831 4) 40),(R Z6688 u64 64),(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,(R u53 Z2729 53),Z3719⟩,⟨⟨(R u53 Z1043 53),(R (R Z5027 u15 15) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u57 Z2091 57),Z7141,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z2933 121),(R (R Z3898 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4081 u15 15) u79 79) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1166 87),(R (R Z5052 u15 15) u79 79),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2189,(R Z7291 u64 64),Z2189,Z2189⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨Z228,Z4297,Z228,Z228⟩,⟨Z1370,Z5492,Z1370,Z1370⟩,⟨Z2360,(R Z7648 u30 30),Z2360,Z2360⟩,(R Z3235 u64 64)⟩,⟨⟨(R u4 Z555 4),Z4592,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1623 32),Z5859,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R Z2506 u104 104),Z3488⟩,⟨⟨(R u1 Z814 1),(R (R Z4951 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1914 117),Z6904,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2753,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4105 u15 15) u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z5114 u86 86),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2224,Z7430,Z2224,Z2224⟩,(R u121 Z3038 121)⟩,⟨⟨(R u40 (R u4 Z341 4) 40),Z4354,(R u40 (R u4 Z341 4) 40),(R u40 (R u4 Z341 4) 40)⟩,⟨Z1394,Z5564,Z1394,Z1394⟩,⟨Z2406,(R (R Z7696 u30 30) u64 64),Z2406,Z2406⟩,(R u124 Z3302 124)⟩,⟨⟨(R u68 Z592 68),Z4634,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1726,(R Z6346 u64 64),Z1726,Z1726⟩,(R Z2634 u52 52),Z3589⟩,⟨⟨(R Z938 u23 23),(R (R Z4972 u15 15) u79 79),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u40 Z1982 40),Z7028,(R u40 Z1982 40),(R u40 Z1982 40)⟩,(R u53 Z2818 53),Z3828⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4134 u86 86),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u121 Z1277 121),(R Z5177 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2249,(R Z7473 u64 64),Z2249,Z2249⟩,(R u124 (R u116 Z3096 116) 124)⟩,⟨⟨(R u1 Z398 1),Z4406,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1471 u30 30),Z5730,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2439,(R Z7751 u30 30),Z2439,Z2439⟩,Z3357⟩,⟨⟨(R u78 Z681 78),Z4689,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1802,(R Z6550 u30 30),Z1802,Z1802⟩,(R u124 (R u116 Z2706 116) 124),Z3647⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u40 Z2036 40),(R Z7094 u64 64),(R u40 Z2036 40),(R u40 Z2036 40)⟩,(R u57 Z2914 57),Z3875⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4182 u86 86),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1326,Z5402,Z1326,Z1326⟩,⟨Z2319,(R Z7545 u64 64),Z2319,Z2319⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z464,Z4548,Z464,Z464⟩,⟨(R u78 Z1536 78),Z5806,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u40 Z2465 40),(R Z7845 u64 64),(R u40 Z2465 40),(R u40 Z2465 40)⟩,Z3420⟩,⟨⟨(R u78 Z697 78),(R (R (R Z4914 u15 15) u79 79) u86 86),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u68 Z1853 68),Z6716,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2736 53),Z3727⟩,⟨⟨(R u117 Z1067 117),(R (R Z5031 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2123 121),(R Z7171 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2937 121),(R (R (R Z4049 u15 15) u79 79) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4058 u15 15) u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1100 u30 30),(R (R Z5037 u15 15) u79 79),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2145,Z7220,Z2145,Z2145⟩,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z180 1),Z4254,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1337,Z5414,Z1337,Z1337⟩,⟨Z2334,(R Z7577 u64 64),Z2334,Z2334⟩,Z3205⟩,⟨⟨(R Z515 u15 15),(R Z4560 u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1557 32),Z5821,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2481,Z3428⟩,⟨⟨(R u78 Z702 78),(R (R (R Z4920 u15 15) u79 79) u86 86),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1871,Z6781,Z1871,Z1871⟩,(R u117 Z2741 117),Z3737⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4088 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1178 87),(R (R Z5078 u86 86) u106 106),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2210,(R (R Z7361 u30 30) u64 64),Z2210,Z2210⟩,(R u57 Z3011 57)⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z4326,(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨Z1378,Z5538,Z1378,Z1378⟩,⟨(R u102 Z2382 102),Z7669,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3257⟩,⟨⟨(R u4 Z564 4),Z4604,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1659,(R Z6100 u64 64),Z1659,Z1659⟩,(R u121 (R u117 Z2550 117) 121),Z3527⟩,⟨⟨Z859,(R (R Z4958 u15 15) u79 79),Z859,Z859⟩,⟨(R u102 Z1967 102),(R Z6945 u64 64),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u53 Z2760 53),Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4114 u15 15) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u57 Z1245 57),(R (R Z5150 u86 86) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2234,Z7440,Z2234,Z2234⟩,(R u124 Z3084 124)⟩,⟨⟨(R u40 (R u4 Z353 4) 40),Z4368,(R u40 (R u4 Z353 4) 40),(R u40 (R u4 Z353 4) 40)⟩,⟨Z1423,Z5571,Z1423,Z1423⟩,⟨Z2415,Z7723,Z2415,Z2415⟩,Z3319⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4649,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u102 Z1750 102),Z6436,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u116 Z2649 116),Z3596⟩,⟨⟨Z958,(R (R Z4978 u15 15) u79 79),Z958,Z958⟩,⟨Z2016,Z7038,Z2016,Z2016⟩,(R u117 Z2843 117),Z3835⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4154 u86 86),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1291,Z5333,Z1291,Z1291⟩,⟨Z2273,(R Z7485 u64 64),Z2273,Z2273⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u65 Z424 65),Z4518,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1476,Z5748,Z1476,Z1476⟩,⟨(R Z2450 u79 79),(R Z7763 u30 30),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3376⟩,⟨⟨(R u78 Z686 78),Z4704,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1815,(R (R Z6568 u30 30) u64 64),Z1815,Z1815⟩,(R u53 Z2721 53),Z3692⟩,⟨⟨(R u116 (R u68 Z1012 68) 116),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R u40 (R Z2052 u38 38) 40),Z7119,(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,(R u57 Z2922 57),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4064 u15 15) u79 79),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z1157 87),(R (R Z5042 u15 15) u79 79),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2154,(R Z7253 u30 30),Z2154,Z2154⟩,(R u57 Z2952 57)⟩,⟨⟨(R u65 Z202 65),(R Z4273 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1341,Z5459,Z1341,Z1341⟩,⟨Z2345,(R Z7604 u64 64),Z2345,Z2345⟩,Z3209⟩,⟨⟨(R Z541 u79 79),(R Z4573 u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1592,Z5834,Z1592,Z1592⟩,Z2492,Z3445⟩,⟨⟨(R u32 Z777 32),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z6838 u64 64),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,(R u117 Z2745 117),Z3743⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4094 u15 15) u79 79),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u32 Z1193 32),(R Z5087 u86 86),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2215,(R Z7396 u64 64),Z2215,Z2215⟩,(R u57 Z3015 57)⟩,⟨⟨(R u87 Z317 87),Z4338,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1387,(R Z5547 u106 106),Z1387,Z1387⟩,⟨(R u102 (R u78 Z2389 78) 102),(R Z7681 u64 64),(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,Z3263⟩,⟨⟨(R u68 Z580 68),Z4617,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1694 65),(R Z6232 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2582 u52 52),Z3563⟩,⟨⟨Z888,(R (R Z4962 u15 15) u79 79),Z888,Z888⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6981 u64 64),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,(R u117 Z2784 117),Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4118 u15 15) u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u57 Z1254 57),(R Z5161 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2238,(R Z7449 u30 30),Z2238,Z2238⟩,(R u124 (R u116 Z3089 116) 124)⟩,⟨⟨(R u68 Z371 68),Z4385,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u124 Z1435 124),Z5582,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2428,(R Z7736 u30 30),Z2428,Z2428⟩,Z3337⟩,⟨⟨(R u78 Z632 78),Z4666,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1782,(R Z6490 u64 64),Z1782,Z1782⟩,(R u124 (R u116 Z2694 116) 124),Z3619⟩,⟨⟨(R u4 Z973 4),(R (R Z5005 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2023,Z7070,Z2023,Z2023⟩,(R u117 (R u87 Z2847 87) 117),Z3841⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4162 u86 86),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1314 u30 30),Z5372,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u124 Z2285 124),Z7507,(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z431 65),Z4526,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1495,(R Z5772 u106 106),Z1495,Z1495⟩,⟨Z2454,Z7787,Z2454,Z2454⟩,Z3385⟩,⟨⟨(R u78 Z690 78),(R (R (R Z4905 u15 15) u79 79) u86 86),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u4 Z1822 4),Z6673,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2725 53),Z3712⟩,⟨⟨Z1023,(R (R Z5023 u15 15) u79 79),Z1023,Z1023⟩,⟨Z2083,(R Z7133 u30 30),Z2083,Z2083⟩,(R u121 Z2930 121),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4068 u15 15) u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1163 87),(R (R Z5047 u15 15) u79 79),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2160,(R Z7277 u64 64),Z2160,Z2160⟩,(R u57 Z2956 57)⟩,⟨⟨(R u65 Z218 65),Z4281,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1355,Z5476,Z1355,Z1355⟩,⟨Z2349,(R Z7642 u64 64),Z2349,Z2349⟩,(R Z3232 u64 64)⟩,⟨⟨(R u4 Z548 4),(R Z4588 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1611 32),Z5846,(R u32 Z1611 32),(R u32 Z1611 32)⟩,Z2503,Z3471⟩,⟨⟨(R u78 Z799 78),(R (R Z4947 u15 15) u79 79),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u117 Z1909 117),(R Z6880 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2750 117),Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4101 u15 15) u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u32 Z1200 32),(R Z5107 u86 86),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2220,(R Z7424 u30 30),Z2220,Z2220⟩,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨(R u4 Z335 4),Z4346,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1391,Z5559,Z1391,Z1391⟩,⟨Z2402,(R Z7688 u30 30),Z2402,Z2402⟩,(R u124 Z3296 124)⟩,⟨⟨(R u68 Z587 68),Z4626,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1706,(R Z6310 u30 30),Z1706,Z1706⟩,(R u116 Z2602 116),Z3575⟩,⟨⟨Z914,(R (R (R Z4969 u15 15) u79 79) u106 106),Z914,Z914⟩,⟨(R u102 Z1975 102),(R Z7015 u64 64),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u53 Z2808 53),Z3823⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4126 u86 86),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u121 Z1271 121),(R Z5170 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2242,Z7457,Z2242,Z2242⟩,(R u124 (R u116 Z3093 116) 124)⟩,⟨⟨Z387,Z4397,Z387,Z387⟩,⟨Z1464,Z5723,Z1464,Z1464⟩,⟨Z2433,(R Z7744 u30 30),Z2433,Z2433⟩,Z3352⟩,⟨⟨(R Z651 u79 79),Z4676,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1790,(R Z6530 u64 64),Z1790,Z1790⟩,(R u124 (R u116 Z2703 116) 124),Z3637⟩,⟨⟨(R u4 Z984 4),(R (R Z5010 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2027 u104 104),Z7084,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R (R Z2881 u52 52) u64 64),Z3868⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4170 u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1320,Z5393,Z1320,Z1320⟩,⟨Z2299,(R Z7521 u64 64),Z2299,Z2299⟩,Z3158⟩,⟨⟨Z456,Z4532,Z456,Z456⟩,⟨Z1499,Z5789,Z1499,Z1499⟩,⟨(R u40 Z2459 40),(R Z7829 u64 64),(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3413⟩,⟨⟨(R u78 Z694 78),(R (R (R (R Z4911 u15 15) u79 79) u86 86) u106 106),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u4 Z1833 4),Z6692,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2731 53),Z3721⟩,⟨⟨(R u117 (R u87 Z1062 87) 117),(R (R Z5028 u15 15) u79 79),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u57 Z2093 57),(R Z7144 u64 64),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z2934 121),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1169 87),(R (R Z5053 u15 15) u79 79),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2194,(R Z7306 u64 64),Z2194,Z2194⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z249 u14 14),Z4298,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1373,Z5501,Z1373,Z1373⟩,⟨(R (R Z2370 u14 14) u38 38),(R (R Z7651 u30 30) u64 64),(R (R Z2370 u14 14) u38 38),(R (R Z2370 u14 14) u38 38)⟩,Z3237⟩,⟨⟨(R u4 Z557 4),Z4594,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5865,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,(R u57 (R u53 Z2512 53) 57),Z3498⟩,⟨⟨(R u65 Z840 65),(R (R Z4952 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1917 117),Z6910,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2754 53),Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4106 u15 15) u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1235,(R (R Z5138 u86 86) u106 106),Z1235,Z1235⟩,⟨Z2225,Z7431,Z2225,Z2225⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z345 4),Z4356,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1395 32),Z5565,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2407,Z7700,Z2407,Z2407⟩,(R u124 Z3307 124)⟩,⟨⟨Z599,Z4642,Z599,Z599⟩,⟨(R Z1734 u38 38),(R Z6348 u64 64),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R Z2635 u52 52),Z3591⟩,⟨⟨(R Z940 u23 23),(R (R Z4973 u15 15) u79 79),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u40 Z1984 40),(R Z7030 u64 64),(R u40 Z1984 40),(R u40 Z1984 40)⟩,(R u53 Z2820 53),Z3829⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4145 u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u121 Z1279 121),(R Z5185 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2264,Z7479,Z2264,Z2264⟩,(R u124 Z3097 124)⟩,⟨⟨(R u65 Z415 65),Z4414,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1472 u30 30),Z5733,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2441,(R (R Z7753 u30 30) u64 64),Z2441,Z2441⟩,Z3359⟩,⟨⟨(R u78 Z682 78),Z4690,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1803,(R Z6554 u30 30),Z1803,Z1803⟩,(R u124 (R u116 Z2707 116) 124),Z3651⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u40 Z2038 40),(R Z7106 u64 64),(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R u57 Z2917 57),Z3876⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4185 u86 86),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1330,Z5404,Z1330,Z1330⟩,⟨Z2320,(R Z7551 u64 64),Z2320,Z2320⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u78 Z478 78),Z4550,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u78 Z1545 78),Z5812,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2467,(R Z7847 u64 64),Z2467,Z2467⟩,Z3422⟩,⟨⟨(R u78 Z698 78),(R (R (R Z4915 u15 15) u79 79) u86 86),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u116 (R u68 Z1854 68) 116),(R Z6730 u64 64),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,(R u117 Z2737 117),Z3729⟩,⟨⟨(R u117 Z1069 117),(R (R Z5032 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2125 121),(R Z7187 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2938 121),(R (R (R Z4050 u15 15) u79 79) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4059 u15 15) u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1101 u30 30),(R (R Z5038 u15 15) u79 79),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2147,Z7234,Z2147,Z2147⟩,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z181 1),Z4258,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1338,Z5417,Z1338,Z1338⟩,⟨Z2336,(R Z7587 u64 64),Z2336,Z2336⟩,Z3206⟩,⟨⟨Z517,(R Z4564 u106 106),Z517,Z517⟩,⟨(R u32 Z1560 32),Z5822,(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2484,Z3430⟩,⟨⟨(R u78 Z703 78),(R (R Z4937 u15 15) u79 79),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u53 Z1885 53),Z6784,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2742 117),Z3738⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4089 u15 15) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1179 87),(R Z5080 u86 86),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2211,(R Z7369 u64 64),Z2211,Z2211⟩,(R u57 Z3012 57)⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z4328,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1379,Z5540,Z1379,Z1379⟩,⟨(R u102 (R u78 Z2383 78) 102),Z7670,(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,Z3258⟩,⟨⟨(R u4 Z566 4),Z4608,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u1 Z1663 1),(R Z6130 u30 30),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 (R u117 Z2551 117) 121),Z3530⟩,⟨⟨Z864,(R (R Z4959 u15 15) u79 79),Z864,Z864⟩,⟨(R u102 Z1968 102),(R Z6958 u64 64),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u53 Z2762 53),Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4115 u15 15) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u57 Z1248 57),(R (R Z5153 u86 86) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2235,(R Z7443 u64 64),Z2235,Z2235⟩,(R u124 Z3085 124)⟩,⟨⟨(R u68 Z361 68),Z4378,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u124 Z1424 124),Z5573,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2418,Z7727,Z2418,Z2418⟩,Z3323⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4650,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R Z1762 u106 106),(R Z6448 u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2659,Z3613⟩,⟨⟨(R u87 Z961 87),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2018,Z7042,Z2018,Z2018⟩,(R u117 Z2844 117),Z3837⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4156 u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1302,Z5334,Z1302,Z1302⟩,⟨(R u124 Z2274 124),(R Z7487 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z427 65),Z4520,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1478,Z5752,Z1478,Z1478⟩,⟨(R Z2451 u79 79),(R (R Z7765 u30 30) u64 64),(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3380⟩,⟨⟨(R u78 Z687 78),Z4714,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1816,(R Z6600 u64 64),Z1816,Z1816⟩,(R u53 Z2722 53),Z3696⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u40 (R Z2053 u38 38) 40),(R Z7127 u64 64),(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,(R u57 Z2927 57),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4065 u15 15) u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u87 Z1158 87),(R (R Z5043 u15 15) u79 79),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2157,(R Z7254 u30 30),Z2157,Z2157⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z206 65),(R Z4275 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1342,Z5462,Z1342,Z1342⟩,⟨Z2346,(R Z7633 u30 30),Z2346,Z2346⟩,Z3211⟩,⟨⟨Z543,(R Z4576 u106 106),Z543,Z543⟩,⟨(R u87 Z1594 87),Z5837,(R u87 Z1594 87),(R u87 Z1594 87)⟩,Z2493,Z3446⟩,⟨⟨(R u32 Z778 32),(R (R Z4943 u15 15) u79 79),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R (R Z6847 u30 30) u64 64),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,(R u117 Z2747 117),Z3749⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4096 u15 15) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1195,(R Z5088 u86 86),Z1195,Z1195⟩,⟨Z2216,Z7402,Z2216,Z2216⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u87 Z323 87),Z4340,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1388,(R Z5550 u106 106),Z1388,Z1388⟩,⟨(R u78 Z2390 78),Z7682,(R u78 Z2390 78),(R u78 Z2390 78)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u68 Z581 68),Z4618,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1698 65),(R Z6254 u30 30),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2585,Z3566⟩,⟨⟨Z899,(R (R Z4964 u15 15) u79 79),Z899,Z899⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6991 u64 64),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,(R u117 (R u102 Z2785 102) 117),Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4119 u15 15) u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 Z1265 121),(R Z5163 u86 86),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2239,(R Z7450 u30 30),Z2239,Z2239⟩,(R u124 Z3090 124)⟩,⟨⟨(R u68 Z372 68),Z4389,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u124 Z1436 124),Z5583,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2429,(R Z7737 u30 30),Z2429,Z2429⟩,Z3339⟩,⟨⟨(R u78 Z633 78),Z4668,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1787,(R Z6491 u64 64),Z1787,Z1787⟩,(R u124 (R u116 Z2697 116) 124),Z3620⟩,⟨⟨(R u4 Z976 4),(R (R Z5006 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2024 u104 104),Z7071,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u117 (R u87 Z2848 87) 117),Z3854⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4164 u86 86),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1315,(R Z5378 u106 106),Z1315,Z1315⟩,⟨(R u124 Z2287 124),Z7508,(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z436,Z4528,Z436,Z436⟩,⟨Z1496,(R Z5778 u106 106),Z1496,Z1496⟩,⟨Z2455,(R Z7795 u64 64),Z2455,Z2455⟩,Z3386⟩,⟨⟨(R u78 Z691 78),(R (R (R Z4906 u15 15) u79 79) u86 86),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u40 (R u4 Z1825 4) 40),Z6680,(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,(R u53 Z2726 53),Z3713⟩,⟨⟨(R u53 Z1032 53),(R (R Z5024 u15 15) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u57 Z2086 57),(R Z7134 u30 30),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2931 121),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4078 u15 15) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1164 87),(R (R Z5049 u15 15) u79 79),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2161,(R Z7286 u64 64),Z2161,Z2161⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R u65 Z219 65),Z4290,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1364,Z5480,Z1364,Z1364⟩,⟨Z2351,(R Z7643 u30 30),Z2351,Z2351⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z551 4),Z4589,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1612 32),Z5849,(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R Z2504 u104 104),Z3472⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4948 u15 15) u79 79),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u117 Z1911 117),(R Z6882 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2751 117),Z3758⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4102 u15 15) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u87 Z1215 87),(R Z5108 u86 86),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2221,Z7425,Z2221,Z2221⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z339 4),Z4350,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1392,Z5560,Z1392,Z1392⟩,⟨Z2403,(R Z7692 u30 30),Z2403,Z2403⟩,Z3298⟩,⟨⟨(R u68 Z589 68),Z4628,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1712,Z6332,Z1712,Z1712⟩,Z2611,Z3583⟩,⟨⟨(R Z916 u86 86),(R (R Z4970 u15 15) u79 79),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R (R u102 Z1976 102) u104 104),Z7018,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,(R u53 Z2809 53),Z3826⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4130 u86 86),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u121 Z1274 121),(R Z5171 u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2243,(R Z7460 u64 64),Z2243,Z2243⟩,(R u124 Z3094 124)⟩,⟨⟨(R u1 Z389 1),Z4398,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1469 u30 30),Z5725,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2435,(R Z7745 u30 30),Z2435,Z2435⟩,Z3353⟩,⟨⟨(R u78 Z679 78),Z4678,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1796,(R Z6532 u64 64),Z1796,Z1796⟩,(R u116 Z2704 116),Z3641⟩,⟨⟨(R u4 Z987 4),(R (R Z5011 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2028 u104 104),Z7087,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u116 Z2903 116),Z3873⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4173 u86 86),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1322,Z5396,Z1322,Z1322⟩,⟨Z2316,(R (R Z7530 u30 30) u64 64),Z2316,Z2316⟩,Z3175⟩,⟨⟨(R Z461 u14 14),Z4536,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u78 Z1532 78),Z5794,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2461,(R Z7831 u64 64),Z2461,Z2461⟩,Z3415⟩,⟨⟨(R u78 Z695 78),(R (R (R Z4912 u15 15) u79 79) u86 86),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u40 (R u4 Z1836 4) 40),(R Z6700 u64 64),(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,(R u53 Z2732 53),Z3725⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),(R (R Z5029 u15 15) u79 79),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u57 Z2095 57),(R Z7157 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2935 121),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1172 87),(R (R Z5056 u15 15) u79 79),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2196,Z7339,Z2196,Z2196⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z4306,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1375,Z5504,Z1375,Z1375⟩,⟨(R (R Z2372 u14 14) u38 38),Z7655,(R (R Z2372 u14 14) u38 38),(R (R Z2372 u14 14) u38 38)⟩,Z3245⟩,⟨⟨(R u4 Z560 4),Z4596,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z6026 u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,(R u57 (R u53 Z2518 53) 57),Z3501⟩,⟨⟨(R u65 Z843 65),(R (R Z4955 u15 15) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1955 102),(R Z6916 u64 64),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u53 Z2755 53),Z3775⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4107 u15 15) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u57 Z1239 57),(R Z5146 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2228,(R Z7433 u64 64),Z2228,Z2228⟩,(R u121 Z3040 121)⟩,⟨⟨(R u4 Z346 4),Z4362,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1396,Z5566,Z1396,Z1396⟩,⟨Z2409,Z7701,Z2409,Z2409⟩,(R Z3314 u96 96)⟩,⟨⟨Z618,Z4644,Z618,Z618⟩,⟨Z1736,(R Z6364 u30 30),Z1736,Z1736⟩,Z2639,Z3593⟩,⟨⟨(R u87 Z948 87),(R (R Z4974 u15 15) u79 79),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u40 Z1986 40),Z7031,(R u40 Z1986 40),(R u40 Z1986 40)⟩,(R u117 Z2834 117),Z3830⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4148 u86 86),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u121 Z1280 121),(R Z5189 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2266 u60 60),Z7480,(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R u124 (R u116 Z3098 116) 124)⟩,⟨⟨(R u65 Z418 65),Z4416,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1473,Z5736,Z1473,Z1473⟩,⟨Z2444,(R Z7759 u30 30),Z2444,Z2444⟩,Z3372⟩,⟨⟨(R u78 Z683 78),Z4692,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1808,(R Z6556 u30 30),Z1808,Z1808⟩,(R u124 (R u116 Z2709 116) 124),Z3689⟩,⟨⟨(R u116 (R u68 Z1006 68) 116),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R u40 Z2039 40),Z7107,(R u40 Z2039 40),(R u40 Z2039 40)⟩,(R u57 Z2918 57),Z3877⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4186 u86 86),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1331,Z5407,Z1331,Z1331⟩,⟨Z2321,(R Z7560 u64 64),Z2321,Z2321⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z490 u106 106),Z4552,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5816,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u40 Z2469 40),(R Z7850 u64 64),(R u40 Z2469 40),(R u40 Z2469 40)⟩,Z3424⟩,⟨⟨(R u78 Z699 78),(R (R (R Z4916 u15 15) u79 79) u86 86),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u68 Z1859 68),Z6733,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2738 117),Z3732⟩,⟨⟨Z1088,(R (R Z5034 u15 15) u79 79),Z1088,Z1088⟩,⟨(R u121 Z2126 121),Z7191,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2940 121),(R (R (R Z4051 u15 15) u79 79) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25609 ok25609)
