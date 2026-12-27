import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s15491 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 8191327250706466537534) (lf 155659) (lf 155659)) (lf 1548349) (lf 909411) (lf 3506559)) (node (lf 152837887811602) (lf 1035945575462789314) (lf 2023651) (lf 112162266251316)) (node (lf 7046832169) (lf 1513254010252525640) (lf 14020088513050138345532) (lf 1022420479036063758)) (node (lf 3959840803) (lf 8389369947) (lf 3547567) (lf 1022431476971077688))) (node (node (lf 109962438312080) (lf 1135011022429913260) (lf 7315693645) (lf 1687630)) (node (lf 981886983751221386) (lf 14564270279) (lf 7852564533) (lf 126456320278586)) (node (lf 12550774955) (lf 5973368853) (lf 9408965512754617893054) (lf 1022401787874983958)) (node (lf 101716973740197) (lf 140202699612375) (lf 3391835) (lf 1022438074846249028))) (node (node (lf 147339658756109) (lf 17114325167) (lf 7449927759) (lf 8412526040109193527340)) (node (lf 1351717) (lf 13893198019) (lf 2040055) (lf 125358687682646)) (node (lf 103915460010125) (lf 122609976631495) (lf 3195149) (lf 1022438072027676698)) (node (lf 12819259543) (lf 107598678076771388835266596) (lf 3309929) (lf 8191048001141289992206))) (node (node (lf 14027202705) (lf 125907840344261) (lf 1941681) (lf 9372080991117006307372)) (node (lf 1324083581899038754) (lf 8707854109071898132620) (lf 16712016089) (lf 139653412798566)) (node (lf 131403519221903) (lf 104576584825608357357961242) (lf 3359023) (lf 1022424878693253158)) (node (lf 136901614280857) (lf 66527500755045) (lf 3449251) (lf 7969840213335401267248)))) (node (node (node (lf 1161964990027153418) (lf 33539064504365) (lf 614443) (lf 138550008840236)) (node (lf 12416393367) (lf 4899528773) (lf 1859795) (lf 119858847760436)) (node (lf 15637749927) (lf 14027448465) (lf 16980484285) (lf 1022438071222370318)) (node (lf 1532083) (lf 14832845004) (lf 3211601) (lf 1022421581634715708))) (node (node (lf 9597722763) (lf 1564735) (lf 7315497005) (lf 139652339056726)) (node (lf 188431) (lf 15638012101) (lf 16980549861) (lf 113263388508236)) (node (lf 11745452171) (lf 12544308438262711205908) (lf 17047716088) (lf 1022424877619511318)) (node (lf 103915996881045) (lf 139652943790286) (lf 3539291) (lf 1022435875957178438))) (node (node (lf 112161729937549) (lf 516145) (lf 7449731119) (lf 9150422824656682041388)) (node (lf 10773348927599370633253) (lf 14698504331) (lf 16577781975) (lf 9371972927815693402198)) (node (lf 8707709974640019669132) (lf 9076770979996205891734) (lf 3277077) (lf 1022418281489170468)) (node (lf 1107989974287270038) (lf 9003074083391570215076) (lf 3457387) (lf 8117414147233648443406))) (node (node (lf 10134659219) (lf 125358017388738) (lf 1071986469257216176) (lf 113261375242286)) (node (lf 11745419427) (lf 100949364644899552838074382) (lf 9187586568371679461560) (lf 1022408384273760268)) (node (lf 8781505959783715651726) (lf 122610379350171) (lf 3424565) (lf 1044959919260631078)) (node (lf 94905178124558541550665770) (lf 13282196222757367775272) (lf 3375485) (lf 8191201146618365050936)))) (node (node (node (lf 106663500726410) (lf 8389107765) (lf 1958115) (lf 126455917625396)) (node (lf 14564139161) (lf 5436416069) (lf 8389599349) (lf 138550545711156)) (node (lf 12416589993) (lf 712787) (lf 14093884496544902529118) (lf 1022418280415428628)) (node (lf 12550824083) (lf 1826911) (lf 3375445) (lf 1022439173821022268))) (node (node (lf 11476787339) (lf 516143) (lf 1941677) (lf 1884262)) (node (lf 778255) (lf 1663051) (lf 8523817079) (lf 138552156323916)) (node (lf 26941055082509) (lf 52232775720983) (lf 3547567) (lf 1044959918186889238)) (node (lf 9002839869819446395028) (lf 1876195) (lf 3391845) (lf 1022438075651555408))) (node (node (lf 95667176464522) (lf 1441185969646010416) (lf 1958063) (lf 9371909854331165917228)) (node (lf 125905692598437) (lf 51132727140365) (lf 66527500640313) (lf 138553095848026)) (node (lf 91276186993368266130636814) (lf 1549304248486510664) (lf 3309861) (lf 1022425978070679588)) (node (lf 8120639541) (lf 108203214782563847118798886) (lf 3391859) (lf 8191183113528157863958))) (node (node (lf 14161240211) (lf 12027664488512367419458) (lf 974931) (lf 136351119769646)) (node (lf 1384489) (lf 122609439694991) (lf 1007675) (lf 1022431474018287628)) (node (lf 1369121227842879528) (lf 122610245001371) (lf 3440955) (lf 1022435874480783408)) (node (lf 105016045559979) (lf 15638257833) (lf 3473789) (lf 7969849227131725791292)))) (node (node (node (lf 1646737) (lf 139100906021045) (lf 2056363) (lf 136351925076026)) (node (lf 120409073868939) (lf 7047094345) (lf 8389566565) (lf 117660227125306)) (node (lf 3959791659) (lf 14430134467) (lf 115457101795695841518534718) (lf 1022431474555158548)) (node (lf 31339638464533) (lf 6376054863) (lf 3424599) (lf 1044959920871243838))) (node (node (lf 1155085) (lf 8523341883) (lf 16980484301) (lf 136354877866086)) (node (lf 3422855203) (lf 5167996939) (lf 8523800663) (lf 125358150811726)) (node (lf 97318390292621) (lf 103367511432038939215151126) (lf 3227913) (lf 1022421579353014298)) (node (lf 12819308711) (lf 57731139018789) (lf 3424615) (lf 1044959922884509788))) (node (node (lf 11879456911) (lf 13624729795) (lf 17114718415) (lf 136350985551916)) (node (lf 1026915284316102818) (lf 121510062301325) (lf 13872496542763149099064) (lf 138553766936676)) (node (lf 97318524510351) (lf 119311374549144) (lf 3309863) (lf 1022413883576811558)) (node (lf 16711622837) (lf 9076870068535266394310) (lf 3252619) (lf 8117414153830718210074))) (node (node (lf 10201768082) (lf 127007486173379) (lf 111830139851395718072385586) (lf 102266661453876)) (node (lf 3288670245) (lf 8781650092566125297806) (lf 2056379) (lf 1022399588314824718)) (node (lf 11879686289) (lf 9224362949183415074970) (lf 3350935) (lf 1022420481854636088)) (node (lf 9224227824150620029082) (lf 909421) (lf 3383707) (lf 8117540273311982485564))))) (node (node (node (node (node (lf 548875) (lf 8117540277710028996676) (lf 548875) (lf 548875)) (lf 4094124085) (lf 909387) (lf 3539327)) (node (lf 14429642899) (lf 1035945575865450695) (lf 2023635) (lf 113261777895476)) (node (lf 7046897705) (lf 184723389923400) (lf 114852565098911132447113276) (lf 1022424877082640398)) (node (lf 3959840787) (lf 8389369933) (lf 3162439) (lf 1022438074040942648))) (node (node (lf 1138699) (lf 138551150198964) (lf 7315693613) (lf 1753174)) (node (lf 221207) (lf 15638012103) (lf 16980582645) (lf 138550948364346)) (node (lf 11611234443) (lf 6241853461) (lf 2089213) (lf 1022407285433204758)) (node (lf 103916265447589) (lf 140202699612367) (lf 3440987) (lf 1022439174357893188))) (node (node (lf 94567664820362) (lf 139650796044462) (lf 7449927727) (lf 9150395803058917769260)) (node (lf 55528894341157) (lf 14698537163) (lf 17114783975) (lf 126458199326806)) (node (lf 8707709976289488486564) (lf 135804653068487) (lf 3244301) (lf 1044959918455324698)) (node (lf 12819161239) (lf 9003074085041039229124) (lf 3342697) (lf 6936804512115580141582))) (node (node (lf 1204243) (lf 112163609419970) (lf 1908945) (lf 98967723868206)) (node (lf 1324114368224616482) (lf 8707854107422429315212) (lf 16712016057) (lf 139654620758136)) (node (lf 105015105904783) (lf 104576584816600607743361050) (lf 3440943) (lf 1022431475763118118)) (node (lf 1116994424494424216) (lf 57731273498665) (lf 3473785) (lf 7231970454783723536440)))) (node (node (node (lf 1204363) (lf 68723570860085) (lf 109412288176133264657432618) (lf 1425454)) (node (lf 14563877015) (lf 5436416071) (lf 1859763) (lf 8412697181293080428596)) (node (lf 11879653541) (lf 14027432137) (lf 16980353213) (lf 1044959917650018318)) (node (lf 1466531) (lf 16913244378) (lf 3244369) (lf 1022424880169648188))) (node (node (lf 10403029131) (lf 4228341807) (lf 1941733) (lf 1785946)) (node (lf 516119) (lf 14564335817) (lf 16980549813) (lf 117661435084876)) (node (lf 12550758563) (lf 12544308438262308438036) (lf 3227907) (lf 1022431474689376278)) (node (lf 6936804533563976614036) (lf 139652943757518) (lf 3318163) (lf 1022438074980466758))) (node (node (lf 1171471) (lf 499769) (lf 1958119) (lf 112161729380396)) (node (lf 99517413499043) (lf 1679437) (lf 2023655) (lf 9372062999808240975958)) (node (lf 1433647) (lf 9076798001593970114710) (lf 3162391) (lf 1022420480512458788)) (node (lf 1107986675349635222) (lf 1892455) (lf 3285391) (lf 8191327224318187470862))) (node (node (lf 10403094675) (lf 1630279) (lf 974965) (lf 117659421818926)) (node (lf 15503515811) (lf 122609573945543) (lf 1024123) (lf 1022418279878557708)) (node (lf 8781505959233624260750) (lf 121510733439131) (lf 3277113) (lf 1022418282294476848)) (node (lf 94905178124558541550665754) (lf 13282196222757233557544) (lf 3391869) (lf 8117450199120411656248)))) (node (node (node (lf 17717329960) (lf 8389107757) (lf 1958059) (lf 136351522422836)) (node (lf 1269787) (lf 5973286981) (lf 8121131109) (lf 139650057355316)) (node (lf 15637881001) (lf 745555) (lf 14093884496544902529086) (lf 1022420479438716948)) (node (lf 1482805) (lf 69825364451407) (lf 3424597) (lf 1044959920737026108))) (node (node (lf 13624270987) (lf 8523341871) (lf 16980484325) (lf 2031736)) (node (lf 778303) (lf 5302231115) (lf 8121147495) (lf 139651667968076)) (node (lf 33538124849165) (lf 48934106488855) (lf 3383707) (lf 1022407285701640218)) (node (lf 9002857884217955877012) (lf 1892579) (lf 3424613) (lf 1044959922079203408))) (node (node (lf 113259362508938) (lf 13356277955) (lf 17114718439) (lf 119858310889516)) (node (lf 125906229469349) (lf 100344827939107644646129676) (lf 13872496543863466164312) (lf 139652607492186)) (node (lf 91277957943850287122169894) (lf 136903762043081) (lf 3162407) (lf 1022435873675477028)) (node (lf 8120639529) (lf 108203214782563297027211302) (lf 3424627) (lf 7231970436092025864214))) (node (node (lf 7748434236364146507923) (lf 12027736546106405347394) (lf 974899) (lf 138550143057966)) (node (lf 2751782949) (lf 122609439662223) (lf 2072827) (lf 1022435872064864268)) (node (lf 11879702701) (lf 9224371956933029675210) (lf 3473723) (lf 1022438073504071728)) (node (lf 105016045559963) (lf 16712016101) (lf 3506557) (lf 8117423179721670639676)))) (node (node (node (lf 1384601) (lf 139100906021037) (lf 1663147) (lf 138550948364346)) (node (lf 102264984453258) (lf 7047159881) (lf 1024117) (lf 9371909862027747311674)) (node (lf 3959808043) (lf 14430134419) (lf 17114783935) (lf 1022435872601735188)) (node (lf 33538661720085) (lf 8523604055) (lf 3473751) (lf 1022425980218163268))) (node (node (lf 147337511018506) (lf 12819325103) (lf 16980484269) (lf 139654620758136)) (node (lf 11208532131) (lf 6107553867) (lf 7986798679) (lf 126457662455886)) (node (lf 103915728511141) (lf 103367511405016791359471638) (lf 3260681) (lf 1022424877887946778)) (node (lf 12819308695) (lf 64328208785445) (lf 3457383) (lf 5682272792713718054926))) (node (node (lf 14026940559) (lf 14161600707) (lf 17114718383) (lf 138550008840236)) (node (lf 1026919682362613922) (lf 121509793800333) (lf 16712130745) (lf 139653278580836)) (node (lf 105015240155303) (lf 136354006220952) (lf 3375405) (lf 1022418281623388198)) (node (lf 16711622825) (lf 9076870068535266394278) (lf 3375481) (lf 8117396144929766834212))) (node (node (lf 12080816274) (lf 127008023109831) (lf 2007267) (lf 8412553066105004310580)) (node (lf 3825541157) (lf 8781650092016033906830) (lf 14020088513050675347548) (lf 1022401787338113038)) (node (lf 797232803100295312) (lf 9224371956382669815962) (lf 3375425) (lf 1022421581366280248)) (node (lf 9224227824150619963546) (lf 893027) (lf 3408255) (lf 8191327249606954909756))))) (node (node (node (node (lf 286739) (lf 4094124077) (lf 909355) (lf 102266124582956)) (node (lf 117657945956498) (lf 1035945575865442498) (lf 2056419) (lf 117659824472116)) (node (lf 11342766245) (lf 184723389907016) (lf 16980549853) (lf 1022431474152505358)) (node (lf 1482931) (lf 139103053766861) (lf 3490125) (lf 1044959920468590648))) (node (node (lf 1006739467) (lf 138551150198956) (lf 8389501005) (lf 125358687682646)) (node (lf 221199) (lf 14027399365) (lf 16712114405) (lf 139650460008506)) (node (lf 11745452195) (lf 5973254165) (lf 2089209) (lf 1022408384944848918)) (node (lf 103916265447573) (lf 140202699579599) (lf 3473755) (lf 1044959921273897028))) (node (node (lf 112159850864778) (lf 516157) (lf 8523735119) (lf 9371756731943835041836)) (node (lf 10773132750418941878306) (lf 13893197963) (lf 17114783959) (lf 138552827412566)) (node (lf 8707655931444491223180) (lf 9076798002144061571270) (lf 3178773) (lf 1022408385884373028)) (node (lf 16577454231) (lf 9003074085041039229092) (lf 3359083) (lf 8191183109130111352846))) (node (node (lf 1543675923) (lf 1026932878649893058) (lf 1908913) (lf 102266258800686)) (node (lf 1324114368627277863) (lf 1695823) (lf 16711884985) (lf 139654889193596)) (node (lf 8781505959783715651750) (lf 104576584825607806998102042) (lf 3457327) (lf 1022435873809694758)) (node (lf 1531963) (lf 66527500755017) (lf 3187075) (lf 7969840217733447778360)))) (node (node (node (lf 1597579) (lf 68723570860077) (lf 1941731) (lf 1474612)) (node (lf 12416393365) (lf 5973286983) (lf 1728691) (lf 125356405981236)) (node (lf 12416524453) (lf 14027432081) (lf 9335178535360133824700) (lf 1022407285298987028)) (node (lf 1466515) (lf 138553297944780) (lf 3293521) (lf 1022435875286089788))) (node (node (lf 11476770955) (lf 516155) (lf 2072813) (lf 136354072559706)) (node (lf 778263) (lf 15638077641) (lf 16443547829) (lf 125358016593996)) (node (lf 12550758539) (lf 12544308438262711091220) (lf 3416479) (lf 1022435872735952918)) (node (lf 9002857885867424759972) (lf 827491) (lf 3514795) (lf 1044959921408114758))) (node (node (lf 5301985295) (lf 499761) (lf 2089199) (lf 117659287601196)) (node (lf 125905692565667) (lf 51132458688525) (lf 2023639) (lf 9372081014206750490710)) (node (lf 26941189316623) (lf 1777753) (lf 3211543) (lf 1022421580024102948)) (node (lf 1107989973884518550) (lf 57731273252903) (lf 3482023) (lf 6936804515414115024916))) (node (node (lf 10403111059) (lf 56630687899719) (lf 958515) (lf 119858445107246)) (node (lf 15503581351) (lf 122609573945487) (lf 1040507) (lf 1022424876948422668)) (node (lf 1450033) (lf 121510733373595) (lf 3359035) (lf 1022420481317765168)) (node (lf 94905178124558541550600218) (lf 15638257893) (lf 3416479) (lf 8560280143281303289912)))) (node (node (node (lf 1253521) (lf 68723570810925) (lf 1859787) (lf 1523770)) (node (lf 6107389979) (lf 7047028805) (lf 991349) (lf 112162668904506)) (node (lf 1400875) (lf 6107619411) (lf 14093884496544902398014) (lf 1022424877485293588)) (node (lf 33538930286629) (lf 6376087631) (lf 3473749) (lf 1022424880303865918))) (node (node (lf 11476885643) (lf 1040447) (lf 15906676941) (lf 2064508)) (node (lf 2617548835) (lf 5167996995) (lf 8121147479) (lf 117661569302606)) (node (lf 90673421238059478307651620) (lf 52232641372183) (lf 3178761) (lf 1022408385213284378)) (node (lf 9002857885867424645268) (lf 1859779) (lf 3457381) (lf 1022438076188426328))) (node (node (lf 113261375774858) (lf 13624713411) (lf 16040911055) (lf 125355869110316)) (node (lf 125906229502117) (lf 121510062301381) (lf 13872496543863466164280) (lf 126459138850916)) (node (lf 91277957943850287122169870) (lf 136903762043033) (lf 3211559) (lf 1022438072698765348)) (node (lf 1405189058262892584) (lf 135805324288199) (lf 3506547) (lf 8117414151631694954518))) (node (node (lf 1220629) (lf 118211393167559) (lf 811059) (lf 139649654702126)) (node (lf 3288670247) (lf 8781650092566125297862) (lf 2089211) (lf 1022438071088152588)) (node (lf 11879702673) (lf 9224371956933029675162) (lf 3506491) (lf 1044959919931719728)) (node (lf 105015911211163) (lf 136904835899561) (lf 3539325) (lf 8560145037491505184828)))) (node (node (node (lf 1646745) (lf 139100905971885) (lf 9224444023323630321834) (lf 119860458373196)) (node (lf 119859250946194) (lf 13490512069) (lf 8389566517) (lf 119859250413626)) (node (lf 11745468587) (lf 14698569923) (lf 17114718399) (lf 1022438071625023508)) (node (lf 93091568025198314593337380) (lf 8523604047) (lf 3277145) (lf 1022431477776384068))) (node (node (lf 147339658502154) (lf 17114325179) (lf 15906480301) (lf 95669054717996)) (node (lf 11476967587) (lf 13893214411) (lf 16712130791) (lf 138552290541646)) (node (lf 97318390243469) (lf 122610110881943) (lf 3293449) (lf 1022431474957811738)) (node (lf 16577454265) (lf 107598678076773038304280644) (lf 3178857) (lf 6789077437138304417806))) (node (node (lf 11879456909) (lf 1613893) (lf 16040714415) (lf 139649520484396)) (node (lf 1026919682631049378) (lf 8707854109071898132676) (lf 16712114393) (lf 136354877866086)) (node (lf 97318524477583) (lf 136354006106264) (lf 3391789) (lf 1022420480646676518)) (node (lf 16711622809) (lf 9076870067985174806694) (lf 3408249) (lf 8560280132286187012132))) (node (node (lf 12080840853) (lf 963883583378350274) (lf 2007251) (lf 9150422829054728552500)) (node (lf 7046766629) (lf 1712209) (lf 14020088513050675347516) (lf 1022407284896333838)) (node (lf 1466419) (lf 1810525) (lf 3408193) (lf 1022424879901212728)) (node (lf 9224218816401005428890) (lf 893003) (lf 3441023) (lf 8117450202418946539582))))) (node (node (node (node (lf 548899) (lf 8389107771) (lf 811051) (lf 1409068)) (node (lf 10268893333) (lf 1646665) (lf 2056403) (lf 8412679166894570913844)) (node (lf 11879653543) (lf 14027448525) (lf 16980549821) (lf 1022435872199081998)) (node (lf 12550840499) (lf 138553297944780) (lf 3457359) (lf 855787289937690684))) (node (node (lf 1812045835) (lf 138551150149804) (lf 8389500973) (lf 126458199326806)) (node (lf 778267) (lf 14564270277) (lf 16712114357) (lf 9298276008120105762874)) (node (lf 12550791339) (lf 12544308438262711205956) (lf 2072825) (lf 1022420479572934678)) (node (lf 101716973625493) (lf 139652943790294) (lf 3490139) (lf 1022431477910601798))) (node (node (lf 112161729912970) (lf 516153) (lf 8523735087) (lf 102266124582956)) (node (lf 10773348927599102173218) (lf 14698504387) (lf 2089207) (lf 139652339056726)) (node (lf 8707709976289488486540) (lf 9076798002144061571222) (lf 3195157) (lf 1022413883442593828)) (node (lf 1107989974287270054) (lf 8707908163813707907236) (lf 3391851) (lf 7231970431693979353102))) (node (node (lf 1812111379) (lf 125357748953282) (lf 1712305) (lf 112161863598126)) (node (lf 15503532199) (lf 100949364644900102929465358) (lf 136904835801273) (lf 9372081032898448162936)) (node (lf 8781442908838841073806) (lf 122610379350227) (lf 3309873) (lf 1022438072832983078)) (node (lf 32439015923739) (lf 66527500754985) (lf 3219847) (lf 8117414170323392626744)))) (node (node (node (lf 1597587) (lf 4094074925) (lf 1941707) (lf 125356405981236)) (node (lf 14563877013) (lf 7047028807) (lf 9224480056518695862450) (lf 136351522422836)) (node (lf 15637749925) (lf 941365585509941392) (lf 2089087) (lf 1022413882368851988)) (node (lf 12550824099) (lf 16913244364) (lf 3342673) (lf 1022438074309378108))) (node (node (lf 10403045515) (lf 8523341883) (lf 1941709) (lf 1867876)) (node (lf 516111) (lf 15638143177) (lf 1135043461982748852) (lf 126457528238156)) (node (lf 1417261) (lf 1761367) (lf 3514795) (lf 1022438071759241238)) (node (lf 9002857885867424759956) (lf 843875) (lf 3375461) (lf 1022435876628267088))) (node (node (lf 113811198697611) (lf 466993) (lf 1958095) (lf 8412679162496524402732)) (node (lf 99517413531813) (lf 44535388872717) (lf 2039929) (lf 126458467762266)) (node (lf 34637770711055) (lf 8120901719) (lf 3195173) (lf 1022424878559035428)) (node (lf 1515577) (lf 108203214782563847118798918) (lf 3359091) (lf 8191048005539336503318))) (node (node (lf 12013756563) (lf 56630687948871) (lf 974947) (lf 125356003328046)) (node (lf 1035923583082487970) (lf 122609439695047) (lf 1007707) (lf 1022425976460066828)) (node (lf 3288719405) (lf 122610245066907) (lf 3391803) (lf 1022424879364341808)) (node (lf 94905178124557991190806554) (lf 16712016103) (lf 3441021) (lf 7674701321951836094524)))) (node (node (node (lf 1384593) (lf 103916399665325) (lf 1859755) (lf 125356808634426)) (node (lf 120409073868947) (lf 5973352521) (lf 8121131061) (lf 113262180548666)) (node (lf 3154485291) (lf 14698602707) (lf 14093884496544365527102) (lf 1022425976996937748)) (node (lf 33538930286613) (lf 8523604059) (lf 3490133) (lf 1022438074443595838))) (node (node (lf 13624369291) (lf 69823216705583) (lf 15906676909) (lf 2080894)) (node (lf 2885984291) (lf 6107537483) (lf 8523800679) (lf 119860592590926)) (node (lf 90673421238059478307651596) (lf 103367511432038939215151174) (lf 3211529) (lf 1022420479841370138)) (node (lf 12819308723) (lf 1859747) (lf 3506533) (lf 1044959922616074328))) (node (node (lf 9731956877) (lf 14161584323) (lf 16040911023) (lf 126455380754476)) (node (lf 810742502202319010) (lf 114912724033677) (lf 13872496543863466033208) (lf 136354743648356)) (node (lf 105015240155307) (lf 136354006221000) (lf 3227943) (lf 1044959919126413348)) (node (lf 12416622745) (lf 128108608413863) (lf 3539315) (lf 6936804518712649908250))) (node (node (lf 151736094466066) (lf 118211393151171) (lf 679987) (lf 9372080992216517935150)) (node (lf 7046766631) (lf 8781587041621250719886) (lf 2056411) (lf 1044959917515800588)) (node (lf 11879686313) (lf 9224371956933029609626) (lf 3522875) (lf 846777891659677752)) (node (lf 9224227824150620029098) (lf 9150634525732254580904) (lf 3359103) (lf 7969930291925018607676)))) (node (node (node (lf 1646761) (lf 103916332548268) (lf 8389501029) (lf 1671244)) (node (lf 119859250946186) (lf 14027399367) (lf 958565) (lf 125356808634426)) (node (lf 11611234467) (lf 14698569875) (lf 17114587327) (lf 1044959918052671508)) (node (lf 93091568025198314593337364) (lf 122610245099727) (lf 3359067) (lf 1022435875822960708))) (node (node (lf 1207006484530044938) (lf 140200551866543) (lf 8523735143) (lf 98967589650476)) (node (lf 8338730055520019054755) (lf 14698520779) (lf 16712130775) (lf 139651802185806)) (node (lf 103915728511117) (lf 119311441649815) (lf 3326217) (lf 1022435873004388378)) (node (lf 12416508055) (lf 107598678076773038304280612) (lf 3228009) (lf 8191029986742780477454))) (node (node (lf 14026940557) (lf 6778626117) (lf 1958065) (lf 9298276000423524368428)) (node (lf 1368103) (lf 8707800064226900869260) (lf 16712114361) (lf 138553901154406)) (node (lf 105015240155279) (lf 104576584825608357357961290) (lf 3457325) (lf 1022421580158320678)) (node (lf 136901614280873) (lf 1908841) (lf 3424633) (lf 7010609521500759752752))) (node (node (lf 1237015) (lf 1035941177416278210) (lf 2007219) (lf 9371783757939645825076)) (node (lf 3825606697) (lf 1513254010252525640) (lf 14020088513050675216444) (lf 1022408384407977998)) (node (lf 3959857203) (lf 6241869901) (lf 3522881) (lf 1022425979412856888)) (node (lf 9224227823600260169882) (lf 892971) (lf 3473791) (lf 8117540274411494113342))))))
set_option maxRecDepth 524288 in
private def p15491 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16162d685848817173420545ab8bc2177a2b4c5e10ad1164e2f085928b1f17842d945798af2170a2c0c5790b1d159e2d585c08ab316ac2b345538b5615622a8c5ab0aa114fe2f2855288f3175c23c453d8baa11e2009c53f002514de29e80128a5714dc00940098a5600222bbc5770b02180c28c45a1872e08e404a81eb08ee13b40f6840908e6101428c85fb0bda16841b2483b89da20ea0f4c4f103d107be27881ee83d713c40f544fb89d613ea281c4eb0a05140627585008a3313b428c436589de0d921afc4ef06bd0d86277836086c713bc1b143bf875a0efa1e0c3ad0781226e1d9889a90870c1c4554169823a05a2241c3a30905210602e884286eb13dc1ba480589f2210229ac02b0a69148627a85208b9313d4402437789ee0dda0ffc4f903fd0dee27b837a86e713dc1b9437989ee0de22bfc3850afd02fe1db80be87bb0ecc1ee43c587620f121edc3b307b50f661d983d883ef13e40fb41f989f207e20fdc4f903f507f627c81fc842b13ac10a43c787620f1a1e4c3b107911436279850c878710ac1e1431b89ee1722019c051006200cc20e425b86d20272096c281076a096c247412b882e04b4095848f06330c6418d8010915f00cc029456d876603b42b648ad8846030c09a45f7897e113c1d983ef0bed22a61db841701b60512447c1dd11510b1600682c5111d22ae22782bd05f122a60ed80208b5f20342d7453b89d614ea453c499083e13f627584fc8abf17342af45618576204a0c8c1910ac113fe27584fe9033046c40c456d87de12f444d453b89fa14ec2b645878b9a161a452c23510b5228e2fa88a18a62094242dc4eb10b613f20cec17f0339227e07987689127224c009489d8026224c020489b88960f6a2bdc8350af50f0e1d884a507e60f0a2dac5cd0b69226627a84f902be090a44bc43f079d14e62ec853900250c0e1818885910a004a443c013110e031244ac499083e0eb40d881af018208041df84fd0bcf16cc2f085ee82b7056c077454b8bca152a2e8c5ed0ba211e22a3c5e70a8d224e2a0853691231b441bf86b0911f0a0417d45d38bc2174c23c488b896e10fc1a4888b068d223625b843f05f20bdc445c39104d6146442783ce8b3712ec19b859b079d16262c485418bce1502444c4f70715221e1388536910b14e42ec858a910705e4010409f80b6008204ec09f001602720b4c17308a205a21fec81309360ff427d488183da21dc1b2487f839a071c036887d8112021243dc0f90189120e27b8459058614842418372824717241bc841d063e0c74091811f002121e621382130a0121de2bb85810b5116662f0859880c3018401048758b0215da2ddc5cd0b7521ce224804d02de05522fbc27b07b115b62fb856d0a2713b4289847303d121c641a85e88b9f13c4116809510de07ac20485ce90df08b4408480b909a10722e5c3af0b95202625b843f0a2117e602c80528b9310542448378832317e42bd418f89f217240fe880b031e064442841b5836a004a2e4c4f9083604ac0968808862b0c5419c440b8b92102a436c43110bf0b0c42f45eb89d612e428a452d8a5a17aa435c1270839167e2fc859e906313e404c82c9106221a228bc4ed0a2d21a627c812d013207f2433c27b050920ee2228516902f113c41d435b89f2205a1abc357003a0d6a432c53b0ac1218e27c823d100921862ad813690bf113c20e42c1858a0b04008485d89da13ec42dc84510b313b425b843f0a250f4e1d783d290af0ecc22a827b09920f722e2c3b3076e03ba299c5330b8a102a2d3c4310506050c0b980ee8a5f14bc2d348558bda1682428c2c910a1214e01b809710a30b1c008483390661682427c5b90bf921361da83b7002110f621e883a90970c4c1bf835e909313b42894847876210dc41d48458a7617da2dcc5e10b71172e13783d28b3716ec2e6859a8a2313b428845658b3e14ee2fc85e888ff17342b241b58b9614ea05dc1050176036a0d5c1ab08fe06d2421c13f00850dd618b83749083061c0fb483f830a0722142c4cb050920f605d80d901ae12b40d740a19076107427b80a08507041c082814284b30964177828305020bac12982dc85df0a7414f82dc84b30bbc12c483b89f2048420e4839823a10f42a7c2bf08390d0e1a18341091d14d60a0804284e3179c2a740038006004c13885350b0717942c145cf88ee0d8a1fdc3fb0a0617a4299856d0b9e07a4203847887f70fec1ff847903d2174c2f0857080f701a403d4837802a0d6241ac5f90ad920ce29685fa906312341bd4807900e0dea417c187036520b62cf831304be14cc2c8832690570ec41e14829899a123a413c0c102da04d22bfc4f308720afc286847d06f114c6298857e904b062424748238a020ffc0f440cf819e0082410c4f7062e0e7c1618372903713dc18b839f05860dea10ac49d084e085427e481589f206240fb456f89da206c29985e9102a15bc29685fb0a2a145c23583f909f920560f5846d1029207e2fd881d8bda15ba40dc4ed0ada17dc0f584730a2920660bf81e8902f062409381f6902b07b41ff84fc8b8f13b422381170a26102c2fd85ed0b8d204e277831307020d7a408c4ef012a07b2407c16f088e08cc12885130af620362fc85f690170de424681fc90130de4403c31d063e0042142c3b308ae03b41ee425984b20a12402c4c70a41) (q (ReplayFast.packedGroup 6 0xc1c15e83cb017a0cbc32282df089e05e42718469022218120bcc42f060e0af41e580bd065e191416e844f02560be428f8155082e14a413083e5054611a20aac50509be14a2095c42f060e0af41e580bd065e191416f84170832113c02b8163006502f61e582bd085e0c1c2278179017a11a41ef811305460fdc1d8867b05f2077427a85230a3610740188163090e12b40958645025a06841e4412b837600c40b1826b057a073c1a3812b0966014402b82e106fa055424884d50bc617742dd852d079e0fe427d41558966125426a85e30b760f3c2218672825700c40b1811509ea08a40e7847d091a0c64095811f009605540c8865f040e19220c8c213040a1a9a0aac6590ce2110c0b7815503220942243c1e3002a01420eec307089e10bc05e8469057a0f2c0bc82a302260fdc33d82f9076206f40db848709e612a40ee841d0256058c12144878796044c15183f7037606f4114826b07be170415e867b05f20ec40e785b9090e10740b1867e890f0f2c27c8487068e1914365869b05ba1244259820706fa135445884fe8cff1984121467786320d1a330c031083206dc0de8051002a015c0f182df095a04ac32245b9845209ac2e0804b0d9a0d1c243841d022a00c40b183190cee047c2dc816f0cc1170625b8859109e17022dcc44302aa158c23f85b90bfe0f3c42c84b30dcd19ee1d882bd0a3e14a4254826189e606f40db834303b902f60bc83cb060e10bc15e844f08ca098400c805900ba06f417c82df036e147c32282530a520d0427980bd04cd098623283cb085e0c1c227867b04c119f608d81548cf70af427a851f0a360be4314c15f0c52191416f865180520142322c29d100d18a608882bd04ee09d40108089068e11f42468489017a18a4321c26705bd190625b8859115616ac2fe426182f214a4279811108ca0c1c21782bd089e06dc1f281d70956008414e82ef05be142c130841d02ae181609c817a84c310bc18382bd00420a7416f8261076e105c1f381b300f2002c035804303fa05cc12145ed816a03121f3c13d01b10f960dd81b7037a14a427983cb02221194183842f057a0b2c22782e50452078c00e808d03ba09dc1a0850106fa0e1428580bd04ce0b7c31483b7082e122406d834705e618140b9824303fa024c2f683e50e4e02a438043e58c82190c36b83e707ca19140cd872301521bf2322c8850e31190e321871507721c32321c19b0ea60c943a746418e3e066c3ab45ed89121a4c1a38391075e17b442c85fb10aa1a3c1f088d30d15181624483af045205ec021823b005619443028641040a19f433d86870cfd19061d786430c8a1904343c3e10bd91816101820f0c09194639380a30e6d18a61a1841d05f204e432740bd87620f141a1841d091e02f417c80310631140613b84f3057a0b8416e850d027e193c17c850106850d0628284a904ce0b720eec4f3025a201c28282dc82f30f2c183842f089e149c29284e309be11a40bc81dd111e09d436241dd857a10bc183844f0032016402e817505f20b7c4038253068105e60ee8307089e10bc2348111057a05e413b82750042016402e817505f20b7c1a0c341048620a4280c3b104cd05e60ec83cb060e113c217846902220af411481cf0ca214040bc888f05de0df4314841f0c4918a6343849910ba18a2343c6c90d0e127442e450182da0f2c15e82290c9e0be412c837d0a0119464158261100d193e0af805902f51406280821311461944327849910b9228e20f88ee8a03228c28088a711df109c32748ed842213fa414c4f9031220a2475c08f00f9238e0c488e291d308d441d457d88aa03ac1ee455d8aba15f2439c23110e5220624d888091cf062411e81f891cb10841e041eb82fe080c0f548e38476180609381fe8b1312c428a403f860a162401f45a98c0217cc28b851507f211ac27d41ef8b5214bc43a860103dd23860c38075039e06ba46fc455099209ec1ec41ef8472145c28a840508e607ba46ec20b0b85236e24d84fe91b304740a348d7895a123a46ac11d0839234e18983608783097c1e040d581aa06ca174c2bb08920ba244ac4ad1129234609581fc9173115445c48cf895a20aa466c34f0671232e06a83c4901f112440748c9889214ca463c04d08920552405c099012e07d440548c581aa10dc1e445658aca16ca461c205023207b2460c45d083907de09081f6917f061c2474885910a0c0245ec41f093213ea45dc121100922e613d82f4916f109c10984fc908b211427e443589fa21c40f54261886a098441548b5839e06b2459c02f00a122c629685dc812302441ae48ab89260f8426a48a98a6e154c0704577847215dc2d04897805e015240cc4211031225606a81ac911b17ec42a85b2911715942814881884e140a1fec8550a5a0ff243cc02f00a5212e21284fa90470c4c1afc2bb06bd206612f83bc901f045c205480784a60a02269c34f09a516ce15b85b28bdb13b444545e589da22322f0c4eb1129048e27b81228bbf13c444043fb89d60fea2ecc4eb1045175e1d888a88b370ebc2cd43fd89d60ff22eac4f7100d1736276880e8b8713c440c45c1875e225a2dfc4eb10f116ce277884a83db13c40f643bd875a0ef21e7c3af079d1456276851487a30ebc1e8455d8bda15722d8c5ed0b6100262ec80088b5b17642df45578bb2155a2cbc5ad0b2d) (ReplayFast.packedGroup 6 0xeac20884150912122c17b825b048601cc027884c8acf0e6c1ce86b48abb043406d455980d61546015884c8a7f12a4286414f895a053a28dc25304cd0be616182f88a270e744744511857e0dca207c3e1081d141642285108a031f5c05387e889bf0e8429044db909a0f72065c0cb07c90f7627c88248187108c0e880c307b90c86424840503d1067e2b485ab0ba6067c19084d6833b07440ce42cd859a04da246c4d1064d0b4e16985850b6d121e2bd825088df13d42638278883304640f4440f8bfe17f42da85ab077e13541f5c0c111690f960c3882f035a023403c41f583ea17f21eec3bf09aa16c42ee43db80fe20fa1ebc49d041613f20a7c437119503860a780e087ab115c0b243cf8b160bfc17282588797114c29041718a6e15640b84343803e006c1ac434180d201e218cc28f0a710c0e265845701da0f6a180c40f0836050a177c43b09561432037c06f091d09e60c2848e84ef01dc000803a84eb01ac03c427380560112130c18d00210966014805700a507c640688350a25072e2458481039507762788163081615cc2ff851282c711bc23a8139909204ae40f81e8823f042c06d403f821a0362016c2970605001e2278307085e04ac23484e3000e13cc2434007860e113c21781bb057a00fc17a82f9000e107401881dd037a00b417082dd00ae191408f8676805b0df42278307085e0af401f82f505f204ac23484e302260a8c003841d03ba0fdc0f88163022a0f7c01682430452073c29186dd0dbe1a841038491027213fa0fac5ab09a907c60b182bd0cc107762278307057a00fc17c842f000e10740b1803105ea04ac23482a304f20fb4321805700a1047e08f804282f3191c10986a282eb157412841398bde17a42d5883509aa11cc0f4412b889e0c1c15e803f05f210bc00380bc807f001c2178307089e00fc23480bd060e113c217803f08d2147c00382bd05ee04ac26f84db02aa04e427c83cf048609d40ba888e8273044415e841d02ae04e40db8343025904ae183844f085e00fc2348007025605560de81b9113504ae088851f057a14a4279841d02ae04e433d812a8273006414e817b02720b7a095c2bd0a3e14a4095815504c104ae15e825905ba09dc133403f857a10bc183844f09c6044c01f82f7054604ac18382bd089e00fc17b82a309c61194003827b04f20f541eb82bd089e147c2178179048613e420e81f103ea14a42bf83a682f3113c28f81670252049420c8011031a05e4247831f074d05e6183842f057a0d0429440e581ea039201fc44f05e600fc0dc84cb07b900fe271851f000e0c1c21782bd089e05e2003c2bd085e0c1c22783b307621224240800709c6044c1fb82a303ba0bd2003c02d060e10bc227846907620ed415e8007007e09ca0d0c2970f6500fe17282bd0372001c18c811107620edc16583e7007e133c0d082ef0f661d5c14b83ca85df0a6c07b83e90ace14da0d0c7450ec61da407e829707d20c042b3858c807f0edc1d8811107ce06e416582e5007e1d143b1876901fa0a5c442403f88f604441d982bd007e0be428f8529091606842408485025a140416d83b707620f9c16582e505de1e943d9875705260f2e079888485df0a6c07b83ca83430af413a81a105dd0f2e0dd82cb05ca221439580a90e090c6608883b1076e0b2c3d787650f6e03dc14c83010b16155c18c83e70ea602d4071431987620ed4139c2df053a099a01fc481090a0ecc15e82f300b218a2003c1b90222105c24582bd05960b9417b82f500b2057c327851f00a2090c459812f004600a40fe821b027614a4267888f050e0f941f580f707d216f42c1853f01c6001c05a82730ea100b6183842f057a0b2c22783cb005a0bdc17a851f06320ec42458417091212040ee8469022206e402c815f0c9e014412188b3025e008c01481fd043614a4447828707ca0fac1e687a7007e1bba1f5c763007e1ba21f2c7b3007e1bda0eec51f09c6044c1fb81bb05520d240ee82dc86330c1c15e844f005a0bdc17a851f079610bc05e846909c605e60bc84f30a5105e608984e30a3e1074018816300a2090c00c801500ae06f40db81f103ea0fdc0f182e1095a23442478367074d02f602c815f113200ca016c3cb060e10bc15e844f017a0cbc32282dd005a05e426785270a4a138c2348319111210721e9c5510a6d0f3e27b8899074e0be218cc2bd07960cbc32282dd06fa09ac1658229076a0a04143831905e60e9c1b481bb09760f3c1d782e50c6a0c0424d858b0b5a18dc21f88590bca21742ff841f0b760fac07b83d2879f1cf4051872a879314dc2b383ea86330f2c19782bd0c8a0b7c02e82f900520f220bcc42f060e0af41e580bd065e191416f844f06320be40148179005a0f941e7811305460fdc1d8841d090f13d429443e5885e0f2c197864505be00a4279841d076a0a0415183cf88d20f260af8050863310bc18382bd079602f4197864505ba147c0eec52903430e141d341918dc60f8436d4179857a10bc183844f0032005c02b805d05f211a4095c67b07ed00b62178307057a0f2c05e832f0c8a0b7c16e844f082e00b409582f90a3e05540bc81d90a520644021801904c1064620b842f027211a4151826082f310bc18382bd079602f4197864505be113c0d081790322138c0ab84688343005c00a805d03c6138c2344191885e))) (q (ReplayFast.packedGroup 6 0x522024c05d0091095612a82688ea31f2405487d486b708ec1ad44d7896a0d3c26b474b80be010a1eac0ed07a917e60b285f902d51d1640a84130b9117ae11a839b0bd519f611a83970a29145e15e842f1086130c17043e5846a0e5c28b40478056011a1d4c187075201ac417803f035d0ea60c383e501b2006c08683a88a6f03b413e81cd038e003c43e4443824e2012018c89700aa00c40fe43bf857e10bc29b4151883e12641df40e38cfa054422180e2887b0afc21e4405841e05bc08b88ac87f317a420283f88e4f048440a45df823a10c420e42a3872e025428b8515080a100c23885de84fb0a1418182a304f91c4621882c3102d1bbe42288488d970f5c43888dc841305fc10484188cff13e4468453789f2202a250c0f70a6d030e25080c2890f080c2434649802a09d231cc29b0d9517b610285ec880312c433f41638802058a2bbc3970aed175e20685d6820b041441e457d87621922006c2c70019005e079801687fb0e041fe4087896622aa034c08700d1146e265857c87cf042c1f3415b820e056a261c0290c710a7614e851a8797130c1e546e9895a2312373c0a9015a1f122bac23d1029125e2ba852f06c5067624b819c890f08ac243861c8dc705cc46c43f9906a07a209cc3f907fe04e236ec05f00911b5e06b88cf01b11b3625283c485db016c17688788d97040c29c46c980ba010a353c05f05b209ca01bc59d0c5500d601b803508391a6e22782bd085e10722eac5d5012e004229fc4f9117d10ce219853e8d1f180c28b468b86ee0de418b83aa8d0f0c5c1d08372801b0034007831d01360de2021c02b008519fe24885048cf70e0c30f459b87c2166a2cec3810c690d460da859d06a101c62a0862880df01c40374677804a00f2338c08f05560082330c2a10041184e02f86128cbf0cbc040465986d20e2a133c2a904cd194615182808c93061446b425384a60a741314645859e00f2314c0270079021626283a50c5101160148057008901a60348084836f06f40db848e8b6301ac2d842778a8209da320c11307ed18e602b80428c531164290461d840608ac2e14617892213f22f6c22f023207c2177c21d05dd05864488381070618720acc15902c210722a9c067033201da19ec08b067a021229bc28f079a14dc2a980e285e30bc445745b1811e01e22bdc019106d0bce17988788ae7050c0a4805d00890f4e199873085070a0c0ad81c8871307642bd4341805e2132121c3890a19013e02787490ef2066c38840078a4e001a0fac1d90ab9065631c87a505221eca06dc3d3113e1d5a00bc19b0bd9001e0fa8007002e1862064c0570ca1005e24581f5000e032409e8417002e07f41da83b10486099c3148645091611ec0d683b10ef21e142b985b10406185a064c0170c52001c21d81f5082e051c3228640802f07d420b843b0192005c0a4810b028d005e21d81f50192005c23d850d0c52104413982d901b6042c23440db882e05dc0a140c9876210ec23d81f5000e105c24583b70682032400a805d0c91032621d81f5000e0d041da83b108f6143412182670c52008406d813d04e6156416c80c9032a18e4125878481b710ec0fa8007076211ec314841709160edc0a480db035e023c320824b0f261e34327c4d10c65090e3148007087611ec0fa850d082e122c1d883b70032007400f828704860d0406486498292036c13a81ae8c8317943c240c9891611ec09e8559035a0654064824b0f0a1d240cd85b0832b122c23d81ad0f261de402785b0819304bc09e82730ab21c3416d871f0e221c5407d8195077203221a0c41709160ec41db847b028e050c2ac83408487122c20b81f503fa001c32086450ef2148c0b9824504861dea322c48b082e07d40fe852302e6091c12582430f11190e013803a8c8307d400386188c53001c0fa84650c3318643bc824d0ed51866125824f0ed9047e1d883b7023d0ea603c81ae868306bc06d41a7810e0d02027c04f0e260654386404f832e06643a5400787520ecc1d8811307ee0abc23d843b03ea16dc20b84650286069c0a382a30032148c231850d039e18a424481cf0902105c24581bb0692186400381fd009d1866208841507620ecc17a86190c6e159c3c8462987620ecc30c876d04921e22309c2d900890ea62f28628800f09cc1b48007075116c61d883b30b62184a31dc3b1076a17021e9c0fd01ee1d12064c3d3019118e614c82950f3918b605a88868c5307d43c98523039e0ec41d986198c6618c43178637048a1902307c2cf113918161d883b504d109de2a382768bcb096c31945c185b609a22dec1a70ab9059e12c81668b7316e43ba80f50ed116e608080f70eb1078e00b801503c516de00e801f03c515fe15285848abb0ec41db855c8927074430641f58afe086c10e825b0a4607d212dc49307c2096a249c3b30c6107d61d883b30c6218bc30686370c2a12cc249822f03a207d442c45b18c220f8430742eb8176072a13fc48109120ecc1da8349068e0bac13f45ad87620edc08780da8b1b0bb412c458587620ed41334583829a05c22bfc50b0afd0b5616a82a504c915fe10d821d0a4e148c20a8489076618ec30986190c7208bc42c85fb103a07ac0498379012a18b22bdc08d00f90a9e1d883b5054e099a2b9c74907721df2187c783049e1dca12dc3b10c5d01ce02f830e809f) (q (ReplayFast.packedGroup 6 0x204428b862b087212ac10c850d06fa062426683970cfa19fc2fd8093105505d6107840502de05d2408c8110f9211e630a81eb0c19101e419835e83d708bc25884ed03d50c860b184790ba621d42fe832083d707440bf820303d6067c0b1c40702c507ae11785710bfa07ac0538588908f082432e4811806a145c21c84ab102215da1e8c3e107a115de31b84b10c2a18ac3058447072e02542bb81ef0402234c1be850c9023145c01a86370c2a08b425884510fb318ac18984f3072e19f404a81ef06ca17ec158881d104e1f5646186068b3b167435282330cc91f2601a86368c1318241ce83970d6d182636983950d7d177610382030d2117462e88691041e196a2e8c211042618fa2dfc45110d51676117822b0ce9145e01a83fb899e14a21edc2070c110efe04c809710990e963e48646850b08c4332427d88b60e8c13e4247869e19aa0f6c2030c1907962cb81eb0cc5026e326809b10ca22da091c34f0c450276108860c806b148c31a8035013a0afc2268247022a183431186150422074426b85dd0a5a08544538607108e18ba08ac4950c1a188c0e88311096a135c2e885dc81371ad432688730cd500d6123809d089a125431180350c2a026c2f788b70c0e1d941df8768813712d418884c710c608f41954035848e188c25a834f0622064c24a8207045a00d41be83fb09fe060c2f783db0b2616ac2a4832709ae134c14a81d3036900d61238623092a131c10381e5013a0afc217844d09ea045445b88a70c0e18bc09183b10afa00d418f809a822b131c25a8311057e113427a84cf0bde17a42d5883509a617942a7811503da024c1bb83910a3e0ef2123c09d057e0e8418b837b0126113426285210d0e0df424a83bf0c2a081c27f85e9106a165c22d860a813b148c123809d0c56167424a860d0c4608440e8881109fd027629182470c56167404e844d092a1854306821109fe17a42cf87d5050a218a123c5bf0a4618ac2ce83a50bde17a42d5859f0faa133c1ab85230716188c28b834f09ae147c12345bf8a4618ac2ce83a50bd2167c3ea82850a2f148c1c588530c420c1c28b43a58b7e214c3034285874a188204ec52303ca0a14111820703ca0e2c04e80370c5602543ec432b87220ef2142c1e50a4600dc315885306560a1430345d1903a13c4101817f045a11d42e8486f83a2237426b866a8fa319343e8863e8f8701343e147bd8402084433c85750c7d173e11688350b9e1a2446e866c8cd3133c1ab82090fe20d3c3424315898e125445b85f50a6217bc2d5859904261f240c48863047a0e4433483a5062a135c3de866a862b073c0e881c90d121a1403f834f096a0c52334c495116e17d429885e90b3e084c43781d10cd21ef60b787bc8cd319b43ea866890df1a243ea86828f93199433c816f0f91208e24a88b70bd220d4109882290bb1a643e88678907b1a743ea869690470464437822d04121a223e5c34f0fe11db602683990f950ef62d58599069e0ef226dc31d063e049420e43bd877a135a204c42f060e1db21edc593092a01dc19443bd839e0f6c19c432b892a0cac26d8646865716fc2f488350b3e17bc109845b098e09041c8881310461024195886f0d32021434b432b8b5616641a784b510790a1624a88b70bd2173c24a88b70bea14c42f4859f0bde164c2f8855f0b6a109c1098185062610bc33287d502de045c37486970462094409a8039039e0304427825d064e0cac2688075077a06c4256869e84df09ac13782850dbd201e11687f28f23125427d85e90b3e1e44403869489f722dc27d84250c95214e2918495006e18d4315878909b61852427c307057a0b7a41ec31509ae01fc41e484584be1a7a40bc6950d3e210c12f881690871a8c45e869e8e4f086c393483d839e20fa0fbc189047a086c0fb4837840a181a417c16f090d114e3fc80910fcd0f6622983d89057215446948278876001c46a48258232081411684968ee713141a240918b6e02420b2c3110ee503a6093845102e613dc11d88e302ca026404b80e9109a214c2ef48178bde20562c98326902317bc405c5ab09ad1ba621388b702de045c37485f0891b206412f848c878b10ac234882707890bde26182f6875311ec1d883a88fff105424744db840e1ffa23ac40708ea07a20fdc1ff03f6061c113436f812e0dbc26d44bd897a0f62403c207100b0e0424d87ff89fe173c2f447d7818204d22e7c8350b3e081c1c085ce8fab0e043e643c784ba0f1a3e8c1d109ad1f361ca88228f9307443de47c58462231a3dec23104a11e461b180a70b651e2611e8764848f091c3ff44138312104a2bac1210ae904a604a8758824b04a4092801080df01bc04d45978456046c0f643bd88460ef2166c4290abe0b34205453d864e165c29e4105820a06aa3bdc317091d134e24a84d289af125426b477988ba0b0c20e44d3896a134a374c55f026d067e24a819e86c70dfc1b1445b88b609042e44497862602541bf82b7092e2042304c2050c11098e374814f0afa095c1314773896a2332154c6e9029e098e15482628edb0af417040d5895a03522a7c42f0a9d140612685008dcf1b9c3e880b10f791da60908187042e07f23b2c21711751d66189839505760d9222cc45910c5104e11e81ff0826218a300c23f0c010d8e18982b706c515ce3e687e5064a1f8a0a4c5730056) (ReplayFast.packedGroup 6 0x5bc08c85630ae21f1446186bd0126206a0d5c1cf04be12542c785930782206406084d1035601d419641d380660c5c01a8495084a212c2f885ef0bd217d42da85930b5620d429881d304a2095432a863d1032021c2cb80a707be195c0aa87e884ab230c0b780930cde0dec28080a304be09540dd87d283a716d424a81d30caa18f4246811b08ee07a20e9c4750b6a13c40198317092a046446181e9012611dc40d837b091a0ac43378191901e1ae204dc17900661254267844d0a420e8c1d083570fe20d3c36286990c9a046404d405582f200cc01a84cf06fa0e0c351865b0ce613c408c816f032201541ab86c5069e1e343f0851d0a3e118423380bd05f21db435e40558ce6131c27b831710421a1c2be86bd05921b6412a804d00aa097c3e3419188520df43c384830fbe1af423382b308921fbc29982d110c104160718495020a06441c1884b0bde16ac0e982f10066116c1d0822d10b9074e0e982f1845a1a920e9c185045200cc263845b07220e8c1d08537045a1a8434c84b306220ef20c8c22d0d4504160718179006612540e98383109617bc2f485ab106a04140c882f10482211c35242f182f200cc267852908b60e8442e86690fa1064634986790c7e116c12083a10cd1041624a80e3006605e40e98383109617a441a85ef0b5617c42da810509ae064440c84d508e60bc412086a508321972178c4cf05e21fd429483cb07da0e84360419189ee133c1ef830305e2090436386e1062e13342be819085e313dc26787f30a52131c22d83a106ce1b0c2be822b810e1b02082c033099e073c08282410a5104160c28529098e116c0e3883f074201a408241d3899e1b9422d824107420d5c3e586c481c705e401a84950d2a1acc358864b023222dc2f885e90bea11fc41a853105e2199c11586e902de165c0f4802704a206040e9803d0a8602942ab80e285e300cc01a84cf08b609041d083570d560d3c11687f0848708cc19c4033806612c4315824306290b4e0b785cd07d604d2121c67d072e22320f7c4090c0d00ce31b852303de00cc1698121062a090c01a8161092a062411e81ff012618ac1b1852f0be61a6a169c1ef062a089c121c03502c200cc10b862b006a125416984130722090c2d941ef83de18da0fcc42d0a1907be2918315006600d4267816103de14a40fc862b006a12541ad88e70aea024c1c241f9806a0e1c0b08033047a15d42e887f283df0c540f78033030e08a40fc80930eca110c01a8161092a0bc41c2c3630a5e17cc27d82310ce50bc6118866c83df133c29481ef006a058418a8033092a239c2ba82d381260d8c121c52f0be613ec31a41ef806600d41c381610da61b4411e8575070a1fca019c615006611e40f782f1062a087430388250c5507be01982f1062a090c189837f03dd090e01a81eb04861a2201cc42104be10b4279845102e6209c08e82b10602051c060803905a60f021b0c2050232111c2e6816f0bda073c2ad87d703590c5601a861e848712ac216824283df02541cb81ef06c10bc601981e3899e02162878528806700cc31b405783a220ba019c523006618dc1118853044900ce2678529087200cc2e885dd025e1ef43514033806a05841c3878f09ea1254267844d062a10c402b82f10cf21a8c0e884ff0fce114c2f481e3069e167c34c883d010a00cc0dd875085e300d40b082f10d621b44339811b0456125a178c49509fe173c2f44057886211343c784f508b609042ef811d02e605a40a3805705e10c5622683db0926128435183150c8d12860e88035094220bc115864b0cb6109436544a18ce6208c31e44938d2219e4411863e87b700d40b0849508b60e441ed86a30d3a1a542b284fa87b700d40b083870482201a0bcc3db02f110e6429803502c218d43c8862a813b027431a4409842618d21c2c2130ca50d96227830708d10c862768320867712c430681d10cfd054e41b8163069e0c4425884ed092a182c303811b088e05bc42481f10bfe17f42fd85db08fe16642e9881d09a6054c0c085970942028c19d4339888e212219bc31b09b60de217bc4cb113500d61b280350f92188c2588235073614542fe85ab0926135a01ac5170872133c1b28357006a12ac3e482f70432143411a8385074e188c1cd824b869e12c428a87fb0bfa092c40542f78c460d3c1888035046a12c42558439073614542fe85fb0b32207419c833704d60bdc2bb838505de028c3ac42f7806a08d425885150bf6207427984510b7e0afc1c2882705ee1a2c049875885ef0c1c17b84088b7f12c43ec8614887b1b1445b864c86cb1f2411a84cd06ca0c5c28b882b057e0e141bc837307221f2425885150bfa16ac408843c87bb0ec425483dc887b025c04c843909620afc27b860d03a20dbc42684a90b7e18bc33f8087087a112c318482b8f9211e4408c365062e0afc28b838506f2024c1b9839108721f2425882ef0956143410c82350fab14542fd881d0eb31f5430a469b8c6a23b430645e58c6a22f431743d1896611041e8440589ee114441c43658f92101425888110a2e10e4315860d03a21a6c10d867f0c1a074427988e301260c4c2588495099e0e5c33e85fd0bf616ac42a84d506ca0ac42f285be8d3706241ad84f30cfa17ec42a867f0242001c0fe869b01261d64310467f8c16181c10785cc82eb07440ba44058962)))) (q (q (ReplayFast.packedGroup 6 0x1094053843480af13c433186910236212c21285e9106a079423a809301c6206c15888c90d050156006803306fa0e0c41083750d2219cc35e889703a21f0a01cc495006a00cc004800d0742116c00784cd024a0c5c3b9834704a606ec04181c100f615cc0e886910706212c2f4883503ca024c071841b058e0b2442880cd017d003e34086b10cce07442e184870ae221d40b685690bea067427f80c106fa0c04343400d801200cc27b8035030a015c255843b000e0bbc10e800d02421d943b48869012e0dac1b680a1036e117c0d781470c9209ca006c0350012015c10e8033001e0034177837d000e015424a862f0c3e097c01c859d092a18dc30586230962111c188834f109220542fe400f830a0aa444a80d5001e075c03c405787f6003629180090f12015c01984f7006a131c131800d017a18d2006c0350246125404285f10b6a00d418a8123099e0e3c02b8357006613dc00484c704c6061424a800d04d201fc04380c3024a18bc12f881910060f7c26883e1069e1fac0aa86c2818700d41c7803309ee002426382630a3e05943fe407f898e116c120827d07220e8c03f40bd806a02f424a820707061a64188834f102d02f634a82070d61015e0048033062e015c00380bc80af00cc1d0845b006a12541c7805706ea024c30581230c2a030c0bac2070c69030e2cb88750bea021627f86348013181c267818100120214113850902ea0d5c10f803309ee18dc311833b01860d3c093823b11c611441d8841d046a0e6c1b88800830300240428523044d05d60198009010a089c0c0821e818712c419d860d0c5e030c1f083df02e9060618b850b0a0e20a40a9c3bf063501be27b84c507421a1c1ba8415059201ba042c00902a608642678607010a054c00482190302125431a86370c4622dc263823d062212d42f7832b0249060601984cf00ae14a20bac3030c61054e00482250a16054a0b2c1e30c3d054e0b2823502ea18540a980930c0e230c43a86030c460e6c2c441538c2a181c11a8009040200d431181190c3e10a40ee823500120894284803309ee18840a982c308ba0cda0bac165046a12c4004822500660c5c02a841506360dcc04983910fa9059631b80090a4608920b1c22d046a1a920abc66f0eda1ae2092c44d0a4101fe24a81250706212c2f885ef0b7616642d5807f039e135c11586c280ff07240e3807f01be059435a86c307a21b02092c6c50d7a1b7c36c8311069e09bc220859a817f0e8418b84c7068e020c0e180bf0021038e18b83a106f500260048033024a038c0ab860700660d6c24a820f0c4618343058311069e12d425581630c6e07e4223823306fa21242fe85930b560ca447084d682c7062443488e7047a131c1b7874482af055c306820f0c0d038e30381250a4618dc11a80090312049429180e30c6e12c41ad831508520cec255860b0c460e6c08b82d30a2a20342ad40e3824a148c31b8235006600240928157062e13341ee852306b60cec0714157831201541db8417075207f2071c033006a19d407186db02ea1a4a092c1ef001200d4267852906b608f409281378462182a092c38f0fe6048e33d863480af08f402b40098c2a20dc004860680ab13dc18b84cd03a5002608c8055045e058c0f584b109da125426781ab06ae0c542148123024a1a143318311069e111c0b785c7064221242f687e105720ad40c181810bfe156c2c8846700120b3409b83270fee150c3224125824601540c88315085212c4255818506c2182a091c247006a01540c8842d03560c54091822f023210a40ee84cf06ae00cc27b824b0c460d3c0ab878d04121de418e831f0249055e27b8481037a1de40ab87e1049e1f92125c4cf06ae143c2b383ab04961ad2091c055045e06ac267835702461fc20d5c191092a00d401984f700aa08bc0f58317099a06ac104824683bb111415981dc848f11e402a420989ee15f40e983b504d21e2c0f1c25f0c5d074e2558278835712c434084ab030a15f424786ad0766108c357840f10b106460f1805580aa0416291863681c713dc18b84cd0d6612ac0c2857d091e1b6c1da825f04d21e2a05ec4ab08dd026e26284de80ab041402a8087845a0a1202bc3a1089a172202ac10501c605e40198495099e0fec26380550136015c2758383084a212c2f885ef0bd217d42d588350a620e940f2808706ae21bc342851f069e029c3fd408787420c5c23a81e50126206c1bd82b1010e18fc30e863c810f0464104840b0cc6112434140578d46196c33980570d2101560c28179006a125426784c700aa026c0438357017a191c35186990cca10a44258311069e045c0b785f1102e1f842af851d095a119423383c4817b133c1ab8035017a19341a7838f0ff102f628f84cf06ae00cc01a8495032213ec21e8673069e05bc3fd878d0fc214741cc846108ce02f417c86bc8323046427885f10bde17a42fa85ab106a14c423a88c303d2024c23b819109ae09440b7866a8323164c2af84290066073c0d581d308fa12b41bd866f05620b0c0c841d3892a06b40d780c100ea04d4194816f048d021e263809b00aa05e401984f7062e15f404386470cca1a7c421842902de17bc2fa81ab1141021e263803309ee0c5c2be83a1006a12540e9865b0ce61b64214825f04aa163c2d581ab1032021c1ef86df07b2055412987e284ab) (q (ReplayFast.packedGroup 6 0x1e740da8025850e0a5c14581c70f3d005e00a877d049e00b200ac0810a820054023876f004a005c1388547049209343ca878b03e600fc0218535025e001c3a78223032621ec0028076807f005c023876f049a1e2c124879503e602042a38541082e1034376803f007609dc0008193043a051410f402580be016c3768703007e009401d408982be22ca023c4670029005e39d80170dda005404085410c8600fc016c4670edd005e39d8017014a1c0a00bc73b002a163405387a2802b03843b080170ede03d41248795008e052c0a68703019200540708761002e1dbc07a80890dda00fc0504015802e1dbc070876101ea1e741248795008e0534381814b1166225c00c801505ca00b43cf84e506b9011e0448415081a05c4126812f007e1e2c37684c30e06029439d804703e60b742858224807f0ec41db812f026200fc3a74017802e1c0c0578795048e06ec39440178102151c072874f002e00a4426806304561e2c0cd8076802f03843b0808104e203943a780f3011202d42a08415081a1bb416f80170f160444097800701420314020819303c61e84111838d03e60da43ca80b30f4504463a780f300b204440bd814b04810396088808107620edc2ae80d907ce064c09782770dd9005e099801681130a1c0444081810203860df81b90e5202ac3ca408987620ecc3ce8297032a1e7c273864081031d8404080e501121e940fc824281130384044811300420a1c29540e581ea03dc3b784650f490386044801901c203cc07a874f03921dba070c01903761e542aa83b1076614ac0fc87a50c8207d4273874f0f3e02d414b80e10f3a016c38140818ec215542a68481091612141d9847b0e5207340328081065e091c3b780f504961e8c11c8019047a04b429587030f36053413680e4847308e40548702847b12042458485076611ec00c805b025a08f42954239814614ac39d82ed0f3a0bcc11c424b865e0ecc1da8331066a1e7c08a879a848f02a4381805902be22cc051873a848703dc29542418e9e02d4454423d8f3a08e6145879a84670f843d241f9850e07e414781c7838e1e6a08fc48b08f604ec0d7811e845700a4420421d8b7a157438a819300ed086e05180a50df101ae1db83b5005e01ac00841a183420a6c14c87ae834306843db421987620ed416a42098f660f343b141f9852a0a6c3cf41f787721d4c192870c83db142c11341eb864a1c7a0e1c1c30ee107960d3815a837b0ec41db81bc83c71bb4168879c83bb03640d1814683af1c8405486fa83a71cc4051874283a303ec07f8746839f120423d846309d1072e16b826483930ec41db810b110603620e3c3b3076a0cfc140415b8902122c1d983b70392056c0e541c583321d4a0e1c70f064a1dba0e0c3b1076a099a09dc3b1076e04ec0dec10b01b106de170826881431bb4050873a835701b41a0409f8556027a004c0090c65067e2138616833b0c5c288419187de12f2065c84d09ee0544247831d01960042095c4470255063614f8280831712e41cd8518830711b427e41678976059a0c0c4f70ffe0dea0bec3b307620fda0b6c119041a08bc095c53b02da11b4095416d909211ac29d410f821e03620b3c4410b9504e625b8504824b13dc3bd4033845e04e401983f909f9013602687cd072a04920b1c4310dc50546004815082af09ec02b88b90a36020c16041558702204c29785a882a3129c31941498ac20e04445412990ee04a2048c451012104de16f838e824b16942c382e8822b0a841404105873a20ea071c0f30c59035609f86c881870af418382dc817f049c46040bd82a2179c45e40a19126190a049c2b7081501be11c806e812313dc2a74039893600e2043c42f109d021608d81e880af132402b407f911a146202ac0550726101a037c5a1103e0a8a02bc27b0695015622283930a3100d61d6825f0a7900ce09c86ee80631b5412f86ae801f07a44388502801b0c5c41440098066015c0068009000e1c4424a8033001a002409084cf001e015c10d806f0c4601540e884d70bc616d41a78357006a10ec0c481fd02920304393835b000e13dc1d580310c3e23940ab84a908660dac1ee81b7038a1b9a037c033001e015c00680090436048401a843b031207f40a480c106b6125418b84cd07ba01bc00784b10c6d01be30f86370c1618bc12185af11c9015e2678529001f002400681f7001200340908033006a0624263823d03fe04941c7812306e204840c4823d03fe025c04c844d086203a405081370f2d003630a800f001a045202ac00d0c19003e007861480730e0c425400f801a07b40078163001e00e42668033062e00340048055000e015c03781eb0c6d01be18b84f70cc61a4c08d8447096221242fd881d03ca07a4049817d1036123c34184a903ba1084346405780ae0024019800709ee114441382c7059201bc283848e80df062c1304057806600240068007087613dc08e877908a205cc4138143028e015c05d816680af001c27b84a9019a123c0c6885080ab133c00785288073003401a86b303d61a02007c00d03da08b400680390446003a01cc50f0209003e019800d006a133c1c7806f095e00242188495006a00cc00683a108b6003c26784f100720d34048805500ae07440bf87e90eee01fc30e85710b2615a42d5819f033a136423880c107be0f1c193407f8ce6) (ReplayFast.packedGroup 6 0xa541e4401988ae049c11d80ed11c600642fc802f02d5024e0d180d68083082c0204057862e0e7c02b408d87621294247408b886e1b32041c0e707e20bda02bc8df10ae0424075827b099611540ab834500ae020c04582c1013e0bea044c4ef012501f61f9814e80ef081c11788490bf6207429684ff08da176203ac39103390186155806080e307dc000406d89360522035c4f9017d00a6156802880cb143c032402b830e00aa031c213033d006611d801880bf054429f405d82a206b2029c151036501460a881ae806b127c01a404782a21782021c13d0d910106296881d02fe0f5c1ff81e8806712e4019403f8946143201ec151036100ee1df81248057054410b81ac804f10ac1f986cc803f081c11b801e8047112c0c8401f823604aa00ec12704760f5200cc8e30312219c07684cb10fd00162668151030a0492001c48109120d2414f827e80030014153800507620ed41338005003a0ec41da85c10002000c07b801f0032000400180fd003e03c40808027037e008a013c417076210341db874703ba1572011c3b3076e03bc0dc80230e9a02ac391402387620edc06c813b02c5006601185b90e4a028c39a80a901561bfc00c875e804706fc2dc81bf01b604ec3ae824503761d7a001c00101e2007c20b83b1081a0edc001855d01b2068c3c98027028e09143cc81bb0e62074c054870b00330164044400381b606e40df879901561cc2000c01f0006000404682750e7e028c0d3872c8003000c01587a9000a007410c87af0f6e06841d883b50e360c6429585430b16151c13482cb05b60bfc37982e50001004e038852a800700141d883b500da007400282190342007c0018023003214ac00985410b0218a410c803d011a0c1401d403d860a1c6200cc0130b020062011c63b0009000e00e800504320684015800305ca0ec41da852b002615042a385810002170400cc00504320c143784001803a0014020803d0cee04bc011800100ee064c10785850032014c0f687008007001410c83b1076a09a416d852b002615042c082ff0f4e1bc4314873d007a19dc0018705066606ac3954027800a18ec00e401f800a00741d883b5004e007c01f85c10ded00fe002801d004e007c240847b09d20ec41da826905b61bcc32786ea804f120420b848b076210341d983b701e2009c080810301fa03dc3b587490eb6036409d811f034e0a0a013c78501fe03ec3ba875703ca047a00fc005003a08640d0801f0f6e1ecc00283b1076a09a414e82cb0f5a018c2c58304803f001400e8219003e1e040d080470efe0c642c583b1076a09a41658304803f120423d84e9000a0ec41da801f0c9e1c6c134829d05961ea418c8543004d00ee38c82750e79007e240847b09d2001400e82190342011c32787a90206001418c85430a56151c1d883b7076a1614134801f059600f444e8001025e01dc06c81c48057011c002401d800a15fc00e4029839e05f2013c03d0cee009c383806b0e7d007600283b1076a103400e8415036d007603a801d00521edc3dc83230e3d00a61d880050912007414e85850c0a0b2c01d8075082a00a40158379006e096c2938632805700ac3d483230e2d00ae00c8043005a0684208848b076210341db847b08d200ac1f380d5099e06cc2db815a8057104420b83b1081a0ecc1db846907ce03540b985a70142004c2c08579060a08241f4402987620014244829d007601d40d084810f6a1eac0158741005a0d2402f802880570ec4002829d0f561ed401d87b10c0a0b2c03a81a10056029438483cf063218e407b8783037e1d9a014c3b10766189c01486248057028c397402987c60f841a8401d803a09d400e807d081a11ec01581a50a1a064c2de8005007601d40d080b308221034002803b08d201742458417034a07f423d850d032616f4052803f015e00a4261817300a102be37e86ff015e1c0201fc03f037e028c37c40b38916105c0fe87330e6e02bc39a81b9048a1ce2057c0e30426081430d402b80ea02bc002803b0822122c1d8840d076e11ec23483e7035a2104005802a815f01f400ec01d0009028607885c501b502063db83d30f5901d60e0800480db0b2c1344067835216b2032c2e50c11018e146853880bf1ed4199872e80b7107c24c885a808f0ec414e401d803a161201dc3b1076a0a940e5402d80da1542015c585003a01e200bc145044d00160028715034e005c394402585b20e3a00bc0050e2a028c054873b00d61c0a00ac2d90db900461d983b50319001600280150efa01d407f80fb0ede047c3a74005800a1ca40328017002a1df41d8801100ee064c0cc82eb0e9d0046032879d07660ed42a285490a9606d4143828b0f36197c1404005802e1e7400a877d00ea122c1d9847b004a00b42b585490a5609c4008874f036206642a980770e76018c00280c5018e154437681310ede18440ea84650465004600b879d004a005402387030a561504016854900ea10441d8840d076e0ed408f805b032601dc031800100ce004439d802b0dda00ec097810f08d1016e00a8075023e1dbc1d883b7017603743b0812f0b05011e00b879d005a152401280150efa0ec41db80470e9e06ac39d806700ee064c0cb80bb0b5a03743c587610f4a04bc0a082430dda15043214047805a152400a877d0aa606ac39d403f820e05742e2402d802e))) (q (q (ReplayFast.packedGroup 6 0x44007848b007a142c001800d0556104420b840d0766089c0a286a705b2184c0398045001602941624011801e122c008811f007a142c000825d082a1034113813f026d0046206841108d21384001400f89ca000e008800f0006020c000825d082a103413a801b0ab200a416f80ce8023000c041848b002201442d6804f0c190046007800301060f7c00881cf00a5004624583b10a161964317838b0c6a011c050400f8006073c0298003010611940074007800e000412e8415081a04da007c00f00061862007c003039e000c04184650a16000412e8415081a04dc00180b10a16003c041837d07be00041d886350c5e02f41dd86070c6a109c1d986310402105c45280c3012a147c31b400f815202c4001808300ce028c20b840d028a04bc001850b0162020c033820106fa0f7c1d886350c5e107c24c80bd0a5609c400881930056031430a80b9016e08b40074011876218bc31a8499083e0ecc318807b0402122c06388a504460324300863680070e24010800104ba105420680110042010c00b80030e9607d420b840d08ce050a001c4e30006000412e8415081a004617180ce80070edc0168093000600441d8862f0c4601c404040218a4e010c2338043002e00843538417081a051c27180cd076218bc0f780710f25008623386a7013d005e29380170636000401b87b5064a1c7200bc5270086009420b848b002e07f405a817908ce02ca00bc38f008600942338021082e10342ae80168087010c029c00104ba02ec067404381620344069848b019e022402186c900a6001c04e80b481a7000412e81c3049a02d2068c00107620edc31780cf0112024c03884e303d61eda058c417091602c40fe80b50c2a149c0ba40b189021224245847b0402142c1c5818107220ec41d9862f0c6218d4292849f083e02c431b40cf80020ec40b240cd8002097420683b7021a1b5a05ac0010f1a0c9438940a38146074407c87488153000414882930f5d027e0ed81d9013d02860508222814f1044206884108d1029619e80c6804b00940038014814707443b540a1882a0edc1da80998132175204fc5d7044d02562408411082a12241d983b5034e0d1c32882f504b2027a049c1410125021605383a710be0eaa039c2d900e501b611b806d0109022e213816f022e04d2044c00104ba0292041c47b090213a203bc4c102a209e2032c5270011017e0668026809b109c0b6403b8c1a01f431740358bf6207429680a8804307840ef830d06160082018c4f710d900be1038614803b000414a82890f5900362938353001a16142458355006200bc18d81530b62139400e80d5016a048a017c031001a0004267803709c213943dc8783020600d409d802f0ea900d6069800c80630d4c0068411082e122c206847b06aa12fc1c5838f0a4a18dc27080310076080420b848b03fe08a41d883b30c6a18c402d862e80630894111806508d20b6418680cf02890076032830e801b149c006835506a60074018805f00ed00c6293800d06a60d5400e852504020d3401a804d0da2194c11a849b084e00c445285e90d9e20342fb81050d6d01361a680350c6a00c42f4859f101a0e5c0268812806b080436986e5006a1974189838109361afc44085ef0b260c9c12e83c30db6097c359838b015501fe1cb823500a901de006835506a60192036c8750d1d017e25f831700be089a032c225003b05dc441400d8a4a149c00e806509ba0032032c0a3003b149c032801d0da208d401885e9101a144c42c86b70bee1b3a018c201006e236a00ec065072e08d400e803100ab0ff40aa85fb009b100c1f240318d7a17dc06886df0d6210fc25b807e803b00c40328037046a0e5c15d81550626015425b86df003a008c339826b0099019610085270da60d3418986e509360e0401a86bf01a2036a01ac38109360c4c1ca835f00da168c20f85930db60c9c12e83c2806300d42938355040200c434e86d10936019404186b702c217dc03b843f0d9d019634e86d1045e019404a856e806313b41aa835304020d34044808302c200c2044c065057608d40aa86a30252168201ac52704021b9435288050da500c61008313006a126c46d85ef0bd2164c406832704ba0f0c044822f10b2022c2fb803081171aa412f86b88113211434a40358d621a8c35e844f0bee1b7c1d7843f096e00d436c802708560fcc04584690612008201ac313093e097c21080a1006a0c9c0f380890b29020e21780d10d7a1adc34b838111b608bc2f4880d10b21aec011844b07de020c330830d08d1034627080d080ef08bc03b84ff08e612dc2f486cf106a15b4042866c81a310bc1b2408b8116034206dc6b3084a140c2f78593064e097412f83c30db502c621f8138815b22bc0ac40a3800a088a04fc0a3013e02b405840d98a160e3a06bc637072e18aa050c37f0141024e086809281170fd404540d3806e0c3a068c0d30441022e068808a81ab089411181410079031e10d81d6809304fc02440c383f6089205fc2a70177103420a82dc816b103420a82e28167103420b8146815f02bc07d81030fb902c605887ba815f1f6c07e87ec815710bc06140a789ea13dc1d340a5881a105416f40a3814a028c05387be8153083408c8427030607a2019c17f0406127401940958c2a025431540a1893e20b41b1409f8f9e02a43e0402f8772) (ReplayFast.packedGroup 5 0x9431b8235020a11141ce80030bfe17ec0f785870a5a100445382e70c6618bc17e842b00160032002c0010c16049c228802b000a08fc04d852502d205ac31186330c0e037c03185f10b76059c00c40058002182c093801b0c3e00ac31b8235020a17ec296803880070004074860a8003002401280050c2a13e4032802b0006183424e821103121304003862f08560f0c252808d04ae00742fd852d042a13f427f8607084a0df4090805f0c3e00dc00982bf000202641bb401d800e18bc25280050c2a009431b8189088e08c41f2818b0c56004c31140078056000c3068211093a009431b84470462107c453805b0dde17a431884b9101a008c311810504f61882001c0250c6e001430a8065005605440c380070026188c2f585fb0a5a007431788a7000607bc00783aa803b00ac0128637000a18540c38151000e004c31185eb0bfe157c032807d004e181c0f780c10115000e01580250c6e001430a818702a2001c00986230bd617ec2968065114e22f410081ef06fa20c40c780970982000a003c0250c6e08c4015862b01ae0152002c0090a4a00b408d802b040e08c431b8447003e01bc0f884250c5617a430f84f7062e001400e860d09fe05fc1be8075000d00b60158623004a18dc223801f009a00cc20f86070c1a18bc03e8008803b1274248860d003a18ca00cc0190c6100ae0328634801b0fcc0064029888a0132012c5250011004e25f801280030004042401d800201da00dc0010121005e0008030802b0004035400580020012009c001024900460008404801f0004388400d885611a2005c00100b202b2003c44700d9000e0c380ca80030024006800f0916002c00a805d00060044047810b00c20ec41db83e7081a001c01f84e104ea000412e8195082a1034171831b02c21ee43c187b10dea1d0408182cf00250056008807b0029001e0018011001e00340058006802b0034007815a800f023c24583b1076e23ac02e83e7021606f403080068023003c006800b023e013c245803d0c190036005800f0c31002e001800d00221394005806902b5002e008800b0006005423380be802b002c1d983b50006003408a801109ca1384233801d0a4e04ec024848b007a0004111822702a604bc01b87b10dea02bc30740118022000c005800d0002097420a84890a4a149c09180ab006e0eac1b940118016000c272830e8017000c00680110006023c03c800b0af60d0c1ac8671055e036405380888023004423380030022005c292837d001a142c00d80150c6e000412e838f010e159a00dc01b0043149431b401b8762006c1d988090c61006e2fd852d0bc900560a08014802f)) (q (ReplayFast.packedGroup 2 0x1854116802b005e0004305811d0022005c30f8621084a0414222839d0bf6100429680410c66229c01d4003800600141d18458800b0004305800305860054215862f00ca003c0f7802b0c6e08d402d88a70c6217a402b880d0bd6188a001c02b0002182c093801b0c3e109427b845100ca188415980050096) (ReplayFast.packedGroup 1 0x24010802b000201fc31540018056000c30a822d004a18dc000860700520134310843f0c62015c31180350bd5000601286370006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15491 : (runProg 6 (evenMask 217) (s15491,get4 s15491 0) p15491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  intro h14 h15 h16 h32 h64 h78 h79 h91 h96 h106 h112 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u12 := (R u32 (R u16 (R u15 Z764 15) 16) 32)
  have u8 := (R u32 (R u16 (R u15 Z766 15) 16) 32)
  have u48 := (R u32 (R u16 (R u15 Z768 15) 16) 32)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4021 u14 14) u48 48) u78 78) u112 112)
  have u66 := (R (R (R (R Z4022 u14 14) u48 48) u78 78) u112 112)
  have u3 := (R (R (R (R Z4023 u14 14) u48 48) u78 78) u112 112)
  have u67 := (R (R (R (R Z4024 u14 14) u48 48) u78 78) u112 112)
  have u42 := (R (R (R (R (R Z4861 u14 14) u48 48) u78 78) u106 106) u112 112)
  have good : Claims4 f s15491 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z7788,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1500,(R u53 Z2726 53),Z3885⟩,⟨(R (R (R Z517 u3 3) u12 12) u27 27),(R Z1815 u67 67),(R u121 Z2936 121),(R (R Z5356 u48 48) u112 112)⟩,⟨(R u4 Z989 4),(R (R Z2053 u8 8) u56 56),(R Z3182 u64 64),Z6062⟩,⟨(R u57 Z1253 57),(R u42 Z2354 42),Z3620,Z6510⟩⟩,⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R Z1548 u96 96),(R u53 Z2759 53),(R (R (R (R Z4852 u14 14) u48 48) u78 78) u112 112)⟩,⟨(R Z651 u79 79),(R u68 Z1853 68),(R u57 Z2955 57),(R (R Z5567 u48 48) u112 112)⟩,⟨(R u117 Z1058 117),(R u42 Z2140 42),Z3263,Z6170⟩,⟨Z1316,Z2439,Z3735,Z6614⟩⟩,⟨⟨(R (R (R Z254 u2 2) u8 8) u14 14),(R u91 Z1597 91),(R u53 Z2818 53),Z5082⟩,⟨Z864,(R u117 Z1909 117),(R u121 (R u91 Z3029 91) 121),(R (R Z5796 u48 48) u112 112)⟩,⟨Z1119,Z2226,Z3373,Z6278⟩,⟨(R u91 Z1379 91),Z2585,Z3799,Z6929⟩⟩,⟨⟨(R u68 Z379 68),Z1750,(R u128 (R u120 Z2900 120) 128),Z5192⟩,⟨(R (R Z938 u3 3) u27 27),Z1974,(R u128 Z3095 128),(R (R Z5846 u48 48) u112 112)⟩,⟨Z1165,Z2318,Z3536,Z6418⟩,⟨Z1436,Z2668,Z3861,Z7647⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1505,(R u53 Z2735 53),(R (R Z4766 u14 14) u78 78)⟩,⟨(R u68 Z580 68),(R u4 Z1822 4),(R u121 Z2942 121),(R (R Z5390 u48 48) u112 112)⟩,⟨(R u68 Z1006 68),(R u120 Z2066 120),(R u128 Z3199 128),Z6086⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z2396 u78 78) u106 106) u112 112),Z3690,Z6534⟩⟩,⟨⟨(R u65 Z202 65),Z1553,(R u53 Z2763 53),(R (R Z4875 u14 14) u78 78)⟩,⟨(R u16 (R u15 Z710 15) 16),(R u68 Z1860 68),(R u121 Z2977 121),(R (R Z5656 u48 48) u112 112)⟩,⟨(R u117 Z1065 117),(R u42 Z2159 42),(R u128 (R (R Z3313 u96 96) u112 112) 128),Z6202⟩,⟨Z1331,(R (R Z2451 u79 79) u112 112),Z3741,Z6634⟩⟩,⟨⟨(R (R Z280 u66 66) u78 78),(R u32 (R u16 Z1614 16) 32),(R u53 Z2822 53),Z5112⟩,⟨(R Z890 u2 2),(R u117 Z1917 117),(R u121 Z3039 121),Z5806⟩,⟨Z1127,Z2239,Z3417,Z6358⟩,⟨(R u91 Z1390 91),Z2611,Z3806,Z6997⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z1763 u66 66) u106 106),(R u120 Z2908 120),(R (R Z5261 u48 48) u112 112)⟩,⟨(R u91 Z954 91),Z2003,Z3102,Z5978⟩,⟨Z1179,Z2325,Z3566,Z6442⟩,⟨Z1469,(R Z2691 u56 56),Z3873,Z7694⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R u32 Z1513 32),(R u117 Z2742 117),(R (R Z4794 u14 14) u78 78)⟩,⟨(R u68 Z592 68),(R u4 Z1831 4),(R u57 Z2947 57),(R (R Z5401 u48 48) u112 112)⟩,⟨(R u68 Z1013 68),(R u57 (R u42 Z2086 42) 57),(R Z3232 u64 64),Z6126⟩,⟨(R u121 Z1280 121),Z2401,Z3707,Z6558⟩⟩,⟨⟨(R u65 Z213 65),(R u32 (R u15 Z1561 15) 32),(R u120 (R u117 Z2783 117) 120),(R (R (R (R Z4884 u14 14) u48 48) u78 78) u112 112)⟩,⟨(R u16 (R u15 Z714 15) 16),Z1871,(R u57 Z3000 57),(R (R Z5691 u48 48) u112 112)⟩,⟨Z1088,Z2196,Z3339,Z6226⟩,⟨Z1338,(R u121 (R u117 Z2538 117) 121),Z3776,Z6658⟩⟩,⟨⟨(R (R Z328 u67 67) u79 79),(R (R u32 Z1628 32) u64 64),(R u120 (R u117 Z2836 117) 120),Z5164⟩,⟨Z903,Z1939,Z3072,(R (R Z5821 u48 48) u112 112)⟩,⟨Z1150,(R (R Z2267 u12 12) u48 48),Z3495,Z6374⟩,⟨(R u32 Z1407 32),Z2635,Z3835,Z7245⟩⟩,⟨⟨(R u65 Z431 65),(R Z1787 u3 3),(R u57 Z2921 57),(R (R Z5295 u48 48) u112 112)⟩,⟨Z970,Z2018,(R u57 (R u53 Z3123 53) 57),Z6006⟩,⟨(R (R Z1205 u8 8) u56 56),Z2336,Z3593,Z6474⟩,⟨Z1475,(R u120 Z2699 120),Z3877,Z7736⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z1533,(R u117 Z2750 117),(R (R Z4823 u14 14) u78 78)⟩,⟨Z645,(R u4 Z1837 4),(R u57 Z2951 57),(R (R Z5552 u48 48) u112 112)⟩,⟨(R u53 Z1032 53),(R u121 Z2123 121),Z3237,Z6146⟩,⟨Z1302,(R u15 Z2419 15),Z3719,Z6594⟩⟩,⟨⟨Z228,(R u15 Z1569 15),(R u117 Z2787 117),(R (R Z4895 u14 14) u78 78)⟩,⟨(R u1 Z819 1),(R u53 Z1881 53),(R u57 Z3011 57),(R (R Z5732 u48 48) u112 112)⟩,⟨Z1105,Z2212,Z3353,Z6258⟩,⟨(R u91 Z1372 91),Z2576,Z3787,Z6694⟩⟩,⟨⟨(R u68 Z366 68),(R u65 Z1698 65),(R u117 Z2846 117),(R (R Z5175 u48 48) u112 112)⟩,⟨(R Z913 u66 66),Z1965,(R Z3078 u64 64),(R (R Z5841 u48 48) u112 112)⟩,⟨Z1158,(R (R Z2290 u106 106) u112 112),Z3505,Z6402⟩,⟨(R u91 Z1424 91),Z2660,Z3854,Z7358⟩⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),Z1803,(R u57 Z2929 57),(R (R Z5333 u48 48) u112 112)⟩,⟨(R u4 Z982 4),Z2027,(R u121 (R u117 Z3149 117) 121),Z6034⟩,⟨(R u120 Z1224 120),Z2346,Z3613,Z6494⟩,⟨Z1496,(R u53 Z2721 53),Z3881,Z7759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z7808,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u32 Z1501 32),(R u53 Z2728 53),Z3886⟩,⟨(R u91 Z535 91),(R Z1816 u67 67),(R u121 Z2937 121),(R (R Z5366 u48 48) u112 112)⟩,⟨(R u4 Z990 4),(R (R (R Z2055 u8 8) u48 48) u56 56),Z3183,Z6070⟩,⟨(R u57 Z1254 57),(R u42 Z2365 42),Z3642,Z6518⟩⟩,⟨⟨Z175,(R (R Z1549 u78 78) u96 96),(R u53 Z2760 53),(R (R (R (R Z4869 u14 14) u48 48) u78 78) u112 112)⟩,⟨(R u16 (R u15 Z706 15) 16),(R u68 Z1854 68),(R u121 Z2973 121),(R (R Z5570 u48 48) u112 112)⟩,⟨(R u117 Z1059 117),(R u42 Z2149 42),(R u128 (R u120 Z3292 120) 128),Z6178⟩,⟨Z1325,Z2441,Z3737,Z6618⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),(R (R Z1603 u79 79) u96 96),(R u53 Z2819 53),Z5085⟩,⟨Z882,(R u117 Z1911 117),(R u121 Z3036 121),(R (R Z5797 u48 48) u112 112)⟩,⟨Z1124,Z2232,Z3375,Z6286⟩,⟨(R u91 Z1384 91),Z2607,Z3800,Z6982⟩⟩,⟨⟨Z387,(R (R Z1760 u66 66) u106 106),(R u128 (R u120 Z2902 120) 128),(R (R Z5201 u48 48) u112 112)⟩,⟨(R (R Z941 u3 3) u27 27),Z1975,(R u128 Z3096 128),(R (R Z5851 u48 48) u112 112)⟩,⟨Z1169,Z2320,Z3539,Z6426⟩,⟨(R Z1446 u96 96),Z2670,Z3862,Z7689⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1507,(R u53 Z2736 53),(R (R (R (R Z4777 u14 14) u48 48) u78 78) u112 112)⟩,⟨(R u68 Z581 68),(R u4 Z1825 4),(R u121 Z2943 121),Z5391⟩,⟨(R u68 Z1008 68),(R u120 Z2068 120),(R u128 Z3200 128),Z6094⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z2397 u78 78) u106 106) u112 112),Z3691,Z6538⟩⟩,⟨⟨(R u65 Z206 65),(R u32 Z1555 32),(R u120 (R u117 Z2780 117) 120),(R (R (R (R Z4876 u14 14) u48 48) u78 78) u112 112)⟩,⟨(R u16 (R u15 Z711 15) 16),(R u68 Z1862 68),(R u121 Z2979 121),(R (R Z5673 u48 48) u112 112)⟩,⟨(R u117 Z1067 117),(R u42 Z2161 42),Z3321,Z6210⟩,⟨Z1335,(R (R Z2452 u79 79) u112 112),Z3756,Z6638⟩⟩,⟨⟨Z281,(R u32 (R u16 Z1618 16) 32),(R u120 (R u117 Z2833 117) 120),(R (R Z5131 u48 48) u112 112)⟩,⟨Z895,Z1924,(R u121 (R u91 Z3040 91) 121),Z5815⟩,⟨Z1129,Z2241,Z3422,Z6362⟩,⟨(R u91 Z1391 91),Z2613,Z3823,Z7028⟩⟩,⟨⟨(R u65 Z418 65),Z1765,(R u57 Z2914 57),(R (R Z5278 u48 48) u112 112)⟩,⟨(R u91 Z958 91),Z2008,(R u57 (R u53 Z3110 53) 57),Z5986⟩,⟨Z1181,Z2328,Z3585,Z6450⟩,⟨Z1470,(R Z2692 u56 56),Z3874,Z7708⟩⟩⟩,⟨⟨⟨(R (R (R u4 (R (R Z158 u2 2) u3 3) 4) u8 8) u12 12),(R u32 Z1515 32),(R u117 Z2745 117),(R (R Z4796 u14 14) u78 78)⟩,⟨Z599,(R u4 Z1833 4),(R u57 Z2948 57),(R (R Z5402 u48 48) u112 112)⟩,⟨(R u68 Z1016 68),(R u57 (R u42 Z2089 42) 57),(R Z3233 u64 64),Z6130⟩,⟨Z1288,Z2415,Z3710,Z6562⟩⟩,⟨⟨(R u65 Z214 65),(R u32 Z1562 32),(R u117 Z2784 117),(R (R (R (R Z4886 u14 14) u48 48) u78 78) u112 112)⟩,⟨(R u16 (R u15 Z715 15) 16),(R u53 Z1874 53),(R u57 Z3001 57),(R (R Z5692 u48 48) u112 112)⟩,⟨Z1093,Z2198,Z3341,Z6238⟩,⟨Z1339,(R u121 (R u117 Z2544 117) 121),Z3778,Z6666⟩⟩,⟨⟨(R (R Z329 u67 67) u79 79),(R u65 Z1689 65),(R u117 Z2843 117),(R (R Z5165 u48 48) u112 112)⟩,⟨Z905,Z1949,(R Z3073 u64 64),(R (R Z5822 u48 48) u112 112)⟩,⟨Z1151,Z2276,Z3498,Z6382⟩,⟨(R u32 Z1412 32),Z2639,Z3837,Z7249⟩⟩,⟨⟨Z436,(R Z1788 u3 3),(R u57 Z2922 57),(R (R Z5296 u48 48) u112 112)⟩,⟨(R u4 Z973 4),Z2021,(R u121 (R u117 Z3136 117) 121),Z6010⟩,⟨(R u120 Z1212 120),Z2342,Z3594,Z6478⟩,⟨Z1476,(R u120 Z2703 120),Z3878,Z7737⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z1535,(R u117 Z2751 117),(R (R Z4824 u14 14) u78 78)⟩,⟨(R (R Z646 u78 78) u79 79),(R u4 Z1838 4),(R u57 (R u42 Z2952 42) 57),Z5558⟩,⟨(R u53 Z1038 53),(R u121 Z2125 121),(R u128 Z3244 128),Z6150⟩,⟨Z1305,(R u15 Z2420 15),Z3721,Z6602⟩⟩,⟨⟨(R (R (R Z249 u2 2) u8 8) u14 14),(R u91 Z1590 91),(R u117 Z2788 117),(R (R Z4902 u14 14) u78 78)⟩,⟨(R u65 Z840 65),(R u53 Z1885 53),(R u57 Z3013 57),(R (R Z5733 u48 48) u112 112)⟩,⟨Z1113,Z2213,Z3355,Z6262⟩,⟨(R u91 Z1373 91),Z2580,Z3789,Z6901⟩⟩,⟨⟨(R u68 Z367 68),(R u65 Z1700 65),(R u117 Z2847 117),(R (R Z5176 u48 48) u112 112)⟩,⟨(R Z914 u66 66),Z1968,(R u128 Z3085 128),(R (R Z5842 u48 48) u112 112)⟩,⟨Z1160,(R (R Z2291 u106 106) u112 112),Z3527,Z6406⟩,⟨(R u91 Z1429 91),Z2661,Z3858,Z7518⟩⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),Z1808,(R u121 Z2932 121),Z5334⟩,⟨(R u4 Z984 4),Z2029,(R Z3179 u64 64),Z6038⟩,⟨(R Z1229 u96 96),Z2347,Z3614,Z6498⟩,⟨Z1497,(R u53 Z2722 53),Z3882,Z7760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u32 Z1502 32),(R u53 Z2729 53),(R (R Z4754 u14 14) u78 78)⟩,⟨(R (R Z541 u67 67) u79 79),(R Z1817 u67 67),(R u121 Z2939 121),(R (R Z5383 u48 48) u112 112)⟩,⟨(R u68 Z999 68),(R (R (R Z2056 u8 8) u48 48) u56 56),(R u128 Z3196 128),Z6078⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2382,Z3677,Z6526⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z1550 u78 78) u96 96),(R u53 Z2761 53),(R (R Z4870 u14 14) u78 78)⟩,⟨(R u16 (R u15 Z707 15) 16),(R u68 Z1857 68),(R u121 Z2974 121),(R (R Z5571 u48 48) u112 112)⟩,⟨(R u117 Z1062 117),(R u42 Z2151 42),(R u128 (R u120 Z3295 120) 128),Z6182⟩,⟨Z1326,Z2444,Z3738,Z6622⟩⟩,⟨⟨(R (R Z276 u66 66) u78 78),(R u32 (R u16 Z1609 16) 32),(R u53 Z2820 53),Z5087⟩,⟨(R Z885 u2 2),(R u117 Z1913 117),(R u121 Z3037 121),(R (R Z5800 u48 48) u112 112)⟩,⟨Z1125,Z2236,Z3412,Z6350⟩,⟨(R u91 Z1386 91),Z2608,Z3801,Z6989⟩⟩,⟨⟨(R u1 Z389 1),(R Z1761 u66 66),(R u128 (R u120 Z2903 120) 128),(R (R Z5228 u48 48) u112 112)⟩,⟨(R (R Z942 u3 3) u27 27),Z1977,(R u128 Z3097 128),(R (R Z5852 u48 48) u112 112)⟩,⟨Z1177,Z2321,Z3540,Z6430⟩,⟨Z1447,Z2674,Z3866,Z7692⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1509,(R u117 Z2738 117),(R (R (R (R Z4792 u14 14) u48 48) u78 78) u112 112)⟩,⟨(R u68 Z586 68),(R u4 Z1827 4),(R u121 Z2944 121),(R (R Z5397 u48 48) u112 112)⟩,⟨(R u68 Z1010 68),(R u120 Z2072 120),Z3209,Z6114⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z2399 u78 78) u106 106),Z3694,Z6550⟩⟩,⟨⟨(R u65 Z207 65),(R u32 (R u15 Z1556 15) 32),(R u120 (R u117 Z2781 117) 120),(R (R Z4880 u14 14) u78 78)⟩,⟨(R u16 (R u15 Z712 15) 16),(R u68 Z1863 68),(R u121 Z2981 121),(R (R Z5687 u48 48) u112 112)⟩,⟨(R u117 Z1069 117),(R u42 Z2162 42),Z3331,Z6214⟩,⟨Z1336,(R u57 (R u53 Z2512 53) 57),Z3763,Z6646⟩⟩,⟨⟨(R u15 Z301 15),(R u32 (R u16 Z1620 16) 32),(R u120 (R u117 Z2834 117) 120),(R (R Z5158 u48 48) u112 112)⟩,⟨Z897,Z1933,(R u121 (R u91 Z3041 91) 121),Z5816⟩,⟨Z1135,Z2242,Z3424,Z6366⟩,⟨(R u91 Z1393 91),Z2623,Z3830,Z7118⟩⟩,⟨⟨(R u65 Z424 65),Z1773,(R u57 Z2918 57),(R (R Z5285 u48 48) u112 112)⟩,⟨(R u91 Z961 91),Z2012,(R u57 (R u53 Z3116 53) 57),Z5998⟩,⟨Z1182,Z2330,Z3589,Z6454⟩,⟨Z1471,(R u120 Z2693 120),Z3875,Z7728⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z1518,(R u117 Z2747 117),(R (R (R (R Z4819 u14 14) u48 48) u78 78) u112 112)⟩,⟨(R u15 Z615 15),(R u4 Z1834 4),(R u57 (R u42 Z2949 42) 57),(R (R Z5525 u48 48) u112 112)⟩,⟨Z1023,(R u57 Z2095 57),(R Z3234 u64 64),Z6138⟩,⟨Z1299,(R u15 Z2416 15),Z3712,Z6570⟩⟩,⟨⟨(R u65 Z218 65),(R u32 (R u15 Z1563 15) 32),(R u117 Z2785 117),(R (R (R (R Z4887 u14 14) u48 48) u78 78) u112 112)⟩,⟨(R u1 Z814 1),(R u53 Z1877 53),(R u57 Z3002 57),(R (R Z5718 u48 48) u112 112)⟩,⟨Z1098,Z2207,Z3351,Z6242⟩,⟨Z1340,(R u121 (R u117 Z2550 117) 121),Z3780,Z6674⟩⟩,⟨⟨(R (R Z333 u67 67) u79 79),(R u65 Z1692 65),(R u117 Z2844 117),(R (R Z5172 u48 48) u112 112)⟩,⟨Z908,Z1961,(R Z3074 u64 64),(R (R Z5838 u48 48) u112 112)⟩,⟨Z1153,Z2278,Z3500,Z6386⟩,⟨(R (R Z1418 u12 12) u27 27),Z2647,Z3840,Z7253⟩⟩,⟨⟨Z440,Z1796,(R u57 Z2927 57),(R (R Z5297 u48 48) u112 112)⟩,⟨(R u4 Z976 4),Z2024,(R u121 (R u117 Z3142 117) 121),Z6014⟩,⟨(R u120 Z1218 120),Z2344,Z3595,Z6486⟩,⟨Z1487,Z2707,Z3879,Z7739⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z1544,(R u117 Z2752 117),(R (R Z4841 u14 14) u78 78)⟩,⟨(R (R Z648 u78 78) u79 79),(R u68 Z1848 68),(R u57 Z2953 57),(R (R Z5559 u48 48) u112 112)⟩,⟨(R u117 Z1053 117),(R u121 Z2126 121),(R u128 Z3246 128),Z6154⟩,⟨Z1310,(R u15 Z2421 15),Z3729,Z6606⟩⟩,⟨⟨(R (R (R Z250 u2 2) u8 8) u14 14),(R u91 Z1592 91),(R u117 Z2789 117),(R (R Z5066 u48 48) u112 112)⟩,⟨(R u65 Z843 65),(R u117 Z1900 117),(R u121 Z3027 121),(R (R Z5736 u48 48) u112 112)⟩,⟨Z1114,Z2222,Z3357,Z6270⟩,⟨(R u91 Z1374 91),Z2581,Z3793,Z6906⟩⟩,⟨⟨(R u68 Z372 68),Z1712,(R u117 Z2848 117),(R (R Z5177 u48 48) u112 112)⟩,⟨(R Z915 u66 66),Z1971,(R u128 Z3090 128),(R (R Z5844 u48 48) u112 112)⟩,⟨Z1161,(R (R Z2294 u106 106) u112 112),Z3528,Z6410⟩,⟨(R u91 Z1430 91),Z2665,Z3859,Z7562⟩⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),(R Z1813 u67 67),(R u121 Z2933 121),Z5337⟩,⟨(R u4 Z986 4),Z2030,(R Z3180 u64 64),Z6046⟩,⟨Z1235,Z2348,Z3615,Z6502⟩,⟨Z1498,(R u53 Z2724 53),Z3883,Z7772⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u32 Z1504 32),(R u53 Z2732 53),(R (R (R (R Z4761 u14 14) u48 48) u78 78) u112 112)⟩,⟨(R u68 Z574 68),Z1818,(R u121 Z2940 121),Z5384⟩,⟨(R u68 Z1002 68),(R u120 Z2059 120),(R u128 Z3197 128),Z6082⟩,⟨(R u121 Z1268 121),(R (R Z2395 u106 106) u112 112),Z3684,Z6533⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z1552 u78 78) u96 96),(R u53 Z2762 53),(R (R Z4871 u14 14) u78 78)⟩,⟨(R u16 (R u15 Z709 15) 16),(R u68 Z1859 68),(R u121 Z2976 121),Z5584⟩,⟨(R u117 Z1064 117),(R u42 Z2157 42),(R u128 (R u120 Z3301 120) 128),Z6194⟩,⟨Z1328,(R (R Z2450 u79 79) u112 112),Z3739,Z6630⟩⟩,⟨⟨(R (R Z279 u66 66) u78 78),(R u32 (R u16 Z1612 16) 32),(R u53 Z2821 53),(R (R Z5108 u48 48) u112 112)⟩,⟨(R Z888 u2 2),(R u117 Z1914 117),(R u121 (R u91 Z3038 91) 121),(R (R Z5801 u48 48) u112 112)⟩,⟨Z1126,Z2238,Z3413,Z6354⟩,⟨(R u91 Z1389 91),Z2609,Z3803,Z6993⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z1762 u66 66) u106 106),(R u128 (R u120 Z2905 120) 128),(R (R Z5251 u48 48) u112 112)⟩,⟨(R u91 Z952 91),Z2001,Z3098,Z5872⟩,⟨Z1178,Z2322,Z3550,Z6434⟩,⟨Z1464,Z2675,Z3868,Z7693⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1511 32),(R u117 Z2740 117),(R (R Z4793 u14 14) u78 78)⟩,⟨(R u68 Z587 68),(R u4 Z1828 4),(R u121 Z2945 121),(R (R Z5400 u48 48) u112 112)⟩,⟨(R u68 Z1012 68),(R Z2078 u112 112),Z3211,Z6122⟩,⟨(R u121 Z1279 121),(R (R (R Z2400 u78 78) u106 106) u112 112),Z3696,Z6554⟩⟩,⟨⟨(R u65 Z212 65),(R u32 Z1557 32),(R u120 (R u117 Z2782 117) 120),(R (R (R (R Z4883 u14 14) u48 48) u78 78) u112 112)⟩,⟨(R u16 (R u15 Z713 15) 16),(R u68 Z1864 68),(R Z2998 u106 106),(R (R Z5688 u48 48) u112 112)⟩,⟨Z1076,Z2189,Z3337,Z6218⟩,⟨Z1337,(R u57 (R u53 Z2518 53) 57),Z3775,Z6654⟩⟩,⟨⟨Z323,(R u32 (R u16 Z1623 16) 32),(R u120 (R u117 Z2835 117) 120),Z5159⟩,⟨Z901,Z1937,Z3052,(R (R Z5818 u48 48) u112 112)⟩,⟨Z1146,(R u42 Z2245 42),Z3489,Z6370⟩,⟨Z1394,Z2634,Z3833,Z7185⟩⟩,⟨⟨(R u65 Z430 65),Z1782,(R u57 Z2920 57),(R (R Z5292 u48 48) u112 112)⟩,⟨(R Z966 u67 67),Z2014,(R u57 (R u53 Z3122 53) 57),Z6002⟩,⟨(R u32 Z1184 32),Z2334,Z3591,Z6462⟩,⟨Z1473,(R u120 Z2697 120),Z3876,Z7735⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z1531,(R u117 Z2748 117),(R (R Z4820 u14 14) u78 78)⟩,⟨Z644,(R u4 Z1836 4),(R u57 Z2950 57),(R (R Z5535 u48 48) u112 112)⟩,⟨(R u53 Z1027 53),(R u121 Z2121 121),(R Z3235 u64 64),Z6142⟩,⟨Z1300,(R u15 Z2417 15),Z3713,Z6586⟩⟩,⟨⟨(R u65 Z219 65),Z1568,(R u117 Z2786 117),(R (R (R (R Z4888 u14 14) u48 48) u78 78) u112 112)⟩,⟨(R u1 Z817 1),(R u53 Z1879 53),(R u57 Z3010 57),(R (R Z5725 u48 48) u112 112)⟩,⟨Z1100,Z2210,Z3352,Z6254⟩,⟨(R u91 Z1368 91),(R u121 (R u117 Z2551 117) 121),Z3782,Z6682⟩⟩,⟨⟨(R u68 Z361 68),(R u65 Z1694 65),(R u117 Z2845 117),(R (R Z5173 u48 48) u112 112)⟩,⟨(R Z911 u66 66),Z1963,(R Z3075 u64 64),(R (R Z5840 u48 48) u112 112)⟩,⟨Z1157,(R (R Z2289 u106 106) u112 112),Z3501,Z6394⟩,⟨(R u91 Z1423 91),Z2649,Z3841,Z7343⟩⟩,⟨⟨(R (R (R Z461 u2 2) u12 12) u14 14),Z1802,(R u57 Z2928 57),Z5312⟩,⟨(R u4 Z980 4),Z2026,(R u121 (R u117 Z3148 117) 121),Z6022⟩,⟨(R u120 Z1221 120),Z2345,Z3596,Z6493⟩,⟨Z1495,Z2716,Z3880,Z7754⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z1547 u78 78) u96 96),(R u53 Z2758 53),(R (R (R (R Z4842 u14 14) u48 48) u78 78) u112 112)⟩,⟨(R (R Z649 u78 78) u79 79),(R u68 Z1851 68),(R u57 (R u42 Z2954 42) 57),(R (R Z5566 u48 48) u112 112)⟩,⟨(R u117 Z1056 117),(R u121 Z2128 121),(R u128 Z3247 128),Z6162⟩,⟨Z1311,Z2438,Z3733,Z6610⟩⟩,⟨⟨(R (R Z251 u2 2) u8 8),Z1594,(R u53 Z2817 53),(R (R Z5081 u48 48) u112 112)⟩,⟨Z859,(R u117 Z1905 117),(R u121 Z3028 121),(R (R Z5737 u48 48) u112 112)⟩,⟨Z1116,Z2224,Z3359,Z6274⟩,⟨(R u91 Z1375 91),Z2582,Z3795,Z6914⟩⟩,⟨⟨(R u68 Z373 68),(R u42 Z1729 42),(R u128 (R u120 Z2894 120) 128),Z5190⟩,⟨Z917,Z1973,(R u128 Z3091 128),(R (R Z5845 u48 48) u112 112)⟩,⟨Z1163,Z2316,Z3531,Z6414⟩,⟨Z1435,Z2666,Z3860,Z7643⟩⟩,⟨⟨Z493,(R Z1814 u67 67),(R u121 Z2934 121),Z5339⟩,⟨(R u4 Z987 4),(R (R Z2052 u8 8) u48 48),(R Z3181 u64 64),Z6050⟩,⟨(R u57 Z1242 57),(R u42 Z2353 42),Z3619,Z6506⟩,⟨Z1499,(R u53 Z2725 53),Z3884,Z7787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15491 ok15491)
