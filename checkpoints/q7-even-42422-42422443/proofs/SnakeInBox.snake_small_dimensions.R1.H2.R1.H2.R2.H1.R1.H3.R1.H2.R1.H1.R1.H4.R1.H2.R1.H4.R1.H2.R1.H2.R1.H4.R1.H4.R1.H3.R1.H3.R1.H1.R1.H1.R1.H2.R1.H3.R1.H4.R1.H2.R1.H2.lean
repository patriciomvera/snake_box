import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s32161 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522869) (lf 90117) (lf 90117)) (node (lf 88255274414894044227608580) (lf 1008926169741606940) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8338874188302428700867) (lf 9298240000213807661152) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9150666052579048063144) (lf 1153049057485979662) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1253521) (lf 3178857) (lf 1253521) (lf 1253521)) (node (lf 6862972516324592599178) (lf 125356003328046) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1504262753983479878) (lf 140754333892628) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 17114718415) (lf 6789149504627947126816) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013707411) (lf 1144009971924451374) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914660876304) (lf 16643981366) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134423) (lf 1022435873809694758) (lf 14430134423) (lf 14430134423)) (lf 66527500640313)) (node (node (lf 2214830107) (lf 1026943869269082208) (lf 2214830107) (lf 2214830107)) (node (lf 101716906541208) (lf 139652339056726) (lf 101716906541208) (lf 101716906541208)) (node (lf 827491) (lf 5682263784414951669772) (lf 827491) (lf 827491)) (lf 3260675))) (node (node (node (lf 1138823) (lf 3350935) (lf 1138823) (lf 1138823)) (node (lf 56628540203047) (lf 1080990361923141660) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 1022401787203895308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941731) (lf 8560009907512451268628) (lf 1941731) (lf 1941731))) (node (node (lf 11476885643) (lf 3424627) (lf 11476885643) (lf 11476885643)) (node (lf 103915460059277) (lf 9298167915131978907694) (lf 103915460059277) (lf 103915460059277)) (node (lf 16174932169) (lf 1022407285701640218) (lf 16174932169) (lf 16174932169)) (node (lf 141303419314353) (lf 6936723459416915230756) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12147957909) (lf 119855693643830) (lf 12147957909) (lf 12147957909)) (node (lf 3959873587) (lf 1080987063388209206) (lf 3959873587) (lf 3959873587)) (node (lf 16711885015) (lf 140754334122032) (lf 16711885015) (lf 16711885015)) (lf 1153058410315055288)) (node (node (lf 4093878285) (lf 11543085084) (lf 4093878285) (lf 4093878285)) (node (lf 103916399648939) (lf 136354743648356) (lf 103916399648939) (lf 103916399648939)) (node (lf 1062977070778040484) (lf 6493947545257412608012) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3162383))) (node (node (node (lf 1220741) (lf 3457359) (lf 1220741) (lf 1220741)) (node (lf 3288670245) (lf 102266124582956) (lf 3288670245) (lf 3288670245)) (node (lf 13490512069) (lf 1022398488803180558) (lf 13490512069) (lf 13490512069)) (node (lf 7584194605) (lf 8560136008302017871892) (lf 7584194605) (lf 7584194605))) (node (node (lf 81605370723237347941498886) (lf 3473789) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8707709976289488437388) (lf 126455917625396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1761491) (lf 1022418281220735008) (lf 1761491) (lf 1761491)) (node (lf 2056419) (lf 8560081975002093977638) (lf 2056419) (lf 2056419))) (node (node (lf 2214797333) (lf 14630821978) (lf 2214797333) (lf 2214797333)) (node (lf 103916265447603) (lf 139650460008506) (lf 103916265447603) (lf 103916265447603)) (node (lf 8389353501) (lf 1130512370738184252) (lf 8389353501) (lf 8389353501)) (lf 1153060609606910140)) (node (node (lf 12819030159) (lf 113254932594716) (lf 12819030159) (lf 12819030159)) (node (lf 68723570860061) (lf 9371981930616901648462) (lf 68723570860061) (lf 68723570860061)) (node (lf 9076870068535266394278) (lf 7010555458514021908492) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3326231))) (node (node (node (lf 204805) (lf 3490139) (lf 204805) (lf 204805)) (node (lf 8560118009301034123428) (lf 9298167914032467279916) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663115) (lf 140754333843470) (lf 1663115) (lf 1663115)) (node (lf 8523751535) (lf 1153025968278323222) (lf 8523751535) (lf 8523751535))) (node (node (lf 9731956877) (lf 125351036682247) (lf 9731956877) (lf 9731956877)) (node (lf 131404458762415) (lf 9150611980239078457396) (lf 131404458762415) (lf 131404458762415)) (node (lf 14094467220) (lf 1022421580024102948) (lf 14094467220) (lf 14094467220)) (node (lf 8121147479) (lf 1153030368069730352) (lf 8121147479) (lf 8121147479))) (node (node (lf 7969822190145161576596) (lf 17046741118) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339772698647) (lf 117661569302606) (lf 31339772698647) (lf 31339772698647)) (node (lf 2089175) (lf 1022435875822960708) (lf 2089175) (lf 2089175)) (lf 141304359002353)) (node (node (lf 1335331) (lf 14362001436) (lf 1335331) (lf 1335331)) (node (lf 34638576148527) (lf 8855446081551400173658) (lf 34638576148527) (lf 34638576148527)) (node (lf 108807456308923179341512744) (lf 6493974567954688507918) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3260711)))) (node (node (node (node (lf 155655) (lf 3211577) (lf 155655) (lf 155655)) (node (lf 125906229436579) (lf 1117012562409111580) (lf 125906229436579) (lf 125906229436579)) (node (lf 1459221259681832964) (lf 9298194966416557129828) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 9150666052578913616040) (lf 7305586274501646270484) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1646745) (lf 3309929) (lf 1646745) (lf 1646745)) (node (lf 26941055082509) (lf 138550143057966) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893197967) (lf 1022408384944848918) (lf 13893197967) (lf 13893197967)) (node (lf 1657386792662171752) (lf 7010555469509138186272) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14161207443) (lf 12080701492) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849681) (lf 1135020364117164086) (lf 132503030849681) (lf 132503030849681)) (node (lf 16577650839) (lf 828759095103651888) (lf 16577650839) (lf 16577650839)) (lf 113643491687329514818043960)) (node (node (lf 33537051025421) (lf 1135030260460388448) (lf 33537051025421) (lf 33537051025421)) (node (lf 136351858360472) (lf 131956025983066) (lf 136351858360472) (lf 136351858360472)) (node (lf 1876195) (lf 6493920523659648335884) (lf 1876195) (lf 1876195)) (lf 3514795))) (node (node (node (lf 1204363) (lf 3227973) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952419553286) (lf 1117024657037197340) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7896134315035445444742) (lf 1022413881831981068) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958115) (lf 1153011674492731412) (lf 1958115) (lf 1958115))) (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511117) (lf 9298276001523035996206) (lf 103915728511117) (lf 103915728511117)) (node (lf 1974497) (lf 846761398985261082) (lf 1974497) (lf 1974497)) (node (lf 974965) (lf 8560081973902582349860) (lf 974965) (lf 974965))) (node (node (lf 10256777027746147745798) (lf 138547391594550) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12550824099) (lf 1135032458745249846) (lf 12550824099) (lf 12550824099)) (node (lf 16711885001) (lf 1022424879901212728) (lf 16711885001) (lf 16711885001)) (lf 1024123)) (node (node (lf 10805764239) (lf 1008901980485435420) (lf 10805764239) (lf 10805764239)) (node (lf 105015911211163) (lf 136354877866086) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731273252903) (lf 1153006176397639692) (lf 57731273252903) (lf 57731273252903)) (lf 3293455))) (node (node (node (lf 122887) (lf 3473751) (lf 122887) (lf 122887)) (node (lf 7046832169) (lf 113261241024556) (lf 7046832169) (lf 7046832169)) (node (lf 1646789) (lf 1022407284896333838) (lf 1646789) (lf 1646789)) (node (lf 16175177957) (lf 6125039690877872898070) (lf 16175177957) (lf 16175177957))) (node (node (lf 11745239183) (lf 3408255) (lf 11745239183) (lf 11745239183)) (node (lf 26941189316623) (lf 9298086853637220974644) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698602707) (lf 1022421579755667488) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 1153022670817132582) (lf 1859763) (lf 1859763))) (node (node (lf 5972959257) (lf 15301910628) (lf 5972959257) (lf 5972959257)) (node (lf 99517816152213) (lf 9150548933142830039098) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843419) (lf 1044959920737026108) (lf 1843419) (lf 1843419)) (lf 1720444884832141422)) (node (node (lf 855771900466610318) (lf 125351036895260) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 68723570745373) (lf 8855419057754612645974) (lf 68723570745373) (lf 68723570745373)) (node (lf 1908841) (lf 1153024868095590412) (lf 1908841) (lf 1908841)) (lf 3178785))) (node (node (node (lf 335897) (lf 3408225) (lf 335897) (lf 335897)) (node (lf 3959808043) (lf 8264952088618760306734) (lf 3959808043) (lf 3959808043)) (node (lf 14698504387) (lf 1022407285298987028) (lf 14698504387) (lf 14698504387)) (node (lf 7449927759) (lf 7969714100451206758426) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715085) (lf 131948911755271) (lf 10805715085) (lf 10805715085)) (node (lf 131403384938639) (lf 9298194940028278063156) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106488855) (lf 1044959919126413348) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 1153024871048380472) (lf 8523800631) (lf 8523800631))) (node (node (lf 50031738707979) (lf 1144027564110495822) (lf 50031738707979) (lf 50031738707979)) (node (lf 93696104730988573316399126) (lf 126457662455886) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510288929) (lf 1022435875957178438) (lf 6510288929) (lf 6510288929)) (lf 141304224751857)) (node (node (lf 12013838499) (lf 15435874332) (lf 12013838499) (lf 12013838499)) (node (lf 1432179320012849198) (lf 8855464095949909688410) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 136904835916005) (lf 1153011674090078222) (lf 136904835916005) (lf 136904835916005)) (lf 3457325)))) (node (node (node (node (lf 548875) (lf 3359035) (lf 548875) (lf 548875)) (node (lf 8412490009117514285188) (lf 1117015860944044060) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15369576645) (lf 9372081021903331885156) (lf 15369576645) (lf 15369576645)) (node (lf 909411) (lf 6789095454835348815892) (lf 909411) (lf 909411))) (node (node (lf 1006739467) (lf 3285391) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307651620) (lf 8486430111093989425198) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1958095) (lf 1022420479572934678) (lf 1958095) (lf 1958095)) (node (lf 16175194345) (lf 1153024869437767712) (lf 16175194345) (lf 16175194345))) (node (node (lf 1220629) (lf 1035926879402246196) (lf 1220629) (lf 1220629)) (node (lf 1080961229026328744) (lf 1035945568885194806) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 53332287348809) (lf 1022421580829409328) (lf 53332287348809) (lf 53332287348809)) (lf 136905775456441)) (node (node (lf 33537319477269) (lf 1135032459349426276) (lf 33537319477269) (lf 33537319477269)) (node (lf 94905178124558541550665770) (lf 125359358771296) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876069) (lf 7231790286609372577804) (lf 1876069) (lf 1876069)) (lf 3227913))) (node (node (node (lf 1597587) (lf 3162439) (lf 1597587) (lf 1597587)) (node (lf 1035920284480454790) (lf 1144052852273938460) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486466157489704943750) (lf 1130506869958737932) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859787) (lf 6789194534027151147028) (lf 1859787) (lf 1859787))) (node (node (lf 9887652997286160605188) (lf 3449251) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 130304812884133) (lf 1135006070465806388) (lf 130304812884133) (lf 130304812884133)) (node (lf 16175079569) (lf 1022425977399590938) (lf 16175079569) (lf 16175079569)) (node (lf 974899) (lf 8560118002699601379364) (lf 974899) (lf 974899))) (node (node (lf 14429659287) (lf 12482723847) (lf 14429659287) (lf 14429659287)) (node (lf 31339638579237) (lf 117660227125306) (lf 31339638579237) (lf 31339638579237)) (node (lf 6107521051) (lf 140752723574840) (lf 6107521051) (lf 6107521051)) (lf 2072827)) (node (node (lf 1319055) (lf 12080021532) (lf 1319055) (lf 1319055)) (node (lf 9224218816401005428890) (lf 138554572243056) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 131407277777095) (lf 7010483400919983849484) (lf 131407277777095) (lf 131407277777095)) (lf 3277077))) (node (node (node (lf 1171591) (lf 3227993) (lf 1171591) (lf 1171591)) (node (lf 12416524455) (lf 125355869110316) (lf 12416524455) (lf 12416524455)) (node (lf 1908937) (lf 846754801915494414) (lf 1908937) (lf 1908937)) (node (lf 16980484325) (lf 6125057705276382412822) (lf 16980484325) (lf 16980484325))) (node (node (lf 7600842263877932630150) (lf 3539327) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 91277957943849737030778894) (lf 8486484157588052852788) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698569875) (lf 1044959918857977888) (lf 14698569875) (lf 14698569875)) (node (lf 8121131109) (lf 1153040263003439142) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416393367) (lf 16107217008) (lf 12416393367) (lf 12416393367)) (node (lf 103915996881045) (lf 9298140900131284402234) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698602703) (lf 140754334220348) (lf 14698602703) (lf 14698602703)) (lf 14093884496544902529086)) (node (node (lf 1297054836503805968) (lf 12482723868) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 139100905971885) (lf 8855446079352376918102) (lf 139100905971885) (lf 139100905971885)) (node (lf 57731273498665) (lf 6051198666989325418510) (lf 57731273498665) (lf 57731273498665)) (lf 3195173))) (node (node (node (lf 1187975) (lf 3375461) (lf 1187975) (lf 1187975)) (node (lf 11611234467) (lf 102266258800686) (lf 11611234467) (lf 11611234467)) (node (lf 13624713357) (lf 846758100450377748) (lf 13624713357) (lf 13624713357)) (node (lf 7449731119) (lf 6789194537325686030362) (lf 7449731119) (lf 7449731119))) (node (node (lf 1319057) (lf 837764097616855084) (lf 1319057) (lf 1319057)) (node (lf 8781505959783715651726) (lf 1008908577555300406) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311441748119) (lf 1022418281623388198) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114800375) (lf 1153029269363392572) (lf 17114800375) (lf 17114800375))) (node (node (lf 14698111123) (lf 1008926172358901850) (lf 14698111123) (lf 14698111123)) (node (lf 66524279136309) (lf 139651802185806) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101272225) (lf 1044959922616074328) (lf 15101272225) (lf 15101272225)) (lf 9482770506747171700960)) (node (node (lf 8338730055520019054755) (lf 17046683676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17114325179) (lf 9372081016405773746266) (lf 17114325179) (lf 17114325179)) (node (lf 136904835915945) (lf 7969786151448175050766) (lf 136904835915945) (lf 136904835915945)) (lf 3457327)))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 1080989262411497500) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 138001326563388) (lf 56630151028807) (lf 56630151028807)) (node (lf 811051) (lf 6789122476433113088020) (lf 811051) (lf 811051))) (node (node (lf 10403029131) (lf 3457393) (lf 10403029131) (lf 10403029131)) (node (lf 103915728511147) (lf 9298140893534214635566) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893165199) (lf 1044959918186889238) (lf 13893165199) (lf 13893165199)) (node (lf 16175177961) (lf 8560181050895361425440) (lf 16175177961) (lf 16175177961))) (node (node (lf 10182836931263069331460) (lf 1089590) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1080961228892078224) (lf 1035947767908483126) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12691900403601495359512) (lf 1044959919931719728) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 141303956054201)) (node (node (lf 4093911069) (lf 1135033558861054054) (lf 4093911069) (lf 4093911069)) (node (lf 94905178124557991190806554) (lf 138553498501216) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 107598678076773038304280612) (lf 6124994649384040972300) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178765))) (node (node (node (lf 172037) (lf 3293511) (lf 172037) (lf 172037)) (node (lf 2751782949) (lf 8264952087519248678956) (lf 2751782949) (lf 2751782949)) (node (lf 7047028807) (lf 1022435872064864268) (lf 7047028807) (lf 7047028807)) (node (lf 9224444023323630321834) (lf 7010591491709087449108) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1171471) (lf 3375485) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488486564) (lf 117659824472116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839151171) (lf 140754333941786) (lf 5839151171) (lf 5839151171)) (node (lf 2056439) (lf 7969849213937586257956) (lf 2056439) (lf 2056439))) (node (node (lf 1677910037) (lf 13825515598) (lf 1677910037) (lf 1677910037)) (node (lf 33538661720085) (lf 126456320278586) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698504347) (lf 882808887701962812) (lf 14698504347) (lf 14698504347)) (lf 2072701)) (node (node (lf 1269911) (lf 1080962874132037660) (lf 1269911) (lf 1269911)) (node (lf 33539064504349) (lf 139654889193596) (lf 33539064504349) (lf 33539064504349)) (node (lf 135805726941351) (lf 6789140486433576091660) (lf 135805726941351) (lf 135805726941351)) (lf 3211543))) (node (node (node (lf 139271) (lf 3359067) (lf 139271) (lf 139271)) (node (lf 15637749925) (lf 139649520484396) (lf 15637749925) (lf 15637749925)) (node (lf 5302214667) (lf 1022425976594284558) (lf 5302214667) (lf 5302214667)) (node (lf 16980484269) (lf 1153018271696814102) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288473615) (lf 229383) (lf 3288473615) (lf 3288473615)) (node (lf 105015240155303) (lf 9298167918430513791028) (lf 105015240155303) (lf 105015240155303)) (node (lf 14564237461) (lf 1022413883442593828) (lf 14564237461) (lf 14564237461)) (node (lf 7852564533) (lf 1153024870511509552) (lf 7852564533) (lf 7852564533))) (node (node (lf 14563877013) (lf 16912523388) (lf 14563877013) (lf 14563877013)) (node (lf 846776247694688404) (lf 9298167921729048674362) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1794255) (lf 1044959920871243838) (lf 1794255) (lf 1794255)) (lf 17114783935)) (node (node (lf 10625756950164750401552) (lf 1080966172666970140) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 138551150198956) (lf 9150621006130030886998) (lf 138551150198956) (lf 138551150198956)) (node (lf 66527500754985) (lf 1153002877996924942) (lf 66527500754985) (lf 66527500754985)) (lf 3326245))) (node (node (node (lf 1187973) (lf 3359079) (lf 1187973) (lf 1187973)) (node (lf 12550791339) (lf 113261375242286) (lf 12550791339) (lf 12550791339)) (node (lf 15906414733) (lf 1022425976996937748) (lf 15906414733) (lf 15906414733)) (node (lf 16175194287) (lf 1153024869035114522) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812111379) (lf 11678031918) (lf 1812111379) (lf 1812111379)) (node (lf 62125695688749) (lf 15033172022) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804250415303) (lf 1022421580158320678) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783959) (lf 1153029269497610302) (lf 17114783959) (lf 17114783959))) (node (node (lf 981886983751221386) (lf 1080983766396960858) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11511308765289750265880) (lf 126458199326806) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 17248821465) (lf 5460875833932270125068) (lf 17248821465) (lf 17248821465)) (lf 1157564758855909600)) (node (node (lf 55528894341157) (lf 1008923970718318620) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294659) (lf 9371972933313251541088) (lf 4765294659) (lf 4765294659)) (node (lf 136904835899561) (lf 1153024868229808142) (lf 136904835899561) (lf 136904835899561)) (lf 3309873))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 155653) (lf 155653)) (node (lf 99517145063587) (lf 1026940568519524380) (lf 99517145063587) (lf 99517145063587)) (node (lf 1613893) (lf 9372026976508780085344) (lf 1613893) (lf 1613893)) (node (lf 8855486620552901755048) (lf 5903633724897170210836) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1384593) (lf 3211625) (lf 1384593) (lf 1384593)) (node (lf 1417261) (lf 126455514972206) (lf 1417261) (lf 1417261)) (node (lf 1504262753983479822) (lf 1022401787874983958) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 17114718383) (lf 7305658338692754096160) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161191059) (lf 98965106638900) (lf 14161191059) (lf 14161191059)) (node (lf 97318524526761) (lf 16912449590) (lf 97318524526761) (lf 97318524526761)) (node (lf 118211661586583) (lf 1044959919260631078) (lf 118211661586583) (lf 118211661586583)) (lf 13872496543863466164312)) (node (node (lf 15944730714125) (lf 1026943869403299936) (lf 15944730714125) (lf 15944730714125)) (node (lf 136351858458792) (lf 123159932829786) (lf 136351858458792) (lf 136351858458792)) (node (lf 843875) (lf 5903624713299868942348) (lf 843875) (lf 843875)) (lf 3293443))) (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 1117019159478976540) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821732469624815622) (lf 1022405085738827788) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056429) (lf 1153009475469443092) (lf 2056429) (lf 2056429))) (node (node (lf 13624369291) (lf 3473779) (lf 13624369291) (lf 13624369291)) (node (lf 103915728511141) (lf 9371954891426951331886) (lf 103915728511141) (lf 103915728511141)) (node (lf 16174932113) (lf 1022408385213284378) (lf 16174932113) (lf 16174932113)) (node (lf 16175145137) (lf 6789194542823244169252) (lf 16175145137) (lf 16175145137))) (node (node (lf 810731505810817156) (lf 119855827861558) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550840499) (lf 1135030259721961526) (lf 12550840499) (lf 12550840499)) (node (lf 14564384921) (lf 846777891659677752) (lf 14564384921) (lf 14564384921)) (lf 1121531562716496056)) (node (node (lf 10805797015) (lf 1035922479140667420) (lf 10805797015) (lf 10805797015)) (node (lf 103916399648923) (lf 138553766936676) (lf 103916399648923) (lf 103916399648923)) (node (lf 1044961022799544484) (lf 6789095450437302304780) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3211535))) (node (node (node (lf 1351813) (lf 3490127) (lf 1351813) (lf 1351813)) (node (lf 3825541157) (lf 8264979109117012951084) (lf 3825541157) (lf 3825541157)) (node (lf 1646791) (lf 1022399588314824718) (lf 1646791) (lf 1646791)) (node (lf 8389501029) (lf 1153024868632461332) (lf 8389501029) (lf 8389501029))) (node (node (lf 9961593105863934074886) (lf 3539325) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1433647) (lf 131953475846196) (lf 1433647) (lf 1433647)) (node (lf 1794259) (lf 846764697520144416) (lf 1794259) (lf 1794259)) (node (lf 2056403) (lf 1153018272770555942) (lf 2056403) (lf 2056403))) (node (node (lf 3825410069) (lf 14630838362) (lf 3825410069) (lf 3825410069)) (node (lf 101716973740197) (lf 8043708259921224646714) (lf 101716973740197) (lf 101716973740197)) (node (lf 8389402653) (lf 972880880249536572) (lf 8389402653) (lf 8389402653)) (lf 140754468946108)) (node (node (lf 1237135) (lf 117653515976732) (lf 1237135) (lf 1237135)) (node (lf 33538661785629) (lf 9372062995410194464846) (lf 33538661785629) (lf 33538661785629)) (node (lf 8781695141208057757862) (lf 1153018271025725452) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3162395))) (node (node (node (lf 204817) (lf 3539291) (lf 204817) (lf 204817)) (node (lf 1400875) (lf 9298239971626505338924) (lf 1400875) (lf 1400875)) (node (lf 13893198019) (lf 1022399588717477908) (lf 13893198019) (lf 13893198019)) (node (lf 7584211023) (lf 6493974574551758274586) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805715087) (lf 125353386082332) (lf 10805715087) (lf 10805715087)) (node (lf 131403519221903) (lf 9371972909123995729972) (lf 131403519221903) (lf 131403519221903)) (node (lf 14497120404) (lf 1022424878559035428) (lf 14497120404) (lf 14497120404)) (node (lf 8121147447) (lf 1153040263674527792) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 17046683655) (lf 1269787) (lf 1269787)) (node (lf 34638307581975) (lf 119860592590926) (lf 34638307581975) (lf 34638307581975)) (node (lf 2089167) (lf 1044959921273897028) (lf 2089167) (lf 2089167)) (lf 141304359002337)) (node (node (lf 2617548835) (lf 14630469660) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705591) (lf 9298167939321234718810) (lf 69823216705591) (lf 69823216705591)) (node (lf 108807751456828358694338600) (lf 7305631307199385174030) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309863)))) (node (node (node (node (lf 548871) (lf 3227961) (lf 548871) (lf 548871)) (node (lf 99517413531813) (lf 1026943867054456860) (lf 99517413531813) (lf 99517413531813)) (node (lf 1614019) (lf 9371981942711529554020) (lf 1614019) (lf 1614019)) (node (lf 909421) (lf 7969669061156398088212) (lf 909421) (lf 909421))) (node (node (lf 1646761) (lf 3359083) (lf 1646761) (lf 1646761)) (node (lf 33538393350157) (lf 139649654702126) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695943) (lf 1022413882503069718) (lf 1695943) (lf 1695943)) (node (lf 13577312605488510992432) (lf 1153018272367902752) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013756563) (lf 981883683739484212) (lf 12013756563) (lf 12013756563)) (node (lf 132503030833321) (lf 1144027563506122806) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804116066455) (lf 1022418282294476848) (lf 135804116066455) (lf 135804116066455)) (lf 141303956299993)) (node (node (lf 1946378253) (lf 1144037459715145824) (lf 1946378253) (lf 1946378253)) (node (lf 1116994424494424216) (lf 136354072559706) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1892579) (lf 6789068428839538032652) (lf 1892579) (lf 1892579)) (lf 3383707))) (node (node (node (lf 1335435) (lf 3260741) (lf 1335435) (lf 1335435)) (node (lf 127005338427555) (lf 1135039055815114780) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486430125394151096454) (lf 1022418279878557708) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056431) (lf 6494001592850987663380) (lf 2056431) (lf 2056431))) (node (node (lf 9887580933094851559428) (lf 3375481) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 130304812916909) (lf 9372080992216517935150) (lf 130304812916909) (lf 130304812916909)) (node (lf 1843345) (lf 1022420479841370138) (lf 1843345) (lf 1843345)) (node (lf 958547) (lf 1153018272636338212) (lf 958547) (lf 958547))) (node (node (lf 84023517546404981246148614) (lf 139647037456438) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550824083) (lf 1135033558256894006) (lf 12550824083) (lf 12550824083)) (node (lf 16711884953) (lf 1022425979412856888) (lf 16711884953) (lf 16711884953)) (lf 1040507)) (node (node (lf 12819112087) (lf 1026916379263352860) (lf 12819112087) (lf 12819112087)) (node (lf 9224227824150620029098) (lf 138553901154406) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 108203214782563847118798918) (lf 6493974566855176880140) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178773))) (node (node (node (lf 188423) (lf 3490135) (lf 188423) (lf 188423)) (node (lf 7046897705) (lf 117659287601196) (lf 7046897705) (lf 7046897705)) (node (lf 14564270277) (lf 1022408384407977998) (lf 14564270277) (lf 14564270277)) (node (lf 16980517101) (lf 6789122477532624715798) (lf 16980517101) (lf 16980517101))) (node (node (lf 11745222795) (lf 3441023) (lf 11745222795) (lf 11745222795)) (node (lf 34637904994319) (lf 9298122882434240004148) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134467) (lf 1022424878290599968) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 1153024869840420902) (lf 1728691) (lf 1728691))) (node (node (lf 5973155865) (lf 15301927012) (lf 5973155865) (lf 5973155865)) (node (lf 103916265447589) (lf 8265123232001670463546) (lf 103916265447589) (lf 103916265447589)) (node (lf 1843415) (lf 1130531062436134972) (lf 1843415) (lf 1843415)) (lf 14093884496544902529086)) (node (node (lf 1318945) (lf 126450682740764) (lf 1318945) (lf 1318945)) (node (lf 103916399665325) (lf 9150566962934502342742) (lf 103916399665325) (lf 103916399665325)) (node (lf 62129454243941) (lf 7969849200743446724620) (lf 62129454243941) (lf 62129454243941)) (lf 3211553))) (node (node (node (lf 598041) (lf 3473761) (lf 598041) (lf 598041)) (node (lf 3959775267) (lf 11677384750) (lf 3959775267) (lf 3959775267)) (node (lf 14698504331) (lf 1022408384810631188) (lf 14698504331) (lf 14698504331)) (node (lf 7449927727) (lf 1153009475872096282) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456909) (lf 136348502523932) (lf 11879456909) (lf 11879456909)) (node (lf 7010555477762724118670) (lf 9371981916323250487348) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12618104419557713788998) (lf 140752723410980) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7986798679) (lf 1153025970560024632) (lf 7986798679) (lf 7986798679))) (node (node (lf 10404224881745549475850) (lf 981902375437156438) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1515577) (lf 131955220676686) (lf 1515577) (lf 1515577)) (node (lf 193520556769312) (lf 1044959921408114758) (lf 193520556769312) (lf 193520556769312)) (lf 141304224751841)) (node (node (lf 11476983971) (lf 16107044892) (lf 11476983971) (lf 11476983971)) (node (lf 1432213954964701230) (lf 9298185953719744233562) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 136905372803303) (lf 7305658328797149446158) (lf 136905372803303) (lf 136905372803303)) (lf 3522861)))) (node (node (node (node (lf 286739) (lf 3391803) (lf 286739) (lf 286739)) (node (lf 8412526037914533249156) (lf 1135030259721961500) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1876165) (lf 9372026979807314968678) (lf 1876165) (lf 1876165)) (node (lf 909387) (lf 6936669407425293664276) (lf 909387) (lf 909387))) (node (node (lf 1812045835) (lf 3375473) (lf 1812045835) (lf 1812045835)) (node (lf 90673421238059478307651596) (lf 9298086850338686091310) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1695887) (lf 1022424877619511318) (lf 1695887) (lf 1695887)) (node (lf 17248952559) (lf 1153025968949411872) (lf 17248952559) (lf 17248952559))) (node (node (lf 83417800140907063963435012) (lf 1116991671687872519) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8855234388183685070992) (lf 1144031961552699446) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 66526963769431) (lf 1022424879364341808) (lf 66526963769431) (lf 66526963769431)) (lf 136905775325369)) (node (node (lf 2214830101) (lf 1144039658604183652) (lf 2214830101) (lf 2214830101)) (node (lf 94905178124558541550665754) (lf 126458870415456) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 64328477483045) (lf 8559955859918876213260) (lf 64328477483045) (lf 64328477483045)) (lf 3260681))) (node (node (node (lf 1597603) (lf 3211591) (lf 1597603) (lf 1597603)) (node (lf 1035923583082487942) (lf 95669054717996) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1646665) (lf 1022421578413490188) (lf 1646665) (lf 1646665)) (node (lf 1859755) (lf 7010555462912068419604) (lf 1859755) (lf 1859755))) (node (node (lf 11610988683) (lf 3473785) (lf 11610988683) (lf 11610988683)) (node (lf 130303739076749) (lf 102266661453876) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069697294480) (lf 1022435873004388378) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 811059) (lf 1153022670682914852) (lf 811059) (lf 811059))) (node (node (lf 14429642899) (lf 12483354682) (lf 14429642899) (lf 14429642899)) (node (lf 33538930286629) (lf 119859250413626) (lf 33538930286629) (lf 33538930286629)) (node (lf 50033349713947) (lf 140754334187576) (lf 50033349713947) (lf 50033349713947)) (lf 2089211)) (node (node (lf 1564833) (lf 1008905279020367900) (lf 1564833) (lf 1564833)) (node (lf 9224227823600260169882) (lf 139654083887216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 131407277777063) (lf 7969714092754625363980) (lf 131407277777063) (lf 131407277777063)) (lf 3293461))) (node (node (node (lf 1237127) (lf 3277145) (lf 1237127) (lf 1237127)) (node (lf 15637749927) (lf 126455380754476) (lf 15637749927) (lf 15637749927)) (node (lf 15638143177) (lf 1022420479036063758) (lf 15638143177) (lf 15638143177)) (node (lf 1941733) (lf 6493992586751244533782) (lf 1941733) (lf 1941733))) (node (node (lf 1187857) (lf 136348368306183) (lf 1187857) (lf 1187857)) (node (lf 97318524510375) (lf 9298140896832749518900) (lf 97318524510375) (lf 97318524510375)) (node (lf 14564352197) (lf 140752723378208) (lf 14564352197) (lf 14564352197)) (node (lf 8121131061) (lf 7969822198936891752496) (lf 8121131061) (lf 8121131061))) (node (node (lf 14563877015) (lf 16107233392) (lf 14563877015) (lf 14563877015)) (node (lf 846777897163571364) (lf 9371927876426256826426) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 17114554583) (lf 1022424880303865918) (lf 17114554583) (lf 17114554583)) (lf 17249067255)) (node (node (lf 10625756950164750401552) (lf 1008908577555300380) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 103916332548268) (lf 9298167937122211463254) (lf 103916332548268) (lf 103916332548268)) (node (lf 66528037642343) (lf 6124985643284297842702) (lf 66528037642343) (lf 66528037642343)) (lf 3227941))) (node (node (node (lf 1253511) (lf 3391845) (lf 1253511) (lf 1253511)) (node (lf 12550774955) (lf 8043618181331607306286) (lf 12550774955) (lf 12550774955)) (node (lf 1941701) (lf 1022420479438716948) (lf 1941701) (lf 1941701)) (node (lf 16175194343) (lf 6936768489915630878746) (lf 16175194343) (lf 16175194343))) (node (node (lf 1450129) (lf 11543814188) (lf 1450129) (lf 1450129)) (node (lf 8781505959783715618958) (lf 13825065014) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564384967) (lf 846767996055027750) (lf 14564384967) (lf 14564384967)) (node (lf 16712130791) (lf 1153030368875036732) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627467) (lf 1026940570734198874) (lf 12550627467) (lf 12550627467)) (node (lf 66524279136297) (lf 119861129461846) (lf 66524279136297) (lf 66524279136297)) (node (lf 2105569) (lf 140754334449752) (lf 2105569) (lf 2105569)) (lf 1157564759124410608)) (node (node (lf 1351717) (lf 1008919572671741980) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 8486529217773582450784) (lf 17114325167) (lf 17114325167)) (node (lf 136905372803301) (lf 1153018271159943182) (lf 136905372803301) (lf 136905372803301)) (lf 3178801)))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 1117018059967332380) (lf 30239724216359) (lf 30239724216359)) (node (lf 56630687899719) (lf 1022395190134030348) (lf 56630687899719) (lf 56630687899719)) (node (lf 614443) (lf 6936696429023057936404) (lf 614443) (lf 614443))) (node (node (lf 11476770955) (lf 3482023) (lf 11476770955) (lf 11476770955)) (node (lf 97318390292621) (lf 8412724199592309817390) (lf 97318390292621) (lf 97318390292621)) (node (lf 1843407) (lf 140752723296278) (lf 1843407) (lf 1843407)) (node (lf 17248952557) (lf 1153040262600785952) (lf 17248952557) (lf 17248952557))) (node (node (lf 99516071190675) (lf 1105974) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466419) (lf 1135026961187029046) (lf 1466419) (lf 1466419)) (node (lf 12691900407449987383320) (lf 140749300326448) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 136904835801273)) (node (node (lf 33537050976269) (lf 1135033558995271782) (lf 33537050976269) (lf 33537050976269)) (node (lf 105016045559987) (lf 139653010145376) (lf 105016045559987) (lf 105016045559987)) (node (lf 107598678076771388835266596) (lf 6789077436038792790028) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195149))) (node (node (node (lf 303109) (lf 3342663) (lf 303109) (lf 303109)) (node (lf 3288670247) (lf 11543167020) (lf 3288670247) (lf 3288670247)) (node (lf 5973286981) (lf 1044959917515800588) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 7305739396888977145876) (lf 1941613) (lf 1941613))) (node (node (lf 43433863553039) (lf 3391869) (lf 43433863553039) (lf 43433863553039)) (node (lf 8707655931444491223180) (lf 119858847760436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839151123) (lf 1022407286104293408) (lf 5839151123) (lf 5839151123)) (node (lf 2023651) (lf 1153025969217847332) (lf 2023651) (lf 2023651))) (node (node (lf 2214797335) (lf 13825531982) (lf 2214797335) (lf 2214797335)) (node (lf 93091568025198314593337380) (lf 131953878499386) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1126020317460381850) (lf 1022424880169648188) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 14020088513050675347516)) (node (node (lf 12819062927) (lf 1135006070465789980) (lf 12819062927) (lf 12819062927)) (node (lf 68723570860085) (lf 8855446074954330406990) (lf 68723570860085) (lf 68723570860085)) (node (lf 131407143297191) (lf 1153011673955860492) (lf 131407143297191) (lf 131407143297191)) (lf 3227927))) (node (node (node (lf 204807) (lf 3391835) (lf 204807) (lf 204807)) (node (lf 12416589993) (lf 8043744281021662281772) (lf 12416589993) (lf 12416589993)) (node (lf 1695947) (lf 1022435872199081998) (lf 1695947) (lf 1695947)) (node (lf 1941677) (lf 6936804516513626652694) (lf 1941677) (lf 1941677))) (node (node (lf 2214731789) (lf 1105948) (lf 2214731789) (lf 2214731789)) (node (lf 97318524477583) (lf 9371954894725486215220) (lf 97318524477583) (lf 97318524477583)) (node (lf 14497235140) (lf 1022418281489170468) (lf 14497235140) (lf 14497235140)) (node (lf 2023543) (lf 7969849220534656024624) (lf 2023543) (lf 2023543))) (node (node (lf 12416458905) (lf 16912449543) (lf 12416458905) (lf 12416458905)) (node (lf 846777897163456660) (lf 9371954898024021098554) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 2089179) (lf 140752723623998) (lf 2089179) (lf 2089179)) (lf 17114718399)) (node (node (lf 15100813465) (lf 1135009369000722460) (lf 15100813465) (lf 15100813465)) (node (lf 1135011022429913260) (lf 9150666042126304673878) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 66528037642341) (lf 6051207674188580175886) (lf 66528037642341) (lf 66528037642341)) (lf 3162407))) (node (node (node (lf 1253509) (lf 3408231) (lf 1253509) (lf 1253509)) (node (lf 11745452171) (lf 117659421818926) (lf 11745452171) (lf 11745452171)) (node (lf 129755929673868) (lf 1022435872601735188) (lf 129755929673868) (lf 129755929673868)) (node (lf 17114718439) (lf 7010501426313609642016) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812127763) (lf 11678048302) (lf 1812127763) (lf 1812127763)) (node (lf 11215841098488869093392) (lf 15301640246) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441649815) (lf 1130507971215212582) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 1153030369009254462) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888236565) (lf 1135026961791287386) (lf 18143888236565) (lf 18143888236565)) (node (lf 11511308765289616048152) (lf 131955757547606) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101272225) (lf 5903597691702104670220) (lf 15101272225) (lf 15101272225)) (lf 1157563659344281824)) (node (node (lf 88253503491431971867082756) (lf 1035945568885194780) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13356277955) (lf 8855473106447699329120) (lf 13356277955) (lf 13356277955)) (node (lf 136905372803273) (lf 1153025967741452302) (lf 136905372803273) (lf 136905372803273)) (lf 3391797))))) (node (node (node (node (node (lf 548869) (lf 3473719) (lf 548869) (lf 548869)) (node (lf 99517413499043) (lf 1035947767908483100) (lf 99517413499043) (lf 99517413499043)) (node (lf 1459205866317692932) (lf 9372081019704308629600) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 9150634525732254580904) (lf 6124994653782087483412) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1646737) (lf 3228009) (lf 1646737) (lf 1646737)) (node (lf 26941055131685) (lf 131953073193006) (lf 26941055131685) (lf 26941055131685)) (node (lf 1504262753983447054) (lf 1022405086409916438) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16040714415) (lf 1153012774809681952) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403111059) (lf 12080021509) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526737) (lf 17046683702) (lf 97318524526737) (lf 97318524526737)) (node (lf 16577650887) (lf 140752723427366) (lf 16577650887) (lf 16577650887)) (lf 13872496543863466164280)) (node (node (lf 33537051025429) (lf 1035951068523839584) (lf 33537051025429) (lf 33537051025429)) (node (lf 136351858458776) (lf 125358956118106) (lf 136351858458776) (lf 136351858458776)) (node (lf 811075) (lf 6051198665889813790732) (lf 811075) (lf 811075)) (lf 3326211))) (node (node (node (lf 1335431) (lf 3178821) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 1135033558256893980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127007083520195) (lf 1022407284762116108) (lf 127007083520195) (lf 127007083520195)) (node (lf 1941707) (lf 6493992585651732906004) (lf 1941707) (lf 1941707))) (node (node (lf 7453250302387237781643) (lf 3506547) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 8855473078959908634670) (lf 97318390243469) (lf 97318390243469)) (node (lf 1843401) (lf 1022413882771505178) (lf 1843401) (lf 1843401)) (node (lf 17248952497) (lf 6936768495413189017636) (lf 17248952497) (lf 17248952497))) (node (node (lf 1237015) (lf 123154228576310) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 1144037459110920246) (lf 12148170915) (lf 12148170915)) (node (lf 16711950553) (lf 1022420481854636088) (lf 16711950553) (lf 16711950553)) (lf 1153058409375531192)) (node (node (lf 12819112091) (lf 1080958476085461020) (lf 12819112091) (lf 12819112091)) (node (lf 103916399583387) (lf 139653278580836) (lf 103916399583387) (lf 103916399583387)) (node (lf 1062975421309026468) (lf 6936669403027247153164) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3244303))) (node (node (node (lf 1613957) (lf 3359063) (lf 1613957) (lf 1613957)) (node (lf 7046766629) (lf 8855274919476792344620) (lf 7046766629) (lf 7046766629)) (node (lf 14564270279) (lf 1022401787338113038) (lf 14564270279) (lf 14564270279)) (node (lf 7315693613) (lf 1153025968144105492) (lf 7315693613) (lf 7315693613))) (node (node (lf 9961593105863866925062) (lf 3359103) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 26941189349391) (lf 138550545711156) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728707) (lf 1022420480244023328) (lf 1728707) (lf 1728707)) (node (lf 2056371) (lf 6936804525309719674918) (lf 2056371) (lf 2056371))) (node (node (lf 5972893717) (lf 15033475168) (lf 5972893717) (lf 5972893717)) (node (lf 101716973740181) (lf 8043744288718243676218) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101288663) (lf 1022435875286089788) (lf 15101288663) (lf 15101288663)) (lf 139105000063164)) (node (node (lf 1564823) (lf 119852807667740) (lf 1564823) (lf 1564823)) (node (lf 68723570810925) (lf 8265123247394833252438) (lf 68723570810925) (lf 68723570810925)) (node (lf 9076843046387410583718) (lf 1153022669072302092) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3195163))) (node (node (node (lf 335889) (lf 3318163) (lf 335889) (lf 335889)) (node (lf 3154485291) (lf 9372062976718496792620) (lf 3154485291) (lf 3154485291)) (node (lf 14698537163) (lf 1022401787740766228) (lf 14698537163) (lf 14698537163)) (node (lf 7584210991) (lf 6789122479731647971354) (lf 7584210991) (lf 7584210991))) (node (node (lf 11879456911) (lf 126450682527751) (lf 11879456911) (lf 11879456911)) (node (lf 96218744414351) (lf 8855473082258443518004) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 1022425978070679588) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 1153049059767681072) (lf 8523800679) (lf 8523800679))) (node (node (lf 50031738724379) (lf 17046757502) (lf 50031738724379) (lf 50031738724379)) (node (lf 93696104730989123407855654) (lf 123159127523406) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1144037465285902542) (lf 140752723673156) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 141304358969585)) (node (node (lf 11208532131) (lf 15033171996) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705583) (lf 9371954915616207143002) (lf 69823216705583) (lf 69823216705583)) (node (lf 108807751488355205353373736) (lf 1153009475066789902) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3375405)))) (node (node (node (node (lf 155659) (lf 3277113) (lf 155659) (lf 155659)) (node (lf 125906229502117) (lf 1035951066443415580) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369543875) (lf 9372026978707803340900) (lf 15369543875) (lf 15369543875)) (node (lf 893003) (lf 5903651739295679725588) (lf 893003) (lf 893003))) (node (node (lf 7379454317793767374980) (lf 3391851) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538124849165) (lf 8043708253324154880046) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040714439) (lf 1022418280549646358) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792662171696) (lf 1153022670414479392) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14161240211) (lf 981883683873701940) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833297) (lf 981902372551442486) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076770979996205891734) (lf 846773493613166640) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 141303956299961)) (node (node (lf 4093878299) (lf 1035953267681312868) (lf 4093878299) (lf 4093878299)) (node (lf 1531963) (lf 138553095848026) (lf 1531963) (lf 1531963)) (node (lf 1859779) (lf 6936642381429482881036) (lf 1859779) (lf 1859779)) (lf 3178761))) (node (node (node (lf 1597579) (lf 3293509) (lf 1597579) (lf 1597579)) (node (lf 783718705347707014) (lf 1144046255204073500) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8486466154191170060422) (lf 846753702403866636) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958091) (lf 6789149498030877360148) (lf 1958091) (lf 1958091))) (node (node (lf 9887652990688889487364) (lf 3408249) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130304007577741) (lf 981883680853508148) (lf 130304007577741) (lf 130304007577741)) (node (lf 1974417) (lf 1022421579353014298) (lf 1974417) (lf 1974417)) (node (lf 958515) (lf 6936804524210208047140) (lf 958515) (lf 958515))) (node (node (lf 10256777044238889312262) (lf 12482723845) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 837768498751226002) (lf 1144052852273938486) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9150593986187843141784) (lf 1022435875017654328) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 1007707)) (node (node (lf 1319063) (lf 1035923578652311580) (lf 1319063) (lf 1319063)) (node (lf 9224227824150620029082) (lf 139653412798566) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 108203214782563847118798886) (lf 6789122472035066576908) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195157))) (node (node (node (lf 319495) (lf 3178841) (lf 319495) (lf 319495)) (node (lf 11342766245) (lf 119858310889516) (lf 11342766245) (lf 11342766245)) (node (lf 15638012101) (lf 1022413881966198798) (lf 15638012101) (lf 15638012101)) (node (lf 1974509) (lf 7969714098252183502870) (lf 1974509) (lf 1974509))) (node (node (lf 113811198697611) (lf 3473791) (lf 113811198697611) (lf 113811198697611)) (node (lf 34637770711055) (lf 8265123228703135580212) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134419) (lf 1022425977802244128) (lf 14430134419) (lf 14430134419)) (node (lf 1126035161941164210) (lf 1153025969352065062) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10268893333) (lf 15436128358) (lf 10268893333) (lf 10268893333)) (node (lf 103916265447573) (lf 8412697184591615311930) (lf 103916265447573) (lf 103916265447573)) (node (lf 1843407) (lf 140750105632828) (lf 1843407) (lf 1843407)) (lf 1720444884832141374)) (node (node (lf 53328528777241) (lf 138546787041308) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100906021045) (lf 9298140915524447191126) (lf 139100906021045) (lf 139100906021045)) (node (lf 66527500755045) (lf 1153025967607234572) (lf 66527500755045) (lf 66527500755045)) (lf 3244321))) (node (node (node (lf 598057) (lf 3490145) (lf 598057) (lf 598057)) (node (lf 3959775243) (lf 1008901980485500974) (lf 3959775243) (lf 3959775243)) (node (lf 1663173) (lf 1022413882368851988) (lf 1663173) (lf 1663173)) (node (lf 8523735119) (lf 1153011674895384602) (lf 8523735119) (lf 8523735119))) (node (node (lf 1187981) (lf 138547391594524) (lf 1187981) (lf 1187981)) (node (lf 8781505959783715651750) (lf 9150666023434607001652) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564384979) (lf 140754334023716) (lf 14564384979) (lf 14564384979)) (node (lf 7986798647) (lf 1153030368606601272) (lf 7986798647) (lf 7986798647))) (node (node (lf 10404368996933625331722) (lf 1008923973201428566) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 31339772813353) (lf 136353267253326) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843417) (lf 140752723689542) (lf 1843417) (lf 1843417)) (lf 141304224686305)) (node (node (lf 12013854883) (lf 16643981340) (lf 12013854883) (lf 12013854883)) (node (lf 12819325103) (lf 9298276025712291807322) (lf 12819325103) (lf 12819325103)) (node (lf 132506789404841) (lf 7969741115451901263886) (lf 132506789404841) (lf 132506789404841)) (lf 3408175)))) (node (node (node (node (lf 548883) (lf 3440955) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 1144037459110920220) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 9372063008604333998182) (lf 1630279) (lf 1630279)) (node (lf 909355) (lf 1153006176934510612) (lf 909355) (lf 909355))) (node (node (lf 1812062219) (lf 3408241) (lf 1812062219) (lf 1812062219)) (node (lf 90673421238057828838834188) (lf 8265105211006091182126) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040714383) (lf 1022425977131155478) (lf 16040714383) (lf 16040714383)) (node (lf 141303419363505) (lf 7305793446681575456800) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10182728842672787832836) (lf 1144013269854748677) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1080961229026328720) (lf 1008926169741606966) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526963769417) (lf 1022425978875985968) (lf 66526963769417) (lf 66526963769417)) (lf 141303956185305)) (node (node (lf 33537319477261) (lf 1144039658738401380) (lf 33537319477261) (lf 33537319477261)) (node (lf 94905178124558541550600218) (lf 131956428636256) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 57731139018789) (lf 1153002877862707212) (lf 57731139018789) (lf 57731139018789)) (lf 3293449))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 8264925065921484406828) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4899528773) (lf 1022424876948422668) (lf 4899528773) (lf 4899528773)) (node (lf 2056363) (lf 1153018271562596372) (lf 2056363) (lf 2056363))) (node (node (lf 11611021453) (lf 3187075) (lf 11611021453) (lf 11611021453)) (node (lf 130304812884109) (lf 8264979113515059462196) (lf 130304812884109) (lf 130304812884109)) (node (lf 1728595) (lf 1044959918455324698) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 7010609514903689986084) (lf 679987) (lf 679987))) (node (node (lf 963853893275631750) (lf 1008908580172857402) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33538930286613) (lf 123157785346106) (lf 33538930286613) (lf 33538930286613)) (node (lf 12765696388194831515674) (lf 855787289937690684) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 2056411)) (node (node (lf 10403111055) (lf 1026919677798285340) (lf 10403111055) (lf 10403111055)) (node (lf 1548349) (lf 138555109113976) (lf 1548349) (lf 1548349)) (node (lf 135805324288167) (lf 8560009903114404757516) (lf 135805324288167) (lf 135805324288167)) (lf 3326229))) (node (node (node (lf 1368199) (lf 3293529) (lf 1368199) (lf 1368199)) (node (lf 11879653541) (lf 131952938975276) (lf 11879653541) (lf 11879653541)) (node (lf 1663051) (lf 1022421578547707918) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 6936714444521079078934) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140973581) (lf 229381) (lf 1140973581) (lf 1140973581)) (node (lf 105015240155307) (lf 8412724202890844700724) (lf 105015240155307) (lf 105015240155307)) (node (lf 14564352149) (lf 140754333990944) (lf 14564352149) (lf 14564352149)) (node (lf 8389566565) (lf 8560118009296671146032) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780629) (lf 16644087928) (lf 10805780629) (lf 10805780629)) (node (lf 846777897163571348) (lf 8412724206189379584058) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1794263) (lf 1022425979815510078) (lf 1794263) (lf 1794263)) (lf 17249067247)) (node (node (lf 1297089471455658008) (lf 1026922976333217820) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 1135011022429913260) (lf 9371954913417183887446) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 62129454243913) (lf 6493920524759159963662) (lf 62129454243913) (lf 62129454243913)) (lf 3260709))) (node (node (node (lf 1384583) (lf 3424613) (lf 1384583) (lf 1384583)) (node (lf 11611234443) (lf 8264979110216524578862) (lf 11611234443) (lf 11611234443)) (node (lf 1613965) (lf 1022421578950361108) (lf 1613965) (lf 1613965)) (node (lf 17114734831) (lf 1153018271965249562) (lf 17114734831) (lf 17114734831))) (node (node (lf 1204243) (lf 11543830572) (lf 1204243) (lf 1204243)) (node (lf 8781505959233624260750) (lf 14362001462) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16577667287) (lf 1022420480646676518) (lf 16577667287) (lf 16577667287)) (node (lf 16712130775) (lf 1153040264479834172) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111115) (lf 1026940570868416602) (lf 14698111115) (lf 14698111115)) (node (lf 11511025036863824265240) (lf 123159664394326) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1843361) (lf 140753059471464) (lf 1843361) (lf 1843361)) (lf 1157564759124410592)) (node (node (lf 29140078338083) (lf 1144027563506122780) (lf 29140078338083) (lf 29140078338083)) (node (lf 139650796044462) (lf 8855464099248444571744) (lf 139650796044462) (lf 139650796044462)) (node (lf 132506789388489) (lf 7305739393590442262542) (lf 132506789388489) (lf 132506789388489)) (lf 3244337)))) (node (node (node (node (lf 1335429) (lf 3244351) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 1135032458745249820) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630687948871) (lf 1022398488668962828) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288176133264657432618) (lf 7010483405318030360596) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13624254603) (lf 3359091) (lf 13624254603) (lf 13624254603)) (node (lf 103915460059301) (lf 8486511175887282241582) (lf 103915460059301) (lf 103915460059301)) (node (lf 1974479) (lf 140754333909014) (lf 1974479) (lf 1974479)) (node (lf 16175177905) (lf 1153049058693939232) (lf 16175177905) (lf 16175177905))) (node (node (lf 10268876947) (lf 113258623778870) (lf 10268876947) (lf 10268876947)) (node (lf 3691421747) (lf 1144034160575987766) (lf 3691421747) (lf 3691421747)) (node (lf 15101272279) (lf 140752723509296) (lf 15101272279) (lf 15101272279)) (lf 1153058410315186392)) (node (node (lf 1946329101) (lf 1144040758250029158) (lf 1946329101) (lf 1946329101)) (node (lf 105016045559979) (lf 126459138850916) (lf 105016045559979) (lf 105016045559979)) (node (lf 128108474179749) (lf 1153003977374351372) (lf 128108474179749) (lf 128108474179749)) (lf 3244301))) (node (node (node (lf 565253) (lf 3359055) (lf 565253) (lf 565253)) (node (lf 3825541159) (lf 1008900880973873196) (lf 3825541159) (lf 3825541159)) (node (lf 7047028805) (lf 140752723214348) (lf 7047028805) (lf 7047028805)) (node (lf 7584194661) (lf 1153022669609173012) (lf 7584194661) (lf 7584194661))) (node (node (lf 9961448974183116652550) (lf 3416479) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8707709976289488486540) (lf 123157382692916) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107586627) (lf 1022408385615937568) (lf 6107586627) (lf 6107586627)) (node (lf 2023635) (lf 6789194543922755797030) (lf 2023635) (lf 2023635))) (node (node (lf 3825410071) (lf 14362001413) (lf 3825410071) (lf 3825410071)) (node (lf 93091568025198314593337364) (lf 136351925076026) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8389402715) (lf 891816086956720188) (lf 8389402715) (lf 8389402715)) (lf 141304224653501)) (node (node (lf 1269903) (lf 102258474139676) (lf 1269903) (lf 1269903)) (node (lf 33539064438813) (lf 9298167932724164952142) (lf 33539064438813) (lf 33539064438813)) (node (lf 135805189808295) (lf 1153012773467504652) (lf 135805189808295) (lf 135805189808295)) (lf 3277079))) (node (node (node (lf 335879) (lf 3440987) (lf 335879) (lf 335879)) (node (lf 15637815465) (lf 8265123224305089069100) (lf 15637815465) (lf 15637815465)) (node (lf 1663171) (lf 1044959917650018318) (lf 1663171) (lf 1663171)) (node (lf 1957999) (lf 1153022669743390742) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 117656804573212) (lf 3288473613) (lf 3288473613)) (node (lf 131403519221927) (lf 8486529193584326639668) (lf 131403519221927) (lf 131403519221927)) (node (lf 14497235092) (lf 846766896543399972) (lf 14497235092) (lf 14497235092)) (node (lf 8523817079) (lf 1153025970023153712) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563942553) (lf 16912539772) (lf 14563942553) (lf 14563942553)) (node (lf 34638441930791) (lf 9298185936127558189114) (lf 34638441930791) (lf 34638441930791)) (node (lf 17114521807) (lf 140754334236734) (lf 17114521807) (lf 17114521807)) (lf 9445881521099734106302)) (node (node (lf 15100813457) (lf 1144016568389681180) (lf 15100813457) (lf 15100813457)) (node (lf 138551150149804) (lf 9372062999808240975958) (lf 138551150149804) (lf 138551150149804)) (node (lf 62129454227529) (lf 1153003977508569102) (lf 62129454227529) (lf 62129454227529)) (lf 3211559))) (node (node (node (lf 1384581) (lf 3424615) (lf 1384581) (lf 1384581)) (node (lf 12550758563) (lf 119858445107246) (lf 12550758563) (lf 12550758563)) (node (lf 1695823) (lf 1044959918052671508) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 1153011675298037792) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 963865986829303854) (lf 10134659219) (lf 10134659219)) (node (lf 91882494582086001678942224) (lf 15435874358) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804250415255) (lf 1022424878693253158) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144050661371723990) (lf 1153040264614051902) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 18143888236557) (lf 1135026961925505114) (lf 18143888236557) (lf 18143888236557)) (node (lf 136901614280873) (lf 136353804124246) (lf 136901614280873) (lf 136901614280873)) (node (lf 141302345441441) (lf 6493893502061884063756) (lf 141302345441441) (lf 141302345441441)) (lf 3162371)) (node (node (lf 88255274378863047984037892) (lf 1135024762163740700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624729795) (lf 9298194964217533874272) (lf 13624729795) (lf 13624729795)) (node (lf 136905372803241) (lf 1153030365788028942) (lf 136905372803241) (lf 136905372803241)) (lf 3424565))))) (node (node (node (node (node (lf 90119) (lf 3178809) (lf 90119) (lf 90119)) (node (lf 125905692565667) (lf 1080983764853276700) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940559313576148996) (lf 9150621013826612281444) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9150666052579047833768) (lf 6789077440436839301140) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1384601) (lf 3260777) (lf 1384601) (lf 1384601)) (node (lf 33538393350181) (lf 136351119769646) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893198023) (lf 1022407285433204758) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 6936768493214165762080) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 12080685108) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849709) (lf 981897974504865846) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430036119) (lf 140754334040102) (lf 14430036119) (lf 14430036119)) (lf 13872496543863466033208)) (node (node (lf 1946378261) (lf 1035951068658057312) (lf 1946378261) (lf 1946378261)) (node (lf 1116994424494424216) (lf 126458467762266) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 811043) (lf 6124985642184786214924) (lf 811043) (lf 811043)) (lf 3416479))) (node (node (node (lf 1597575) (lf 3195205) (lf 1597575) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 1144040757645852700) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023060679) (lf 1022408384273760268) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941675) (lf 7010501419716539875348) (lf 1941675) (lf 1941675))) (node (node (lf 1155085) (lf 3539315) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 9298194936729743179822) (lf 130304007577765) (lf 130304007577765)) (node (lf 1974473) (lf 1022418280818081818) (lf 1974473) (lf 1974473)) (node (lf 9445818464107210014896) (lf 7010555471708161441828) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10256632912558071889926) (lf 131950321729590) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12148170899) (lf 1035953265466703926) (lf 12148170899) (lf 12148170899)) (node (lf 15101272217) (lf 1022421581366280248) (lf 15101272217) (lf 15101272217)) (lf 2056315)) (node (node (lf 1319067) (lf 11677319196) (lf 1319067) (lf 1319067)) (node (lf 105015911276715) (lf 131956831289446) (lf 105015911276715) (lf 105015911276715)) (node (lf 1892455) (lf 7969687071156861091852) (lf 1892455) (lf 1892455)) (lf 3260687))) (node (node (node (lf 1105927) (lf 3424599) (lf 1105927) (lf 1105927)) (node (lf 3825606697) (lf 9371783753541599313964) (lf 3825606697) (lf 3825606697)) (node (lf 15638012103) (lf 1022405085873045518) (lf 15638012103) (lf 15638012103)) (node (lf 8389500973) (lf 6789095455934860443670) (lf 8389500973) (lf 8389500973))) (node (node (lf 96216999387275) (lf 3383707) (lf 96216999387275) (lf 96216999387275)) (node (lf 34637904994343) (lf 139650057355316) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728659) (lf 1130506871300915232) (lf 1728659) (lf 1728659)) (node (lf 1859795) (lf 8560118003799113007142) (lf 1859795) (lf 1859795))) (node (node (lf 3825475609) (lf 15033491552) (lf 3825475609) (lf 3825475609)) (node (lf 103915996995733) (lf 8265105217603160948794) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101288655) (lf 1044938474623098940) (lf 15101288655) (lf 15101288655)) (lf 2089087)) (node (node (lf 1564815) (lf 123151745204252) (lf 1564815) (lf 1564815)) (node (lf 68723570810909) (lf 8412697199984778100822) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076870067985174806694) (lf 8560136003903971360780) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3277083))) (node (node (node (lf 598033) (lf 3375457) (lf 598033) (lf 598033)) (node (lf 3959791659) (lf 98967723868206) (lf 3959791659) (lf 3959791659)) (node (lf 13893197963) (lf 1022405086275698708) (lf 13893197963) (lf 13893197963)) (node (lf 8523735143) (lf 6936696432321592819738) (lf 8523735143) (lf 8523735143))) (node (node (lf 1187983) (lf 126452897726492) (lf 1187983) (lf 1187983)) (node (lf 105015105872015) (lf 9150620987438333214772) (lf 105015105872015) (lf 105015105872015)) (node (lf 48934106587159) (lf 1022435873675477028) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523800663) (lf 7010609525898806263864) (lf 8523800663) (lf 8523800663))) (node (node (lf 50031738707987) (lf 1035941172919189582) (lf 50031738707987) (lf 50031738707987)) (node (lf 93696104730989123407855638) (lf 125358150811726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843297) (lf 140754334285892) (lf 1843297) (lf 1843297)) (lf 141304358904033)) (node (node (lf 11476967587) (lf 15301640220) (lf 11476967587) (lf 11476967587)) (node (lf 69823216672815) (lf 8486529214475047567450) (lf 69823216672815) (lf 69823216672815)) (node (lf 132506789404901) (lf 6789140487533087719438) (lf 132506789404901) (lf 132506789404901)) (lf 3440941)))) (node (node (node (node (lf 286731) (lf 3309881) (lf 286731) (lf 286731)) (node (lf 6641602578041397330052) (lf 1080987063388209180) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646789) (lf 9372063007504822370404) (lf 1646789) (lf 1646789)) (node (lf 892971) (lf 6493947549655459119124) (lf 892971) (lf 892971))) (node (node (lf 1138699) (lf 3457387) (lf 1138699) (lf 1138699)) (node (lf 59927477723173) (lf 8265069182209072152622) (lf 59927477723173) (lf 59927477723173)) (node (lf 13893165199) (lf 846759199962005526) (lf 13893165199) (lf 13893165199)) (node (lf 141303419363561) (lf 8560136014899087638560) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7748434236364146507923) (lf 1026919680147488820) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 797232803100295312) (lf 1008923970718318646) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1777753) (lf 1022420481317765168) (lf 1777753) (lf 1777753)) (lf 136905775456473)) (node (node (lf 18143888187405) (lf 1117018059967332357) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638710399003) (lf 139652607492186) (lf 34638710399003) (lf 34638710399003)) (node (lf 1859747) (lf 7010429357724455305228) (lf 1859747) (lf 1859747)) (lf 3211529))) (node (node (node (lf 1335443) (lf 3342661) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 1135043453861691420) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489772093574) (lf 1022420478901846028) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958059) (lf 6936723450620822208532) (lf 1958059) (lf 1958059))) (node (node (lf 9887652997285959254020) (lf 3424633) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103915460010125) (lf 1008905279020384308) (lf 103915460010125) (lf 103915460010125)) (node (lf 16175079625) (lf 1022424877887946778) (lf 16175079625) (lf 16175079625)) (node (lf 974947) (lf 7010591500505180471332) (lf 974947) (lf 974947))) (node (node (lf 10268893331) (lf 12483338298) (lf 10268893331) (lf 10268893331)) (node (lf 1482805) (lf 113262180548666) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 1044959920468590648) (lf 1794139) (lf 1794139)) (lf 1007675)) (node (node (lf 12819112079) (lf 1080959575597105180) (lf 12819112079) (lf 12819112079)) (node (lf 9224227824150619963546) (lf 136355548954736) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 108203214782563297027211302) (lf 6936696424625011425292) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227925))) (node (node (node (lf 581639) (lf 3211609) (lf 581639) (lf 581639)) (node (lf 11879653543) (lf 123156845821996) (lf 11879653543) (lf 11879653543)) (node (lf 1777865) (lf 1022418280012775438) (lf 1777865) (lf 1777865)) (node (lf 16175177901) (lf 1153009475603660822) (lf 16175177901) (lf 16175177901))) (node (node (lf 13892968591) (lf 3506559) (lf 13892968591) (lf 13892968591)) (node (lf 91277957943850287122169894) (lf 8412697181293080428596) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698569923) (lf 1022435873407041568) (lf 14698569923) (lf 14698569923)) (node (lf 8389599349) (lf 1153030367398641702) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805780631) (lf 15436144742) (lf 10805780631) (lf 10805780631)) (node (lf 101716973625493) (lf 8855419042361449857082) (lf 101716973625493) (lf 101716973625493)) (node (lf 2089185) (lf 140752723607612) (lf 2089185) (lf 2089185)) (lf 1720444884832075838)) (node (node (lf 53328528777233) (lf 139646432886812) (lf 53328528777233) (lf 53328528777233)) (node (lf 139100906021037) (lf 8486511197877514797142) (lf 139100906021037) (lf 139100906021037)) (node (lf 57731273498697) (lf 5903624714399380570126) (lf 57731273498697) (lf 57731273498697)) (lf 3277089))) (node (node (node (lf 79791760605869320014184452) (lf 3514795) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745468587) (lf 1135002771930923054) (lf 11745468587) (lf 11745468587)) (node (lf 1663117) (lf 1022418280415428628) (lf 1663117) (lf 1663117)) (node (lf 8523735087) (lf 6789149501329412243482) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879587985) (lf 94566925910060) (lf 11879587985) (lf 11879587985)) (node (lf 8781442908838841073806) (lf 12482723894) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311441748167) (lf 1022413883576811558) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 1153025970828460092) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627475) (lf 1144031962157006934) (lf 12550627475) (lf 12550627475)) (node (lf 31339772813337) (lf 138552290541646) (lf 31339772813337) (lf 31339772813337)) (node (lf 17248821465) (lf 140754334302278) (lf 17248821465) (lf 17248821465)) (lf 141303956250849)) (node (node (lf 12013887651) (lf 16912449564) (lf 12013887651) (lf 12013887651)) (node (lf 140200551866543) (lf 9372063002007264231514) (lf 140200551866543) (lf 140200551866543)) (node (lf 136904835915977) (lf 1153012773601722382) (lf 136904835915977) (lf 136904835915977)) (lf 3440943)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113757855876) (lf 1035953265466703900) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 47834058006599) (lf 124805710831654) (lf 47834058006599) (lf 47834058006599)) (node (lf 811083) (lf 6493974571253223391252) (lf 811083) (lf 811083))) (node (node (lf 9597722763) (lf 3441009) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292645) (lf 8486484154289517969454) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 1022435872735952918) (lf 13893198023) (lf 13893198023)) (node (lf 16175194289) (lf 8560172043696106668064) (lf 16175194289) (lf 16175194289))) (node (node (lf 10182836929063844724740) (lf 1144013270325116980) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1080961229026295952) (lf 1026940568519524406) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12691792317210438467608) (lf 1022435874480783408) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 141303956185273)) (node (node (lf 2214830093) (lf 1117019159478976517) (lf 2214830093) (lf 2214830093)) (node (lf 94905178115550791936065562) (lf 136354475212896) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 107598678076773038304280644) (lf 5903633720499123699724) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326217))) (node (node (node (lf 106501) (lf 3260743) (lf 106501) (lf 106501)) (node (lf 1384489) (lf 98967589650476) (lf 1384489) (lf 1384489)) (node (lf 5973286983) (lf 1022425976460066828) (lf 5973286983) (lf 5973286983)) (node (lf 1663147) (lf 6936804515414115024916) (lf 1663147) (lf 1663147))) (node (node (lf 774698310208405636) (lf 3219847) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 6936768500368374268044) (lf 113261777895476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107619411) (lf 140752723329050) (lf 6107619411) (lf 6107619411)) (node (lf 111830139851395718072385586) (lf 1153024869706203172) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1253401) (lf 1035930177802911802) (lf 1253401) (lf 1253401)) (node (lf 31339638464533) (lf 125356808634426) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569883) (lf 1022421581634715708) (lf 14698569883) (lf 14698569883)) (lf 2056379)) (node (node (lf 12819062935) (lf 1035926877187244060) (lf 12819062935) (lf 12819062935)) (node (lf 33539064504365) (lf 139654620758136) (lf 33539064504365) (lf 33539064504365)) (node (lf 128108608413863) (lf 1153009474932572172) (lf 128108608413863) (lf 128108608413863)) (lf 3162391))) (node (node (node (lf 1630343) (lf 3342681) (lf 1630343) (lf 1630343)) (node (lf 12416524453) (lf 138550008840236) (lf 12416524453) (lf 12416524453)) (node (lf 6107553867) (lf 1022424877082640398) (lf 6107553867) (lf 6107553867)) (node (lf 2072813) (lf 1153012774138593302) (lf 2072813) (lf 2072813))) (node (node (lf 2214731791) (lf 1089564) (lf 2214731791) (lf 2214731791)) (node (lf 97318524510351) (lf 8486511179185817124916) (lf 97318524510351) (lf 97318524510351)) (node (lf 14161584277) (lf 1022408385884373028) (lf 14161584277) (lf 14161584277)) (node (lf 8389566517) (lf 1153022671488221232) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416393365) (lf 16912449541) (lf 12416393365) (lf 12416393365)) (node (lf 828761849185206420) (lf 8855446063959214129210) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 17114554575) (lf 1022435875420307518) (lf 17114554575) (lf 17114554575)) (lf 17249067199)) (node (node (lf 1297089471455625232) (lf 1035930175722176540) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 138551150198964) (lf 9150611998930776129622) (lf 138551150198964) (lf 138551150198964)) (node (lf 62129454243881) (lf 7305577264003856629774) (lf 62129454243881) (lf 62129454243881)) (lf 3309861))) (node (node (node (lf 1646727) (lf 3457381) (lf 1646727) (lf 1646727)) (node (lf 11745452195) (lf 9297996778346138517550) (lf 11745452195) (lf 11745452195)) (node (lf 1941645) (lf 1022424877485293588) (lf 1941645) (lf 1941645)) (node (lf 16175194319) (lf 1153022670011826202) (lf 16175194319) (lf 16175194319))) (node (node (lf 1543675923) (lf 95666571755566) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 14630469686) (lf 1450033) (lf 1450033)) (node (lf 14564384919) (lf 1130506871703568422) (lf 14564384919) (lf 14564384919)) (node (lf 17114783975) (lf 1153049060572987452) (lf 17114783975) (lf 17114783975))) (node (node (lf 14698373275) (lf 1035947769988956250) (lf 14698373275) (lf 14698373275)) (node (lf 94300641405253634983526424) (lf 125358687682646) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 17248821409) (lf 140754334580840) (lf 17248821409) (lf 17248821409)) (lf 1157564759124345056)) (node (node (lf 55528894275619) (lf 981902372551442460) (lf 55528894275619) (lf 55528894275619)) (node (lf 1597507) (lf 9298185957018279116896) (lf 1597507) (lf 1597507)) (node (lf 136904835899593) (lf 1153022669206519822) (lf 136904835899593) (lf 136904835899593)) (lf 3260721)))) (node (node (node (node (lf 1597573) (lf 3309887) (lf 1597573) (lf 1597573)) (node (lf 30239724199971) (lf 1144039658134208540) (lf 30239724199971) (lf 30239724199971)) (node (lf 98530627489893313900199942) (lf 1022399588180606988) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958125) (lf 7969714097152671875092) (lf 1958125) (lf 1958125))) (node (node (lf 10403045515) (lf 3391859) (lf 10403045515) (lf 10403045515)) (node (lf 95119232770189) (lf 8855446057362144362542) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695889) (lf 1022405086678351898) (lf 1695889) (lf 1695889)) (node (lf 17248952553) (lf 6494001601647080685604) (lf 17248952553) (lf 17248952553))) (node (node (lf 12147925139) (lf 117656670355510) (lf 12147925139) (lf 12147925139)) (node (lf 3959857203) (lf 1026943867054456886) (lf 3959857203) (lf 3959857203)) (node (lf 14564384969) (lf 140749300523056) (lf 14564384969) (lf 14564384969)) (lf 1153058410315186360)) (node (node (lf 4093878293) (lf 1135039056419192944) (lf 4093878293) (lf 4093878293)) (node (lf 105016045559963) (lf 131956697071716) (lf 105016045559963) (lf 105016045559963)) (node (lf 1062977070778040516) (lf 5903651734897633214476) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3260685))) (node (node (node (lf 1155205) (lf 3440975) (lf 1155205) (lf 1155205)) (node (lf 7046766631) (lf 1144008871808253996) (lf 7046766631) (lf 7046766631)) (node (lf 7047159881) (lf 140754333827084) (lf 7047159881) (lf 7047159881)) (node (lf 8389533805) (lf 7010609506107596963860) (lf 8389533805) (lf 8389533805))) (node (node (lf 9961593089371192508422) (lf 3441021) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8707709974640019669132) (lf 125356405981236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107586579) (lf 1022413883174158368) (lf 6107586579) (lf 6107586579)) (node (lf 2023603) (lf 7969786164642314584102) (lf 2023603) (lf 2023603))) (node (node (lf 5972893719) (lf 14362001415) (lf 5972893719) (lf 5972893719)) (node (lf 93091568025196665124454420) (lf 138550948364346) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510305309) (lf 1022425979681292348) (lf 6510305309) (lf 6510305309)) (lf 140754468946156)) (node (node (lf 1564827) (lf 442396) (lf 1564827) (lf 1564827)) (node (lf 68723570860077) (lf 9371954909019137376334) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076870068535266394310) (lf 6936768482219049484300) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3293463))) (node (node (node (lf 598023) (lf 3473755) (lf 598023) (lf 598023)) (node (lf 15637881001) (lf 8486484153190006341676) (lf 15637881001) (lf 15637881001)) (node (lf 1794251) (lf 140752723230734) (lf 1794251) (lf 1794251)) (node (lf 7584211047) (lf 1153024868766679062) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288604689) (lf 123154362794012) (lf 3288604689) (lf 3288604689)) (node (lf 105015240155279) (lf 8855464075059188760628) (lf 105015240155279) (lf 105015240155279)) (node (lf 118761350267028) (lf 1022420480512458788) (lf 118761350267028) (lf 118761350267028)) (node (lf 8121147495) (lf 1153029268558086192) (lf 8121147495) (lf 8121147495))) (node (node (lf 14564139161) (lf 17046683653) (lf 14564139161) (lf 14564139161)) (node (lf 34638441930775) (lf 9298239979323086733370) (lf 34638441930775) (lf 34638441930775)) (node (lf 1761487) (lf 1022425980218163268) (lf 1761487) (lf 1761487)) (lf 141304359002361)) (node (node (lf 123156108083344) (lf 13825064988) (lf 123156108083344) (lf 123156108083344)) (node (lf 1564735) (lf 8412724223781565628506) (lf 1564735) (lf 1564735)) (node (lf 66528037642313) (lf 6125039686479826386958) (lf 66528037642313) (lf 66528037642313)) (lf 3227943))) (node (node (node (lf 1646725) (lf 3457383) (lf 1646725) (lf 1646725)) (node (lf 12550758539) (lf 123156980039726) (lf 12550758539) (lf 12550758539)) (node (lf 43435743043599) (lf 140752723279892) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911023) (lf 6494001599448057430048) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 1035923580867362862) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914795094032) (lf 16107044918) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134471) (lf 1022425978204897318) (lf 14430134471) (lf 14430134471)) (node (lf 2039929) (lf 1153049060707205182) (lf 2039929) (lf 2039929))) (node (node (lf 33537319477275) (lf 1144034161180262490) (lf 33537319477275) (lf 33537319477275)) (node (lf 136901614280857) (lf 138552827412566) (lf 136901614280857) (lf 136901614280857)) (node (lf 1859683) (lf 5534689831825006821388) (lf 1859683) (lf 1859683)) (lf 3195139)) (node (node (lf 88255274414891845003001860) (lf 1144031961552699420) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161600707) (lf 9371981940512506298464) (lf 14161600707) (lf 14161600707)) (node (lf 9150666052579048063176) (lf 1153040261392826382) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473717))))))
set_option maxRecDepth 524288 in
private def p32161 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22dc3cd4b5d81de02324bac3e316051c9e1f183e514dd08061008ff50d821ae431586a70e3e2d7412d80f30e4e33b40468f5700ae17044ba899a8e4f1c9c676c043008a35dc67685951acd1c9e07986b90e3e2d7439349759aee341c2d48d6e8e4f18ac36086b91eae170412d808d0e661c9c39b89651266253c33386e512ea0c1c7f588f507be099c1df891b1e463df24bac73312ca1cdc49988fb07ca0fd448d822119f508067fa86c10d7218ac39b820112ea3cd42f986a70b3e1c7c2d0825b01e601140468f5700ae17044ae8933129e33dc1df83bb11ea08344844cf79a9633dc2d48d409feb1ae42fd844f0e393f9e078808c9e6b08046a88f350e6e2cda79acba30782279a4bac2010d8a1ae439b8b5d0be635444ba87211a6605641aa8c81066a2afa4bac5f3174617cc4ba4b5d8d721c740af871e92eb3cd41dd8b3684031ae4100871f0e423f9c5ae8ff90bf617f439a852512ea14f42568ff492eb12b44ba4ff98d72080429587209fef1cd4399856492eb25d44b9808c9feb26044c1808c9fdf01bc0fe8f370f1d0806100871b1fdd3fce7b284dc9fe3146c3c9c06f0f26214a7f7c6c30e6e13741a683d68fa30c3404642018d7218ac34386ff0d4e1c7412d80f3089e057c6bb8fed05060aa41518c3f19da00dc1228fef0bca220c45b87d104020cbc1c04fef887210f46b78d6700ae01140464fed8e6e0f627f5c6350c563d5c046899580a20bd23e9c8a90fa5264e4c9899501193f9e360862b0e6e17cc7f386a70b420a8c1ea4fe981ce0232608c15f01192d7639a8beb0e6e2d7450e8165197206fc6088d5c9e3b19bc3738f1c98231cdc5ae873318220f8c5944fe78d821ae42f9871f069616827f2c267077e0e527f1c3071fc319e41784fdf872a3f5c29a4fdd848207ea7edc3ff07f6136a7ecc32b06523e727d3c7330d063e9a7ebc81b1046218a7eac7330dee19ec3ae486d8e5e0f8c436473f8e6a1cfa7e9c7310e7d22ee45d875c908f22c4423484390de210a446c6610dce22327e8c0f301193f3e411881a9f9b201443fc89b10fd3df639783e31ef93f2e18d86cc918b2314408874b8e561d2c35883909f933c9c45c4fc785ee0bb241ec8c710793dfe2c18f7e9b830a346e04fc58dca199c3a44fc38c621b1c29d4fc1883a16aa7dfc32909b6102c01a4fbd84b60e2a7cfc44d0119134639b84cf07621344194832b1f3d3eee32587789f73074c0b587c90f8722d43e14fb78f9e3ed63c9806e899f1cdc31b827d04fe133a405c8a910153ece12c8606901f219440748bb8d7e0eaa447c6610e911876447861c8f0f1e1c45d478b8f1622e439d4fb184f218e27d7c6cb09b9216646388588e9f1cac3a74f178e6e3c5a436c6e90e991e263c4886c862b1314263803486230c5404183109f5b19bc39586e907ce1d2a231c46708c600d27d5c72b0dca199c3a545af8b0616ba7d4c7610eb93e9e1f7875c9f4b162c2c7822e911b22343a4488b8f16222c30e4fa38c3a22e4463888a90c31e244304fa1917a216a7cfc46b08d200d27cec46108ba00d2790cf2110b53e6e1e7865905713e662e585ac9f2f3e0c4654f958b1a163c01a4f938dce1d227c8c8bb117a22527c7cf0111253d7e32d8f5e9f1b19847c5c72b0e953e262c486510b413e1e067827907da0bc27c2cf7911893e0e458887c9f0309a41674385870a18727bfc41d0b5d3c76396826907ca05943a8cf1d0ea13df61908390858b183c30d868d058a120a7bdc26906420e623a4c72b0e913de646388b88fe3226c3f84f77845a19fc1184f7580aa08b433f8f329ee70de4037880d0f2722443c945b387f610aa16ec0550b660b741174f71808609340f282129edf03bc0ef40b7807e0aa405b4f6d8f5a3dae45b87ca9ed3036c0e84103820604043664f6786460eaa276c4ed09ea1b327b2c04102ae02327b1c5b7088e3d2a74cc1e50421125e02b84969d2f093c12682b89d2b3a5474c84351d2d3a5621c843d1d29125e24b83fd08513d86221848b085d3d7e39b82730c713d760af84531ead3d6e33e845b0c713d66008800108093d2e02a8f4a9eaf0154128808c9eab03fc0914f538a7218e27a8c0ff02ae048a7a7c26f0cb63d3622f86389e9708c4019842c89ff141427f86cc9e93110c24584b29e8f015c223808c9e8b0aa418c4f43807e3cfa7a0c2af1e713cfe07f834f02453cf679c865b05713cee22887170d3e181a79cc03f016d3cde45b87d09e5f01547974f33849a3cca79ac37f0be62afa799c05503ca08c2798c2d91e593cbe118801d01193cb602a824f046520c645a8830894b12940464f2b88a20232794c17102ea00d2793c8c710213c9639583210dd20e64791cf0f0e953c863c388c89e3f1cac1f2866f04d21d3c78ecf0f07293c1e2c086d90c8a3c1a78dc32306b13c662c4859e9e2f0ebc31387449e2b130c789c73508be14ea433cf0110cd3c461068f0b8b12104c2d24f058dae191c1e2873a90271cac785878b11723c14409878711921d343a786a90c161cea782c3930d5a3c12787c8c91e1b22f44094f0b8e56204446283930d621d32784c31f07213c1e0fc859a9e0b0e54307873a911b18744648385917a22321c1c385010e0e0a781c321072d3c0646388c489a314ec36583b0899f14ec26784d1006918060408087063117fe2ff808b0c01) (ReplayFast.packedGroup 6 0x3cfa443c0eb1e890e5639783948b2f16042cb41138072044a2d5c5830b5507f601d81fc83ff00ec0ff41fb807607ea202c03d0809101e01e8406815b00dc05640af806e02ba054c037015102ae01b80aa816300dc058412b809604aa094c04b025104b6025812c824f012c09341178072045a05ec0490179030602480c0817f012405f40c580920312061c049018508960268224844f01341134223809a088a08cc0390231102601e840884530134114411580720452442c72f1e05108602784208847013c211441f809e107a3a6c72b0e9916b62c185ac90e722f44394795918e1e5243cc8c710f1211646388448f0322443c0482b912220aa3f0c8910fc11f5644887d48f3f22443cf486f9122221a3fbc8910fed1e9e44887a6906f224441b483591522212414c8a910511f7e45487de8f7722a43dd47af91521eba411c8a91069200641188008fd7208c3f5484b90de212a30ec89b0c39222644d889890eb22c445747fd91621ff2417c8b110e92086410882e90af208442b483b904220ea432c8651111207e432881e8ff321943fc47e390ca1f8a3ebc8650fad1dfe45b877e904f22dc41347c5916e1f123bec8b50ef91f6e45a87da8d6f229c35b489d914a1ada3cbc8a30d6d1e5644e86b680df1e5c037478f8f2a01ba3c6c78f00dd1e163c6806e802f1e1400b47818f02005a3c1c783002d1dfe3bf80168ea30f94337872b02ca09a43a8481b9036208c4688f8a9f33197c2c18f98a093232442dc8bd10b614d21c8c72f07210e66397839887271cbc1c943978e5e0e5a29ac72d0a6916662c085988b3716042cd448780ae121a814c58d20513a863998ea0a0031ccc8004fff8b163ffa100c73104013f8e1378fe285bb093c16e4f75849a3dd27bbc0551eed02de07580b68b67015c2d94f9b84e63e6a7c3c6851f0d411e3368f929ecf1cdc7b34e99849a3a627a8c0411ea13d8e1298f629eab01047aa4f4382ae3d0a79dc25f1e753d0604c8f40845b0154116422f80aa08ba118c055046108d602a8234885b015c216443180ae10c2215c057085510a602b8428885f015c217475d8e661d72119c05504650846021821087671cdc1d9453b8e6a14ea3a1c7310e8507c62c781f08803163420041238082048a068c05101a1171e2c585c6826b014c09a45a18b1216822d1c5890b4517162c585c48b87162c2e145c18b1617022dfc58b0b7d083e021820e842f010c10b42138086084a10ac04304290eae39b83aa875b1cdc1d643af8e6e0eba1d8c73707613c163948f048b4b16242d247458e621d123a0c7310e81167e324859e9f871cd47e14fa580aa3e92822c28b050e36ea3bec77d002d410e5d88a8905f2295a820c42d0b1a0ffc366503f8d9a043c81d503d8c6609fc13e86cd0997132c2668034a07718cc81d4ffb828a00f47fd503b8c6202947ca4487890e0ff421550398d761c7281bc05100aa0bba81ac64503f20a42819c58f0c66084c15d4dfb9bf60b2476650319cea05f46e1502f9c7a05ec73b502d8dea1484390502b82ba077a814c44508961002813c71d0e3e057c1c0502589861b32811cbab083a2dfa70ecdb1033a3872806c81b104640323c5c7290f1540862c1866b0dda08842d648c58e52231280fc1431ee5405636a86430e771ca439d4ead8b164052750c6f1200139567568e5506c23a8280ec33b05221ffc3f4c89b0fd1406e75b8e43066e3ba278dc04100863c6a80cc959202f235c254854312893c261348f08a02b17ac3798ffe9cdf39bc716817b1d013de633986a6918b1cec7bc88c49083226c4205013902236bc0c18e66902305ec0c78da48f171e2c40844ef89de1b32808c32d0d99403e397826907c20e42806c8d11f55402e19d887790ee226c3ff47e790ea22c43f350098fe2205a450c8b1096a2282803c2391a053fde7fb806ea00b0b5c16f83b2a00701bc7fb80b0a00319d43ae4fff8ce617027fec041008a13822cfc5890b3d21f643e88b1107d167e2f9859e8403080402080450d8613827fac89b10ed3fae29284de9ae7199c2d5479191521e440374d6f8daa190c2c0835706aa07cc1da85990e7621d445888be96bb054404642d985b208ba426c84d0f6f22d43db489f90fe217a315c15b16b912c645e889f0d6d080610085fd1fea1a8c2588feb0c561ae439086c31fe5341e6838a41077628da683c3bf078a2aca67bc06f0f2222a43fa82fe91fb074c67b87ba8c5735cc69086c30d7218d4315805300a2015402b8c9d18c2341c1778d6f0a1a0b2427488fc9ff73fe408a884f0f5b22dc3d64feb9fea080425885eb0dfe01c406980ed01e2128c7f54ff98876146a7f5ccd51fd630fa7fbcced0f1d3fae6b981490d8615a40cb84db0b6635bc21b851b10a321444548f358f9a0762258c6a30bd617f4343871b1e6a01c406980ed0962039c2518ff71fd613cc6b74feb809e34cc6908c3f18c2091c0488feb05860b241198d069fd70bfc05e8f6b8ff221943d44f358e361a8c2fe852b011a18ac028863500aa0bbc0298d331a4232746308d0706c20b2447b4f2381ee04a23cdcf6b0f352cb6258808c8e4f1c9c5968aaa95630c7c1908ab0900722c44014d778db2359e45888a191421ada6a5c33b0ff722f43fd4d419152214267dc7c90f4322d43d04cf791521f324bac975167d2cb61f08b2c99db)) (q (ReplayFast.packedGroup 6 0x47a625b8534a3cf1ba47c551e5837e0ec28f1c58b0df647728f0c64b23bf0f343a051dd89821b328edc53523b321844679046a3af41fc3a448c78b06231a267c6cb0a6e133c1d950658cc6160c2e99064a3ab14dc2684f358f223cd28e9c5db0e053d6e2c58f5aa3a3095418745f98bf21c0a831c70320c616aa8e7c32702060d628e6cf8b0c2a0e428e5c875112d472644587e4a38f18743cb51c5a1ee3e2a10bc259042d470e18e8794a383107482388cd237f210424051bd84ce0e428ddc5c905ee1a2a8dcc4130b3d46de2e48fdea363198436e85db232e3e2a788c65b1e2129ce8cd91b1202a0f042a091b714ea152453951b7a33e29f28dac40b0801416e46688cb1fea21d42cc870503e6416a8d9c6bf06a546c68cd854114fa2a048428a7ea35f0d4427151ad841a195415c51ab90e62252887d10f119546a62ed85990bf21c128d3c4c10a5946962ed85968bf321cc45645f78ca611ec78c80ed0bf217dc04651a385820af410282750069468636b83bb0e75467e0bb8f14a33b3e3c3a4519b8a86269a8ccc41309c142f632a90bca32f3e3c3445195896617ac2175193859a088a8c8c0d703a1463e19b81faa31b05443898109826a041e08481070d99462e22d868522b1462613b822b0cfe0bb28c3c0f7022d46161928380a3070ca413e83b08f67203c3d95181886a0fe408a9157080945fe1749158a2fb16a4112400781b600dc0a081190f621e7c7da800701550e1e0a88251070d45ee3db8126a2f3036c01b804b01ee1e343d69174a2ef063c05846998d321a4431c5175831e04528b9c0f902f60452428c8510a2d454638d84530c0a169438d91510c9218128b8c83b0f8145be1fc8404a2db1e3c3fc82fca2d7021c296516988a2113c04580890e3a0e228b3c0810a59459607684b2a1b7021c86d5163824e004c111516182b6077a8afc447085d457635e84dca2ab05748aa915b810a077a8acc65b2189455e41087b4a2ab05742964bd98b962f627f7c03b0baa172c7f751538116020c25951518e36181a8a7c0ef062e021c0ef514d81d240aa8a5c4390f2145260458316a28f19643a2514588de11dc31c5143848600ec025813d1f69450629686f30d99134e26986cca27f123c068513d821602641d18178a277042c366513981ee045289bc1e9042544d61a48122a267093411651318b3a1822897c4fb026944b638d8386a25703e40c18114a253122c2838428a24f1f5c3d9512586c2078c1135123812202fc055912199da1e8a88fc11321d204a288ec4f308511d2e397911b0c3a205c466874aa2371abc35991199f16445e7878390a1cf0954109446388c6439a7cfc0451f3d44567da806f0f7a20ec0958015083d444e562911194ae0edc59f510f90ea1c12886c6e10a2613aa885c795115544261908b1ea20f03ec093510582ae0d341c55103812a02fa880c15706b143fe6b48d010b5235c287dc08321f5229e3728fab1f2e229a87ec10f006943ee0408388a1f302241c44f3f88823cfa87bc875119543d60f181faa1e70a9410850f1877a26c2877d0ef076e0ee44d050ef94820f0c4e850ed878e2682875c273075d43a63d687b8a1cf19f431c50e58cde3e2a871c2451f6943861f782791f4e1afc1d950df875a0ebc35f862f0eb943763cf87b0a1b7020418b50d98cde2a7a86bc1630761435681e83aaa1a719641e78740a1a307e436c8598a19f186c1cc50cd877622ba865c60f072d432613782bca18f09bc17850c584de18e2861c3a30d9943062318638a17f025c01a4aa58cde2a9285ec20d0b4142ee7cb9020a1731bb411090211f9b3f341b250b786460eb27a2c6711e8942d613f83ae9f6f3edc0e850b38c6e0af2858c321072542be3298210a15b094411950ab8b921682854c4c109b9429e0ad8388a14b102c26d50a386460d52158c2b10c71428610686550b49427e18f8396a13b1a1431c509b89c20574225852ca13309cc1d5509786461b3284ac2731ecd424e13e827f0629424604d8f38a11f081415c508d8bd23f7a845c41509d542262e4871ca10f00ac19650858ada400a841c50f0e05420626184daa0ff3e1439d507d87f610a283dc4c320063f7c20984530a5a056427050798e763f241c950779096227283ac67b0dee111422985bea0e7130426d40c784f6031c17850719066209c203506f84a608b2836c157070141ae0819069868a048a833c405104201ba832c8c70e06418e43c88aaa0c3130c20784da8823194c2088f18a0bf12c4464505d84f20bd282dc36b06a5416638f84530e41415e12f8602a0ab1b442e68704a0a721d442e505185e20bcc13b8230a09f1fe43c7504d82ae048a825c279075540ce0818122a04b1fe417f50059cc213a477e50038986104c26d4fe58efe1e8a7efc65308263c627eec6511fa53f0632b8fd29f7f13cc2964fa984ba180a7bdc78f0ff20c027b0c5130e0520fe41f884709d53d16132861c9e7f0fec2164f258efa1e12791c32b1f7d3c2601b90029adf1ca46b74f038e5e3f7a446c72b11190b1633882c49ae7162481948c78dd63f0245dc733117522f602b8f60916f0f8c79248b58e6a4092458c737200920460c88810915f1cbc78448a980963c8a453c5831ae50b6602a82d88c57096c31548a58e5e3f92451c03b1fb9226e3998fa891330f847bd489182ae) (ReplayFast.packedGroup 6 0x162c92585cd244627a2925c5890b162e145ce89e7166e2e9454086df0ea1480e027804b19293dee06f8f7aa20b44142249252a20b491c3c986ff0d8e493c928924b0e02441426d86330cb211d49019248a20b492c38086ff0d8e13748829248a4a71b1c26d52518f261bfc92783d10b12163c6b8923f24a2084c92986a51f81494e36386330cb248a415d52518f261bfc9278d71247e0f4431486310d8e1964043830b0d4e1d8426e81231eaa03f429d849d248a1592927c5890b1617fc34f8fc0a49b00a4091524b8ad23342924c5691981491e32c83d12472490a922c6bb0d8e162c2c6850d091610aa921d02b03be0554920c6c709b948fe91f85890b162e9c2e68b9e944317344f34a198b12162c51085cd143148fe2c4858b0ba6176c5ce523d8eae1de291dc5890b1e0964109523980f2020c07680f31ae548de2c5858d09e610b2908cced01511e4e1e786591fa61e4c3b48761242227b291ac361190948461da8b010c621b1c2c58ba9176e2cf41f18fab11923c34858816302ca14ec5c54de9808237a23c9c65907a21b1c3c98ffd2462244c90881df02aa1372919cce918fa0cdc697523180f201ec0ef522f8b12162c514ca1b1452172c51152218ac61584806c44f22ce12ca7fec58b0b1217fc5d489ed12aa2e845d785cb24151e4e3638ffd0cb23f4c3af8793079e0f44806521580de208420449b98b12162c4dc89b70b9626d2806d2150d8e16242c5900d174a27c45d68bb30b96482c38a8dd90a7e48845c7500d8b12162c806922793d227ac4f385cb0c7a465e3339196a01b40344a9853f244e2e22916c8c924573c341c9500da42a1b1c2c4858b201a2cdc59c85cb24161c546ec853f1666488626e8f551f85465e8cb8fc4a01b48548068715244148a623a84daa443376431886c70b1214fc26e8f550a76488c5c28af707c6488290cc5890b1601dc03a8602a01b482c90c9228915f0f9480688aea45316244a5853f170a489e9008fc2a433172c911858b129e480490c52238c621b1c2c5853b243314fc5c3520b99a206040c98dfd196a31f40398f548f270f3c1e885890b1619645cb8793231a1da490589e5128e2e445c98b35172a172c90a92190552488c912cdfd19a1488e5ca86c70b12162c38a9223243a180a911c58b172616245c886290c66094c91083df07ca0bb453f52218b9618f433391971f55487e4448688a43318cc90c8dfd0e2e487c15d82591ae548568659214a41700fc905521f8d761b1c2c4858b241e1c8c7d4921d889a136a90dc193032e307290ac6bb1226485290cccd1184637640c5819d193e3d5463352178c660aec6b98083010e09640ef8cd0a42b48440ef8dd90e45484e66d85951a514846489902aa41f483c6118181032630848f78c1ca41f065c0c5819d193e47bc633520d941a172c507520b8c62011423d50cba196056c03c81de9bfb06046fe520982be0234901c25b2405481e11089c6a40b18a4319858905763dc4176520384ae0aea900c17502e23e528fcc2570425463632c8fd2a25f330465d833718cd432e48991609c030c1c3534dff84be0e026feccb50326065c63e8c3b1bd303fc04c8f949bb316242c58089010e180a489c08301de03a46b9484f8106077a3c9cb9b172e19643af8fd28b7b230445c88891e4e432c344450b88a21a8c1c3c0f309650b4e33086dd1f15002602580091bb9017e3c9851680bb187c31382f08013318462f804f009a37f46f7884f0b6e16f4004871d0e3e13ec8c6400998be31840268def009e37f442785bd020e00244698dfe8013244c2c88009009a37bc1c38df718be31840278dfd109e16f408385b71c02169c02f805d0e02178c43788530a160b4c09a4913801201346f783871bee317c630804f1bfa213c2de81070b6e38047b88de9225e37fc380891323f20cdc0918dd8a25f01346f78c5f18c2013c6fe884f0b7a041c4694f4b9ee247dc78cc6551e31213e0268def009e37f46308c5f109e08c401781ed0a063d2c09a48d382a644ba427c04d1bde3ccc6f4804f1bfa022c043884f1bfe13ec21680310269213e0268def04a237dc1298e01010e002428787010e4a244c19b8dd9084f03f40914009809e37f4283804d1bde013c6fe8009084e05440a98f4b1bee37fc2db87011c010026197800900b6109c09082d31bb2213c3d68116884f109c0268def009e37f46308c5f11a50b4e02d805f02a637fc169851a8a17013c6fe805b00be139427d85191bfd109e213804f1bfa1114220808909be13042638134884f02240278dfd18c2317c07e84271bee0d142854427809e37f4222808b0112021421351ff9056214a469c1350062041c2de842c884f01346f7804f1bfa318462f8427046200bc0f6850b8a0604d2213cdff009a37bc0278dfd00a6318462f85b70b7a16ec70081070e0204d446984270119140e281850b0d993d2e04480871e9547f61288230a3f703f40a681348b7716dc2de871c85a701346f7804f1bfa318462f85670886122c8948507092e10bc01880330b6e16ec09a8087010208b47a4864d0d4e0b4c34e51f9829a05446ec83371bed47de0f2820ea3eb03ac79c510d896e44328f9c32904fa0eaa837c5c720de16fa8f8c5a504b23c628f7c1591ea9469636891a4a3db1c34366469d8d3a1a5c31c50d7a1ae14d28f5c0ef2055))) (q (q (ReplayFast.packedGroup 6 0x4a4638c884d20554476227848b22394a3e00680aaa51b013c1fc9066a517180413790daa5130d0c109528784be1812942c34d209945ce0a09172a50704342618178a5030d347a8409d8136027431c527f859a02f28fbc24d23ed48de01c9236936b27544da83bb143910861fc85a9084149f60708f38892b00fc074808c8913122424a863885c70f448a342d785ae0b8c31c527b89d204a293cc0f9066e044a93bc289015944c62269130a1c700ec09f804b087e438a93ac13b01f623f4093527384860d7c1ba5271885e10c4042802d01a149be11c81e303fd49b6260852109bd49ae8748114800b20dc7da8005083d49a625992678c9a11ea932c19324c7074c7b68114a4c3110424c907c9e5703cc795525f807a10ec7da525d812a02f2408c8111b0205fc6c6515ba2b606540bf8c20a4b713a464c52598b3221cc43d517781b645da92bcb910b962e4a906d20d1415495691f89b0a4972cd4923c3e315f148fe9178cdb1a4a0ce46375239866a050c089521d82722b8607b812695bf174c5ce4add8b12162c56e8ae10ba62b7a803d21d200e33a2009c01303f548de7da87b10229456e655817d185d439e021803f057d2f6e2c4858f21cd2f66044915a97af16242c58bdb17b22f5a576c0ef02aa077a573caed15cd48be9178c73066631a2917c335066e337a911c0e903bd43e62c5858904be43e430240078cb2001c3a25101870644041c4521d848a08fc66b5217807a00ec671520fa41e06440bf8c64a41f31cc0bd8caa94232fec508520b8d8e137a902c34f191546c612d8388a31b025c0684e979d2e08c27fecffd1a3208ec6814ffd849208fc6774d73888a48da003c659000e3f4a63dc6a320ad21360418081071507566818d1905923172003c1d5000e0f444264bf38c7a46c25d4c13b0282325c2138c7a909b1dac1c141d58cb23f4c0ea8577000d15762e58bae883304a4426851683ab001c32c841903aa330400383d10aba34c250cc5cb175115762c4858b0ed617fc697855d245e286450bc5d30bb6285a2aec197032606046158c6f13ae329a0eac0070cb207545f98d731ffa1c0420c855d231a064c2bc8c7a9ffb001c7fe876d23193ff600383d10cb23f4c3b58ffc9ae72fcc0ea800707a216242c58cd318ce1dac3b68793033a308c157912f1ae62b9c5708aed8b962bb25f9c1d5000e0f445f98cd30ed61db47fe8d738e0215e46674bf387a20754003918d0ed61db43c981811ffa2fcc38089d70ade32ca4ebcf5500e637a23c9c55d245d07563c98d750f26001c2b383d10b16163c3b5876d1ae6010490589b103aa109c11889d6884f053421351f98f4202f2882c79b03a50756020920b19a2021c09180f501fa32640a38ffd03aa0dc4865d17b0f9135ce6688c7d032626c47fe891386e226fa3c9c0070b12162c8c6876b0eda17fa20cc76d1fa5001e1e886c70b12162c32c87930dfe001c20c8d732196244c66891050c0a114c90e51058832432c32c83d10f26001c6b9891319a233041e7807500fa021c129825d197a485c8828de90246327c07e8c851e2a0d8458a8af102ca271a882c4190cb20f443c980071ae6432c4898cd1247644bc55e49138dfe16242c5858f2462244c0ef8089010e0554109860524662af2865c0070f2616242c59105172535ce003858b1726106432c83d121961e4c37f8d7319a2001c2c491058b9a2e426b9c5890b16097c30280890715322e2c4858f23f12fee2c4858b141a17345054bf38396483c0cb8c390e0230aa4dbc9b717e6176c5fd49b78b9a174c5fa44198832001c3c985890b1627944a2894717222e4c2e68dfc88370dc457c44198f261bfc2c585890bfe196420c40078f261bfc2c4858b0cb2001c2ff84198d3e3f4a003d105248e1e4c37f83d10cb23f4c0038cd1070618c436385890832106c1578cbb136e14fc645912f09b23d54665853b0b2a2e12645c6310d8e162423a84e119963d542ca853b159d26de2c4858b191626dc2e689b4991732ec2c4912f09b2279c510c595199515762c5855c8837162c907841b0abb28642e989e88837308c9078cc10c66162414186a5197e0aec06e8f71197a0134611824b089e18c42c5858d08f6127426c842b18ce33340a184391e11106636385890b1e021c03d8159042613848978475241e35cc35289b8800f19647e99105089e491c3c986ff07a216242c5858f0b1a322c02284d908ea483c20c852d085a2784043815f042635cc352923f18fa33a49198c3b1ad634bc1218007083626da20cc3d1220a491c645844f08ea483c26c80450cb23f4c91c8793079e0ed42c5858d0e6215743528761093a10ac27b8d730c660aec12b85891ee208dc03a86bb0d8e1b249018419021e40fc7ca80cb2446275e64c8d031a5e0d844df44198b12162c1418163037e06f490289d7144231f461d8d191ad631740a080dd2246106478449d7944e275c78f89ac991719647e99105089e491c1e892390f261bfc1e786310d8e0a0c270804102b2048c7aa852d004600a407a80fd09ca023411b855d0d4a48dc23d82af1916492c3fa87bb1052493c6438c95192632642ca9251886a1022927c13b0251492e06f855d0ec2127434382fd058603441fa81c8991734646898cd9191610f42ca813b0252102441587bc8abb1bfc259855d0ef1488e36386310a76) (ReplayFast.packedGroup 6 0x4e161e69384a35316c48d4538d8336367a9c5d0fb22c10fbe1f7904aa3871b8c8e153898cf616fa862c659000e43129c3c045008616929c2c3ef26754e0e0388034a70309cc1ee46b38d660e5a9bfd2fd0d994cf6115933c875f0ecc1d7832307b94df6191933ea6f71bcc2df53798d7e1c8a9bbc6710c394dd60f98290a6e7015402b85c6a6e318dc15d422384461f863f087bca6df1f140b551058126036c0be9104a6cf160c9b35011806200cc80844c989921b329b6c68508ca18e29b5c09902f146a689d81788d6319040fc85db23521664358900aa6d318f42ed8688a35746ac34453678dd6359a7e3c68b1f8e16b29b2c5c921794cce1929332a6c719ec37b85c0a66709c4999536184ee08ac0f8535f808600fc15b46b38d6618727a6c64d1e993ffe37d8ffea6bb021c040830ea6b7096c1875359863a0cf29abc27306460f2c1d85095879642529aac4570a694d4e23884790c7146a631e91a89b2706440ca8d929c3b4bac1d84e0f9c1e064c70e53518cca1a2a743c6f30b8136fe6df8e86a69f0fb499d4e739cc606246d54dbf9b7e05f47394e1d9c1e061c7314d8f9c3a064c0cb8d8e9c1f383c0c08e16a69b17240f985a0845f09441174fc784323f1a9a5c0ed25c94d0e74c82ed05ea09549a1534984ba0c62605c5d318154d1e0798318a68b0e241ab534381ca0c629a0c5a523e2083a99fc27907da0eca402c365059e1fc4402508f84e2423a99ec67f05da46ec2e0533b84f23d9a99cc65b08f54cde22f8f5ea66b44041a95333840a07c2252c4ab09494cc62ed910f05a54cbe1329034a65b19e413783070c9e0bb47b882b88beb22e430a85f4a4b309bc3278638888f111c21451c98db2176c7f7507f85f209948e48292918718f42e5925926111fae1e2826505f23c1481a87eb11852cb683f8f8a895f12bc5964fcd8dda08847e69308a65746847e490cca613172c81051bd863e0edc8de4fef86e21b8c38245d78bae3fba8a0c58b2281118e2c584628007012c00150d58e6e4352791c6cb1e454b6612e9308a32b15b48ca51ff887647fa931c14124c5110622092d8a51b10d4946526582824992832c6eb20c940f639b903ca083015c820481b8dd2206a47ec0fb11f949ce09d9272a5c31b74970529f81b64a7a8bcc13b22f1470633691c0a2a3097c8a8511b8c22446a990c32126414c7e33d931ea3cf19848f3530d887e4c32983c143260d3f9e0298fe6a4f3050c93c527781ba49da210c43d084149ee09f927aa52315f49484ba982922ea28bac14122e9448e06a9122a65310dc8b7518f827e461a8bec23f22f943c6121918ea1db0edc8785055878a43b236fc6df20a904ae12c812aa62b111c98a531384b24c4a246c44709194bb61e692eca543057495052df88c24b7a944c257251144c612c9130a25b097c89652b784a64ada87ac23921e9469631e91a4918f19a446350f384aa43ca454c13911510b6612782d8913719d444d48998e5e2262448c0411121221e12d8886a3f3036417f91f90fe54c9e3b58fc0a64b1db48b3527d812e49f2004c04900114636070918ca0fb110483e44878886121a100c62304013dd60f28f748b6711042d94e9980863a62991c685019e0bd240dc3e310363df2990c26707c60e4298fc6f720dd4c762f485e70ef14bf619392fca1930c1c86445f59e4e0e42208c5f508214af6305860f2231304612d8c10a22b195c3a2486f904e220a26bc86f10a504ae22692bc800b135c3664003a22a001400187bd02554c6e0178134a633012c09f8790a62f08fc2ca81e303f94c562db842aa6271674109531181f205140c38114a61f052c3c8530d82961c0428d400b80161012985c0eb25c94c263518f0b0c114c1e19b8118a60b03c40ef5195891613cc8ca852ca6071f2c0e8530181e240aa97fc0e701a13cae12e8f2a8b63028c0508638891b16c4246842aa5fb0c9401a52fb87f64472899c1e522654be633b845b0c9a18e27f3c14f1fcd47fe8ff8404a5ef1be480050978e6e425a97ac68307e61d72979c6bd0e414bc6221842aa2cf192c7e942f3810a459a175c2f30c5e0baa977c6510e894bb67b392eb8c4e1d12974c8d10e9d4b9e4648f0d2161219e44788670ad54b9604c8f38a5c718fc8d052e18d9e475a96fc0b304ea029245bc269116d4b760d3853a95c303dc57052db827244e296cc4ff20f944ee086913aa5af024496b4f0b8ca63c2a427c087109d4b5e06a80aaa5ab0a7c31c52d383c6088a968c3f9086a1012967c02300360564227808ca20b441405552cd888a0232949c13b252544a62219128a597110c2478428a59320ec03752c78e021462962c70b020d4b0e22992be85831bfc1c142b7856e189c16052c1865e045a95fc15d09294af62ce8604a57716d411851ffa3fe145a896c15f22594ae68388422a56f16dc11852b582be0e22959c20f1e32084a865d0cb03a14ac67b681d0a55f03a479c52ad812602aa47ec13b11fa04a2955c25f011949ae261853a95c304e49358ae0a553024406a80bea54f17cc32486a6a54b057c7ab4ea18eca3a82951c7cb03b13d1e12c8f46a53f33b4413929ea543113c2bd852ca53f065c202801101554a7604c8f3ca537013c8a552998036008c046401980320084046529786861b323d9c7b302314a56040808306820e02949c04b1f6d)) (q (ReplayFast.packedGroup 6 0x10c020807b07120d6a7f7c63d17e7176c8e991cb1467198c34449bb8642403a401c5812216474a299cba50bb62eca28ec0f7223d0da6134839085a7198c9b4426b90064e5a105c86d041609ac4648f0d05a60da499292ef0a3a4f2c52a8bf314a114764f58bf313cd0da637f820b0e8e0b4c7dd426b85a6451c105c26b1466500c1e089a104d628cc1dd83c10d9e232c4668ff505a61b8c190872f13623c444f385810c86359c25a88a113d60da44f1853304150da651983c10e5e0c8437188cb05a60eec4d88f1113ce23347fa88a113d61b3c2c08d67096a190c9df820b934e0c1c105436784e208b2135c8c907c60c841358b7f06ce2e3491584b7219d0d9e1b388c91e1a27bc9e58a5706d21b447888ba286d315241358b7f11923c344f793cb14ae0d9c4678789119621d416983e30e8e1b8c37f838d17321dd428987030b923c445d191d30b9a2ec45d5864f0ce61a9c18383f5151215ac777817f116d09ae4648f0d13de4f2c52b8367119a222416983e30642155491588b707322a24131860f0c2a3fbc5d186d111923c344f793cb14ae155491588b715122e344ab83210dc60f8c29f88cb10060da416988cd11120d9c1cc82630c1e18547f78ba317321474135826d0c3213041978ff50e5e26ec6b38373097a12fc3c187d703f6166c20184da9fdf46ec8d68307176126ee43a88030dc60d9438282190b9242f45d186df26622eac7ff8bb086cf232478689bb119621d440183e30dc60c8456289ef06e21b4c7f7836706ca08fc88d50cf9e1a3e848675409a17a2fda700c64f0cf238029fbc53127ed42c63308688841709bc33c90370cb60ae410582bd016a4d7c23a90b0a80f1cd42c5867f1e9d42c627084a72161420e7ef84130b92420c26d50c18cee430220cc13f08310da6026804b06d14fa637e86cca37742f48dd91ac97e70f8c5f953cf89b6137420790b0a237232c43a87070ffa0ee488c833b22360cf49f484e70f7e22a2299c3210e5e4f3c45b88cd0a66232a867d0cf0a694c4e0f29312a80b3cdc44153ffa36e4082299cd670a664ffa9dfc26927fe11549df5403877e28ca450c87511415006316847aa7ff1cbc33782690c3922862c086d111424fd29fdc6d31fdd4fde39782670c8218729fad1a523a6100c28784daa3a71b448e950c58e6243129f7c44b09c142c6090808c85a74fbc1da83e314660b4c43688c91e1a42c4915d22b13dd4fbe2ac83b507c61b8c9f7866d27ea3e2a9f7c3b514660b4c5b753eb8d0a431a9f4c1e327d54db621f8790a45705945c64a4984de19e418382ec90c33f3c468881910c212dc7c586138c2614d2519c6e30d9e4eca169c7470dfe48ac3688a3327d229242b3877905a60f447ee8a5085a71bfc3a38a331492159c3bc93e924561b4c1f1832105a628dc32c873ea45b174c4634a4994920f449f48a3324561b4c1f1832105a615245274a49a7d228cc91586d307c60c841698549157928ce91586d10d560ed4371864b27d229249f783d10e620f8c4d08a510b1228cc30a8613245a3c0c5264a338642446451983e310363e2c46482631e1a4db48588165149929269f483b527de0f4437183e3149226843368f8b11923c34858816527ee29329f7d3e924561b4c37193ef27f54fb63698abca45b130c23293bea4570ed41f183210dc64e5c43a87fd223612d49158371067a1c1c088850f09b948ae1f1832127da4fa49ff82d3876a0b4c1e889a114aa48b452642d3876a2b0c55d922b05a54ffe9f687470dfe15249fcc7791f814fb699293e927da4fe49fd83d113424ff629f8a4ca7f70ed41f18321157621b4915c9b11192059491553f9876a4fde1f1886d27eb232478693f3a1624fc60b18f14a7df0ed4190911914ce28dc0039398a7db4fa455e83d1149d4fae3f187d7044a1b7c0fe53e9876a4c869f49320a45b059491682d2a7d33f3c468886ca7cf18547c553e184ce4f829f2c66d1f154ece19083e3257a1cec9d993d6a7c709bc17753e18cc2206a153c297054e18e29efc6730b8526ee1f193cb237a26ea45bc66f116d4f76139830ea7b71d5c3ba53d9878227929ebd2bd16594ece45c86151e4e3df2862c68521892ad633993b29487290c7828ab4a7ab187c23d844909654f4e12d8f64977719843368bbaa7a3014c02881c8a79f0f9c87253cd9076005a9e5c3bd26414efe1f183210a76058c9df874ca793099c40d53c7819241429e2cf85208d4cf613b933ca787054409a53b38c924eca2fcc5db0bf246929e0c3cd1ece189c8ef53bf9e1e0e629dec25304654eee36e888e9e433c847c953b98cc23e4a9dbc5b102f11ace1de82670c821aca9dac58b0bfe35d23f3c63d05f243443f3903490ef07e48688877067d44661f2866f04d24462198c59906621c129d9c5e70d4d4dde22b9376a76318bc15e53af8c8e4b82206c40d08014eb67868396a757193c15e53a98cce16ba9d3c269072d4e9637c86cca747192c3b08fd2a7433c043f2539f808601041ac4fbb8e863eec3a247098b921c229cec0e922c14e6e0bb933ea2371cac88d53998e6a19e47a75397902a4e5a88dd11b0d6e359c7e793979196473288dc61922353f5e7eb8534a72b19e47d840ad8122035405652598cf249629c9c7330d063ec29c8c3d71dd1452604291489e0705947815381a7020eca9c7c7570391) (q (ReplayFast.packedGroup 6 0x2eb2607ca8b05f22962605cc0b0bb6172c60a4c0b8b12162c6058c0ea8a31aec38f87230ade1ddaa27c5890b1e0a8ca23c255042130362c48c0d0b16304c35d9446a2eb00348ba544d800e0f5aa25c72108a63ea2a24cce51ad616546af54478e3e2ebc2e68d74a88b1c842298602a887113c25947e784ca1f9aa20c451222d4bbe78a845f0c9a4bbc23d46278c4e18bc353543f81b605040c781d0a87b50f4735818b1b6d50f60c081971b5150eea1d8e23032e3652a1dc19328753fa62278fe8a70f3f147cb9386a87706746db538194fa0be45264e29a7020eb26ddc041007e010c7148dbb031e39f2a1cc6550bd21682a1bc5210e3950d63b58fd2a8670d341c045fb8bf617f404654038cda500aa18c67b0dee4dca966c5eb26f5407e1e388189e8f010c7a34fe59fca02fa75fc2cb1d7d3df61b082268677015c966429591923c3446587fd119a1fa47fa864504ce0c7c1db86d903f243447be829106760a5419f859b087a092480f42cf8cd60b3a9f3c3bf04ce0f94867c66f118921861c18eea90270f044094399896e2184867839911924f9a9aac4b726a950be221842ca6ff1ab439d4f7f8dd63dfa8e6c7350c6211ac9bf4fa38b02190c7d190148f171e2c1cb51178b16162430248c5918a47343569116a39b3e2c35488c4a0130f8c8f348198c7e1cea2e0c8cf10320c8437491cc888f1ab41cb43fd8b8e17041fe8446859f0f844dd822120120b3aa16c25904214f5e194827d076521661ac835504ae429a309cf0110b212dc3098f929eff19a47bf50ab8e7a42ac34552bd88d2100235ac0990069132639a84c88c171ad435586150c161e2c1c845f5a57a4f5c2fa873aa857010c0208356a68b01f4021804100f64d12a14c5db0b9a2e9aa13c76720013f267e49014a0c71b8420e866920c53d863708f609e8b16047a250c98c9e4322142c599050a1a2aa12c1e70501508e1e089f0a8433b7c2ca8eaa8a6714cc582541f84162bca577c3e515dd2c1e583820b1685418e2e6906295df0f9c577541d82ee3c4a14ac29501ba0a4287bcb5104162c6a7a2c6451e893e1636e93bb21ee474a3a7cf850e9d4dde1349376a8371f5440654198dd22c02a0bc5cb118d4ece37493b2a82b19e47a6541382ee4d5aa08c64d2109443e36e910f2775503e222842ca81b1bd439152ab88a24aaaa05d1b70e05500e36e8748a7530ed488a402f805600bc0bc51638f761f7c8b15391812202f28d6c2a926154696225804500a20394608500b82aa3d527c4c64d0d4e12a43ba47059b5a067470c453388822d04299919f171d170e2c4907b09da400a299c5c3177211045a08533174a19443828ac71a970f343a247058a662e942e18bb90dc60c741b886d3222a3f7c78583b50b9207cc6a587048b2308845d6453393e2170c5dc844116823e248d68ac7063a14cc992853f173514ce36885910a66402c52c909d879e451a805c3c320153e262e18bb908822d047a7c3cd22291f1e3c087c702d52286326933f0d923f6484245c38b8627c236fc2792139186684a81bf26ad170e2de8543173516f62a086b68883082c36f8b9b13e211045dc83c10d9e0c844508a591e9e2ecc31f873b11723c9c7c488850c2a18642e185bc8c33110437f8f4f0ee618627a7c20b0dbe12a45cd48a18782191c39d88b91e4e469236fc20b13e211042a18bb88c33082c5dc89f107820e348d693908b87172485e85328883082c450861906421b8c7a78817102a3fd443a838d0dfe3eec1e98a5913e22e6c398872f0cae3f043bc93a9174a160436886451ace12d424e853f171e3c5422f86df06d611042e192ef895a4b922e1c6d108f61a4c20186390b2e162c2e68bac8883296432286d10dfe1de44b289610c5e18cc050869f095a129c97292690806102c2cb859b25fa17340f98441175a0d5c2e1811f03d600d236fc6d10e0e1b7c2898b808dbf1b4439887070dbe143c5d684dd068e478a7a7c20b1142296413389f1077a22140b181651e2a2e3a450cf4f102a21d43fe88a1041618645cd83210dc60b8c8d68ac70da60cf438381110a1e144c26e84c117013d3e10588a113762a2c4f88659000e18645cd86ff1fa61de433c8f4f1fbb14fc5c748a18cb20ed43a2461984164c945d989f106421cbc1c686e30c3229648d28817102a3fd44508ba51fba4bbc1e991c98af246be7858413235d469613383bd110a3e260b286b68c33082c9928bb306421cbc371865905c61d148d68ac7076a1b4c30c8817102a3fd43fe887511420cec9fd8ba503e617247c4461984160b8c56386590e8a0ed48d693251766186435bc549171d186610589f106421cbc3718165110a18648d28ba50d6e12dc2a58b80a34b1b4c37191c9116622b47fa87fb0962469419e84b5277f100c9dac11109c14e461c19390a7533f0434f8fdea72f3db408c534d81ee48da400cf8923ee170235bc6d30d6e12c440088ad06764d3438253958b124ed2842c73727293d3e39a8f4e9e9b1cd47a6507ba10a41ea9c4c6e727c94e1e37293a8a1a3191486853698afa47aa944c1e92511416e368905aa017191486881f920154cc632686a6a63b179c7ef51cba63a3f7a6a5cd4b115946ee2e68c0ca35b0dc4563511f8dee4e2288dc85d10c6359c7e78619072d442e1dd89b0a1171bdc8459388a01f19449c34fff80fa) (ReplayFast.packedGroup 6 0x50b42fe8cd703f20a245638c2706ae03b40ac801888ff162c2c782c3046a33e468e839f076a21cc81c82d18b162eb4376866b0a6616245d282c30b1e08d46778c1714b2303c1328769177240547d188c10fe221fc16885af08fe12745b848738a66162c5d68589174a163c161823519de179435d86c90e3e1c842e4902110f621cc81c8a59181e50b486885fd19ae2b1c1448357184e03b496750398c621b1c0038bb913e215047f9c53b171d347631986c90b1e16341d8817302de25944b08034920337a403892e48bcb347448085e51fe612a46094ff38a4a40e2609cc131ae9179648086c70bca0e0c3b7871909ba126c480854b0b162eb468e858b145a163421591fd21fe2e047f98d6b09d2109c64c4ff38b122e942e58bb2945b022404583808bcb28b44808d1d0bca3fcc1be837f2081303e6078bb2a08324042f28045081e12ac4b2808c9fe7011436390fb0ee6527ca3c838900e64f3a516c9010a661884a1a49019202001c7e08a2d07061da4a2d4feb97f2172c6014a2d920244547e086c7069a137438c853292df056c1c0808322c125a64b78ccc92032ee42f289690896136448080451a3a11d47f587771aea31fc61e819d14593fae3148621095a304435387191f1125a668e89691aea40e4609947929060e22609cc0b0b12162c5d791bb182525a62f2858b0eee25a424e85b292d325a44ce4bb7887210dc6b8499d8b162eb24b4c7750eee24045db85e523fa347436386330c4243fc4b484370d4a112426e8475095a0aec7b2837d22c225bc0a4899d1ea20f748ad499d809e401c7f585a9187633a468c80dd13393fae66b8cef184e037c4cec2891e1125fe0ad8f6e92df32f42d48cd092d32edc67285e50c6618844b4825b1a2a11d415d8c37051229624b4c77712021b1c4b484ad1fe525a620785e4920347f468e86bb0c521b1c319858b00ea014c0288057133a262c7f5920b0eee143424e896f12d2107429e8cff12fe240478a81bf05e93faea4e8d74976f1aec36485e5176e112c360858b04ae057c1c48521208249048fe8d1d1aea34147f58d6ca483095c9058bb7a40a49024c9c43d087e35822f2c5e5176e264ca02c1572865482e0af871907113fae2d48bac976f18a43108d1d1fd6096c5db86a6a3fb162c2c791fc9327264c5dbd4930bc9264e2f2945f1fd6347435d86290b1218842c5858f0d4e45a412d80f3289e08c4905815f132651845d685a9176e258419d4bb79abe165467245e59fd6347435d86290c42526c2f286a70e3a520c8d845e5a8be3fac31986c90b12188429987692942055c90285e50702096c7a882b907622edc69d948919bd1796a5092051fd614cc3b486ff28be1a1c68e858b0b1e0cbc1be8231200e51ec69d8cdf19ea10f42ca926f280a1792a50d20b29373fac68e949f089e526aa4fc15f0c52188429291b10af21a9aa4dc15f28be3fac68e86290c42162c2c7858d29361a9c3a0825b01e608c494c8019203200d419d899d293b34142d48d6ca937188438c948b8e8a1dd2a2fcd1d0c4235d492987190af21dd4a4987449257521c99f49019256267411089009fd7163c2c4948b04ae08440038c8b0696162c79980431a3a18cc3648feb0eee35d46a78d0528460ec45d685a91ada015ca434a2da8be28b27f5cfeb293330545d94feb8b1e1624a4582570422001c645834f1a3a1b1c6ba8feb0ee5525612d9346a917522ca4991152929525e0038a58a92b522c36387730e32136aa49c6c709c2136c1a694918e320e0aa47cd751aca1654675548d94423342a45cd1d0b1235d46b28ceb291316545d2545ba8b62ecaa43c16f02e63e525dbcd07177114ce2998bb6a3bf16445454d1d84be43e438b91df1bb20e04a438d1d069e5222a11cb4128462ee2a44c6210e82353ca3dc6330c422ee4a3d89f1057e0f2452c4d1da1f2097c8ef8dd92432514c7cf8d1d0d8e3faaa43d1df2432514c12f8dd91f3e43e43638d1d07020d347f545918b222c128efc4a91a3931ee2c4858b18f5347668e858b0b1e097c11891df290d31ee2288c7aa90f18a431982ed2646142a8efcd1d0b16163c12f82310c5218cc8ef86a3038e0bba8efd0f90e2e162c35d858922d2415a68ed0f90e2e162c2c7825f046216248ef8a8b1a0a114416390570d463472a42cb4107c22c128efd0f90e2e356c1fa825f21f21c6c38b9483070218848ef90f90b12162c38d845120ae406412f948307021b1c2568965279d520e363815709b95206075947f80323ce2a3ec5890b1e511a9b4ccbf050e3312912c96112ca27c49b49224a8f7259431986c91bd20ec4a118b40a8f318a412d8f88a8ef308c65f8289197551d62c7858d270701e49c15473859232f2a38cca1194a0a24610546f997633041998cc4a8db093c7d2546b80fa01e418754699a16336c1448c2a99b3090c1238cd898eb3384693833718e9519e35d87230d3e1c82180c24701be0c02a32c2bb07b11f462c4858f008609543e88210a8c7162c2c684fb0859518666b859519f928865108cba95d716242c58ae30b962baaa2fc5890b16289c2e58a1e9783197c3318bc0a8bb49f4177545b958e322c60a8589174a162c52c81f919d217fc38b8ceaa8b307e452c545799d634c419b8c7ea8ab094c7d254538b12162c04280830c05302e2c58c0a982b16242c58ba50b96))))) (q (q (q (ReplayFast.packedGroup 6 0x2f363f88c0d18ed2f165e289f70a862f3260ac1df1995304e6658c0d82aa4c1204fc051013d302e2c5858d285d2bae1ae8a6a8d6b163c2c6803f0d69267612782db1f4926562c4858b046e092c1238d631a261a8c2288602922f22b438148738f961eb498347f1822219ae36384e08c1701348fe8cfc8bcb097c38d944086ef013411f878c83f70ddca0d81fa8b5f1b24a27835517b515fe157927c8afb0f8c538455d81ae037c626436d84a651020d7c5cd0ab904ce0bd8fb681cb15fc0d7813307be2a2c07282ed8c5218cc2c58f3317b60bb2072c0e5035e1fc458281330c661624310858b0b1e16bc1ae857d19be33d474b836c8afb06bc2be80e507ad16be07281af0fe215f42f283d71a4915f62bf857d151515fe582813307be18cc36483e1168225944b0857e835f2c1409983df0bca18cc364942b035e0f845a089650aff521c1d941af9516039409983df0c5218cc2c581af1e660bb417a947d060e0c0c1828051122e1dcc4ce87151bb23e7c92942d18b5e1a2a0d7c2d10bca1b241a983b501ca16245dc8ba50c861b542bf82f7060e2ecc0d785af9f2220622bfc13307be1794364896506ae50ac31486330b1e163417880cb023e00d2168c5e50d920d5c1a980e502660f7c314863305a2015443b82f1013e0ecc1ec42d18bca1b241ab835301ca04cc1ef86290c660bb417a805105a10396582813307be179435d86290c661b242c4858f000e16bc3358b4107c2182ca1589650a662a2c38f836f285a0bb417a835710e603942bf460b8b1e001c2c4821502662c142d7860a8cd7163c003858902660f7c2d793c1042a2c14305c5e50d7614cc1b6871f0b9219aa2d7c60b132a16bc1e68b408b5f2b1c3058995076a16bc582499582660f7c31986c907562d02495cd2f06ba340a305c60b02662c141f0800707be179431486330d9216242c58bad174a2a2c52c85330dda1914133876917664d0c60a865f06a60ed44f8892b110a205c43f88891f8d24ae31886c702c605947f9466b99b633a41ae836f19ad182e582800714b22b1c1db85ae8aff1aec38f872102b217ea168c09f11620f62099cb0505a22a2c099857d92c2173a0d7c58b175a305433541338b162eb43768589174a06bc5dc86d50c861ca42be82f702660ed42bf8b410642405446088bf117222246b38f270c160e441338a59060e2ecc60a868a922f17942c4858b122e17fc60949178d7616242c5944b0e3d21de2c5858f049e08c22e7c92b00aa173a23fc47f1981173e314863307da2654495457d8afa173c48b8aeb035e04cc1da82d10c5218cc2c4858b0b1e2e945a086430daa0c8443b82ef04620dbc11b8d1918ba267483c8687012a47e24cec99d0a6521de2be85cf038e21da4cec5e528a1245e2be86c90bca267448b86330c5240dc495c6c91255173e57585cf1736150c4f84917a856245a575c1af17712b8e3198629206e1b1c364858b0b1e1634799835105de0bb406581c1037643f24cec32f035e04cc2be899d15c6058c19781af026618cc36483b307ad2b8e19786330c5215f481b81af026617942c5899d05da0bc46568f33013e31d24cec3ed07ad027e020858f0b1a027c07f803490f70e7c1eb48778c5218cc176836f1ab1173e2e485e50d7614cc60a871f0ede2eca2bec2d115150bf67b582fc835f04cc00385cf079a21ec0d783f5181e0c4468841af8a6621ec43b81330b9e0f3400383b50bca1aec2c4858b175a2e9452c89f116822ecc37685cb04ce0c841c8881710fe3e6410c8361035e21cc38f92250e4506be2f286290c660bb4177927d037607040d78c1f0afa05f464249158c423f4a43bc87710f718847e987690a6521de2f28877293234ba43bc1330b9e0f342f28d2707ea525c43b85890b1617fc6ec94530e2a1dac69681df24922e6a43bc5e510f60dbc43b487b8bca1aec6978c0d0e3e302a43bc0070d7618a431985890b16163ca1685ff20b23ea4a2e946890e7514c9a445cf82660ed456385af8c423f4c2c780070b120854363831d174a14cc52c836d0db219143b48bb3182a33a443b8715022213721b7c58b0b1e094c118413385a226742d781331a6d0db65639459174904ce09981c519210b9e3e481d0826704cc2f28d250d9216242c5858f00960d8409e8cf5046208d41738f311e6608dc1298c531a1e0d4c6a480d9122a2b8c57585cf19ed04ce2f28d250b16163c197836d026633d4118823505ce3cc4799808704a6314c687923f1a920dbc7aa8caa86df025460a91f882671794692836f065e16242c78361192204cc4398087029a084c9174133865e179469285890b16163c2c680fd245e48ec1098d49011616a469f8133085921ce0db81ab038232ac6628c5301ae49743d087c903a2048c90747f1958e2ee41e389f08b5f0b442d78a8a8cd7197c34545af93e218cc36485af16820fb41d545af871a0ef4a4b94228b23322464c85a9192915f66518c8306c2329a23fd23519790b462c5858f058608d416883f523be33e2168c2c308fe0b442c5858f046a179435d896512c214cc2c88ca313e2060465e80ef20724d7418885fb03be1c7c2be872288ff25944b0948685a30b0c2c591df12c225942c5858f058608d467c8cef1a3a0e7c1da85e50d7618a436485890c4216345d2853308fe00d481c8a59181e0b44353872108a6) (ReplayFast.packedGroup 6 0x319c611804519961ec43cf87d5016202bc06e800f197e43c48d28cc09997319c02886330c42162c96d9307190a3304a31815324123d5c4b489a2995b097c7b24c9386a248ea63ac47508922fec6198c23197e037426c85e518ce33044ca814301621e743d78119065e48ec8974c338b12163c141942d28ed2b9e24785b2936f162c5738adc8bb326dc5cb40c38362317a001c0a70006030c2ec857b93f61b1c26e80f10af630ca28ec1390a3930ce363902b09b927ee0aa8c748bb3162c23e85b3008a1aec3638ccd089211d4611803701aa4b5c3ce87af1a8230cc26c8ccf086e324c642850d09d24c6409f89fb046e14642ec86ff222e3342649c0b900a603f40dc903a98671aec31486310d8e319c26e92db0ada32140a984f7037214b464f853b225615940a181c519821c643ae40c38006030c05384750c56448c61b462b8b1630d2061c003014e324c061912308ea30ec3158c29034e30ca653c139269930ce06c844908ea01146108c33183e440c3d287af0f7632b2619cc21012a092406c843901e2012405c80531fce053c81d80f501fa307491b814318563d5c12b8c27184a0b240f180c122fa1ea63f187a88c5711d422480b9008a069c61080951866018c05f87a50f5e1eec6568c1f00a640ec31580fd1856050c60e4c3388ea329c161946d184e0b340d98c32994f11d405c80451842025406287a50f5e1eec6568c1f00a640ec07a80fd022a3072061c44d0186035406c847517f630a2061c44d194e1e743d292d708ea2fec6148ccb0185338e0ae84dc99970b0c1649455184d329e024912308ea329c657c69f187932b696d80fb183a49ec6564ca78f5e1624226858b0c06415c11b82591856309401d9307194e3074656c4d918712fee2c4858b17f5329e21b930e992711d48918c2297f71a8c7d44003814e000c5fd8475193e062c6114bfb97f6029a63bc07303bd2fee0788c7502ba2fea63ac5752609315e29f8bc4986b16cc2af8f3e982b11d40534c138cce475a5fdc0450d8e021c03993cf0d8e103c26e81552532048a5ebc57b2601041602981050d69265623a89948007000c0538475034e286a5e6c7150bfd286e6338995833a308a001c0a709b2162c2248475000616cc4ca85750ae6334a4cac0490b12163c0d38ccf1846333404880d5034210dc66292811982052c4ca80870102053409082130966321465d946709d2450c88b8853258e33424cac1a7250233040a58437006e3d540dc8351190a32ec274824322861e44429879d0a3249dc37f8701197e4b64668400388ea136423e849d0916157c0d386bb199e308c6668037012203540d08cc525023304001814d1bb23214668872309d21c045eb4003a50233040a584370092162c2c78f5503720d446428cbb09d2090c3c880030f4a0d840608cbd058608d2054d1210151029e05392530ade359247bc6bb0d8e014c02b850c8fe30d8c47b478f80a242fa053c9950f1e029c3f88c770c621b1c2c5853b013e315c0248bcd1996035c50d85691ac235946b981b90e2a1c646af8c931ac634a409d843904962fec6f4805511ce16a467e4bfb986a00dc7db4a1b8fe231dc05386c70c6214ec4ca80410b1e163446f8f28932b029c31886c70a76265496e8cca932b1fc463b8199032e34ec61a92811bd234a40298055192633f41b0891a93270b2c8fc478f8fe231dc053855524a6010431886c702b214b403b92010a751c5e0ac860b889e14b2053c7f118ee304c6b2860b0e2e029c5cb875f0eca494c6b987151abe358c290878f1325029e6b28717014e16242c5853f0a7a15a46b089950ebe1d9438a8a1d144a305451549958e2e35943ab860b014e1aec2c4858b132a288c50d889b035e17fc6b149938e2e162c50689f9083a158c4f9460b8b12162c37f8d65182e359438b80a70fe231dc6b18c751ac2264c3808d290c1648146719217048a2fec3ab8d530fe231dc34386a5181a344c66580df02923dec67b828305120b2c61a927d18ad31d622787f118ee056437f87170ac214b25fdc6ff0f2614fc4db47178e2e35924dbc5890b1626da38bc7170dfe2fec3bc4c4d81fa3e525fdcbfb0d3e35925fdc717014e16242c58d63189a31d45fd853d143a17345124c758b12162c29f854117fa17345fb4c4d8c62188423d800724fa315c02487f118ee240465786211fa61d146b187170b16163424e84ad094e1a942b2842b1e72344c6af80290492036421c92851a5231346b0815909ee4c040918c9319960d4409e8181242e3eda4cacb970a7a14fc51747178e2e265436384db0a42314e24e8564932b029c5cb853f13d91c5e38b87791ac91c5e38b80e50b12162c91347178e2e358c05385890b1614fc5c88b930b962e523c7c0a70b12162c29f854117fa2fdc2e58c008e2f359438a87171ac234a40a58dd928a648643f88c77008216242c584511e923cac4ca84b30c06357c689849304a60964027843718ae33f490b80d90f1e3dcc407836106f6324c1978426989b16242c586ff0e02358c60bc69f0bfd30562e58d62814f029c4b88a010fe231dc31886c70c42136c0ac8c1508f5029e3188621182e029c23d4c178fe231dc3638c1709b6056461a89e30a8625f460acde9195e03b40c08c14982f1fc463b8007179a332c60b8c35120232bc0c089e2982f2f34665819713c5)) (q (ReplayFast.packedGroup 6 0xc60a805f0182065c61140c180be000c0cb805f0d8e029c22484dd0b1a305400180450b16163c61c8149030206646108c2f013e03fc9408c1b1856012406b813717f60dbc64980cb1852309c4ca8cd900ea021c16480351eaa023c19781af0dfe3fc41bd8437100e30dc3d085b308fa03020d7c5890b1632bc2ff4137985630e435d85890b1630ec391843f0e02092c5cb8ff10952265c0d7898e819716242c58377222d017e36380a7089213742c48c150006162c09b80cb06de12ac02f8569057e087488b86031eca519a10ec0a70892000c2b48c27009a2fec614823b1866052412c899518ea3cd460d8437059215dc61b405f80063054053844901962fec619836f026e16242c5803700be180c2ff823704b215a4319862105761bfc01b800318660524053858b0ba201342cb8ff1141a10dc24d85b3043917466778cd7051226822cbc037000630cc0a480a70b1601347f88437043a16cc2bb849b240d15de31486330b1616cc573849b05de26a210ecd1519ca0a240ec879b0161017e2e480030292029c2c486210b1612a434f849d1fa616cc5118569138e282c4f98a13141a1bb433486430daa165c43888790b5a231c2d5821d086e017a255c4ad28a5032e09b8c150006162c2c780cb010603cc07384ab0462174431540cb800604dc0a480a708921b1c26e8c150d76162c2c785771866237411891fd046e1c8c4db89af0196491479f8bb724061e4404f89aa8197000c60a80a7026e1aec46e91fd0e4626dc2c58f33132a163c1188237046a15dc61981490d8e13740228c4d011e032c05588e511bd23762bb81370d8e029c22484dd182a000c35d858b0ba230ec614862b136e10fc02880b915ce1c8c6338f6506fa109a2e8cffd0006305461981370292162405384490d8e1374022858b0b1e00dc5d492451e7e2edc511878d1e1233b414180ab25ae023c04985d11f2a047c07f821528e117462c4858f00ea01441088adc8aef04dc60a85890b1621dc508805300ae23dc47388e311ba16442bb84e90ba230d461b4a1190ee04dc36380a70892137460a8003008a1aec5088c35136e4f4c3914c3590ee000c09b8149014e112436384dd182a162c01b80db1752491479f8bb714461e347848ced050602ac96b947d01262b7404f8cb50ad232aa5d4c00301b605240538045189a023c0558ced0f962b962b481d2935f26bc68c44ab8b12162c07984ad095634642b4920c91bf237c7fb4a118d8e16242c78237200e4f3c1094791806e1624784879105060a243ce8e99255a32824dbcc3b135f15a43c984a9142123a62c4858b093a126c90648e58b12162c027804911c2239462c8c5d0b9616cc24e88e8935700dc2c487911e121e74141828925ae3a6462448df814e162c61a8bb68c5718cc31482f705de16242c58c3b1836309c2b482c9135626b44d485cb095226ba15fd2190952237a09bc0a708921b1c26e8c15000630e406d8ba90f321e8415f8bfb1a2e04dc62d80db06de34041649390826f029c15f86c709ba305461c800301b62ea467687cb00a2039c3158137136e097c7cf462b9ed2000a1bbd4670c050afe36384dd182a30e400180db175233b431580371ae22b945db90ff1a020afc1bb4ba981564b5c0498c5b013e32ca15fcc390c6618842c58ba9136e0d3490282bf1a8a339c14689a295cb305461c862b176e35c46b4804f0006036c01b80a70d8e1374022805519c6316c073809f133a32cc68b8093049202ac572879d084e333c9e74ce381b600dc2c5858f25ae1e741188ccf846e09444db929a8c5718ac0534ccb8302064c6324cab8b1632cc6508c8300760914025805f09ca13a479f8cb0992f060464b4c4d80a6313264bc199195531d60018149014e11345fd8c330b162b9c61b804f086e3cd2633cc1b1872307c61b809f0ad213a40578c209867037c06d8c2895cb2b9479a878d19da02ac611c56918712ede5db8d69087e35aa572c1490276325a56ec9952406317462d8c491836310c62c843f029215a412280db09d2017a511c04f009a33fa4dbc149028e34b24cac03b006e30922bbcd7124b635aa28cc6a50ef5030e2c58add136e06bc2ed8ae48007030c001857701e214643638ce28aef03c40aa85198aee077a057c0fb0831000e0618003014e1b1c62380af0a3231d426e45198b1202bc04f8c9f09b2333c226858b08ea1a7c5738f3b17f6308c3018ccd198232fc619818b046e013c21b814b0a3102be028844901ce332c05793d308ea308c04f8c9f03161364667858b15ce332c4ce896919a21aec66087230e02288a057c0af19961a9466886c70d92319c26e8995234a44bc1ab89b8999711240738475015e32ec363947719fa319c26e8995199533f623a8c23197e0374057947719a2162c5738ccd0872013c65d824509b2027c6678c9f03163c2409f8cfc815f334402880450d8e112407380af04ae322c046815f279d02be2c58ae7199a10e423a8c23006e16242c78cc1015e0a0ca3e82151d3232fc1978cbd01ba0a2c662835118ce26540a181190f5a0dda057ccc10496162c5738ccd0872013c23a8c23015e136463385af132a050c65f851981ba3c22057c47518461b1c2c58ccf09ba10fc0a58701013e327c0c58093015e1e746a0851909ca3cfc66684e919fb070c64240c38006030c6694ccb89b2) (ReplayFast.packedGroup 6 0xe3c62c83f9014e06bc62e858f0b1243cc6248595007e019c069805302a630440468c4f049e312c2d48399105a101a1ccc1e300ce01943f187d710ca089c93783710bc50e3e24582de8447123c16f4125837a04920ecc6e906420e62092c051007e025c7ca80a7133a06bc2c7858921e6016406986c9024a124c06882c31162088c16f81c301ea000c31886c70b16320c6438c89192a16440f183f922fa2ce429d81d90fb90b7e2c5858d25e1088e053809701a6124c06882df05860494028803f1f2a03d44ce81af0b1e1624879806300ca32646818cb519d235646268c7d02f635d4352822302261eac3d887db0faa4b4c87a892b05065252111cc7d0b1e16248798ce9067248cc4438d4883b3000c01e85890b16078c2ca877f02d22f9a0d7c45117f5049604b80d3024a124c06841258b1e029c2c490f3012e014401f8f950d8e1b24092810f133a019416182df04461efc0d787e3194632840ec92d2844703d4053899d00a2018c069924f024e1394605822306c60d846aa8d2724f6096c0ab8fe91aad088e07a8cf919fe0d7c93d8cf11a02096c96741af8302029c16f82c3012e02dc028803f1f2a03d44ce858f0b1243cc033806500061efc3dc87e30f8a209c0d781d919f233d41c78f5902d507662c7858921e600fc03280d306c60d846708d2703c6096c63d8157044a02346ac84430b5235520d7c81f0fc607640d78ce125a633e20ecccf525a6337a0d7c38f07d102ae1118126814f30cc2ae8051007e025c7ca800308061b1c27084db023e49f4227803f012e034c2c484930ada034425981c70b9e5134996405f832606046368de91949000e05380030156017c23a8c32818316242c580c0816316242c58c1680bf02c4001805f023305040c981d08163000c02f87cb0326029c02f80030f5a45cc05892db08ea30840dc8c1e81831a7c5e640b199da1eb40d7405f80be35cc053805f09b231e400180ab014e017c26c8c6d01be16242c78475243630740608c7d0bca31bc0a3811903b21f2c67680b105060a24a168c688233029c02f84d9000611d490d8c1d0bca31bc0a38119188212ac225856718fe124c15fc69f0965046600180ab014e017c26c8c6d01be030e96b8ced26050306053805f09b211d460e8003243602ac63680df018631bc8fe80c118d6039c62092d705921e643d09390818702ac053805f09b231b41248475183a00dc001921b01be051c94d879d25ae032c62081bd18c9030605580a700be13646368475183a000c90d844b008a18cc310858b02be3d5c63585a9018231040288fe92412095c634828913450306053805f09b2112c0af80451eae31ac2d48c1d0006486c0558c6d0c5218cc2c580b925ae0b24177879d11fe1f7c046917d04ae078c63440ab814e017c26c844b008a03cc5fd80ab18fa030c63c80c1049608fc63792a518d5030e60a80a700be13640558c1d057e162c2d98ae708fa15da060c0030156029c02f84d9018631bc0a38c15183a036c01b844b17f631f406082bf009e10e479a40c380063054053805f09b202ac60e80db006e112c5fd8c7d01e60afc02291a518223104029804700ae4b5c6318c790f3a04ec8a540ab8182029c02f844b09b230545fd80030d92162c05580db01ae30ec60d8ae7133a469461b8c270b5e0d5c61585a9184a0cdc56b84a90a4a030a055c0030282029c02f844b09b22fec07982bf008a02ac3ce87af02324b6c1978bdb0b2e48cc64c80531821165e15f80ab0f3a1ebc96d85970006050408c832f17b600e42e885d90d4a35b46758245253517661978bdb014e017c26c80f3089612cc2bc85270a4a3ef4a2b45d1857e030447445978182029c02f844b17f6162c2d98f3f28c6127424d85210bb23262055c0c1014e305415f858b0b2e02ac2e88c3711d216ca2e8c5970156000c15f86ed25ae017c053858b0ba22b9c0de8cb08ba335cc62c4597814e017c2258c1517f60afc0018c3b0dda4b5c65a81bd18b902ae0278003028200e4053805f182a03cc15f844b008a10e42cb8ca70f1a48dc3d6800d023202ac1978c1f17b6014c6128c11260e30aa2cbc0a700be3054079844b008a092c122823f0b2e30ac9528c268b2f029c02f844b17f60afc00192d722ee0a0ca3e9007133a3122060c5d1037a029c02f844b09b22fec2e8899d234a16bc803858b15ce288c2cb856701e603043528493096503060018141014e017c2258c1517f635d461e8cb71ada036c06045d18006165c60a805f1ae618ac2e88c1b188a1bb606d917321ba032a2e8c0a700be305415f844b17f6000c4728597028203cc02280d70ba2014c0a9903b011a03d411b8115246e1ec43cf92d7187610e461b462b8b2e029c02f844b182a2fec0798003008a35cc0dc85d11836317462c8c43087245e4125823f189e4a9462545d18b2e159c053805f089630545fd80f3057e000c06b85d125ae448c3ce847d0f5e12cc96d86a5193517469018c3b186e307c21c8ca7047e21dc61345978ace029c02f84d9182a03cc15f844b183a31fc35284b308fa124c2bbd1231881030621c80c086ef050496d87ad25450afe053805f09b2000c90d82bf235a0ddc0cc8c7286ef064c00142bf814e017c26c8ccb000508762c4858f1ffa43cc80341afa2ea02aa09bc78d19da032e0be92ac818305ec07c923680bf))) (q (q (ReplayFast.packedGroup 6 0xa1c1458921123e3614483838b066a36e248ec91d0eda1da441d491d91de237c3378927123a241a493d00f129223bc0fc88d71b764c94918462b91de18ac1da88f1201e248448f892705061bb403d8041008601f4a358949071607e475183351c49249e31583b511e224844834925863e4462315c79112b2249446f88ef04ca19bc395864b008b403c01f8045120e2524322862b08aa11ea492c8df11de19bc478891d92420f3449793c9123123be3c888ef12b2192c492891d11e5249646f88ef0f2224944ac8921120e255418f86dd22320ee446b492591de1e444ac891f8c96247a477c79111de2562478c79112b123be47788f30bb20f3c1da892f120e237c18f91190dba2552477c3b511be19bc1e883cd11e209a440d88ee9243192c7ff891f8ed21d02476c043008a168a474c6ed00f200fc021807d0cb609cc18b82ba90e30f944764791808a21c4474863f008220ec270926d0986247c85885c90f21247e47488931e024ee44b6853d12d51e46022804109c2130c438807911d21a1c01f807f0966116c23d861f00863c2c3c8891f0b9624847a485be9243261429e8976923f260429e8972923b439c139892e92170f9c48c48f78ce64b32476c269219d23a680b8950918b0efc46248e587ca433246fc6ed11f1237618e881e9163198434545d98c96176243cc6f30bd6409a376c6ed10db010c78589488fc3012c65346ed90e21bb23cfc6f30bd61c72376c86d10f20104022879f124a138426189210dda14f4494479f928a1e7c37488790e5622c446488dd0dda010402288df0fc225ea46fc53f11d923762c08041008a1b5480a853d076a138425a86cb098612c49cf831d121522c63cf86e90e92223c3368939093a2542436c79f11ba1ba445c8f0110da237c458486d80f601e403e807f1e5e1e7c37487491f8a21b4336896690db1e7c374886d0e9a3f141ef893704f24c8a46fc04500fe007c43c804124da19e4966849d0851237643c8045008249b445c8f010f3e247c823891d2772127449348b1911e2542445c6610c7e475a43cc83b10e30104022856d09c520ee03d8041008a01fc27191a709c11bb603c803f008a01fc7e086570ed21bb423d481f8b0235da3cfc9610a9e1e7a3f0c4c309c11e7e3f0807b0082011403f85610f3d1f86378855b25ea153c3af8941128a14f44ac479f8a5a138a3cdc6cb09c11e4602080450f1f1af427046ed88b612ca35ac3cd1e3519ae6c68e1b02fa384a054c09101aa02a49c8462b8b02222c3f290348bb31da47e9447f80aa014431b862d05e90e3e0b7832b267d0dbe16482fa85db020c043924d1e710b667bb90c70459088e09d90ca81771cc439b83d680b3135436640178176029c00b8059190902ee05380170aea321200bc0170aea005c02cc0d32485008e0118122802f029c2ec8c9f01f60b6439c844b01a61b1c36480170046043c02c8cbf01b2311c17680bb08a232b4053844b05b2176464f80fb002e1b1c364810f0e72016465f80d9188e0bb405d836f0006088c66683f900c6019c23f917b104a101205dc0a70006100ca4680ba85db124c8c681c7023e0bb205dc0030d8e18c429d84030b1202ec2a1854117be15b426d40bb8006100c36385891406136c29e856d141501660148c9f0006100c31986c90b12163c87981af016e523466283b1031a047c4da4017814e327c22585890b1e165c62380d9012a32fc87981af197621dc1c78003014e33341fc8cd100b2019401e8cbd12d2078c00b877f10761f7421080bb0449176622580a70006100c2c4858b0b1e176435a859700aa015c62380d9197e43cc0d7948d12d226322ecc0ff0ba3000c201866a85b3112c06982d925ca001c00184030d8e174407f84e08ba3029c2c586b50b2e01dc02a80571336311c4b480d917f632fa16cc44b014e018c03280d30006100c2c486210b1e327c07d85d10b2e311c06c8cbf21e606bc65d948d05b2001c3a28fd30d4a221c18883190586093c65e847f024e1f8496942d9835e0e3c16c45d18d8e18c422580290d92043c29d80a701a63ce40038023193e000c201858909b6047c96785d90ba20abc9028f71198a11fc0c689cc8ba3034c2258f3901f6029c03180670006100c2e882a9197e03646238223199a0fe42028825291a1794129847f22f517662c48a1d17d614fc2b68bf68ba3113c0698f39007e029c3198f3d198a06bc608830b031a3344a3789b885b316242c5858f1812072416c89688b2f00fc2c7858d0f1d12ae35d86c7095614322bbc00308061654a30921306c2321a2aec0030806494a255c4432489112e00183e988060496318862108f5029e03380d30006036c06b80a7024a306c0d7899d1876309c1118c3707f216a41f48c1f037a308407d844b084645c4927444b844630dc00184030c6213a461c84930ada113c93443e9824a036c06b81c318350496053887701ae04941f4838f18b2000c05381af18ba163c2c490f31892165403380650d76162c62585a9089612ac60385e30e3a220c3528f37292a0a0c98b44ab84b6163c2c490f30d921bfc62f86a5110e4402225cc5b18ba1aec2c4858b0e46313c3808c0687d3035c092838f18b2000c05381af18ba163c2c490f31892165401f80d30b16113c1f48c4310ee312c2d4898d1822313c1b08b2687d3113c00180d7024a) (ReplayFast.packedGroup 6 0x1c1a60bc6f120023f54a22871e954b096412f835691470c7c40f47f3a7de1372347c6670cc22a922e3d13102561a3c2e3400f81b21fd43f987d30f42228c00780bc86cf09bc1b34c1581b605f41114c1181ee48e2577c29f228929ae2b4814923fd23b61dd88ec8afb2bbc2be8a6a981703ec0b64c0990be218c7e786b2815708ec8b187a5017a003400780aa825b0d7c09645c38d7e1cd42e18fdf0e1e400a603c3e521c92fee12a835297e713cc2b24beb8dd22caa5e6d36f0f452ede39886730c9618e25d4c3150d992d762da8f32964f0be49a84ae788ba1002572c03315c70c542004add86c2088a56bc2071423235c26d4a0d8de21c820eec5f32179076e0ed81dd0119280e4638f97208d25561f3895493e70b246e8442b846608d40458033085520fe375841d0cd2115c25b883f0901006e00d8ae29373006c7f445cf8036173a4dbc01b290d17ee00d85fa936b006c8e6433b80360cea450c01b114126be00d93ce9357006c86049a980363ca2252c01b094912be00d84ae9347006c7f3499f80364bf24ccc01b1821265e00d8f2a932b006c6fe499180364802267c01b099d263e00d91a2930b006c84945f7803617da4c0c01b23a9118e00d846292f7006c86a44cb8036132a4bbc01b207925ce00d903e92db006c81d496b80363c8a268c01b09a1259e00d8f9c862b006c18a496180363d5a4acc01b1eb900d600d8034811b006c0464955844225224a8cdc905123ada483d3fb120e22aa4a6c733274925267bf8f972711251611990ad04a61c924a0c5810db20c74258474f8e9e206249cc01b089e3f4249bc13d024d2476332891c888f191c223436f81b20dba111c0fb04451ca63948fa2925f1b4483146df8e5a4dda316c7370dbd17061f185c087fb18b41fe492b8dae407a089c1390225119e12992ba808b119c0224031888a00c2494c23925a5249e06b925c924303549c8473b89821cea359c72f0d652476320907e923318b49ea46b18da61ac2485c663090117e636885f8920f1b4c8e148f988a24652479c03d2519044e07b811291e30a94985441f883e0f241e38a3691db1e1c786831f2342183c1c848e98dea477246fc65508263c2c0f98207067e4ed446bc01b0826131c18a8f9d016611ea43ec54311cd21e6260852109b921ce11d904f06dd1cee02b80530a421bd4286444784ce0efc223873a90db0f641ee83a306ad04ce01c80df026520ee0a4818115c920de2b281bd1e2917b62f68f788fd7006c9554137806e04da3f3c143031e21cc7b4441fa0aa26c2008c7a7106e02fc008841e8f2303dc93d437582860cdc1ba474182ae41a2376c03701aa1e1232cc41d2219192604280830c0d16ae2d5887d090118ae00d8f2b0d4618022d0c0cf0d0a0fb482e40cb81b6032a216c63d0dc2144c5f943c58dc2144c8e943178dea50da148c64104ca0be4148431382ca0e5a168c01b0d8a3f647d842cf81ce44fa066c43b080901fe32d827501660aea03ec191247101ee193835880f304fc094404584f6033405240438c9217cc2d040418036014c5ae403189f6234c018842c803b0d7c90e401b90da011437680790626258447c891906420f8400d836b1f9a25342b1801c803701e437688f90036246403d886d0082010c1ad83b51f9226ea03cc079125d007e2a7877a803b1bb400e801f00fe1f9c98f4079808a258400d8323268a01e403f856307e23a842a784b2807f37841668e7e8037006c376801d00fa00fc3c882d10b920b3c4cf88ed1322172c4858998859f0b3c47986ed11f2241c16885c911da0c4c3f5894885a300fc4a888df120e006c33289590dae18fc16788f3078a0be416842cf8dda01e403e803f062e006c47482ce8c130be4997438b87c24caa189c03f12a10b3e1eb935e80f7006c4ac403fa032006e167801b0dda01e403e807b123e1d0432c831311f223cc4a882f9059e006c01f8043051b3b646e1828d1d550b3e00d8791201e1bb403c803f008601f43af87611ffe0c5c15b807d00fe182437688f91292241c479895512a2176c46b401b8f220e2c00d875f1075006e3c886ed003a007c03f801b0cf61bdc43c906e8037006c807807d00fe23c4302401b80361bb41e8946b0f2218ac4a8801b0f220f4448e83cd076a1bb447c88f305f20b3a48ec6ed003a01f4485c22d26c523be7e9865907a521e62b187e78ac210a2167c6ed11f22534497891904d20b3a00dc01b00f70e2c41d401b876a1e44807807d0ebe1bc400d90d300f6409c43c85c90dda23e44a4890711e61f9c4a8407b8f221d7c378900f00fa01fc478902680371e443af86f100fa01ec1c08721204e007400d832d201e01fc2b188ef11e3176430148ef8f221bc439886ed003a007c03f858b0cf641bc276842891af1bb403c804300fa0a0c17c81f906263aa23c8c04512c11ad61108f7e87170e2c7e0462b8c9619d4353438b808a1d8c4b0428784d23c0a022c8df1216237c14388f112a21bb403c807d062e19bc3a3872b007e010c1c588f304ca0be402286b5125e24641fa93c91b823a9a022d00f12921bb403c807d062e010c48381f91d56011475283c311ad01161da873d00890e2e46f828711e21bb403c807d062e19bc01f80430cb24d7c7cd82bb076a24bc131881b12310a1e3c889590c5623bc03d8041007e010c03e891d076a)) (q (ReplayFast.packedGroup 6 0x1c54399868706f2136471b43798a4a1a1c32d852b22a626e48638529096601c4399850f0ba2084c1bc846d09a6102c7af8dd50c710de61ff911f0cbe0ed42e886870cb612cc069807122ca1bfc14187470f36138423d88b5098e37444b381f3040a07941eb881d26360e3456f8b9d15d22b2436c859b11e60de44d389c1118627a21bccadf1b8235941bc8e95183a378c4398e8286f3363c57581931bae382471d82cb06f1307660e8e1695d7064c5754ac995922af4726c53d157538fe1a882ba9c6f459432d82bd08f618c467042bd856e38747054213a2a612cc8b280710cb60adc6fe82bd08f6079c269840b04260c9c4c74e339a5214a42928e318d0e0e1a717cf551c520f5a670cce1206538ae2c484d91c161692710d363085200cc11642ad85360ab431c4e1d8c4218cc15e4e0b82b2040c89a80589b6b36d40cb81991b8d36d66da81a11d1d37f631290b29bd7187c9d849179bfa37ac0cf81a11b0512c636984b1122d37f60cc8193032e36326f5cdaf033a386a6f2ce8f1c42066c6da4d298d0e15bc80644458d0e111256fcd2915bd28a6399913b142f156c9db4445942e28a2158c445085d0a7614e82b09bc305648194dd981324a0a6eac275133e0f5a60ec19d1b552f063308bc08e53099c1df872887d70fac683911087d7395460e83eb1cb63b9c1b18ec485670acc96a4dd18c4a4dc25cec63f0c7a2e8a417cb390b962cda2cdc6d90b3620bc44b88bf0d1220642e58baa95d32e745bb8b67107e2e12571cae300692b4e8118b6e9597343c7b691728287050c91b4ac995922ba4569883f1595206636b88189b83013c02680491bd536ee09d88f29b73114c7d94d918ca24d026b2c039007a00dc6c84d53a56644dc6b24adf9aa6380c09e8e189433286456f8ba09b6f454c9a34cdf846e08cc66f47b39ae21eca6cdc4451f7d36161af82229afb158c8c642e7812a0b9a6bbc58d202128662ed8a189aeb47dc78c8f709a5305046944d7184920904123881d1d6135a60488f69199e1f2c17c92108f6720743d941e983d208546b2c58f0d99207611b8f4b19bd1ece121824b1d510fae12183370f650de60a3835f07d60de4405881c9ac700ec2ca843d2429358602a824f0119357e0dc8e749ab306e42864d5782a20e2418b81349aa7050c0a081391c95351673a80cb1b8534ee02a808c9a6f0d8c5704d199a32378406a8daa9a5b080c1ab4d29828e04ec7034d2582824e5c0e84d1d84aa096c1ab4d1981b6035c6be4aeb9c5638c47198d1915d516762ce942c9a3338ac1668dd49a2f23ec17c88f49a27079c18a4d01828234023d9c1430f660dea687c14103a1037606c80dd1af50ffe83e842907fe138267dc0df19f534060a281391c990b9e05f87a105cd33f609d81491c1533ee06c8de499ef293c17c8a7e801700f41bd8809101a209c0058fb499eb15f45454cef828205ec958917299d714b42728ce9915243a496d4ce782a614b2671c03d20cd33861a3805886930d243664cdf99be3384124823b1d8d338666f8ebd047e3b5266fc23d0496091c76043399d9208ec76b4335866a0ce47574ccf83a233ec05e4ccb9e72194c04e401384860d7c939880710121edc79b8013024d204685a8034831319ac0ca8810830b06140c48d828cd7404c33540ab859202aa0c1ce471c0e060c6cd4cbd83661d724a8c243048e3aaa146c28d208a2542659c34b204d27164f59167196627ac3b089c5137d32ce3b489ea938b32bc22089ec9137102c01a43e186462744659855b0a9e0f8465a45c7939627921f0c6bf19660f8497a83df1136171c3af89ec8b8f32cc2a785610b8e158c4ef89eb13ca27842168fdf13cd0f864df83e1134d171e65e83490d96138435f8cb3138a32f412c83df0ac60c9419386c90d8a1674898812b11b650b480086a10ac241f42e3931f05b2259c8bf4cbd8d7e32cc2b189c5197a277c4f689eb0ac2153c4f089e5085a3c2c4f34cbd87be509c44d855b196b27944f789cb8a7a278a4e2c9bf07c2269c2a7855b25ea27944f1875f0a7a27ba4e0c9c11386271441f89ca996726fc1f189f0995f0c8c4e84cab82f24af401a4ca7868a3d42652c1a11b6d328e0c38e2299431bdc44d4c89877e099c323937f072118b62e7862c99072cfc44c8b0298f710742424c7992ce3d7a63ac15b01e21faa639c5890caa18e2168c6c905a1231613388c48e53115c331872898df191c9f34c6d84ce0efc40d4c6ba1763eb24dcc051137131a638984d2841f079c1074c678d96136a15fc451057d31960a4885098c7167494491dc854f079416e80550b3a3a644b382a698931a146244c5f83da08c262ec08902461fca62dc4c3210213842959032989f1cfc312926a96231ba437286e7162131360e480cf0ac9312e02a825301193126067905083d307a410a4a91a2761b3484381788cbf1994331865f15212bc61f389a694eb29d45ad8b2507c22a8a53acc4914ea0f9c5784c4987ca0f8c5364c459e5a07c21b2c6e906c9310e1648cf69883006494c817898770c8c1e68e1c98730ee44924c359d6a3b9c19b8e3e98670c941084c2f84d20f941ca4c2b879a3eea4dac469136930a636684db0806000a613d2e7201130963b691e0984702041c04c218b96434260fc21106a50eb6195816f0759307671f8e3706ba38ba60dc3710dc6) (q (ReplayFast.packedGroup 6 0xc8c0bc4c47a616245a4cac99519a1180e3018c471b3e06747064c478316061c6c14c17936227844f889d1134e1b9c4924b1180aa07b444d4aeb949e2cd49f08af895bf19845888acba33a1a324f9c63d0c8229421b7c18706dd23be6839112901b03fc0bc48099b123a2a2bcc3d907ae0abc1ab43d587aa203471143d5832620220f4c2070b49050e3f081431cb905f647783d681bb037468c40ad8d0e0f54056817d0a9e1c5a0bec5250a5215e2056c3d5015a15b438b40ad83d202b41ea86f109b205f40df875c90db0ef41e08a56841f083c31c43d587aa1a1c2a79220901b06647214809833e3a421eac5250d0e113c1ea85798ac645921eac3d50e361bc405681e90d0e158c0df91530eba305c209817c87d73b7472c8ec31a6e38d21eac68703d21bc438f88090a5602b422787330a1e158c0df81a70ab612cc8a98fd50eba3f047ef8071117a18a489d880d230a0f5444d817307d621b42bc43d587460f52406c62918d205f2404c8090e36113c05681e90d0e1bc43998563037e12cc28591531faa1d7460b8fc100e2514c6f588bd1e163c44103913b113605cc1eb480983d2113c05686870de21c7c2b181bf070e454c3ae865b1bd618bc65982ba900f063c6e147f7800e44ea1eac34107a902b62a780ac8fcf3a3472783611d0916a60cf8cc5030e399a23cc5a908f2060470a47d583d608b23adc65b054218e20c2c1851dc91ca6a398c4680bf017c65f466b99a6060465b4603832606040cb8d8081bb037c06e45a9832611e66518e6a86df06740cf8da4857b06846d440ad8d0e02b491042138276051c72e41859d8616a477041838cb609c415d417d8c3e5002056c5290ac61a1c259852b0de21ccc343817d28a604240be9301015a07a4704807101061bc497a852b0ac607241ef83f112721a1ca2986f11e2a07a47e087330306382c7858213016a061415e8687208615049c042bd9d16066476c4213857a377c0c2c9e713de27444f189df0e5226820c1c0ed0d0e514c38d80830a521bc478a81e91f821ccc287818507d64234575821308f105f639986f103d21c7c0c19301015a158c0be41838a5613646ec80ed024905f604186f103d24bd43358f1501da143c0c283ea815b14ac37881e90e661a1c670945302121ccc378868703d23384a298c9f0e363824069807101064bd429585290ac63f040e4875b07e20f641eb865b016a0cbc7888603127202b41b39133057502b62d382830de21bfc39983fd053a02b40be823b047a08e4751417d8fce091c1218e9e815b2b7c0c180ad0fce0dbc3e787b1230e38646c58e1102fa07421b7c7f70faa43d4751836f1bcd1f9e7378e811a4a38b2056c37b100e20243ed8ced0f5a461c0568361224a08a44f98e24815b374c0568d8683072b7c3f38e071c96391c0c18aca8fcf0dec404880d1e6e1fdc3f390f51ca60dbc6ed47e79c9238146cc87e71ca13386704852b0de2158c3998ce1038a355c3ae4e09810614ac4dc4ce18de21c7c038808325ea3f043998ce107e24a54a02866b0466409c1ec933325be02d418a89729bcb0d8c1b08eea9bc7398472b835d1cb9377e60e8ca51d213766819834500b1375e09181011c5d375603b80730a5936de1a6871e9b6b508477245f18be202326c9c3af07b1362671a817b1ce9355e314810899c31bc438f87330eba072431481071aad33160c981990302384a62dc123206600a479c81249867425c6f041e98ac607a2055c13d0155029623080a4983b06646624b69831a06846cf4ae99e66317c1ab4763983a065c0c98d888af3364c6f241e983d21a1c2bc8763201915e60f486870af21dea529c27f01a10de69eb83b327a209fc18a41e98d0e1494294916506f207a4292868709b2454c29589b9288601c409287330e1637840818059064a259c23d8ce1181a36dc38a8fdf0ebe1d5c02e866b0ab60c8c28783eb1b6a21b657485cb1672294c5b48bab0e522e1a23ccc3306a90fae4f489e313be20fc4f041e98e2a1d7c38587190a520de439987570eaa375443681e925ca01c41f58dd90ba2138423c8a2887d702648f985d107fe44ec44d41e986f21c5438c870b0ebe1d5c3aa8dd510da14947ef86871bae14943438db70a4a14a443681b90e661a1c2878ddf0e663f7c0f481a70dfe17441ff89171452447c0de805d22a611cc62d89b104660faa0f4c21503d200ac9414ddfa3e617441ff913b288601c40b9889b92ce226c5714d6f834e245a436cfdf10da3a649b183d907460f7429286870a1e454c108858f116a32d45748d6f171a14fc5cc4d6f9ade150c92b4dd79bae0d526eac5d117ae1c2c29585251ba9375e8a98c329bab1ccc343944301ce04249c74811a3e60eb440849c184fe00d21f5c3eb138130ce619835a9b8f0e7c1ec4dc193420be44d34d71933e0d52159c35506b61b2415940ab86c202aa3d9c32506ad19ae83a8e21223d06263d98d711d46091476a4185831219ac0c2938d1c19364e6c98dc7031e39026b2c08b22d534a646d808c998b065c0c08da4993f01641a38de095d72e74575491393da244c4d84aeb93de27444d8932b134d2b26662818d193d0de62b1837892db116c99c48c3858e0b2c6ef43799a521c547ef83788cbf0ee41e38b3e86f32f5c1bc459b823e25b21bcc7550eae38cc694875f0a561c2c38c85290a4a) (ReplayFast.packedGroup 6 0x3cc1564e9581da3a526f6c2cb058e37b2156c2ad1d2b42448a249d98d4a0e1a4d2c45723b50efe4ec8a2b077e2692652c1991949270e37386e913852b7e26184dc93e727cc56f4e8f84560bba744c513125d080e2ae82029d0b1b9c3748b0e9ca3198479085348407445410148a38e5e228a724d3e115e9305e87790ed146d0ee632587448407394426883b90406305c7284dfd837e3c5260bcb75166a2e6c5cc8b950dce18fc33089e5078237f21dccc1704061ddc72883b90a8627444f88f15037e39ec4d7c3e3137d0ee610187771ca22cfc2ac915313de39241dc819909862b1465280ed135d080e72884d104053a0e32191d69d032e644f283c7157939fe8018b549c7709dca0a48a583023a42101ce51040622945278b990c8e38ec5cd8b750dce15645b2866d1bfb400c72d8b90914b080c7288b3517362e645ba86e71c764e6478a8a7f02c60f946038f0f1149305e2688e5097d70dfc5f5441f883e27bc52b83c3158921b660b886d14820f2459f4c1793a226841df89ee95630dfc1be830a8d2317ec38e42039ca21344101430b895a129c0464203861639445588e49284623bc26184dd25de4184852849d095a3c54090811f20fa20dc4d781bf02ea226c101899f06a625841be825b05d61a42558ce510ab21dd46fe8693098642048528f4d1e2a41f44d4827711ee07bc0f388b50e1a46cc60b8543167e2ee45588a889bfb39443ba830b0e6a23bc2618f15214a117c0ba89a9133e22d438691b303ce23b2185ce51061613460bb84d086170c2c72885591c92130c26d907d1bfa39be0b881751cde226a6fecdfd24d539ee77e85691d2537f635284751bf90c2e7288f151ca214dc0df94231cf64e6418586918afa386c0cc8e92861705d432784dd09b6103c852830b13523d4413887250d223d3273dce511e2a14dc73790a5135139be22f873504e223b2736cb99149e0f244f242e781ae0b9a72dc6d523ad395682493e49ca338dc723ce471ca10c2e08f8121006a0c2c8474e538b0218f44464e51971a14fc4f74e4b92ea07645814e479c8e38da724cef50ad23a42723c543139539065f28541142938ee59a93d9173138de5c18b991c6715044f24e2f96a62e5a1ddcb99166a0eec55e4deb9bd62d62476c69311d938b60018d6311e633925f8c53f0a862fc25a9caf908822cd258ecb1d08822d4a696c3251a59389659d81651711388e5c18541173138865ad84411649386e4e889ed041626fa70bc53316662bdc1058b8a9c1b2fe45aa820b163d37ae6f58c049c17300c5ab820b1641274e55e8b9317362be453f8371063a0f9c85c49c7942a271c10589d29c1315045ef4e078c9a18dc13f847b095a3ce24e0c10f27ae27041d94a438d2618e251cc8cb0ffa23347fa81f91e0e4efc19f48ed8d3618e23a6c74d11923c343c38a431c0e23b46448a389c0f2b648de8a609487290c5ac478b84ce1e2a5f8cbed21ee2fc2702c003087a10d46b54dfb9676110457f4deb84162c8a6f3cfcf25d10c3619583a113550c2e185830d0119341e6838e88914b22946178a4f273229fa6edc72b0dca417c7e24dd996b22a8445b8b2297d70df40464af387c62bca556c321063e2ab2457c8af15412ac655883e506d23f3c4688fab17d6301a6cfcd9f1c79374e9258b9a9b9f1d5c3bb40198a3e148c00c42e18a421de216ac2d505c218e237cc6870df2113c2af83869b6337ec16382cb1bdd33d62be948519e936961fc843508450ce612383389b3f063c6e24807900e38d2008c8a900221ef2094c7c90f961edc676928f0251366609d81d09b1303ec92748af980a2d6456c88af17f9361e001840322ca04923a7c6610e9d04b609d812c964f1904593474182021d02699c63f14651bb602486ec86eb090c1ba42398472449267ec139230d32760a08cfc976f162c5db440d88ba1032439c04d10e5200e36888028b5719a42d5413781b604da0fdc24303f531866d482891cd930fe2e58afa8bef17dc01293408df31be461f834d0a420e0a61fc6f90a424e2c34386f9098214842e88c3f0ba2148437c8383065e0d0427284f709da320466a8c9d0326147261fc779129a0d04a48481d873e0fd237cc6f90a3e1a1c40e4a4787a249f240ec55f22c91be634386f90abe349237cc521103a361c37c868709b21dec5eb943d024a130461f84fd148e109a61fcc6101ba32746998d21027a30fa37cc6870e62148426c8fc1024a327c37c877884c307ac0f382609b0f2f5c2b0881d0c061484260850f233227b44f88f8513cd360e07884b29ad313dc0e4481d8aaa157c40e851f196b1a1c8b24c6189ea327a40ec81d1f8232d261fcc3f19aa35a46304cb58a46130440e84f5196a13647aa8125148d32d60d3943b196936067b582fa9af73b7472c835f1dad10ae2db842a9aaf1a1c3bc4d2581ce510a3fbc731079e1fda40ec5211a491fde3fb8178831320740c44d258d0e349269bc737218534962b08778936f1cdc1d189b70d9934666bd819d1b9d341e6d882891cf5338632d8dd108f533163e48d0e981702546054cb381324b941e78178948f0d4464f90970c4618d4a324599a356166251fca47088228fa458cf8d1f1e22c2651c14102290c162a1853f15310c0e1828303011916a665185a9198a06347064ca38b52331470d400f801e0bea634c0ff23de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e5c629866106262d6431f838b076a0eec9dd89c71d460e1a1c5c0cf172e4b845ac4313819e2e5c6f58661019e2e5c31f83c125c1033e14380cf16b6301439783c106262c94190838b200636ba1c5cbff17aa3b1c5fc86d5202a230445f887f1e52231c25b8bbf0ab22f92189c0cf16b630141e08c030c7e1cbc0728bd513160a1c379838b16222fe42c086d5202a230445c88891e4e2c9419086ef13760c4c3ca8aa3096e4cf45f288b5064e3c540ba8ea687171bcc0678b5b180a0f04601863f17aa0a1c56d831f1032230445c88891e4e0c4c592838b15464cf42d68ad517f116b656d8c0516b62c9437783c1103222fc18f86f30e5e262c40f84b5096e2f9439a8d7713523c52189cb5b0c2a198c1cb8bbf0ab23b02067c287019e2d5c5a393b911921e1c5ef8b59202a39fc78d40cf8d520a1c0678c01174e0f047e2854111922f843c3901520062fd2067c6a9179e19843a488c91e1a29745e98bfd019e2c8c1f193cb1c8229842ac8bbd140617242e59408819f1aa452e8bfd17a62f3c3308749119a222443f8ff507762b64457831f019e2fdc18985c916460f8c720874d0ab23c645de907d12690c4e3a488c91e1a233443f8a030b5a2ef410c855926462f8c1318312819f172ca0b863d18421a2c5de8a6105ee033c9f54a5d979e19843a488c90f0e0a1c31f83c10a82475c179874f14ba284e7888a1294bb0a1c8014935883a1ddc77d474f91921e1c1e090151e1a1d3c58f83e327e50bce566900305e51aa614386a916ae2d1c49a8b59277223243c38b1116aa40541da854104063b545a546a9850e1aa46008b2107824ecc36a8b1117e91aa674282870cc21d244648f0d16221aa459183e306424f2c7208a61280e2f446178aa08d533a143308749078229743544b118de62b562f487770e3929761e088c90f0e405458f874f18da501c52846a98c7e1aa443885591621284e58a93c914b90bce36b86d515a90a1e1798a1327460a1a509cee7050d27e61048f0a85e738dc2ad828793ca27e414383b91d2e38da143ce97142627e41438bd705e6113c29681590c050bce736864b0e620bcc6ea8f2b1e72424401580290e2e17444d585649e5739b4398800705424be42b246778cee1592736c44f0a5a05647364e9794263c52736c77508f1314e36e8e96942b09e49ee4a13942605dc62989f894270a1c7174a0fa04a1efa500c1591b3527e64fc828727f127e61438b970a1e3cbc50a89f9141e284c36e86610d9e18fc79592e11cda058c0bb8a011f0a184c50588ab281539b674093571cd93cbe795919f1c453cae79582871ccd3cae14382f30ab2510a1c3d07b1c190a1e1c380ad0de23cac3af92f5172a3a8448f83df07e20ed44f2855b0ac62d945c18b75166a29fc22b84b7050d3cae1c3855b1c6d0e1e1c389e49e3b1bbc1908d66870f0e1c5cd4c339e2a314a2fbc73718650e1e1c38565093a17da762ce431d2205ec73c4bcf8dce1b945e74a9f99ee2e5254ad0311d1517de54a93a9152a0e1c2b2852b153e116c32b909d1e9e17dc3168aeb9e562e545ba8a7f19ee293c55e8b911f2609949d09034953f2a541c3856508b62a7c8628aeb17292a7e5c18b75166a3c7453f4a95870e388a409c54117051d3e46485410f0e204a354ca9f1d8a1aa4373874f168e0f9454a4ec5953e3cac31f85411d8a475a1c3c3871e293cae33090d8959b20642a08acc985f2324786818d06d10e1e1c389e496233cac54a438797360e1c2ec8e3702ee2c445efcb9907822cd2588c177166a15640b18b1116ca2dd45cc8a4f0c8e099c373866d208e475c46486ad27592c460bb8559070e06f40df81631fc62d945ba8a7f14ea0e566179388870f2e545cd8b1127522dd40df81bd070e159458883950dce19840b18749119a23244448fa117be1984373874911923e84466888902c62e0c25b85350c1a2cd47c3909d19ee1a321cac6e70cc2058c3a48f1f119a23244448fa11e1a29fc342839517bf0bdc5c184b70a6a1834346439582c60bc4131924707292c461c38e22902740545ef438782ee2cd42ac8529070e204c7968b1117353cb61da83bd228e293a588c55902ea05c439a8529037a06fc0b18f1f14fe0174175873f0e8a01543858991116a327c1ff8b109d3f3a7c6e4481382ee2cd45cc817702c62e6c6e988129e572a8c54793c514e53c3e1eb83d9064a08141ab4c2f9e1e30ba6ecc8a51cf12c3e7c691e70dce2c3a5e8cdd918092a7e5078bd1153e300a794c5831ace4d9c3728bd49e471b2c50c4f2189a611ea055c0d901553ad61238eb4953f2d5c5f08f1d153d3c6e5ac854116953c1e35f871e9e071af438f4ee7815a2e5276ac1a71e293b1e7f58bfe9d8b1b545ef4ec197ca05945ad4e1f993a340470f4e1d862a137250cc98507650d2650c8b9f28522eba15bce1d06920ada75ec6c90d8e30a21d3c089010212ca087d183074e09fc08780349d6b02544c9427b84f60292758d07d092e499a226c44d18953abe3a287769d531c44366493786be24da753c315214a00d22fbc4130ca617da406c09910193a9607f80349d47232c43a88cd1fea176c82d86cb27e9399e4e38b969c832f8c5e98b59164607660b281d89b5f390460249c7938e37ac72085411696082c58a46559b5e062c73341e98caa07a274fc1971d213a5e3708bd4855b) (ReplayFast.packedGroup 6 0xa1c2a481dd17722cfc5c68b7f16de47640ec41dd8a9219442a086b70a8215245b18b730f2a385c409938911921e1c78683c11912405452681dd17091e56409938911923c341e083d7155a1e541c98eef03662292409c3e315ed1e563b78e168e9b1d345c3475188c20c523a7cc390ea22aea354cb0312aa2eaa105ca6f04162aa2345c24922d919a657a820b16f90e561f283948c2b110c217420d850e153c1068b7f041a0a1c2a4854116e516f620e866908ae07648df885e841b08345dc82870b7a083630a8bb1050e083430a868a89630c7c258468b967e2f042a486e70d511856106861516721a2c3a78541169d1d3e3338f93119a21fc3a785411406505c2e48fdf16991d3e2a08b428d1715241434615841a0a1c2a4868b07821b9c5e0863f0a8218548eb86d70daa411c46688410e9e4f2440d861b0f2a1074485479594be2b447888be68e9f2c6458b874da36e280a30ac54116c5083614386150a922e045bf820d0a822f22106c20d0a822d12106c20d0a822f2c2e9c20b161908361e086610a822c349d993c90ba61b5452d820d178d1ac69d98af48c2b0a1c30a85bd17711ab65e18441161518561438615167e15249158e4b17191aa63a488c91f422dbc0ec8b8c8c2b0a1c30a85490ca315045994615850e18542a486510d1715045c44651878218fc330854125c22e2a30ac2870a920f042a08b63208e23243c390150beb42345c2420d841a50e22e9c3c127661b5c36a908d159d173e1e0863f1f1a21c42dac8c90f0e29ca198c65b11ad0bce43a86d30c7a176c198881e850f2794021c0430b9e4e8c02185630b6a2e5c02185cf05e6156c14385f5270a2e0c3968b9516ea2e4c55e84b70b06174c4838af8850f010c2e782f30b6a17d45cb8287213a18521fed4310dee162c399865707f918569c294310dee162c3998b9515f22af4527837107861ac45c8865107fb0ff49c945f58086173c17983f10ab616d45c18b75172e1b8425b872d172a2d9457c8a7f0cc6115c84e92ed153e0c445278383157a190413286d306e20c7468491c68b6b010c2e782f307e21d7c378875d0c3e3f4a179c0430b9e4e8c179856300850bce5ba8b350086173c17985b5170617d45cb8b9502ca12dc5c98b6508ae18522fac75f0de24bd42fa46158a6a227c91642f396ea010c2b180430ab60bcc1f985f485e7010c2e7855b1faa1d7c1798b9687fb162c1fe84610456259c0818e1c85e71b845ca8b3517062d9457c8165096e115c33183210a6a217c4318fcf0d66293c79682e327da0bca2facb3517062d9457c8a7f02ca12dc22b8fd711310f9e32983e68b9f173c5cc44b98b0a12e46b345cf902616d62ad804288ff1afc390438793224e62021c9e500862e6a1b2c5cf07da504423f88a08087010c1b28f4f070d11ae26290a486cb0d940218737070e192c8cf85b50b9e09e41f6941125f211fc450816316ea2d948ec846a8b6b010c1b28387213a467c3958a7f16ea2e0c3378f93119a17645cb8fc10b6a12745b245b5949e29fc22b8f4517223f7c8e585c913a511a62e7838f07da11a484245ad82ee1cdc2e7838f07da4964234d3d707150f9e209934086cb010c1c38f4f16ea0d945ca43bb88b618b21b2c46900860e1c1b283bb0e6e0a1c88a83b507ce173c1f6933f0d7e3ebc213903302aa31321f3c6e7153e293c53f8af915d619041f38fdf0b9222c2234c387222a058c021838706ca198437384690cae1d244648fa108d72e0c25b853508aa115c3168b6488d30ed40b1836507762a7c5c18a4f14fe2bac309864104ca3c2c3f293748777010c84e8386871711ac234847f00690e1e7118365a33e010a189c41d0b55010e59a831300860e1a189c043172e082c57c42f38e5e446a0ecc16526a9010e0218f2d03b21764021426b82fa1d0a0eccb9b1ba609ac5ba8af903b22e0a135cdd31d0a15645dd8f8b11923c349f98af8819f1aec75e4043966a010c6028bd3019e0a1c6f58b23172e0f8c720831304d60bcc5fe8fab119a23244208f0d279629842ac8307180a199c33c836517a509ae33c84c31bd62e5c5918c0507c62f4c14383bb04d617045fe88430cce4f2453083070ab20d965de8c7b129202e410c93e286272c8c1908c050dce2a845ef91188087010c5cd42f391ee17ac37983130e4509ae39a88f70bd61bcc3918d770ab228b421440438086033c13583c105e61b546fe836484d72e5c6fe89c680873a141e080431ba609ac5cb86fd0eea1b3c4e38d5d1ab617d42618fca84d709ac0674365a3723822135c3c105e646e436a8b9080873a1402183c1019e0a1c2c58dd304d62e5c3ba86cf138e357477785f509860f6418d8a491c0216d4366426b9d0a0f0475685eb0de60864391836b15f20c84135836486271bcc2c584c3116a15641a2907d09bd0bce9d98af880870f040678e8514ea0bcc0218b97041629b44388c6f0c8628f47888e0c80870f04021831314da2a749d986670daa4f2454d81dd14690c4e1e088712232190c19091b9163d010e7569133008629fc43891190c864422179c2f3063e0c8455742f3a23217d436b8a68819f2e6c06782f316b215046fe8b4a85e72e645ca80cf07be0f0431f8b0f11923c343308e85165a1ab41c9878702ca0a1c3a782f31bfa284a067c313019e0e1e7108b968627033c5cb8e0b019e)) (q (ReplayFast.packedGroup 6 0x37f441b8f15270e4b740b8821904063174175852b23de0c0c6234295915e197c43186ff07420a4c35885430d1e2dbc5dc895b12ae2cfc8469407208e2e8c14a8a568d632e045bf8b310dae1ac2457c3a10526467c34748638742218c14948a5883a2eb2431c5430d1e2dfc261941d17722a244318b3e914328b4391488d8da6306a1d0c563074121c62b38c568e9b150c29f8bec874312741d0462da1de305c55943c7a7022e22105c20b14ed0e861e383a110e2159c9fc43c78ab21a3c43843a190e20f1c1d045d38a7e2dca1e3c5590bb21a3a1e1ce4916610e861d0855916e614fc43843a1878e21c43a685590d1e195c22d83a10c5a174a1d0c5d30dce1cac1e18b8915862a1425b866f0e922334465887f222a0e8457f8ba711ba40848db8b9e878719849dc88cd11120f0c51b8a670c820be434643c3a772233444487e90a7e0f0a1d0c6570e62162c33e86f326e60e821e1ca4d14fa0f0c3048b27236e2e12347c5430e9d0f1e438874d0ab20f1c84e93a908b64314373868e87cf104c78582af12d90f1e438855907ce0f1c3a7c53f17190f1e1e38e4c87cf21c42b387770e9a1b9c2ac83e707ae35446a7918b0d1f14fc3a743e78cb61b9c22d873704e618b47ad868f0e92233443f854315122eac58193ff07cd216e78f8a668e9f2ccc3a78a7c8ed7197c55983c115890e863798f5b07422614366474d90e215647ee45998c7a1662382c4b71ca11ace17986b31f811ade35b81970302368235bce63031636aa29ac535032e06046d145358a6a3992359c573050d1aa6354819303023842354ce65030e38622fac7050326065c6c54535831636b20bfce7302fe06546d043e797622c0c5d18bab26122a221d7cabb067b2bdc1b88b8a85e721c4149c2870a9e17d45dc829303b20f9c2fa82f316fe0c8c99f8163096e0cf2179c287095217d45bf85f507ce076414983ed04f20a1c25b82f3075e058c19ec9a516dd0bce37384b70e5a2dbc22b82f308ae1b9c25b9047119623247d0853502c64cfc18d8ac50cb61cb440f895d117e2e8a149c5f507ce0a4c0ec8287067a2ee42548b7f151212dc3738b6f0d520c4482184571762295c32082651a362232354c457212a4d5c1ef81631ca90cf62fa8bb90bea2dfc14384a907ce17d437384b70e5a2dbc22b86a905e7411c46688cb11923fd47d08535030e06345d887fd158a2ed458182f3063a0cf2354c4b70e5a411c4648a890dce1aa45628b03211a23022fac54107cf0a1c45082870d6e0a1c0ec83e70a922d8c3368b73208e23243c38619149a0f2445790150be90f9e1f386b7050d0f9e1f382868d5b060473c43e78a922dcc3568549114a2aec82388c90f0e405440c885b17110a4e0ec83e70e9a1dac5dc872d06462dfc5b786b3096e411c22b88cd11921fa47d0853502c6062c9ab933f14ae2a247a2829317462ec498e86a88ed715043a6c28711420a1c35b82870ed61ab4458874d0792235e2a48a4c916315245b9474d8cda1d342a488ae8e9b411c4648787202a15242facb850bea1d32457ca4d275e2e2a3b5c3e70c3207621f3c1d9050e1dac45888af17722b141ee872d16fe2dbc25b90470dce115c4648fa10a6a058c8c18b0307ce23064a08ba291630a1c3b588af11622ee4359cb7f16de12dc82384570d6522c6458876a917f1494785841315ad22c63968bb916fe2dbc4ae8ac5096e411c3738457119623243fe8fa10a6a196c0c38b03063a25045d1833d1e16104c7ef8bb5040e1c5450848af850e15043b5c76b0a922e342a48abb16e62e3c5b18a4d278a3c123b5c76b114222961e3854915751dae3b588a18a922e323b7c67f26f51dae2a486ad171e15243b787730ed623243c3901510b72e145b9931d0e991dbe2a4876f10b64054452892b121a228456748a592f22fa4450cf0b08261494103833109b5216e45c8f010ed7411c5b946ad8a922d8a19ec6d3067a0cfc1b881f31e162ca2328c67f05e10766143854d03b10a161de8a4c83bb0ed48a38c1683b30a1c2a781d903ba0a1c9928b3b03ba3f0414381dd03b22cbc35693271682076459881d90ca2198c3a488cb119a22247fa81dd222a115c3968287096e2cf43b583d32392290459b86410da2176c1428e528527190417c826505251dae88a865707a221d44998ab30da60bcc59b8f0b2106081c46b46b39192063442d46ad8a922cca0ecc2870a9e076225ac5831bb5076614381dd03b23f04992876b1bf62eba0ecc28703ba12d435982e3264e152435688a10882198c1718b1d02ca115c51f8c0903b22c4a450c66317de2f74532816508ae30240ec46b384d61dac29944b583ba0a1c25a85491f820b8c3b588a116c22dcc0b284570cc22df452593bb119a232478686b2914322c445044b583ba09ac14381dd0a921dac2b784b50ba70f4c88a44b5914a2d845be86dd0ba64eec0b28457119a232c4648ff510ea3e8429a84b527ea136c2098b76914b451c1da86610dce229445787489163411c457c8c91f42076470b48a58cc22db45838165096e3e4c4648fa11e1a14d455b861b213d2286a0f8b6c872b2dac1ca8b7a84ef09dc747489f9b9a06747224899a1b6265a438c54d050d218e3738c3883bb0a1c2a681dc90bf1b3c381481b97d61c823cac1510211194636e86e71691083637386eb17590776143854f041a) (ReplayFast.packedGroup 6 0x12ac23883d305da0e7400c433d875e14fc19e44ab884e157c39881c924fa463400382a10cf213ac9a99072803303b425580191e7111c6398909d000e0fd492c84eb08e241ca275c4f51bc1133601483b9097312e4014829302fa152c2af877510f21bd48f78f510982356426d87230bd616ca25dc197032635e2105c20b155512e6266873700520a4c0be854b0eea12ec25c88790a421cec27583dd09de02cc4b544ef87ba09cc327817d0dea180c15d84ef1c52375c04381570e4617cc89b44ab8d2612ac8a244ef8e6e0e6c275c6f50982136c0678004899b0f5c25c84bb852605f42a58775181a21e225cc29302fa11642a5877509821484914441b97e2399a1fec64d0e6e118413f8a4287271a4c74a433d972e106c55e410185d6292493e40bb993a0cf2014c17d0aaa0a4c0be802907fa02ec2a587770ef23abc39886f50c42086205dc3fd00520554091810102fa130414980bb07261de4242c6f50a4230a2234d33f04f20bac3288c5e87430e840c581871b150e866d1819d1c210cd6137833505750b8636e941880530a4c0be83a10726121417084590052148488a877080530b8407684270abe3d241d381230052133479c84690a190b8617084270956157c1d380bb0ef21bd4819448587260a4c0be82e107260e84301829302fa157c3bc86f501da459415f88a087430a4c1c98777074205f414983930ef21bd43bb87310a420ff421384ab098234dc548448385464d82234c6f5228e1dc222ccc1d16d219521fec29307261de41ddc87902f90e8632b8eae872b174427643938a9605f219fc4f909dd098e0738262867b340470f813f1c050cd68638f7505d50cb611a82330056020c0684263891e098a162cc4505750a7674385ef0be10a5619a8e27066638e2149c56102f909b602780491be900be8f9802e84c7110c25942178106308a107c21704b2194c107421982aa40ca0fbc07118ed07760bb8468839f195c1dd417d8432073c0be9325008505f60be81cf043207743b0864b0e7e174a0eec1cf02fa08640ee85d916f907760ee817d233e174a0eec17d17021bfc3348b30839f1acc0be85d304c607dc0be821916fa44540ee875f04320e841319115076a05f45b08b7b03ee2df455c8b811e2a467c0b18b3107a63c7c1418a7b280e2de43728fc5119a2324467884111123c343c4826d0b8a073c2b542638a92010a0fbc6ff0ace086488a81dd0ab61de20eec32d189d05f6359817d03ba098a0bec17d043207dc103c75f1f8107de0ee86b303ee14fc5c541f782fa08647e08761040e077435982930742144c0fb853f1f821d8488a83cf17122e1c05683fd07060cf41e383111da5081e0ee817d0d660a4c10c8731222a3f041e98761000e0a5429f8b8b12862e245c3842d015a19ec5c28f0b08260a74103875109b50a560fb8513167a16f45c541f78a7e2e2c5c486d320c907762ad817d8d6605f40fb81dd04c714fc55d41dd82fa07dc56382930d6608641d0919f1566077488a83d30dce1764561888f050623344828f150b8a058c4338f1f039a073c5338485280e2b020bec6b3043205f429f8abb233e159c5598ac7121244547e08f1503ba0f4c3bc8163070e216a0bec6b30ace08641c982951f7605f43bc853304320f4c003817d076a130c3598293074219b4373874911923c3478a907b273205c462e8263058a249459e8e89166d0b165438e891501098e78a8163000e4e6422f83b50e62098c4998b390ce61d6c7588e6e84c730e418f83971506098c5db429587261acc106c53f1c2d07de3598567074215941c982190d660a4c2b383a104d6176488a83b507a6001c10690471192233c78687891e2a058c2e2856b039e07340c981f716760e5418f8397150a186ca0391c1174d07de78a8163208e232478688cd11122104373828304da24b424281f684db19b418f9119072e183c30d826d21621a3424182491b0202f20fbd04711961ff44668889108219b4373872b126224b459c86f3280e472c45a8a71166e0c6c16285810db218f440f861d067e12e485884bb08b209140fb85dd1e49083610c839307421acc2ec911507a6001c141826b076a130c1498731168225944b1895f17660c7c3318f1502c605c40ba8c5d0b8a197c2b581cf039a064c14a8bad041a185420e889b03c212143ff881710920e5c275861b0d5616ac2eb833e890b1074331884110fe22242408485118e3dfc30685d510e61a3214acf1502c62d0418f84c30ace1bcca0391cb116a2a2c5d293a70c7a205c4448a330b920a5232fc86b10d221047868397274e186c5458481280e22922e2c5671e2a17642878adf07cb0e9c7aa43938d66159c1d0919f0ac90da636c8a3885271acc1d083690ab60e84359829306d314fc5b1429384320a4c6278743065b05dc0be429387422dc437386b312762adc2b3821909860a4c3bc8fbb1e2a50744c88b2f07a630e49cc8a7885270e8455b84c304322dc43b48b6b277223247869115076a3c54a0e8163165e0c7c579839284330cb41d082190526156c3a7421984322b14196c3a10a860a4a181c3e51bce0da214acd77065a10a40f685c484330e8414982190a862dfa10cc2190a660e84149854316de2ed482386d30a26232c43a8c1b160508661d082930ace218c45783d7052a150c3478bb912ba2eac56984c308be))) (q (q (ReplayFast.packedGroup 6 0x344c942ff8c6a0d5c68986cc853350943d9828084eb13dc2de40dd8ec6091c6c780dd09760bfc4c987f501221eec49b83bb1b2d01fe00c83d100fe1dec3ba86750c9e1ccc3a982990ac209d431c838b0e6617121c5c3d10ef6193c1c5835115da0aea1c5d15503ee118422e899f07160a8c4bf8356871737441028e1c84eb45540fb827104ea38741a38ba8853300641e8807f0eea1dec33a838b05423d3414c438b80320f4403f87750ef619d432783cb0ea628a4301835107161a9415d438b80320f4403f87750e661d4c3bd86750c9e0f2c5148603068e1b349ed827104ea4f4418a43878d1e38da03fc01907a20e2c03f400f81ae0b2c00742b582be35941c4407f80320f4403f83cb056a03a49ce81df02aa15e4365841b08be4b7215ac01907a20f2c15a855508350ad603f82b5070e0f942dc856508b612443ad45b98b72174e23a90808b73135478943e59972060466a438780320ad41a383d100fe0a8415483cb076a058c0de880d037e1cd429b85550ab21b3402186db0a862dfc5da8b3f17722dbc78885131e3e25745d18a891fde24bc1c38651174d0ad600c83d10796106c1f2801908f201fc15082b507961cd429b85550baa174c19293330d9a16e437e45d3816a15640b88537013211d48b28f4900ee32aa1f2c01907a20f2c20d807f055200641e88479037a0a840df8fe1075e0ad439a85370aaa1754021867327d20c9411a8db10a862a220c1c0ff030501fe00c83d100fe0e2e2ad82998ac21a3c02141838e6619d43278a1680ff01fc15185d300320f441e58183034e453c7b7897f0366055478783570d960c9c1c5841a830701fc14c82ab0ba600641e883cb287a17740798491123101fe2e9801900fe0f2c1e8943d181a50f40d981b117b2175c25c90c680ff174c00c81a707a20f9407f83510796060c03f8178830703fc2aa855902ea1c5c83081831d4e01c425945d380320f2c1e885d3060e17c4a1e8f6f036605542eb410b8d8a042c9db45f18032174c14c864f07a20f2c34b85dc802704ec00945dd8836175639a8f528ba700641e883cb0ba617540d881b31fc630342eb44df8256137a2ebc89f14ea14fc2a187271e2a2d422ead43d0ba7006432781a7037a06fc7f183cb28760d4407f82bb0c6a18bc9db85550e2e010c67a8e7a8b8b19d48a2453b8e6e4d2c139914487170e2c29d417f82fe36fa2dec44f19cd16ce758889a8b571dd42b5cca51d3d14d690d8a1a89f303c47a444bb89763462277cecd1bca3982275c8f31a7d13363a98755145112e62488d8286df0dbc6c6818b1c250f963b8943a8777064c6bf4395872a42a214fc29f18e63dc21d5c6f901590cf619e8da7032e39a219ec181031636ca182c4911d2905f64088173006904b636e91c50e0d006600c817d025a3d441dd417d870604b200cc17d0a9604b44b7817d025a006423c838302ae37fc18b42e185c214ca180c3631d9104b600c8fc102590bf670b853f1c5d06868f283aa825b05f42a5801902fa40b418282fd0366069c09691eb03423ebc71441a182fa00642aa81a085fb05f400c8555025a0cf417e84cd060246b47744305825a2bb40be80190aaa04b418283dd067a0aa474681971b890c160be80190aaa0cf474681991dd106861eb8304825b05f42a5812c833f0f940d0819f1b290ce619c818d033e38521f2cdc9033a390a19cce79030e390a180cd9f1d190bf674681911c790bee1758cf4825b00640be902d05f62f64096817d0abe360a17dc12d003205f427285550abe0c040df81b9037a0bf41ee8283067a3a3476b8eeb1cba37dc06f82cb07ca38f40c788a91b8a1efc15787f91d66090417d42fd803205f42aa84b905f90c163b582fd867a3ba2096c305109e04b41ee828302fa0f5c00c86870aaa069c0d881b3067a3f8c9eb8e771dae3bac6fb822d01b20b2c19c82fd24b90c1609683d700320c0443d817707ba06f419e8fe31bee3b5c77582cb060a29fa266d02f1d190c060be80190aaa0cf474681811ced04b6343812d0032069c0d881b306021dac875841e86033ba476c8e791bf23ad4777412d803205f434384e50602107c7488ee91db2133412380df037e06e40de8eef1cbe37e409682cb141d133600c841f1bb10c06141817d0d0e155418084b98d1e3a02180c01902fa13947488ee91db20c043fa87bb09723bbc0968e5f084e06e476244b9838a06fc72f8d891cf10e8675d83a1048a3bfa19ac05d066912ae3948cbe875f38d40c98e8a87433bfc75d8d631df10a4e6d88edd1d860b346f9410182024632014cdcb1db60a2475c401980321a94014401982fa155400c802909721da41c1876d0526069c1d7833d07410ebe25c802905261db46064293803200a425c876907061db4149833d0be90a4e01483af037e06f425c864b00321d14149817d09560f4c1d2873123de130406784db08da23b2255c64b0e8a1cc400383cf1fc611c467a8d8e88e303fc34993b6875f006401484b90ed20e0c3b6833d0a69006625c80290eda006407481df02aa05f48a690a8803312e4266873102fa00641d78099227a12ac1e992e502de51d423844aba27a026439880070fee13b48ae43af803212e401487690eda0eba238c4ed21510ebe1c1833d0d51006626684b900323d5407f808119650066213817d0972133401487310526) (ReplayFast.packedGroup 6 0x503c37f800308061aec360866b0e321c54702818f000e49f479c947f18b6008411b832f06a226548fd801701de002a0c7c55d0cd6113c03f8521031e158c3b29164831f3f0c2b2849d0eed002e0018e2d001609b20c1c0ad174d042e12c835281bb0374080ccd91a150376120823b19ad033e2b3854b03b101fe3608525019d006e006807f003606e42b091fb0b5101ee00684588037006c03f86750e66193404e807b23ea0a6c8a2407b803601fc00c800d00f6193439980dd00a235f493e908f24b2259c08f85a881bb01fc399801b0cea0064006807b0ac2193404e81c90eb23a5423a8aef239e16a484787171d4e319c03a933480f7006400686750a7619d4399855b101a4dac03d8aef269501fe00d800d003201fc06e873706464d5c1d8862f1d29037603f810b186501fe00d801900fe18649a5407f803601fc40685550032048430585d280ff00347dd877507a9006e006801b08b1017e88a886c80370064006805f0e66245c03f80dd00361d4c08083231ece001470341018c9a133206ec619030501fe006805f0eae15aa02fcfbb0b5500965cb89830b9a261a00dc56b001b006c0d6801b004a0554911800d0036006401281a703ee06c42cd4025801a162400d86c90b1e0064012939d00bd009635d86c70d921b040d3802480bf0d5c157884f042100960fb81b112e5006e00d800d04ea157200dc00d0032006c0128915247a001c2258a4726960722012c5890b161dec1a493948037003400d807f0031006e02f801b004a1d8428c40b180ee01d488b405f801a0094058801b0ec24f6c00184030d7618c436386330d9200642b1855b05be480c702805f07960ecc0b9816f269626dca3a807724d1017e0778687002e000c01e86c90b160f6414180dd0af220340e493d102020cb44ca805f05861a2a06ec6330c420aec1a88534804b0094006844b235a19aa012c00d0d76006c80086290d92188400c86a7288201d412c8aa5122a00340128de90cd5009600686330c420aec6e3866a8037003400c801b004a0d343528cd318fe05ec0c78cb7235a30f2012c01b0d4a003400d8877076a009200dc00d0032006c03fc34d0ba1006e00c800d00fe1dd41e6800701ca1a1c36080b101ba003400c807f0eea0f3405880ef0c5218cc360858b0b1e071c1fa903705de006c4ca8231019e08dc00b8d73021b480c71640ef81de330409e8c8481df04ec0a38c8c81bb033c00b8003007a18a4319858b0b1e35cc9018e0501ba0bc466f857d046a349c6888cc918aa33e40a38c4281bb000c20186310c4249f423d407f8c5218841da86a706da43e4012c91505c203942c4858b193634c4682836116022bf45818afb0d9e199c741400d801a00942b080dd0eea00641e6807f034e06cc2aa820d01dd037600680250366069c03f80dd003103be06e8b970eea0f345a940dd981a07dc5eb8fc122ba0982012c00d181a009406e800d17b2158c6c140dd801a06cc0d380dc804b003442781a700fe006408680ef1ede0c3c0aa937d07b209ec3b0802484f700340d3807f021a03bc427830f00324df48b383d8821b0034606800d109e429c0d981f7034e01fc00c810d04f61d4c3b083d91b260c8c13f82fe84f719d442790a722aa3f5480086bf0d7a0d5c26f9330821b0034012c49d004a159206ec04322aa07dc29f802509ba3ebc50c8e16804b130c84d8ade801b01fc00687311fd9003603f8019060a0034012927d01ba04343a983bb0c0509861ec8d93064625da086c0dd060a00643ba83cd0217155417e40dd860a03743ab875300fe009493e800d0032180c1a38351193e010c0e1855b0ac60cf439e8761000a169429f8b63170a2e2c5c4842d16e500960858305003213040128323079a25343ba40258032042c182807f07b21cf4012810d07261de2086c4c10eaa253404e8325064e0d1c3cd840b27063ce2012c3050032042c260800d0c060d341a384ed09fe47744a685090ef21a9400c90730c06047c090855503920fd471787790d3e11b413d88ed004a226c29f894282170034182801902160c8c1e693db0eea1d4c1bc909682170c1403f83d90e7a003406e87550ea64e3c083810b013a118479c410b860a0374006938f23f6180a06ec00d060a30cc3bc400d837a03741828019098204341e6873d099a1de40df81b90aaa11c4343873d079a0e541a0913d02161a5400640dd837a0372086c07f07b21dd43a98d3681bb01fc9a5801907160f34182873d099a1de4086807f01ba136c26e834d01fe04840df86930d4a1a7c22485b1276e17542ac802505020bac02a85b2804b0094130830a81bb00641c583cd060a1cf420d834701b9106e0df81b9099a1de408686870fe614b40af86a50019043608685370cee4eda006c00d0be90e2e182807f07b200643ba8753212e14dc1c3430580fe0c1493e838a86bf0f646c98323267e294a182c35f00320c140e2841b1ad2142428086cd068e3eba20dc41b06091186040813488370d7c8fd8478860b0e2c182807f00323f0426083d9212e13d423a9072860b0d7c0e4807f08360e2c1af807f1e2a0c1220dc3f11f820f621e8d18f22ae4ca21ddc34723b90e2ea1e835f9f8201fc1ec8177070d0cf60e4927d067a21c4289874c860b0c142b243019bc60d7c18040dd89da1c5a006c4bb1b1e1d8c16580dd048e)) (q (ReplayFast.packedGroup 6 0xc34e426d8006140a083c003020d09860019158846b000c269421d8006451210ac0031169040e0018102841b000c27641d5800618e20e6c0030d9906be1e08b3c831f2bc44df4189918e2a5a0bec9ed02c3274422089be826747cc0be41258c9e09bc1838e3f2191043609081608203159c2a582f281df000c0ab906b1d5103960018737212e40ca060c56705e502c619a857c814f270c3a4409f8cde0c0a016c49d1d61003e016800e808f15d425c40278d462262012c67f04ed005e06b8cce801f009c572400b828204ca003c6471189000e2bd800b0006100c2c4858b0b1e027c007807500aa015c058801712d233444c3898d14420844003887d1335005e007800b0b12162c023801711c623ac2e688e6802f003c02a800b0162000c201809f008e162c2c48025024a0874029801700ae06640e6800d09d5011e0078053002e002c058805700aa000c2018c991ad604ec092821d11e5003e0018403024a03b42ae844f013e002c2c5858d014e0304668843d0ba2056438b8de9011a1394072800f0f2612749788ccd07f210144128831084625a41268d61008d03962ae80030806113c09280ed0ba2056404682370016027c05387170182334421e803d0b12162c2c682750df22884204882d10ca1784072879311c212749788ccd12d213dc1fc8961002e03bc83340c1814e15740608cd281cb027c005800c814f157404f800b0ba21c5c27b810d0b16163400184030016040404f81250ba237a42ae844f02b203b4046823701ca1e4c24e92f1087a029c01e818901de23cc9498c948313480c3198de90d920ec43108745089e03b40ac808d046e029c902807f1c5a0ae409d886d192104362c5858d0006100c0058101013e04942e88de90aba1c5c227815901da023411b80e50f26127497885c9014e09d41408e2d027613dc0018589041a321a080c0a70006100c09280ed0aba113c04f800b0ba2056438b808d046e04046b984f71ad636ec64c4101814e000c2ae800b0b12162c2c685ff0182179424e8d3125e2051c4798d6c81cb002c0068c96813f15b42ae407f81e6113c4cc40478c66188415c80030806162411a4023803226c2010d1b106a5002e2bd800b000600f436485890b1e157404f802101ca063c38a807f00a6011c02a8057002e03bc0d78e0500460d4c879947d05063c249468c368047002c04f802101ca15740c7871500fe01540d780571c0a000c01e804700a6005c077878d0f5a040403980228203015c02a80530d9216242c585af06ae48fc481890f122215dc2c88d2f1a92304463e407f8042039404f81010aba18843a2807f031e002c2908529031209b43bb41018aba04040ac8021127208dc0108bdb0aba063c38a80e5084e03bc08641af835e092c11f8cf0835f34bc11e8d0282030394010809f001616bc080418f81ca008435d81af0e3d0626364835506a605643e840e58aba174490287190e36002c00184030b1209ea010c09f0aba002c00184030c5218cc364858b0b1a049422780ed01ca06241aa835302b2063c290811f281e165c0ea808d049a0bbc01084ab12d226b2010c00308060494076855d013e1b24072818906aa056422783530016063c0ea808d046e047c2cb85210b161634a0780211c0a00f40538fb723f603ba0eac00b11b5063e0018403024a03b422782591a5106260728003080604942ae800b0c5218c436085890b16163c2c6818f0e2a06242e889d703aa085414f84270a42005c07788f3281e34ac6588c9519fe2b7466641d58006100c09285d10aba0564076809f0c421aec31986c10572316a086c0170006162c2c6852111e6503c0868d6a831f027c072800308060494076855d0c42002c35d86330d821c7c91d82b924aa056462d40e58006100c09280ed0aba113c31486330b1218842c5871902be1c6c8fe86a701ca0df45f589531296253c4dc90370b96075447d40e58aba057c0018403024a03b404f86210d7618cc3608c8b0572316c2e8409f8aba000c01e84030d7618a431986c10b12162c2c68521281e027c17b944f04c217440ac812501e6113c0d782a91ac2520493e8c5b200e096c6db86a506220bd41ef8757038a039400b80ef13e62e9c9468e2d114d027e2c5855d0a420ed40058589013e063c3b2876901ca279c4f489e113de190c36a86eb1825063e04f800b0b12162c0c780070ebe279c4f489eb1342039432285cb232d063e2ae809f00fe113c6c385210016063a13ac5890b1e0abc13a42818006100c2c4804f289223820c7c9e50eee02b42ab8a2b0a7a281a04fc00b0006100c35d8589013e1c7c0c7827ba91e279a04fc55d0a421c6c2e8858b0b1a503c649809f1ada334c001803d014e4a340a38d3084eb0d4410a426d815a27aa130c021133a288a11accbb291a4da4528420d8b2a279a0c7c00308061aec36386c10b12095c1a58d52820b0fc42b24101a47e1b241aa89b081bb152c8fd409f820233641208cda8043013c0248c588017002c03f8c0d0ba1002e00184030c62188423d85d1001601fc0078de90c421d144ae8543128d003e64b8ac88017000c1f4855d0ba214842c5858d281e000c076800b23de027c6f48901020a4a048d68f41065e015414183cb002e03bc06e880d11e637f46668c5919ca34540078d54801717442ae8159089e1484076858b0b1a) (q (ReplayFast.packedGroup 6 0x23476182eb059a1fc2045c1ad1cb203ec03c87b90f5a058c02b8c0d075e168a018c0870106015c0ef808b1cea00c41b581811d15022e0a18185026e020c045805708ee025c2b48ee309163d2427985ed085d025e0c284751dbe00f400980971be6035c0048031028e04dc11b8057050e3cd4272843b11fa3b8c27d8e58812f061409b80571a4249f404b846f04c60bd4167418582c600c46e185891d162a540a380cb19da1f2c7b441438b123a2a06ec1a701b904de77081431abe06b474580130062051c11b8185026e15a477188f319de3b7c26c8e34826f06b474591051b8604dc027803d086a3cd20c2c1ad0b363a2a0a1cee10b1200c41b58e59027a3a2c00980dd1cea050c6f980fb038e3b746bd8d85126e305403387b91b86209c23a916f1dbd050e72c823701ae050c6c487b919da23cc0658edf08ea370a0a1ce5901f6013c11b84e91dc623cc76f85a509b21eac71a87a10286105c88140319dae097c018828d0b123a2c12b8eab0076020c045808712c23b0c026823700ae11d476f8db50842459423b8687266217b433c918d1be6035c0c292f10c2a0fdc272840714d6209c771878d09f604ec72c41859dca3b840c283f90bc221bc20344219dae095c12f803108ea36d476f828d1dca020c045808712c23b0c23e85ab1dc20fe483884208b57020c02b849d1e910a36772843d026f11d476f40319dae162474580830116021c4b08ec3009a097c7728dc300620a340df8e75026e10fc21e84391dc63b7c97d8ee0826f08dc09b428d9d1604ec0e28e58806316247458dc304ae3aac01d80830116021c4b08ec303c6097c11b8edd006237cc14681c31cb10a3611b80830116021c4b0825f04ae3aac76181e3007616247458dc31dba00c46f980db1dca04ec1468ee321c61ef409383e1837a39d2146c13b1dba370c06d825f1dca020c045808712c23b0c12b8237051a38d440383e103a10a36755803b009a136476f843d1f6a1e343de8f37024e4c5c73a9281051900c606d8ec3009a3b9404882cd24fe1e943ef9193044a0d8c2d381851cb200c4771814926d9162602b884e875f39d40c38e3482270cbc00c40dd82263a2a02bc0571cb20ebc06e8e348a3b114462543af80ae39642b381110a3a3a2c1d7859b24c603e46af451d80ae06b472c40578aea015a1f5c34f1ae90a06045823708520fdc67140af85024daa02bce8b0ada015c7718edf0a96162202bc03d1d1604ec009804b0ace15b4771843b015e37cc06b837703a6319479a8e350f961f34274823707d635047708dc31ff2015c22180ed02263d9473a8ed706e649d2057c56d1dc63a2c2b38d21037a124c73a851d015e370c27284e9231a3b8445e84430cfe125c130927c8b4b13642d1d2db1c6916262b481131cea13c4770843709d202ba28ec1490ad2004c06d81d30f960fac76f87ad0f921edc9888e3501ba396407d88fd24f6139477084f1891641f21f5c43b253d0f863e587ad25b5044e0dc8e59022606fc2d5411389e206f46f980d7022606e472c85670302057c0098d21037e3b741f0820d0c160df4389871b00b2073411a8ee51c6a0fac2628edf087a1f8488e82450b123aaa278c1130b4a0604009856d1a4226cc14384e50b4638d428e8e59036e13c427e8edd07c207322d1cd211122329c8f184d922a2168c6da8a0a822706e472c8ee30ad205242d28181002606f46f980d703a61f2c3e787ad022638d40ab88911d56236c4f290e31dca097c25245a5865e06fc2d285ab9dba06047a88e35002603dc2d588a9243a13941b18217070628b476186ff12c2057c77187910ad23fec7708edf0b763cfa2d5ce350282004c3db87c9037a46446f94181837e06e40098d7b137d004e0c08e75002616960dc8e588027072c1d781811cea066476c928100320d44755832f032e370c0df8ed71dba004c141934a8b37035c2cbc1c31be516561fd91288b2300644f8458fa21627ba2c6c5212819162e341875c8b133ccc0f28f7726f5049e07d8363024d15f616580168af737bc1b08ddc867b130419e45778ac20a1a2aec1a526ad155e3af90d28a7719cc2f388008a6b400c71591988a1b130437a852110f207342868347084d14664368d508a1300640678c250201140e3d4892083e707cc855450180320f340ec44ff8032269a01fc8c3007d13b6239846d03a900869ae9447004113ae4098b3289bf511c1a944d38dea132c16f43d785f229c2092c3d7024a0f62189c6eb062513364ef89e112aa27a2097c12f00690c1e37a872106820c1a001c0030d31006e001801a841f000c107433f80060cfa264c0030eb50866001821887fb000c1fe439380060e4a25dc0030f2912e600185f68957000c790448980063aa2238c0031c750ab600182ac88c3000c74a4459800623b2225c00323d90c36001830c85ab000c16a44418006290a20dc003193d042600181088813000c8d443e9800628a21ddc00318f10e2e0018cca854f000c153437980064eda1b6c00318c50d260018aee867b000c4a6405980060162196c00311d10c1e00184c8860b000c4d5430380064e6217fc0030b610bf6001918a85ef000c7a642f580064962177c003266d0016001800485c3000c97c42df8006425a04ec00301390b5e0018488853f000c16b4281800644ea13dc003258909de001929684eb) (ReplayFast.packedGroup 6 0x1304082407180a201c425384ad093a12a401083cb23c219d419187331d424bdc80086bd00e6023403b852d23f601d41d284ed09b501de5528d1d266101ce0438fd5117a1af4399812100e60ad426e407586be0722039c6bd06460d5c03983a509da1e3a039c05107960c8c1d993d706be09fc10881c9081a04ba038c051094e12b4254802107960c8c33a884f134630348b0856107e232f41ab8fd50d7a069c45e89c127ae1034108405385c20412010c0530ac20082029c56100a219d4254849d0c9a1a9c22884ad00a61ccc1f890011faa437c8f986bd22be0bfc0de8071250e10340b7803480e3014422883230c9a0d541a9825902560c2c30290a115ce046c104803508c20bfc13f80a480a7014419187330de23a8416f881b041a2604082402187e219d445d90df0142400435e91f31faa4254750832307de158c028802126ba10448d8842f06aa10347524051843e014c028807100ee157c25940538ae63f040c040518302033c10f88db00e601c403b81f7096608740ef807300e20144029807500ee07242ac8c40843b236c067818125da00620fbc0190ace4bb40ec4181843a087c03880770966236c0c089890a7e15644be418180e201dc10f84b311b6150c2af8042819f06fc067857503ee033e0678181043b040446d418180e6236c0678223043e01c403a807709660604a1e83e528fe0bf42b183f48303087c6e740cf8446087c46d807100ee08a406784b30ac615642af865703b20b8c3a283b5043a25940c089328453006446d422391b60fc400c83ed0c32087c4b28953123623d468b86e90c8206ba10fc8db0446087c2a1854112e2142446d422391b6087c39c855505e6236c2a1821f92ba236c32585d90e8a4c94006421d91b614fc49141e1879a0ee20d7c6611595061672b8ecf09d23b420c0c8f527c2254a0b5c6630d19050e378875f0e4103764f681af176903364f68371136103161e680bf803227aa05cc6d11439025e07f837880fb2e8455f837115f5011604e804480af148418340318a4202b2012c7610e7d00768218013802601f467680251d1603746a24013802637cc01884e5003a3b8c02b8e5909d23b849308edf00fa209c02ad2cb07ee0332018c0310f82215c00e8ee3004a3a2c02b8e59027611d476f843b0ad2145a018c0131be6038400e8ee300ae39640128e8b0062025c02a80791152362476e8d7b06c603d471a8e751d864a147a1929d06ce49f203ec0571cb2004c6f980251d161ee403e8d8907c101f63dc80971dba015c72c805506c63b0c03e801d1dc6004c6f98d2109d23b8424c918d05ca0ba410e4055804a3a2c02b8e59002637cc02a83e080fb1f2c0128e8b002637cc6e180db00fa06f454a407d804a3a2c02b8d991cb100760128e8b00ae39640098df3006226e40ac815f1c6a3b5c07b80971dba35ec00e87bf0f721edc40787ad0f920dd403e943f1d563b642bf8dc2812f004c0e38df280af165c009c01301ba39d2009c0251d16004c0a18e59004a3a2c09d80d7030200940a18e591d1604ec06b81d100ae050c72c80fb012a05ac1348c0b030a0cbc0128e8b027602e41ef80c501ae01243e487cb0f9a1f3c3d087b71e6e202c05f8d8900aa19c437784b70642078437786711dae20141a7809700763aaa0f0c0251d1604ec16180311a3e346c56e8ec31f0208b489987ef03c23aac4a88d6703fe1b441bd4185804a3a2c0a18e59003204ec06b8181006203140128e8b0172050c72c801920da3b5c02b81850ce203ec1ef809501ae302c0b5845704d2006416180251d1600c468f8d1b04462b747618f810faa44cc3f68eab1e1a0e144dd863b051e0ed419982b9146d06160128e8b0286396400c813b05cd06063e293028287071405c4137868e073205cc025018a058c05c81c900ae3b741668ec3058600c48fd8561045a4f5c67a40c582c6009474580d71c6a202406280c78f5a1f2c68740c59c6a00948b98e8a812f139423e821b043e3ed43c08433082e0fdc2148ee080af00947458013004a3a2c49387a10f92015c72c813b2321015e02b80251d16249c3d087c901ae025c76b81470026074204bc0fd004a3a2c9e184f710763b8a02bc0251d16249c3d087c902c6035c02b408b86c2015202bce351012343a02ac13b220d00960d68e59034e06c40d98e751be63b7407d80251d860bac166836300aa1e943dd87df126e48744948ed71c6a3aac1a784fe80ab06b472c81b1034e39d40d98edd0116009476180551dc605746f982cd05d6139404a803100ae497449080c501a6370c23e833b1dc2113c259860b083a4afc75688fe80ab0d8c6f982cd09ca04fc27481271dc21efc3de87e30f4e497403282290b4e22f2012c08b09ca06b472c81b3036200c402a8097018e00cc0128c4908623b842748ee302ba113c078808c818f025c1618055011613940d68e59034e39d407d81b31dba06c46f9803100ae348409b81431dc6057429692bf2056370c49087a50f5e1eec49b8ed70e263ddc1c080c7065e0c5467e81cd0e8238d20a1c08b035a39642748ee100ae00c40d981b1012e01747bb92b70d4e13e209bc08b035a39642278ee309d2110c7704097806208b40d381b327ae06cc76e803104663f5467a408b834e39d404b808b1dc5025e0d68e5903663b740d88df30062057422780f11a76))))) (q (q (q (ReplayFast.packedGroup 6 0x85e01b824e83a30fec246847303a1000611d800083a34adc2db81eb090e075209ec5870b0604f2026c03b1a1a01046618083010e08dc0268d470a3a33cc00081c1886e053e2ca8d3c827b089416382c91a6a0704628404d846e037c02d85870b0210fc0008cf304a209346918cdd027a220c41a8f370f9a07fc08981d08003037c02d8217009a161c2c182c9044a1f6c3ef87850f4a000405e406b812a1df2020c449134603c40d18ca9046e053c01d8d0d0b0e160c0d581a91a6a314406c82cb24ba1e943ef8835044a33cc128844d1a4604f46a3403b8b0e160c22480f30082348c0358cc3029e268c1068d61046e351c679803b1a8604f444087db044e0d740d58d348077053c60c803b026a4a840e5c27b1a9901ae0208d2300d647ec63881930396350c1bc81b9046e09546548cdd24f2449c09f41cb80d647ec63881930ad227942b98d4c80d7010469184490076350c2b4806a807703cc0a98379041a358411b82551a8e33cc01d8cdc8083096c020406b89ca01ac0e5843f1a8e04c410641cb80b6145a035c50f09ca306442a8865027a351c10686a300d610dc69e83fb091a4a2c276406b8432072c03580db049f11d4616421981e611240c98c71029a0cec1068d2309b2351c6a1813d09ae4c32035cd431986016c428403b8076160c2c0806100d60e6441c4217838631420a2c4d918e1010622480f3008104fe2c38581066e07fa09ec5830b021c04125843f0bc501ae27d8d3d009e016c0308439259101a606f8d0d00c7093c17340618b0a160c27284fb1a7a10e4211405b80b6330c09d8c8f028231c407e81491a8601ac2c285830b0247ec46984e509b234f495c8d3880b701ac03485850b02016c0d18c8f027204f46388d2304321f64410830c80b7016c691813d035a323a02dcca900c2016c2c38585027e31c40a2813901f2350c6478063042e22043be809503523142031c139191e03e4031806100b601a42c385850b020cbc0d581a91a6a314404a877f0f061e8c3eb925d24fe07fc1618cf32266337210bd12d1a8e01ac03485830b020b042f1413f80d630642c28583065220cc09f8c8f23f6109c2728345084609b469e413f80d601a42c28581027e350c1b182170fb22084203829086c74a446a6432980d601a42c285811e6e209c10b8427191e0c3609f84071a860a4626c8d38842f161c2c0832f069e085a10cc5870b02402c448832f042f07fc66e41f9a22a0eac8d741f59b8227aa0f9c5c91fbe11120e4c54913c5040e081904c8303198c2ef85151466225c44a8875070a1abc3814143882a1432099c9af13a1048e3c38818823b176c0fc8598818b0eb409940a78cc2029a029c0c502860d9402981230abe0f340c086bd0d7e4c9439884f5072a136c23581f304fa09fc1ce8035023a07d497f81c883eb12b40ef41f38c963f4c398846d0881060621384fd22b9048e99281f3093a1d1c2b240538c961cc402981cd06520c341cd821706ca07cc99283cd0bb23f4c0c084dd024607d404083fd01a106063a381cd06520c3410b85650a46366c1fe830480a71cc499284c106c606040294217898e0cac0e641f5884e08640e441f3879a00647e0876113e1050e1dc80c5817e0314066cc3b003103160a18f17019a03120a1c3f113e103361e68019019a27c499f868321c21cf416840cd83e60f3400c89a704ca19941e78dc1062219041da838d052227c410b8143136226fc4f188d511b2277c4f6831d019a1cb422b86d30dc640746848e71123a18743cb81f501260eba0a1c0310285085e1c18a2d042e4c9c25942918032158c4f841f3879a00641e789a0817f30ec00c9115079e268461d8019017e07cc1f68363267e0c6c9eb83cf076a26fc37489b10cc21d241b489e7082636420f9c0bf079e30ec00c89a7062237044d089b1137e190433083b500263eb446687e91112182414881f313cd02fe61d80be86630dac0448330876716d49dc41f7896e12d2059c0b303ed0ebe25e84bf0f8d0e061b3862686f74254430437982a60b9a077c6f501de0c5a1bac32107210dc603b826081df130481680ef10f1014602884d282670144099407f80a201fa1b5c05110350d9e0288c74853b014414e402780a2009a0edc05103b5043e028810e86c70144791435f80a2134219dc05127a50cce0288ab086630144348431580a22faa101c05104050c36028830c861701446b8430780a22b8a182c05111350bce02883ba85d3014419842d180a20b42173c05112710b9602888de859f014431542b980a21faa15ac05119590a3e02885fa851b01444da426980a20c12131c051135108ce02884a484530144257422380a2267a10fc0510929087602892c2841b01444cb41f780a2263a0c0c051130904be02889808237014423140cf80a225ea05cc051099502960288976811b01444b5407780a2259a03ac051062900d6028803480e30144046402180a200843b387570ea60b7c2b0828700e2069c791407180a200843b28767003619343ab875305be133c2b087610cea1ccc4c284c51e46131c17081d502c60bfc01a845513f201d4052807713c6277c37091e910ba211c43a8659221a01c420a911f0b923d8442f80b8814b144c03bca090a7a28ba03ac9f700e714f44fe4071944a14f45024021804219d424e84a900e20e743ac82f705be) (ReplayFast.packedGroup 6 0x37242b58e9100c6159c00b8e5f027601ac0de91051cf101e62788ef080d7005c72f8e91027637e40e987cb19da4b5a00ace910ace005c72f813b0ada3bd403584751de247fc21d8015083101ae2b68ef5002e397c27284e91de6122c2218fdb085101a677a856913c9019e06d80671b91018e24d8d5101be036c06b8ed91b9237e48c6846f08ee0a7a00bc1ad1d2201e400b85691de9005e0e181b91cf23a440358df9012a018c7218141002e0714777857d00fe3b6200bc1b91cf237e40a9806b002e01a203cc1b91cf2018c72180f91d2201e4035926280c7022c8fd4017812a3a447748147002e15f41668ed900c63b2a02dcee90486016c75b408b89ee3bd42838ef31d2201e403585691dea10dc748814909ca214203cc0d7038637e2035ce9103721ab2034c1c51ddd019e6a880df01ae3b646fc927d0cb611bc14d82d7053e463202dcee91aa208f4123824b1d963b6402d8ef680cb30fc57f4061869e41b2013c027059e0bf4285405ba6260a9c193811f06a9010677b8b5d03ca094c6a880f5020e397c02d84c7039a317c89692b70b4e3bd40208ef280b735445ae84c704ed013e39b873107b21462024c15f062a14b201dc52b062a34b4038403788a2127c038400b8ca6104c8f88fdf08b611ec24e80ed1e721144a3f802b0c0e14ac9a0812109c50006024804f00c231c40328cc300b600ec62880371a7a0004647804b1a4a35340de869f0d4a32a46a38d0d087209240054065807606c4628405b8076124c628403b8b0a161c0008c8f00c231c407b8067009601a461680910efe1ee43d1877d006e34f402d803b11524874490841705861bb411b821b19e608b4899802b19ba01941218d0d00fe348a01dc001191e018463880f700ce012c0348c2d0122035401d4037806e4bec69c4061806e34e426c80499a8601840008c8f00b601a46168049198615a406d81970252074a024c069185a012403080670002323c02585870b0a03ec049877f0f7201e2034c03708ea34e2030c4e5006e34e40008061191d019e01b82171a71018627484f11a79013e2b78d4c8093069c654403b8b0e16147f240378b0a160401b803b1a8610ec2034041a4f645c4027403b806e16142c08407089e0124661815d01e201c411b804118e210f421a803b1a8e34f43ee83671e8e3cdc691813f19b901260008c8f008231c407b80370b0a1604024856724ca019c2034049808231c40c9844f0002323c0248d2302be33ac38c8d4c809301046388193006e000464785850b02101c9288ae119d210f469e836109ca351c7b18cf2808300dc2c285810082351c21e8406808300dc2c28581080e114c0ac85870b0201b403384351a7a08346868041198600ec07887dd00e23d1c79b8cdd03fe07f4197828305120bb4616404188a6016c0208c5101ce123c03087db0f92075c6a68567057d01060ac820d1a1a114c0008c8f00820ad46258d23015633ca020c5870b0603b4616804119e60b242818224808316dc02084a30c921c546a64041a62a00cc95b4037905a209441387e30f421f2c01b8cc3008210cc0368067087610f421a8d431a8e34f40248d0d023231c403080e701da3144616892125520b0c164847d085633ca030c001191e161c2c18159056a312c6918f7d19e50126020843d1a8e10ec6a18037198620843da8001191e016c106815900d631c2020c037198620943db882d0fae000464780411a8601846388159011e034c06f8069009234346798ca900fe022c691408f80c231c401e88210082350c0008c8f0096016c037808f1a1a091c11d82490482348c6798d4719ba1c6c4ac834f1099023e0008c8f0096016c410803d00de08dc0208d4300c231c40ac82e680c300dc66188210f6a00040308c8e80d7064c89c40659832091c11d82490482348c6798d4719ba44b40f28b5d068601d40e6406181ee064c651404f89d23692024c5870b02019406f80db1a1a30b497288f1050607f466e4041807a20944108037198601046548403009230b404c850f18ce136c03a928304fa0682024c0371986209c3e5805b0091013628b81d309ca010a024c0db0ad2065c0e940418f6e0004647804b00b6161c2c28d8901f61394274877d1a7a023c04a809318a230b424c80e101a2071c69a812719e60b6c7b18d0d1a8e037c124806e807700046478583087610f421a8d431a8e34f40ae80f10a3a0d9c7a38cf31a4608e466e4037807a20940008c8f0096161c2c281a7036232a462880fb00d500060d680011a7200f42c38585198600dc63881c303723144654804901ae025407c817b0efa331201bc0011a7216142c1858123f6139427b85071a8634f421d92b8800300ec68684490002350c01b8cc31346068c11b8ca9035606a469a8c510596036404a80bd0f4a208c3e987df027a33cc128824d04a6348c66e8d47027e01848fd8c70806f00046a181530892306401b8567008204d40e58ce68083000427b8d42806f00046a181450076343406f819300b6074c3e587ad22e606e46544001889201340008039006e31c4616814d01da01c2000c0011a8e10fc01d8d0d04920104661804f029d00060208cc30076343460c81c1000233cc0e88d3d042e013c12382411a4633740a88b5d06da0422027c04f01be016c2c285831f6a1e143e78831084613948fd811918e1)) (q (ReplayFast.packedGroup 6 0x1540c682bc809b0c8c1a983ed022a029c85183f1017a03f402680ab8762460c084404d802600449a581a5134226fc14587e7009a37140558dbc821302f41918353022a189c2e4942d156a27c44df8c6b13d103f639b81b7029a03f409a83b1230609b431b827f0c4e1674183404f802221b420f832306a64d3c08a89a70212013c7b390b723e609fc08781b500ea073414984670c4d045607991d0821f0044436841f06460d4c8998041137d0426008886d083e4d3c05e410787b2004207cc13313e103de0c789f081eb1bc410140e7972e039c07a857716a503d64f2857718560062073cb97173215dc5a98e33233e2e0a06dc7230de62ba206cc0d90316061c6ca40d99c2a06746d440c184b20872055c0ab059236740ca89a6814f4d3c899405f839a1354391402f82b23d540178c6909bd01262a585670182140448f403f93e213344d3403d8ee2004201dcfdf0826194c23d845122c900e67d380bc805326844f18f1508be130c2ad805f039200a47e080390aaa4b740bb83d9040500e69778f1509b200a47e0840f0816156c070845f0e6a15546fe817702ea06f41318471095a00e474c81ed03d608d417b86730dfa00ec38989b107b633d401e4039934e00e4024829904ea0a4a014c9e525de103c205855b1e2a117c26185590aaa37f496e81bd04c641f423889a70052193422f873508b211d434f81eb03de12ac9ef870b0df900a6326845f0e6a0e4c22089d903d6079c014803f014e15a41668ebe8053341c2b48028814f00fc2b48ded1be1017e4f1854913c6156c0708f1502c627ac06c911500be00443b8919f014e287c4ea808f1391029e3208735014e0cb406d89c30cc2039c06a89cc814f190418d80a71462277436a878a814f0c6c07389bd04ce0e5c7e7855511a2029a073c6610dd24f8406a89da80bf467c02f40e189861cd42e186530a6903664f589e3233e03644f140df865a0d1c43c40db9462287c4e789dd0daa0c843c540d9876a156c06189f081ab191472d4017876a445400b40d38806116c340846108f50346a018f8f05a5002e22d8fdf1e160f9c107867d0015032e378871c803b0c4400e40c785aa0c42061c9bf27c2274205ec31103ea004a01cc3db0071024e3978f1c8123159c723408f87c6309a031c39d00c5005e00b83be808b0bfc022408b89aa12e203cc45d23690096325802480df153c2bb406d84ba0a3c18c406b84e20b12034c72f0961019e1f6846880c70ea4087405b89920aca02ac34908c101362bd8df6809714a42958070808f40b48fd4041860213ba01ec295186900e64778010805b37340cd8e44802f005c1e083bd14c5005e52283c916bd0056209865323e208ca008c011002a019c7484015802235440d88df901aa03646e48ed90aea005c00a8bd9008d005e34b801588de0ab2008c0171cbe005472180f7027200440168e90802301342b3801100723bcc221803d1dea005c72f80151c8603dc09c804b1aa203c427c864d00821394288907d085222f424b8ef107ee19cc1408ce3080a0754038882102b61ed47748117048e092c197901b1db23bdc14b820e8083005c72f80151c8633a40d38040807300f477a80171cbe005472180f70272012c21b84e90072018c078805b1de2015408983d080ab005c72f80151c8603dc09c91808023015400b803d1dea397c2458ef309d211f46fc80151c86004401e8ef5086e122c779405b8892016a02ac05500d23bca02dc23700b6056c0384069807a3bd400b8e5f09d206c4031c0151c86005c72f83d519d1015600a8e43002e397c0318ce900c600f477a80171cbe005472180f7027213949308ef1022a1ec4415805480c706f4020404d809a01a403184e5009a15d40214063809a00f477a80171cbe005472180f7083200f477a801508763bc423a819e809b013400b8e5f002a33a4721404d807a3bd400b8e5f002a390c07b8139009613942748ef3022a1ec4026925f00f1013600b8e5f002a390c07b8139022a1ed442b803d1dea01b428d804d1d222b8437f823706e6429c774404d802e397c00a83771c8500f600b8e5f002a390c07b803d0ace0134748806324c60134034c01507a901362b8803c805b0f540164039807248dc7da80190f624b02020c015067100f600a804117ae00f2020d30107a900f600a8e431d22019c00b8e5f01ee04e4016c0c7022900564fd80151d22019c01680171cbe04ec076803d1de2010477a815909e6147c0388ef3046e23ca01ec4750059005601680151dea056426c8ef101da00f421e84351dee23e4779403d802a3bd40ac802d1d2203b42278071046e1364778803d00ce005c72f813b009601bc41092d1080a3bcc1fb911c802b3a442b48015050d01067488067005a100c0208ed901d601340348ee902ae0ae477b8245047e3adc1f58eca80d300b40758d510496090c11e8ef71d6e3b2c15281e505ba0e2c74c40419d22037c026824700823ba2026c0151d2215a400b8e5f1d2204ec025925f10a61f3c21d804c80830924120823b1d6e3b2c1a78041209900b674880150ad601a43a1801509b23bc40358e91089e37242b580171cbe022c73c80fb0126032c3ce87990f7620a43e18d8925a205b42728ef30a5e14f42458bf3005a02b4515408b9d22036c00b8e5f027606f40618df880d715ac4f28015802a) (q (ReplayFast.packedGroup 6 0x2904320816b14660be42e48a7109863c5401d817502e2013c4174065819e44541da845f013a1b9c44788c91e1a2334444809f0ab2029c39884c31e2a00ec0b1808f01ce099c320839721620c6c03281cd0de62bf2073d115076a027478a8163011e02fc1718a3a819f029c04f809d0e8e4fe204fc5d9013e192c3a280c5071a386c04e40c5814e003205fc00b0045027e053800b017e1764559864b05c6027c3a240bf83c2008a04ec09d0ab627c205cc34108fd027600c8559014e1cc432b85551f8244546a582e3076a156c5b88b811682296413384c31e2a038404f816302ea05c45d28769160a19145d98885013a205c43f8889282e05ac3448bad181e1724027c6f30cfe4dec027813707fd0296615817c813f14bc006802880fb27d4513841d13fd01a6225835480a71de4009403989d62e3a012c00b079a008a005c02500d2044c005852f007242740144039801644547e08769022627ac01c93f100a5002e00580a7022600e44f889e31f821da44f58661065e1cc405f911513a20f4c0528053063e027c29889a7137e0bf42e089df0aca210c0a184808017044c05389e31f821da44f5803913e20cbc3988163222a0ed4029909d0746268419689e10aca1c1430981cf0016186c3f281f5206a279a029c3b513e2274404789be807300e4012832f00a61d7c1354069865e014e00c89ec80730094197801907e227b43788ea10ebe155c01c4025865e029c3698019018a0094034857713d627442ad856313c6277c22b805302c644541d1833d13c21b8428991e920a603ca034d3a301890096062832f00321b4c37f80a7063e03d41418267076e158c067806901ce277c4f086e10a2600944f486f7194214ec1ef855b072202e440a84b7108e21d4451908b00fa1c22012c0a70dfe01a407380c5063e1cbc19780190da603f401289e280d30cbc00c80a713ca0cbc00c80c50ac6033c078806913c21b4c4ef851320ca27a2034c0f501e2190406780c50506158c1db8267063e1cbc369832f014e169c33d86f70ab601a45ba893d127e2d845b9866308ae04740c08b7710021724519889511263c341c2883d072e16142c3848102d2059c9e6842280d3029c06280f10ab60cbc00c89e500d20cbc05c40698a261b8406286f70cf603d432082830ac60c7c39786d3065e12dc03488030c2e1844082910d082a447c2e48f61243e22ca082c849108a210445587030b9216fc400841509022d9a034c4b70a261b8418f872f0da62274425910d082a447c2e4806881fb12dc370858320ee196207ac32f0032029c4f280cf065e031400c89a113c203d49d189ea81eb144c370831f071a0cbc00c86d301ea277c21680f313ce029445687fb05c903d62b180c4819f1584062c0f50dba031419780190da61bfc05389e5122605844df805302de033c398940327763eb47e289df13d6269c4f485a10c9609e4115811a81eb0cbc2c840c58aaa0cbc00c86ff02fa03141978019014e278428986ff13e21b4c0bb855924d6313c4ef86250ef219b448989bf03ba2bc409640c5865e006406240f3a3a61c0c8db89e681e3044c4f540cf91961ff443a87070a1e144c7dd83b513c242a44df811126b1031605389e4817300644f140a78ae63f02052c3b5228e18b204ec6630cc22dc2044c7310659007e00f8772810f21b40834085864a4ccc102835304a24cd2040c019122501fe1a590ad03e100ae957802b215e0272031c3410399013e2f78089010a19fc3b7829d084a08ac01a4037806e00ea022c6850089013600f8fd4805f0c8c39b832c801f0c8c0d0804f009a0084017800f0102018c1c080fc809f0134010802f00fe003c1918f670102013c031c4a90405013e3138451070221641a98c0d04b2076a026c021019d00be191833d064606842a58063260a18bc39b8273009a1184191806300fe4bac3ba80810c4e00bc1c4856b009d020619180f3014e2852026c55504e601fc1d480810952014c3ba804c810301fc03191b10c5e0e2412f83a918763e22031c07f0646021c04080cf01e218dc13f827d014a02e437d8131018a4cd450a8627025603f40ab80f500c503f6139804c818b0c8c05286fb04fe09f405c827904e618dc03f80c5020a0d4c08a80fc820b1bec31b8081010e44049ad80fd8c4e04ac07ac505080103c619181a0819f01fc34d8573291501fe03f837f0242428a01fc03f137d01fe03f837d2146003c2fe940d0e4a1d9425480ce80ff0c8c39b832d00fd033e606820280ff08a419180cf00e21124250859f015604bc9a781a10c320c3c13e807f183d033e00783230e6e03c425180ab025e03d40e640ab8aca0414750407f86461cdc244844b0c4e068202ac63704fe09f4183402f84be042a007c3230e6e015484a8f67216e031431b827f02ee01fc0ac805909b2003c19f80ab0e1e167c38586270e2600ba055c44f0ada14b203fc0551ece18bc8f99095089e0c8c1aa835902be01fc12b8229042202ac29684f5019d02ae38c92a680ab06fc2b6844f06461cdc9ab83b1230618bc31b827f00aa056426a811f09b20c1c19f914111790156227835506b2015403f8257042243ec90592a6814f096c5fd405586aa0d6412b83152569013619183ed07e201544d3804d037602aa02ac323002201541d8934b034a329202ac32306a61cdc008862f0752) (ReplayFast.packedGroup 6 0x158409580ad0de21d74340858b1faa021c05f853d151902fe8448d33112e3e0c29e8188810f02fc04380c308ae4224189412b8de2162c7508a8480a70ed485b805280ab01547b3406184ae0182059c47f08a63c1a049c5670a8a1aca01dc0df05be00ea048c5411341000600089e08053196c84780b30069000609689d1014e27c400089a7005231bc4d040298052278c00089a713a204b44f884c31e26058c45b89be805300044d389d1014e04b44f886e7180e232478688e51362233478889e70b02190c29e86df13ca126c4ef4001825a27c405389d10052278c25b809113d64ee446588c90f0e4b8c4d880011e22279c2c086d5012626fa000c12d012200a44f189f113d64ee446487871e1a233433080a713a2011406f89a100024fdc2234091812212a44f24091812200a60968029060604aa014c12d02621cd4075802900461a142328260826312a42a3802993d604b429789f1014e27444ef904711921e1c97189b10052411c466887f280e27a45019417026104ce04889e4825f04bc0374131a6ca279a097c55b012104b62a78128825727c402289d1137e4c844d0412993ca029c2ad89ca824f104c0f482e909b50496343801f0021033e193832504460fec18240c5831a0664735409f819e031441f809e823b425400c40258ace156c012411b8076041400841198e46017438e41178aba425208ac6230c6a0aec06f411393ca14f4014411186d645a439040738ab6155410140638a6e018a02ec05d0e321c3410a834515bd00f604480b7018e1ad4039400b801600f2026c00b009902460058090821f002c09240dd80160372080c00b0201042e005820a8213002c787410780160e1a082c00b083d040e005857881fb002c5ce40f98016320a07ac00b284503ce005897481e3002c3ba401f8016007a075c00b0eed039e0058ba281bf002c1ec40d38016295a067c00b1655031e0058b02818b002c58d40c380162a6205fc00b154d02de0058a88814f002c4f740a580162eaa04fc00b1611025e0058b3e811f002c550408980162dba043c00b152501ce0058b7e80db002c5dc406580162ec202ec7350e1a1c640818ade80a7002c2c7841f21d62742027c00b016e0aa404d8d92808b002c436403b80160f7201cc00b17190096005887100e62f12011c00b010d00760058b3107822dfa00bc00b0eee0072005c0bf1e9e029c01c802517b2360c2af80a700160a1c00b853f009d005e011800b0076005c0228065050a4c845264045814e002c29f82868047029c01c802517b2360c2b18287002e008c5c74039813e081c047800b007601149a5853f00a6005c0df80391b1d014e02280530cae025a029c017017e027c05387310c3e1d141a38053065a1592029c55f002e029c2488564808b4454053800b001a017401d80a7004a014c30083110016005c39882071f82180c39e91f501d6221c022806d0b1a159202ec05d040e031202ec053014e002c00680bf068e02248fd8fc10e7a00ec01280a70622005c3988565189a116c0634053817e0094005803b002e029c398805d0026029402991150d6e383c1a680d301da11842488565057e5032052c05d0026002c05280c302fd03362b080ac818700ec398875508c1029605380a50015017602e800b004a005c0538b890a7e2e5203dc3d71481017600580cf00f600ec0128017078e2ccc005803b002e0a14526927d1f8201743af80de80bb3f04012800b014e01743bc40a58ebe003202ec3f300ba00343a2407b81ce01ec012800b0076005c0528e25019a2952052c00b014a059406680a70076008c52740a5814a002ca1d83b50076005c52680c301bf037c5c740e7814e005c59980231669030e05f834d01860316062800a81a71cc4385841a80f7002c01d8017011e4ff4069875f0016029c03d40d38016009401d801701a62ccc5c78b89050a037e9f08af681a7002c067c53f011f0094005803b002e029c2bb8a4f166a2e545c18b9b077a05940478af8819b02fc005943b1bbe0d4463040c3814e0eac50640a59bbe002a04bc0170e62025a012c0250dfe027e00580a7001a445204ec6f50a420cc2012c5d9014e2e5c00b8b8b004714fc005c00b013a27842b089f08017002c0118747013a029c4f089b10982271401280a480471a1c3a3809d014e1cc44f0800b00463f043bc80df2229014e0538052813b027c00589b1013a44541e680f8813f3f04053800b1362279401d87310ec21d7c4f589ed0dc2144c32b81f913ce3fbc2fc80d313bd027604e800b1362027c97689d0813f027c9d1838d1f821da40be409f813a027c01d89a1001626c4133826513a232bc4d383cd2095027e05389eb0076268400589b113ca26fc88a83b5079a2744061837513e2205443a8fc103f21d7c4f383c513d9027601d809d001626c44d08657222a352c1da89d1264226fa04ec9f10eae3f02032c0171665013e00b8af680770b8c05f40258e62121200bc555004a005c4f04025813a009400b80190aaa195c88a82e31a960ed41e18a4a804b005c04f855516f5005e04e803b00ca013c04f8025002e19b452a8b3b27922bfa032c06505c60062032c09f004a27aa027c025013e27ac0bb80cc8077009404f855916d50096067911508be019404e86e7111e233444484e5013e15640538731001600940118b2f05c6)))) (q (q (ReplayFast.packedGroup 6 0x112018c02915be00c40294029805200fc04d805381d60f5201fc05b004a00a4029803e80b70094014805300321afc35e806907a9014e39980eb19aa06446404029834e00a2015c007216e0112014c019036642dc43c8025008a0ce40378faf09ba0d5426284c712fe00a2012c02b0102026c39986f1002e156c01f81a7036606c41b7802525be02d43aa916100b61174185402b8102026c00b86f10e66156c2b080ad007e2f6442781a706de03a48b0835b06d61d54015403f8b5202bc48b40159c5e15840214001814e0234089805300fa00043a38015011e15640a880bf007d023e2e3808d802a056203ec07d0aaa278a03ec53d0a962792029c12f13e100560488001013627c40488001011e00541f680bd0c3202440008015137e27841ef83ed134e270c87288c90f0e029c4d886d7063a20641da835f13c601e40fb807d13d1005605380910002026c4f089f10cc21b9c00a9095136202343a481771192014c091408d8122000400a909513621b5c02789e1013627c4373888b00f20ed40298525012a05cc046401581222784000809b13e2023c05e811b26760c8c9be83b52736058c4f186131172005204ac0910002023c84c904b0179005640c9015002a26c2048c0910a9601e2048c0910aa21cd404789df01c2279c07780d113d902462a989f0811f024404d80010aa6023c048c9f1018602a40008095269e18640538dc10121025600f80eb0186000405483b50796268429291af0129030e2a580ea80fb27843738017020a09cc03e86610e560ed439b89b113c61d2429284b7119623247d0865b024e3d6c4f389df103e115c18d90d68153005c04d857301d502564e18661014e03544f34015802a279a049c2af2695021e00f856a810303ac008407d802e013c00f811a80df02b4075406781be0d52027c6190032013c2b38619071a02041c1806700de01f407b837b037e06cc0e281c71cee3a3472e8df701f6084c04a80d71f7101f6027861901020e0c033806f0a9a152c4d883ed071e0564049807d0cfe1cdc32d808706e20b442414093809e1864040838300ce01bc2a681590a9626c4049807d8c2a3bb403e89ed0da607cc8874093871e0fb48c4867f05e501be027809300cf159c037404f809e158c39b804f00ce0bf44d34067809e11f430c838d058602041c180f101ee0dec0df81b3038a071c73b8e8d1cba37dc07d80d7012a2f34881404f809e04a4078404f8c320e0c04082830136030c74681a7036606c442790eb1dd637dc07b82c300ce02a40278dc48187026c30c89df13ca26c44df89ed0a66500c46588750ad2223205fc11f05dd024e2b980f080e318d4038407b8d721c82025c6f100621c82024ccb50186032419a4017803200042aa854b0265001e0258007002e024c1fa807b0092159c048854b0d65024631f89f1137e1ba40d740498122007c19180490e6e159c17c832d0d662682048c049017e004c17c80d30a8a02449c040d38ace1acc05e407b817e03ac0098cf700f6012417c8543134101ee05f807b0025024e1f6804b02ba0fb400385670a961acc4e84017800e005c1f68096802f012c00b856701261acc05340938a96005a003c04b071a0574003804b00da034c1338641000e0e341ef8661012600e42a6808908ae01143a54093871a024c2a2800081a7034c003c04b000d05760758022800f057433083df000e0e3401180eb0122235a0aec38d004603ac08089f08097026c3ab80228043008402540158d0e005200bc687002d027604e804a815702ac025400f801e012a005c68700150136343804c817b1a1c05e410f821e012a001c0030095006e00d804a82b74eac02541598952012a0a9c79f009505462d6804a829f0ccc025414da4ce012a0a4c4590095051e3439442828b4bbc0254143851e012a0a0c269009504fe24e804a827b0bd4025413b85c2012a09ccea1009504de100804a826b3f8c025401f8d0e007a075c68701d504c62f5804a825b0c24025412b8d42012a090c6790095047e339804a819f193c02540cb8bfa012a061c687096502fe3438310813f1a9402540498092466c05b4049934e02fc04f804914fd00860108018817f269c08089a70032027c007800d134d027e04d804b134e2a2c05b809f076629ea04fc9a7016e15542a08a7c8137467c047c54f00f1021e8f9909906560bca03cc107026501ce2a48072809f46b40274077898a01e203ac3df05f501c609b82b680cb14f4719404b809601942a089ea8097012c8cf8b888097012c00081d90a860192025c555171100de06784e0802b3c2c1048fdf04b2104c32980152332138c36184c700ea114c03b847b01da026c02580711b72149c7ad83a6802b3c2c1048fdf04b2047c0908077002a00da019c32306a5009601985610a9e00945ba403380661bc42ad8fd50ac21d7434082b1015a143c047806f010e162c75080bf16d610747678b89044214f404f40bfa77a42b438f408f9faa3a842b08183006700cc3788721010e15843ae86810b163f542a78733128a12ec05f808f00260b1c0c2408f8a161c72019c0870ac21bc43ae86810b163a847ea9271086210bc8af80330e4a08bc8a48292810f158409580ad0de2153c043858b0eba023c7ea8a9d0d022a3c06188c70cba18fc7c188970d11030e2e480ca817f401477d40878ab6) (ReplayFast.packedGroup 5 0x1bcc02f40098e6e0452003c07102b500160808005001a001c0d98005024a0044063800b0012026c00b8007000a007c9c5884f010a06b402682310081004600280090136150c00a400b807e00260048019000e069c0d98005001a42dc00581b11aae213c011808501ba03d416c86dd05d60a4c03a8a710b9e042a004c005000e069c0068d571ede055419c40078012001c0028011009e4d2a008c005001a00440398009000e20341ea8d570e661d4c0574011800e06fc002800d0012006400883d501fe13645008055101a155438b4011819a355a004c005001a00140434007800a001c00f80c50021001e0068005801200ac00c8007000a03ac36580131e064bcc26a847901b203041ab4013869a11e49ce80d88013001c7898106800f001400c8009000e1c4c083873500c5001e03c801d0e8e03ac0028007034e50ec0bb8559020602cc65a4009834e00743a380eb0032001405c8025050e001ca1d81b9037e06f49a591ad08ea03b404980bb00120f2c009811106ae33ec38883a10a8603ca012c00710f1007600e8561000a0074075806d0032015c0328b8e803b0074036801d0de2026c00280df0756058c2b18577004a022405b80f9102e14fc43f8889007200f408c80a50b9217a407e8a32803b150c0214007800a00741cf811d003a001c2a1853f004d001e0029281000e007404d80eb25e600ec37a8042804f05dc01c401d800e001494086ff002e0cbc1a880df0506007401380eb103a33d402387210e4a3bf47758ebb0de6052c9de80411d9a078c0fd4027800a037c94086f100961d5432d83e8803b001406f801d004b1a0c378873304de156c1f981bd08120aac178401d800a4a0400380eb0e4a01ec06f802708a206fc17e8048800f0014294802d23de0d4426c80df000e203405a8559028d001e670896d1c6100160148025000e001404d8157003a1bd43898202803b022c07284c1040500160128007002e0d1400280810de208540834005800e001402e8106800b06640228007004a005c1a28061005239f400286f10dea1bcc389871101ea47ec00e8e9b217a3a7472784e700620f044174031812e031c19080a5096a164c073400599aa01640029081020d001e08380310056020400380f501d600a42aa82870a8603cc6fe8e92806300ac0cc8080800f0064012802b01d6011c9a78033226600c40208619000d00c601580810032031c1e48a3b2826041a016c177020d00ae2ad810680533034012c0250032014c01580190062045c0298029004a2f64427805b03be3dbc10f80e30ab603ac07a81b3016200b202dc01906fe0d543658f1280a7069c018403f8136)) (q (ReplayFast.packedGroup 4 0x10c004820309b2051409e8006801304040068015000620342aa80050e6a037c29c813d0086001e2a1801d001a058c05b806d012e22dc0634003801a005407f8011002e0014001873502ea001c2aa800901be043c1a383512502033c005861500d60c12004c00d000614e400e81010aaa069c00a8005040613640a640078ab2000e0068011002a03fc0bc80a3000a0284003800302920c5c080801d027e1592003c015020230340088017000a1ae43618137013e00240038045198e065c618400986a2002200ac01d002a004400b8005029d0076008800d000a06fc09c40158022001400f8015003a11fc0959378803b005c00e8066802b00340de801f0026009401180150022001403a8027028603b46c74027803e004c0118075004a004400b937906ae0d5406f82af1b1d00960df800c8047004400b80050046032c126937906ad008e0088017000a2ba409880da803f00340d38011003e1484006800501be033c084801700460264081913d05421b1435f86cb064e088c0a0828d2052132408f842f00ed008e00f80df001a00140df81bd1b1e04d467a401f801a35bc00b83550d96003404c8036803b0d5c1518354802b004429580130022005c1bf800d03720432008c0110027069c0064011800a040400d400d82023c54083400b8262) (q (ReplayFast.packedGroup 2 0xe9408081770e6e0042003c003000a0404006817702de05cc39b802500120b7c0058007074a004609d80aa800f000c8f98006801700bc001400980060014010800d02ee1bd43858003001a004c0808203074a1cdc002813b0ac9001e2628034800700340d38015001a000c4068735003a040400285550a72) (ReplayFast.packedGroup 1 0x801900260014080801b000600340b98323000a001c00783a5073e0024028809d205a1484041815300fe048409693c68013000c002800d001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32161 : (runProg 6 (evenMask 217) (s32161,get4 s32161 0) p32161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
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
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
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
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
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
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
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
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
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
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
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
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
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
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h91 h96 h102 h104 h106 h110 h111 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32161 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3570,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z890,(R Z4876 u78 78),Z890,Z890⟩,⟨Z1706,Z5848,Z1706,Z1706⟩,⟨Z2714,(R Z7036 u64 64),Z2714,Z2714⟩⟩,⟨⟨(R u68 Z168 68),Z3793,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1070,(R (R Z5241 u32 32) u96 96),Z1070,Z1070⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z6168 u64 64),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u117 Z2846 117),Z7412,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4252,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1208 u32 32),(R (R (R Z5440 u32 32) u91 91) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u111 Z2228 111),Z6430,(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3072⟩,⟨⟨(R u46 Z656 46),Z4650,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5624 u32 32) u96 96),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6732,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3613,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z935,(R Z4894 u78 78),Z935,Z935⟩,⟨Z1788,Z5966,Z1788,Z1788⟩,⟨(R u117 Z2738 117),Z7080,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3837,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1110,Z5296,Z1110,Z1110⟩,⟨(R u104 Z2062 104),Z6238,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2903,Z7491,Z2903,Z2903⟩⟩,⟨⟨(R u106 Z482 106),(R Z4338 u91 91),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u57 Z1248 57),(R Z5490 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2271 106),(R Z6492 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R Z3101 u122 122)⟩,⟨⟨(R u46 Z672 46),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1478,(R (R Z5640 u32 32) u96 96),Z1478,Z1478⟩,⟨(R Z2608 u122 122),Z6767,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3382⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3684,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z5102 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1848 68),Z6030,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2757 53),Z7135,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z304,Z3877,Z304,Z304⟩,⟨Z1128,(R (R Z5347 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6306,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2939 121),Z7576,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4438 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1315,(R (R Z5520 u32 32) u96 96),Z1315,Z1315⟩,⟨(R u46 Z2358 46),Z6544,(R u46 Z2358 46),(R u46 Z2358 46)⟩,(R Z3206 u122 122)⟩,⟨⟨(R u79 Z748 79),(R (R Z4802 u78 78) u91 91),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1510,Z5746,Z1510,Z1510⟩,⟨Z2661,Z6820,Z2661,Z2661⟩,Z3430⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3739,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1018,Z5176,Z1018,Z1018⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z6100 u64 64),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u53 Z2808 53),(R Z7264 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4027 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1164,Z5405,Z1164,Z1164⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6366,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u57 Z3002 57),(R Z7672 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z595,(R (R Z4466 u32 32) u96 96),Z595,Z595⟩,⟨Z1349,(R (R Z5599 u32 32) u96 96),Z1349,Z1349⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6610,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,Z3292⟩,⟨⟨Z811,(R (R (R Z4829 u32 32) u78 78) u96 96),Z811,Z811⟩,⟨Z1564,Z5819,Z1564,Z1564⟩,⟨Z2689,Z6934,Z2689,Z2689⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3582,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z899,(R Z4880 u78 78),Z899,Z899⟩,⟨(R (R Z1738 u38 38) u42 42),Z5855,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2718,Z7046,Z2718,Z2718⟩⟩,⟨⟨(R u68 Z172 68),Z3799,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1088,(R (R Z5245 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u104 Z2007 104),Z6182,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2880 u40 40) u64 64),Z7425,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4264 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1218,(R Z5462 u91 91),Z1218,Z1218⟩,⟨(R u111 Z2234 111),Z6449,(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3076⟩,⟨⟨Z660,Z4668,Z660,Z660⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5628 u32 32) u96 96),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6736,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3635,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z942,(R Z4898 u78 78),Z942,Z942⟩,⟨Z1813,Z5982,Z1813,Z1813⟩,⟨(R u117 Z2742 117),(R Z7094 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z249,Z3854,Z249,Z249⟩,⟨Z1116,Z5310,Z1116,Z1116⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6253,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u57 Z2914 57),Z7510,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4362 u91 91),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u121 Z1279 121),(R Z5497 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2282 106),Z6502,(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u79 Z736 79),(R Z4777 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1487,(R (R Z5644 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2623,(R Z6778 u64 64),Z2623,Z2623⟩,Z3388⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3721,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z5116 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z6046,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u117 Z2780 117),Z7189,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u79 Z315 79),Z3882,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1135,Z5371,Z1135,Z1135⟩,⟨(R u121 Z2121 121),Z6314,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2943 121),(R Z7587 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4446 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1322,Z5556,Z1322,Z1322⟩,⟨(R u111 (R u79 Z2431 79) 111),Z6562,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u79 Z752 79),(R (R Z4807 u78 78) u91 91),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1520,Z5792,Z1520,Z1520⟩,⟨Z2666,(R Z6847 u64 64),Z2666,Z2666⟩,Z3469⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3759,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1038 53),Z5201,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1914 117),Z6114,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2818 53),Z7302,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4035 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1174,Z5410,Z1174,Z1174⟩,⟨Z2198,Z6394,Z2198,Z2198⟩,⟨(R u57 Z3012 57),(R Z7696 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z619,Z4552,Z619,Z619⟩,⟨Z1367,(R (R Z5603 u32 32) u96 96),Z1367,Z1367⟩,⟨(R u46 Z2467 46),Z6634,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3301⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1574 u15 15) u32 32),Z5824,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2694,(R Z6958 u64 64),Z2694,Z2694⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3589,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z913,(R Z4886 u78 78),Z913,Z913⟩,⟨(R u102 Z1750 102),Z5862,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u53 Z2726 53),Z7057,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3823,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1098,Z5263,Z1098,Z1098⟩,⟨(R u111 (R u104 Z2011 104) 111),Z6194,(R u111 (R u104 Z2011 104) 111),(R u111 (R u104 Z2011 104) 111)⟩,⟨(R u104 Z2891 104),(R Z7452 u64 64),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z440,Z4296,Z440,Z440⟩,⟨(R Z1230 u96 96),(R Z5476 u91 91),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2247,Z6458,Z2247,Z2247⟩,Z3087⟩,⟨⟨Z664,Z4686,Z664,Z664⟩,⟨Z1469,(R (R Z5632 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2560,Z6740,Z2560,Z2560⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z967 u91 91),(R Z4903 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1817,Z5992,Z1817,Z1817⟩,⟨(R u117 Z2747 117),Z7107,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z254 u38 38),Z3861,(R Z254 u38 38),(R Z254 u38 38)⟩,⟨Z1120,(R Z5325 u91 91),Z1120,Z1120⟩,⟨(R u104 Z2076 104),Z6266,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z2922 57),Z7520,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4371 u32 32) u96 96),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1290,(R (R Z5512 u32 32) u96 96),Z1290,Z1290⟩,⟨(R u46 Z2304 46),(R Z6530 u64 64),(R u46 Z2304 46),(R u46 Z2304 46)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1498,(R (R Z5648 u32 32) u96 96),Z1498,Z1498⟩,⟨Z2645,Z6784,Z2645,Z2645⟩,Z3417⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3727,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z5121 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z6061,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u117 Z2784 117),Z7202,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z330,Z3886,Z330,Z330⟩,⟨Z1155,Z5392,Z1155,Z1155⟩,⟨(R u121 Z2128 121),Z6342,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2948 57),(R Z7626 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4454 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1331,Z5564,Z1331,Z1331⟩,⟨(R u111 Z2438 111),(R Z6568 u64 64),(R u111 Z2438 111),(R u111 Z2438 111)⟩,(R Z3237 u47 47)⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R (R Z4813 u32 32) u78 78) u96 96),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1544,Z5798,Z1544,Z1544⟩,⟨Z2670,Z6887,Z2670,Z2670⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3775,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1056 117),(R (R Z5222 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 Z1957 102),Z6129,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u53 Z2822 53),Z7332,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z4134,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1179,(R Z5424 u91 91),Z1179,Z1179⟩,⟨Z2219,Z6406,Z2219,Z2219⟩,⟨(R u121 Z3026 121),(R Z7747 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u79 Z638 79),Z4624,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1398,(R (R Z5607 u32 32) u96 96),Z1398,Z1398⟩,⟨(R u111 Z2487 111),Z6682,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3311⟩,⟨⟨Z859,(R (R (R Z4837 u32 32) u78 78) u96 96),Z859,Z859⟩,⟨(R u79 Z1595 79),Z5837,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2701,Z6977,Z2701,Z2701⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R Z4890 u78 78),Z917,Z917⟩,⟨Z1771,Z5914,Z1771,Z1771⟩,⟨(R u53 Z2732 53),Z7071,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3829,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1104,Z5290,Z1104,Z1104⟩,⟨(R u111 Z2021 111),Z6226,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u104 Z2897 104),Z7472,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z466 u42 42),(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R Z1234 u96 96),(R Z5483 u91 91),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2266 u42 42),Z6486,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3097⟩,⟨⟨(R u46 Z668 46),Z4702,(R u46 Z668 46),(R u46 Z668 46)⟩,⟨Z1473,(R (R Z5636 u32 32) u96 96),Z1473,Z1473⟩,⟨Z2582,Z6751,Z2582,Z2582⟩,Z3372⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3649,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z973 4),Z5081,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1828 4),Z6010,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2752 117),Z7119,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z281,Z3873,Z281,Z281⟩,⟨Z1124,(R (R Z5343 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u57 Z2097 57),(R Z6292 u64 64),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2935 121),Z7534,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4426 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1305,(R (R Z5516 u32 32) u96 96),Z1305,Z1305⟩,⟨(R u111 Z2336 111),Z6537,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3158⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R Z4795 u78 78),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1506,(R (R Z5652 u32 32) u96 96),Z1506,Z1506⟩,⟨Z2657,Z6795,Z2657,Z2657⟩,Z3424⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3733,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1012 68),(R (R Z5126 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1887 53),Z6074,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2788 117),(R Z7237 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1160,Z5401,Z1160,Z1160⟩,⟨(R u106 Z2177 106),Z6354,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2955 57),(R Z7651 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4462 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1339 u122 122),Z5570,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6594,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,(R u111 Z3256 111)⟩,⟨⟨(R Z784 u32 32),(R Z4822 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5808,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2675,(R Z6900 u64 64),Z2675,Z2675⟩,Z3496⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3784,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1064 117),(R (R Z5236 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u102 Z1969 102),Z6142,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u117 Z2836 117),(R Z7361 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4202 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1186,(R (R (R Z5436 u32 32) u91 91) u96 96),Z1186,Z1186⟩,⟨Z2223,Z6414,Z2223,Z2223⟩,⟨(R u121 Z3037 121),(R Z7775 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4636,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1419 u32 32),(R (R Z5620 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u104 Z2497 104),Z6713,(R u104 Z2497 104),(R u104 Z2497 104)⟩,(R Z3315 u96 96)⟩,⟨⟨Z882,(R Z4869 u78 78),Z882,Z882⟩,⟨(R u1 Z1663 1),Z5842,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2707,(R Z7000 u64 64),Z2707,Z2707⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z892,(R Z4877 u78 78),Z892,Z892⟩,⟨Z1712,Z5849,Z1712,Z1712⟩,⟨Z2715,Z7038,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z169 68),Z3794,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1076,(R (R Z5242 u32 32) u96 96),Z1076,Z1076⟩,⟨(R (R Z2001 u40 40) u47 47),Z6170,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u117 Z2847 117),Z7416,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4256 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1209,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1209,Z1209⟩,⟨Z2230,Z6442,Z2230,Z2230⟩,(R Z3073 u64 64)⟩,⟨⟨Z657,Z4652,Z657,Z657⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z5625 u32 32) u96 96),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6733,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z938,(R Z4895 u78 78),Z938,Z938⟩,⟨Z1789,Z5970,Z1789,Z1789⟩,⟨(R u117 Z2739 117),(R Z7081 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3839,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1113,Z5297,Z1113,Z1113⟩,⟨(R u104 Z2066 104),Z6242,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u104 Z2904 104),Z7501,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4340 u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1268 121),(R Z5492 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2272 106),Z6493,(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R Z3102 u122 122)⟩,⟨⟨(R u79 Z732 79),(R Z4763 u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1479,(R (R Z5641 u32 32) u96 96),Z1479,Z1479⟩,⟨(R Z2610 u122 122),Z6768,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3384⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3686,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z984 4),Z5108,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z6034,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u53 Z2758 53),(R Z7136 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3879,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1129,(R (R Z5348 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6309,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2940 121),(R Z7577 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4440 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1316,Z5534,Z1316,Z1316⟩,⟨(R u46 Z2364 46),Z6549,(R u46 Z2364 46),(R u46 Z2364 46)⟩,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R (R Z4804 u78 78) u91 91),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1517,Z5751,Z1517,Z1517⟩,⟨Z2662,(R Z6828 u64 64),Z2662,Z2662⟩,Z3441⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3741,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1023,Z5188,Z1023,Z1023⟩,⟨(R u117 Z1909 117),Z6102,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2809 53),Z7295,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4028 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1165,Z5407,Z1165,Z1165⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6370,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨(R u57 Z3003 57),(R Z7681 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z599,(R (R Z4467 u32 32) u96 96),Z599,Z599⟩,⟨Z1358,(R (R Z5600 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6622,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,Z3293⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1566,Z5821,Z1566,Z1566⟩,⟨Z2690,Z6939,Z2690,Z2690⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3583,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z901,(R Z4883 u78 78),Z901,Z901⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5856,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u53 Z2721 53),Z7048,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3801,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1090,(R (R Z5246 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u111 (R u104 Z2008 104) 111),Z6186,(R u111 (R u104 Z2008 104) 111),(R u111 (R u104 Z2008 104) 111)⟩,⟨(R Z2881 u64 64),(R Z7433 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4282,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1221,(R Z5463 u91 91),Z1221,Z1221⟩,⟨Z2235,Z6450,Z2235,Z2235⟩,Z3084⟩,⟨⟨(R u46 Z661 46),Z4672,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R Z1446 u96 96),(R (R Z5629 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6737,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3637,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z956,(R Z4899 u78 78),Z956,Z956⟩,⟨Z1814,Z5986,Z1814,Z1814⟩,⟨(R u117 Z2743 117),Z7095,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z250 u38 38),Z3858,(R Z250 u38 38),(R Z250 u38 38)⟩,⟨Z1117,Z5312,Z1117,Z1117⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6254,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u57 Z2917 57),(R Z7511 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z517,(R Z4368 u91 91),Z517,Z517⟩,⟨(R u121 Z1280 121),(R Z5501 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2284 106),Z6506,(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u79 Z737 79),(R Z4778 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1495,(R (R Z5645 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2634,Z6781,Z2634,Z2634⟩,Z3412⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3722,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z5118 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1859 68),Z6050,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2781 117),Z7191,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u79 Z321 79),Z3883,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1137,Z5388,Z1137,Z1137⟩,⟨(R u121 Z2123 121),Z6318,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2944 121),(R Z7596 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4448 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1325,Z5559,Z1325,Z1325⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6564,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,(R Z3233 u64 64)⟩,⟨⟨Z758,(R (R Z4808 u78 78) u91 91),Z758,Z758⟩,⟨Z1531,Z5793,Z1531,Z1531⟩,⟨Z2667,Z6851,Z2667,Z2667⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3761,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1041 53),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1917 117),Z6118,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2819 53),(R Z7306 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4040 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1176,Z5411,Z1176,Z1176⟩,⟨(R Z2210 u47 47),(R Z6398 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3013 57),(R Z7704 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z620 u15 15),Z4590,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1394,(R (R Z5604 u32 32) u96 96),Z1394,Z1394⟩,⟨(R (R (R Z2479 u40 40) u47 47) u64 64),Z6646,(R (R (R Z2479 u40 40) u47 47) u64 64),(R (R (R Z2479 u40 40) u47 47) u64 64)⟩,Z3302⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1577 u15 15) u32 32),Z5826,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2697,Z6964,Z2697,Z2697⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z914,(R Z4887 u78 78),Z914,Z914⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5865,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u53 Z2728 53),Z7058,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3826,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1100,Z5266,Z1100,Z1100⟩,⟨(R u111 (R u104 Z2012 104) 111),Z6202,(R u111 (R u104 Z2012 104) 111),(R u111 (R u104 Z2012 104) 111)⟩,⟨(R u104 Z2893 104),(R Z7460 u64 64),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z461,Z4303,Z461,Z461⟩,⟨Z1231,(R Z5480 u91 91),Z1231,Z1231⟩,⟨Z2248,Z6462,Z2248,Z2248⟩,Z3088⟩,⟨⟨(R u46 Z665 46),Z4690,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1470,(R (R Z5633 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2575,Z6746,Z2575,Z2575⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3644,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z968 u91 91),(R (R Z5060 u32 32) u96 96),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1818,Z5994,Z1818,Z1818⟩,⟨(R u117 Z2748 117),Z7109,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u102 Z264 102),Z3862,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1121,(R (R Z5327 u32 32) u96 96),Z1121,Z1121⟩,⟨(R u104 Z2081 104),Z6274,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u57 Z2927 57),(R Z7521 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4372 u32 32) u96 96),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1299,(R (R Z5513 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2313,(R Z6532 u64 64),Z2313,Z2313⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R Z4792 u78 78),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1499,(R (R Z5649 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2646,Z6788,Z2646,Z2646⟩,Z3418⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3729,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z5122 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1864 68),Z6062,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 (R u102 Z2785 102) 117),Z7203,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨Z334,Z3963,Z334,Z334⟩,⟨Z1156,Z5395,Z1156,Z1156⟩,⟨(R u106 Z2164 106),(R Z6346 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2950 57),Z7638,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4456 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1336 u122 122),Z5565,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u111 Z2439 111),Z6570,(R u111 Z2439 111),(R u111 Z2439 111)⟩,(R u111 Z3243 111)⟩,⟨⟨(R Z780 u15 15),(R Z4819 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5800,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2671,Z6888,Z2671,Z2671⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3776,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1058 117),Z5227,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6130,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u117 Z2833 117),Z7333,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R (R Z4138 u32 32) u96 96),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1180,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1180,Z1180⟩,⟨(R u111 Z2220 111),Z6409,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z3027 121),(R Z7753 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u79 Z639 79),Z4626,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1403,(R (R Z5617 u32 32) u96 96),Z1403,Z1403⟩,⟨(R u111 (R u104 Z2488 104) 111),(R Z6688 u64 64),(R u111 (R u104 Z2488 104) 111),(R u111 (R u104 Z2488 104) 111)⟩,(R Z3312 u96 96)⟩,⟨⟨Z864,(R Z4852 u78 78),Z864,Z864⟩,⟨(R u79 Z1599 79),Z5838,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2703,(R Z6981 u64 64),Z2703,Z2703⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,(R Z4891 u78 78),Z922,Z922⟩,⟨Z1773,Z5954,Z1773,Z1773⟩,⟨(R u53 Z2735 53),Z7072,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3830,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1105,Z5292,Z1105,Z1105⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z6230 u64 64),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u104 Z2899 104),(R Z7482 u64 64),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z469,(R (R (R Z4320 u32 32) u91 91) u96 96),Z469,Z469⟩,⟨Z1235,(R Z5486 u91 91),Z1235,Z1235⟩,⟨(R Z2268 u42 42),(R Z6489 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3098⟩,⟨⟨Z669,Z4704,Z669,Z669⟩,⟨Z1474,(R (R Z5637 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2585,Z6753,Z2585,Z2585⟩,Z3373⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3651,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z976 4),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1833 4),Z6022,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2753,Z7121,Z2753,Z2753⟩⟩,⟨⟨Z291,Z3874,Z291,Z291⟩,⟨Z1125,(R (R Z5344 u32 32) u96 96),Z1125,Z1125⟩,⟨(R u57 Z2099 57),Z6294,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2936 121),(R Z7538 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4428 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1310,(R (R Z5517 u32 32) u96 96),Z1310,Z1310⟩,⟨(R Z2346 u110 110),Z6538,(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u79 Z745 79),(R Z4797 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1507,Z5734,Z1507,Z1507⟩,⟨Z2658,(R Z6805 u64 64),Z2658,Z2658⟩,Z3425⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3735,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1013 68),Z5157,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z6082,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u117 (R u102 Z2789 102) 117),Z7238,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1161,Z5402,Z1161,Z1161⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6358,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z2999,Z7655,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4463 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1340 u122 122),Z5571,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u111 (R u79 Z2443 79) 111),(R Z6598 u64 64),(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,(R u111 Z3257 111)⟩,⟨⟨(R u79 Z791 79),(R Z4824 u78 78),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1551 u78 78),Z5811,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2677,Z6903,Z2677,Z2677⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3786,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1065 117),(R (R Z5238 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6150,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u117 Z2843 117),Z7402,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4204 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1203 u32 32),(R (R (R Z5437 u32 32) u91 91) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2224,Z6416,Z2224,Z2224⟩,⟨(R u121 Z3039 121),(R Z7781 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z653,Z4642,Z653,Z653⟩,⟨(R Z1420 u32 32),(R (R Z5621 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u104 Z2498 104),Z6716,(R u104 Z2498 104),(R u104 Z2498 104)⟩,(R Z3316 u96 96)⟩,⟨⟨Z885,(R Z4871 u78 78),Z885,Z885⟩,⟨(R u65 Z1689 65),Z5843,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2709,(R Z7008 u64 64),Z2709,Z2709⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3577,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z895,(R Z4878 u78 78),Z895,Z895⟩,⟨(R (R Z1734 u38 38) u42 42),Z5852,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2716,Z7040,Z2716,Z2716⟩⟩,⟨⟨(R u68 Z170 68),Z3795,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1077,(R (R Z5243 u32 32) u96 96),Z1077,Z1077⟩,⟨(R (R Z2002 u40 40) u47 47),Z6174,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u117 Z2848 117),(R Z7422 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4261 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1211,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1211,Z1211⟩,⟨(R u111 Z2232 111),(R Z6446 u64 64),(R u111 Z2232 111),(R u111 Z2232 111)⟩,(R Z3074 u64 64)⟩,⟨⟨Z658,Z4654,Z658,Z658⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R Z5626 u32 32) u96 96),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6734,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3632,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,(R Z4896 u78 78),Z940,Z940⟩,⟨Z1794,Z5974,Z1794,Z1794⟩,⟨(R u117 Z2740 117),Z7083,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z225,Z3840,Z225,Z225⟩,⟨Z1114,Z5303,Z1114,Z1114⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6246,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u104 Z2905 104),Z7502,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z493,(R Z4342 u91 91),Z493,Z493⟩,⟨(R u121 Z1270 121),(R Z5493 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2280 106),Z6494,(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R Z3104 u122 122)⟩,⟨⟨(R u79 Z734 79),(R Z4764 u78 78),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1481,(R (R Z5642 u32 32) u96 96),Z1481,Z1481⟩,⟨(R Z2611 u122 122),Z6769,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3385⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3716,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z986 4),Z5111,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1853 68),Z6038,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2760 53),(R Z7144 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z307 u15 15),Z3880,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1132,(R (R Z5350 u32 32) u96 96),Z1132,Z1132⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6310,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2941 121),Z7578,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4442 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1317,Z5551,Z1317,Z1317⟩,⟨(R u111 Z2428 111),Z6550,(R u111 Z2428 111),(R u111 Z2428 111)⟩,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R (R Z4805 u78 78) u91 91),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1518,Z5789,Z1518,Z1518⟩,⟨Z2663,(R Z6838 u64 64),Z2663,Z2663⟩,Z3443⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3756,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1027 53),Z5191,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1911 117),Z6106,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2810 53),Z7296,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4031 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1167,Z5408,Z1167,Z1167⟩,⟨Z2189,Z6374,Z2189,Z2189⟩,⟨(R u57 Z3010 57),(R Z7687 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z609,(R (R Z4468 u32 32) u96 96),Z609,Z609⟩,⟨Z1363,(R (R Z5601 u32 32) u96 96),Z1363,Z1363⟩,⟨(R u111 Z2448 111),(R Z6626 u64 64),(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3295⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1568,Z5822,Z1568,Z1568⟩,⟨Z2692,(R Z6945 u64 64),Z2692,Z2692⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3585,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z908,(R Z4884 u78 78),Z908,Z908⟩,⟨(R u102 Z1744 102),Z5859,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u53 Z2724 53),Z7053,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3803,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1093,Z5260,Z1093,Z1093⟩,⟨(R u104 Z2009 104),Z6190,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z7443 u64 64),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4284,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1224,(R Z5473 u91 91),Z1224,Z1224⟩,⟨Z2239,Z6453,Z2239,Z2239⟩,Z3085⟩,⟨⟨(R u46 Z662 46),Z4676,(R u46 Z662 46),(R u46 Z662 46)⟩,⟨Z1447,(R (R Z5630 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6738,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z964 u91 91),(R Z4900 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1815,Z5989,Z1815,Z1815⟩,⟨(R u117 Z2744 117),Z7096,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z251 u38 38),Z3859,(R Z251 u38 38),(R Z251 u38 38)⟩,⟨Z1118,(R Z5319 u91 91),Z1118,Z1118⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6258,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u57 Z2918 57),Z7512,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4369 u32 32) u96 96),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1282 u91 91),(R Z5508 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2293,Z6514,Z2293,Z2293⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z4779 u78 78),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1496,(R (R Z5646 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2635,Z6782,Z2635,Z2635⟩,Z3413⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3725,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z5119 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1860 68),Z6054,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z7197,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨Z323,Z3884,Z323,Z323⟩,⟨Z1146,Z5390,Z1146,Z1146⟩,⟨(R u121 Z2125 121),Z6322,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z7604 u64 64),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4450 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1326,Z5560,Z1326,Z1326⟩,⟨(R u111 (R u79 Z2436 79) 111),(R Z6565 u64 64),(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z771,(R (R Z4811 u78 78) u91 91),Z771,Z771⟩,⟨Z1533,Z5794,Z1533,Z1533⟩,⟨Z2668,(R Z6855 u64 64),Z2668,Z2668⟩,Z3471⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3762,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1043 53),(R Z5215 u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6122,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u53 Z2820 53),(R Z7319 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R Z4042 u78 78),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1177,Z5412,Z1177,Z1177⟩,⟨(R u111 Z2216 111),(R Z6400 u64 64),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z3014 57),(R Z7717 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z621 u15 15),Z4594,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1396,(R (R Z5605 u32 32) u96 96),Z1396,Z1396⟩,⟨(R u111 (R u104 Z2485 104) 111),(R Z6650 u64 64),(R u111 (R u104 Z2485 104) 111),(R u111 (R u104 Z2485 104) 111)⟩,Z3304⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u79 Z1593 79),Z5835,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2699,Z6966,Z2699,Z2699⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3593,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z915,(R Z4888 u78 78),Z915,Z915⟩,⟨Z1765,Z5867,Z1765,Z1765⟩,⟨(R u53 Z2729 53),(R Z7067 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3827,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1101,Z5278,Z1101,Z1101⟩,⟨(R u104 Z2013 104),Z6206,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2894,Z7461,Z2894,Z2894⟩⟩,⟨⟨(R Z462 u42 42),Z4309,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1232 u96 96),(R Z5481 u91 91),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2259,Z6466,Z2259,Z2259⟩,Z3095⟩,⟨⟨Z666,Z4692,Z666,Z666⟩,⟨Z1471,(R (R Z5634 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2576,(R Z6747 u64 64),Z2576,Z2576⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z969 u91 91),Z5066,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1822 4),Z5998,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2750 117),(R Z7117 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u102 Z270 102),Z3866,(R u102 Z270 102),(R u102 Z270 102)⟩,⟨Z1122,Z5333,Z1122,Z1122⟩,⟨Z2083,Z6286,Z2083,Z2083⟩,⟨(R u57 Z2928 57),Z7522,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4396,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1300,(R (R Z5514 u32 32) u96 96),Z1300,Z1300⟩,⟨(R Z2321 u47 47),Z6533,(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u79 Z742 79),(R Z4793 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1500,(R (R Z5650 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2648,Z6791,Z2648,Z2648⟩,Z3420⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3730,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z5123 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1871,Z6066,Z1871,Z1871⟩,⟨(R u117 Z2786 117),Z7205,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1157,Z5397,Z1157,Z1157⟩,⟨(R u106 Z2166 106),(R Z6348 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2951 57),Z7641,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4458 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1337 u122 122),Z5566,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6574,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,(R u111 Z3245 111)⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4820 u78 78),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R Z1548 u96 96),Z5801,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2672,Z6889,Z2672,Z2672⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3778,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1059 117),Z5228,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6134,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u117 Z2834 117),(R Z7342 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z387,(R (R Z4140 u32 32) u96 96),Z387,Z387⟩,⟨Z1181,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1181,Z1181⟩,⟨(R u111 Z2221 111),Z6410,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z3028 121),(R Z7762 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u79 Z640 79),Z4628,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z1415 u32 32),(R (R Z5618 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u111 (R u104 Z2489 104) 111),(R Z6710 u64 64),(R u111 (R u104 Z2489 104) 111),(R u111 (R u104 Z2489 104) 111)⟩,(R Z3313 u96 96)⟩,⟨⟨Z869,(R Z4858 u78 78),Z869,Z869⟩,⟨(R (R Z1601 u91 91) u96 96),Z5839,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2704,Z6985,Z2704,Z2704⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3609,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,(R Z4892 u78 78),Z926,Z926⟩,⟨Z1782,Z5958,Z1782,Z1782⟩,⟨(R u53 Z2736 53),Z7073,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3833,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1107,Z5293,Z1107,Z1107⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6232 u64 64),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u104 Z2901 104),(R Z7488 u64 64),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4326 u91 91),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u57 Z1239 57),(R Z5487 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2269 106),(R Z6490 u64 64),(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R Z3099 u122 122)⟩,⟨⟨(R u46 Z670 46),Z4708,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1475,(R (R Z5638 u32 32) u96 96),Z1475,Z1475⟩,⟨Z2602,(R Z6763 u64 64),Z2602,Z2602⟩,Z3375⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3680,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z978 4),(R Z5095 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1834 4),(R Z6026 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2754 53),(R Z7127 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3875,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1126,(R (R Z5345 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u57 Z2100 57),Z6298,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2937 121),Z7567,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4433 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1311,(R (R Z5518 u32 32) u96 96),Z1311,Z1311⟩,⟨(R u46 Z2351 46),Z6541,(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3199⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R (R Z4799 u78 78) u91 91),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1508,Z5736,Z1508,Z1508⟩,⟨Z2659,(R Z6817 u64 64),Z2659,Z2659⟩,Z3427⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3737,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u68 Z1015 68),Z5165,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6094,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2806,(R Z7247 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z346 4),(R Z4016 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1162,Z5403,Z1162,Z1162⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6361,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R u57 Z3000 57),(R Z7659 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4464 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1346,Z5575,Z1346,Z1346⟩,⟨(R u111 Z2444 111),(R Z6600 u64 64),(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3259⟩,⟨⟨(R u79 Z793 79),(R Z4825 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5815,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2678,(R Z6916 u64 64),Z2678,Z2678⟩,Z3500⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3787,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),(R (R Z5239 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1977,Z6162,Z1977,Z1977⟩,⟨(R u117 Z2844 117),(R Z7410 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4220,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1205,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1205,Z1205⟩,⟨Z2225,Z6418,Z2225,Z2225⟩,⟨(R Z3050 u91 91),(R Z7790 u64 64),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z654,Z4644,Z654,Z654⟩,⟨Z1435,(R (R Z5622 u32 32) u96 96),Z1435,Z1435⟩,⟨Z2499,Z6719,Z2499,Z2499⟩,Z3317⟩,⟨⟨Z887,(R Z4874 u78 78),Z887,Z887⟩,⟨(R u65 Z1698 65),Z5845,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2710,(R Z7021 u64 64),Z2710,Z2710⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3581,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z897,(R Z4879 u78 78),Z897,Z897⟩,⟨(R Z1736 u42 42),Z5854,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2717,Z7042,Z2717,Z2717⟩⟩,⟨⟨(R u68 Z171 68),Z3797,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1087,(R (R Z5244 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u104 Z2004 104),Z6178,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2859,Z7424,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4262 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1212,(R Z5456 u91 91),Z1212,Z1212⟩,⟨(R u111 Z2233 111),(R Z6448 u64 64),(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u46 Z659 46),Z4656,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1444 u91 91),(R (R Z5627 u32 32) u96 96),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6735,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3633,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z941,(R Z4897 u78 78),Z941,Z941⟩,⟨Z1799,Z5978,Z1799,Z1799⟩,⟨(R u117 Z2741 117),Z7086,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z228,Z3841,Z228,Z228⟩,⟨Z1115,Z5305,Z1115,Z1115⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6250,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨Z2907,Z7503,Z2907,Z2907⟩⟩,⟨⟨(R Z514 u15 15),(R Z4354 u91 91),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u121 Z1271 121),(R Z5494 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2281 106),Z6498,(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3105⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1484,(R (R Z5643 u32 32) u96 96),Z1484,Z1484⟩,⟨Z2613,Z6774,Z2613,Z2613⟩,Z3386⟩⟩,⟨⟨⟨Z88,Z3719,Z88,Z88⟩,⟨(R u4 Z987 4),Z5114,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1854 68),Z6042,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2762 53),Z7177,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z310,Z3881,Z310,Z310⟩,⟨Z1134,(R (R Z5351 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6312,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2942 121),Z7586,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4444 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1320,Z5552,Z1320,Z1320⟩,⟨(R u111 Z2429 111),Z6561,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3211⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R (R Z4806 u78 78) u91 91),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1519,Z5790,Z1519,Z1519⟩,⟨Z2665,Z6846,Z2665,Z2665⟩,Z3446⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3758,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1032 53),(R (R Z5195 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1913 117),Z6110,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2817 53),Z7297,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R Z4032 u78 78),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1172,Z5409,Z1172,Z1172⟩,⟨Z2193,Z6382,Z2193,Z2193⟩,⟨(R u57 Z3011 57),Z7688,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z618,Z4534,Z618,Z618⟩,⟨Z1364,(R (R Z5602 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2454,(R Z6628 u64 64),Z2454,Z2454⟩,Z3298⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1571,Z5823,Z1571,Z1571⟩,⟨Z2693,Z6948,Z2693,Z2693⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3586,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z911,(R Z4885 u78 78),Z911,Z911⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5861,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u53 Z2725 53),Z7056,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z175,Z3806,Z175,Z175⟩,⟨Z1094,Z5261,Z1094,Z1094⟩,⟨(R u104 Z2010 104),Z6193,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2890,Z7451,Z2890,Z2890⟩⟩,⟨⟨Z436,Z4292,Z436,Z436⟩,⟨(R Z1229 u96 96),(R Z5474 u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2242,Z6454,Z2242,Z2242⟩,Z3086⟩,⟨⟨Z663,Z4681,Z663,Z663⟩,⟨Z1450,(R (R Z5631 u32 32) u96 96),Z1450,Z1450⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6739,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z966,(R Z4901 u78 78),Z966,Z966⟩,⟨Z1816,Z5990,Z1816,Z1816⟩,⟨(R u117 Z2745 117),Z7097,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z253 u38 38),Z3860,(R Z253 u38 38),(R Z253 u38 38)⟩,⟨Z1119,(R Z5320 u91 91),Z1119,Z1119⟩,⟨(R u104 Z2073 104),Z6262,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u57 Z2920 57),Z7513,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z520 79),(R (R Z4370 u32 32) u96 96),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1288,(R (R Z5510 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2295,Z6526,Z2295,Z2295⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u79 Z739 79),(R Z4780 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1497,(R (R Z5647 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2639,Z6783,Z2639,Z2639⟩,Z3415⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3726,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z5120 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z6058,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u117 Z2783 117),(R Z7201 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u79 Z327 79),Z3885,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1151,Z5391,Z1151,Z1151⟩,⟨(R u121 Z2126 121),Z6330,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2947 57),(R Z7617 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4452 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1328,Z5562,Z1328,Z1328⟩,⟨(R u111 (R u79 Z2437 79) 111),(R Z6566 u64 64),(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z773,(R (R Z4812 u78 78) u91 91),Z773,Z773⟩,⟨Z1535,Z5797,Z1535,Z1535⟩,⟨Z2669,Z6886,Z2669,Z2669⟩,Z3472⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3763,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1053 117),(R Z5220 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6126,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u53 Z2821 53),Z7321,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4130 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1178,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1178,Z1178⟩,⟨Z2217,Z6402,Z2217,Z2217⟩,⟨(R u57 Z3015 57),(R Z7740 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z637 79),Z4620,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1397,(R (R Z5606 u32 32) u96 96),Z1397,Z1397⟩,⟨(R u111 Z2486 111),(R Z6652 u64 64),(R u111 Z2486 111),(R u111 Z2486 111)⟩,Z3307⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1594,Z5836,Z1594,Z1594⟩,⟨Z2700,(R Z6970 u64 64),Z2700,Z2700⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3594,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z916,(R Z4889 u78 78),Z916,Z916⟩,⟨Z1770,Z5903,Z1770,Z1770⟩,⟨(R u53 Z2731 53),Z7070,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3828,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1103,Z5287,Z1103,Z1103⟩,⟨(R u111 Z2014 111),Z6214,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u104 Z2895 104),Z7466,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R Z464 u42 42),Z4310,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1233 u96 96),(R Z5482 u91 91),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2264 u42 42),Z6474,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3096⟩,⟨⟨(R u46 Z667 46),Z4697,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1472,(R (R Z5635 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2581,Z6749,Z2581,Z2581⟩,Z3359⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3647,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z970,(R (R Z5075 u32 32) u96 96),Z970,Z970⟩,⟨(R u4 Z1827 4),Z6002,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2751 117),Z7118,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3868,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1123,(R (R Z5341 u32 32) u96 96),Z1123,Z1123⟩,⟨(R u57 Z2095 57),(R Z6290 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2929 57),(R Z7530 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z546,Z4402,Z546,Z546⟩,⟨Z1302,(R (R Z5515 u32 32) u96 96),Z1302,Z1302⟩,⟨(R u111 Z2334 111),Z6534,(R u111 Z2334 111),(R u111 Z2334 111)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u79 Z743 79),(R Z4794 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1505,(R (R Z5651 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2649,(R Z6792 u64 64),Z2649,Z2649⟩,Z3422⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3732,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z5125 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1885 53),Z6070,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z7226 u64 64),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1158,Z5398,Z1158,Z1158⟩,⟨(R u106 Z2171 106),Z6350,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2953 57),(R Z7642 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4461 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1338 u122 122),Z5568,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u111 Z2441 111),Z6582,(R u111 Z2441 111),(R u111 Z2441 111)⟩,(R u111 Z3247 111)⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4821 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5804,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2673,Z6894,Z2673,Z2673⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3780,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1062 117),Z5233,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6138,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u117 Z2835 117),(R Z7352 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4196 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1182,Z1182⟩,⟨(R u111 Z2222 111),Z6412,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z3036 121),(R Z7768 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z641 79),Z4630,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1418,(R (R Z5619 u32 32) u96 96),Z1418,Z1418⟩,⟨(R u111 Z2490 111),(R Z6712 u64 64),(R u111 Z2490 111),(R u111 Z2490 111)⟩,(R Z3314 u96 96)⟩,⟨⟨Z873,(R Z4868 u78 78),Z873,Z873⟩,⟨Z1659,Z5841,Z1659,Z1659⟩,⟨Z2706,(R Z6991 u64 64),Z2706,Z2706⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3611,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,(R Z4893 u78 78),Z928,Z928⟩,⟨Z1787,Z5962,Z1787,Z1787⟩,⟨(R u117 Z2737 117),Z7077,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3835,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1108,Z5294,Z1108,Z1108⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6234,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u104 Z2902 104),Z7489,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4334 u91 91),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u57 Z1242 57),(R Z5488 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2270 106),(R Z6491 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R Z3100 u122 122)⟩,⟨⟨(R u46 Z671 46),Z4714,(R u46 Z671 46),(R u46 Z671 46)⟩,⟨Z1476,(R (R Z5639 u32 32) u96 96),Z1476,Z1476⟩,⟨(R Z2607 u122 122),Z6764,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3376⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3683,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z980 4),(R Z5101 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1838 4),(R Z6028 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2755 53),Z7128,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3876,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1127,(R (R Z5346 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u57 Z2102 57),Z6302,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2938 121),Z7573,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4435 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1313,(R (R Z5519 u32 32) u96 96),Z1313,Z1313⟩,⟨(R u46 Z2352 46),Z6542,(R u46 Z2352 46),(R u46 Z2352 46)⟩,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1509,Z5737,Z1509,Z1509⟩,⟨Z2660,Z6819,Z2660,Z2660⟩,Z3428⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3738,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1016 68),Z5167,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z6098 u64 64),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u53 Z2807 53),(R Z7256 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4024 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1163,Z5404,Z1163,Z1163⟩,⟨(R (R u106 Z2186 106) u122 122),Z6362,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u57 Z3001 57),(R Z7666 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4465 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1347,Z5582,Z1347,Z1347⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6602,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,Z3291⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R (R Z4827 u32 32) u78 78) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1553,Z5817,Z1553,Z1553⟩,⟨Z2683,Z6933,Z2683,Z2683⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3789,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1069 117),(R (R Z5240 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1990,(R Z6166 u64 64),Z1990,Z1990⟩,⟨(R u117 Z2845 117),Z7411,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4236,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1207 u32 32),(R (R (R Z5439 u32 32) u91 91) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u111 Z2226 111),Z6422,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3052,(R Z7796 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z655,Z4648,Z655,Z655⟩,⟨Z1436,(R (R Z5623 u32 32) u96 96),Z1436,Z1436⟩,⟨Z2507,Z6731,Z2507,Z2507⟩,Z3319⟩,⟨⟨Z888,(R Z4875 u78 78),Z888,Z888⟩,⟨(R u65 Z1700 65),Z5846,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2713,(R Z7030 u64 64),Z2713,Z2713⟩,Z3568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32161 ok32161)
