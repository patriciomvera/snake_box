import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s36182 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162431) (lf 7231916392896497319958) (lf 90117)) (node (lf 88255274414891845003001860) (lf 927836086473162780) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369543875) (lf 1035941170838618166) (lf 15369543875) (lf 15369543875)) (node (lf 8121016421) (lf 1022413883174158368) (lf 8121016421) (lf 8121016421))) (node (node (lf 1646761) (lf 3424627) (lf 936836688792502304) (lf 1646761)) (node (lf 1417261) (lf 117655797940252) (lf 1417261) (lf 1417261)) (node (lf 52232238784583) (lf 9372026955618059157562) (lf 52232238784583) (lf 52232238784583)) (node (lf 16175194343) (lf 936852083230507068) (lf 16175194343) (lf 16175194343))) (node (node (lf 1543675923) (lf 138546786828295) (lf 999902477678002236) (lf 1543675923)) (node (lf 16174686381) (lf 1035922479141044268) (lf 16174686381) (lf 16174686381)) (node (lf 134154915823764) (lf 131949449314394) (lf 134154915823764) (lf 134154915823764)) (node (lf 8523800663) (lf 7969732107153134878732) (lf 8523800663) (lf 8523800663))) (node (node (lf 10404368996933625331722) (lf 102263507845178) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 94905178124558541550665754) (lf 1026916380605972526) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701903) (lf 1022408384407977998) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211535) (lf 999877188910563342) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1138823) (lf 3440975) (lf 8191075029336124031002) (lf 1138823)) (node (lf 56628540203047) (lf 1135002771930857500) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023060679) (lf 1026943867054456886) (lf 127008023060679) (lf 127008023060679)) (node (lf 909355) (lf 999887084851019808) (lf 909355) (lf 909355))) (node (node (lf 7453250302387237781643) (lf 3539325) (lf 6936804524210208047140) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 1035953265466703900) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609439694991) (lf 1135020364117262414) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175177937) (lf 1022431477910601798) (lf 16175177937) (lf 16175177937))) (node (node (lf 83417800140907063963435012) (lf 1135001673023848492) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538930286629) (lf 1135001672419835948) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804653084887) (lf 1135030259722158176) (lf 135804653084887) (lf 135804653084887)) (node (lf 2072827) (lf 7969840193544191967244) (lf 2072827) (lf 2072827))) (node (node (lf 2214830101) (lf 117656804851798) (lf 2214830101) (lf 2214830101)) (node (lf 68723570860077) (lf 837768492777685044) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510338137) (lf 1022408384810631188) (lf 6510338137) (lf 6510338137)) (node (lf 3326231) (lf 6789122476433113088020) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1351813) (lf 3440987) (lf 999883785980330010) (lf 1351813)) (node (lf 3288670247) (lf 6040240156) (lf 3288670247) (lf 3288670247)) (node (lf 5973286981) (lf 1144046255204073526) (lf 5973286981) (lf 5973286981)) (node (lf 2056395) (lf 1022420480646676518) (lf 2056395) (lf 2056395))) (node (node (lf 9961593105863934074886) (lf 98959536390151) (lf 846767993571999782) (lf 9961593105863934074886)) (node (lf 91277957880799342247591950) (lf 6862972516317008347180) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12396716473473078722576) (lf 1135024762163773526) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2056437) (lf 7231763265011608305676) (lf 2056437) (lf 2056437))) (node (node (lf 10268893331) (lf 1144009971319816199) (lf 10268893331) (lf 10268893331)) (node (lf 6936804533563976614036) (lf 8264979110216524578862) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769431) (lf 1135039055815180400) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114718431) (lf 8191029986742780477454) (lf 17114718431) (lf 17114718431))) (node (node (lf 14966546575) (lf 1135030259721961479) (lf 14966546575) (lf 14966546575)) (node (lf 34638576148527) (lf 1035926877187555380) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321377) (lf 1022408384944848918) (lf 15101321377) (lf 15101321377)) (node (lf 3326245) (lf 792714902438805524) (lf 3326245) (lf 3326245)))) (node (node (node (lf 598041) (lf 3178857) (lf 792721499508572192) (lf 598041)) (node (lf 1400875) (lf 1135009369000722460) (lf 1400875) (lf 1400875)) (node (lf 13893198019) (lf 102262635184186) (lf 13893198019) (lf 13893198019)) (node (lf 1941733) (lf 1022435874480783408) (lf 1941733) (lf 1941733))) (node (node (lf 5435957261) (lf 123154362794012) (lf 8191201142220318539824) (lf 5435957261)) (node (lf 62125695672361) (lf 1135001672419295276) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107586627) (lf 9372081014206750490710) (lf 6107586627) (lf 6107586627)) (node (lf 8121131061) (lf 6936669403027247153164) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893333) (lf 125353251864630) (lf 10268893333) (lf 10268893333)) (node (lf 31339772813337) (lf 8855401021365870575662) (lf 31339772813337) (lf 31339772813337)) (node (lf 52232909905947) (lf 1022413881831981068) (lf 52232909905947) (lf 52232909905947)) (node (lf 3416479) (lf 8191093037137563779086) (lf 3416479) (lf 3416479))) (node (node (lf 1319065) (lf 126451891093509) (lf 1319065) (lf 1319065)) (node (lf 103366442483872) (lf 9298194940028278063156) (lf 103366442483872) (lf 103366442483872)) (node (lf 107598678076771388835266596) (lf 1022413882771505178) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391797) (lf 8191291198819703324692) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155655) (lf 3178821) (lf 7674674279463350894614) (lf 155655)) (node (lf 125905692565667) (lf 1035922479140667420) (lf 125905692565667) (lf 125905692565667)) (node (lf 1876165) (lf 1008923970718318646) (lf 1876165) (lf 1876165)) (node (lf 8121016361) (lf 1130504672277626912) (lf 8121016361) (lf 8121016361))) (node (node (lf 1812045835) (lf 3375481) (lf 7674728328156437577760) (lf 1812045835)) (node (lf 33538124849165) (lf 125351037190172) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644900102929465414) (lf 963883575995449422) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911055) (lf 999902478013808700) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 139647037456412) (lf 972885277557686334) (lf 10134659219)) (node (lf 8855234388183685070992) (lf 8412724198492798189612) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1761367) (lf 139646433427546) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 8191102043237306908684) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888236565) (lf 1144016568994218042) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916399648923) (lf 1035923579860729902) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825364418639) (lf 1022420479036063758) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326223) (lf 7969885230639977381902) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335435) (lf 3244369) (lf 8191102050933888303130) (lf 1335435)) (node (lf 88859811120685952419553286) (lf 963869282075574300) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127008023109831) (lf 1135030259721961526) (lf 127008023109831) (lf 127008023109831)) (node (lf 109412288176133264657432618) (lf 1022418281489170468) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9887652990688889487364) (lf 3441023) (lf 846766894060372004) (lf 9887652990688889487364)) (node (lf 8707655931444491223180) (lf 1144039658134208540) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297862) (lf 9298167932724164952142) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1085498367919390896) (lf 1022439175163199568) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10182836931263069331460) (lf 95666437537838) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 93091568025198314593337380) (lf 8855247898978539700270) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415255) (lf 9298194966416557129828) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020088513050675347516) (lf 7969876222341210996748) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 33537050976269) (lf 8053800965) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810909) (lf 9371783757939645825076) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690018337) (lf 1022420479438716948) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277083) (lf 7674566191972782178324) (lf 3277083) (lf 3277083)))) (node (node (node (lf 188423) (lf 3244381) (lf 6789140497428692369440) (lf 188423)) (node (lf 3825541157) (lf 131948911968284) (lf 3825541157) (lf 3825541157)) (node (lf 729161) (lf 927843783860142138) (lf 729161) (lf 729161)) (node (lf 1941613) (lf 1022431475763118118) (lf 1941613) (lf 1941613))) (node (node (lf 11745222795) (lf 102258473926661) (lf 7969930279830390702118) (lf 11745222795)) (node (lf 97318524477583) (lf 6862999537914772619308) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178595529) (lf 8486529212276024311894) (lf 132505178595529) (lf 132505178595529)) (node (lf 2056439) (lf 5682263784414951669772) (lf 2056439) (lf 2056439))) (node (node (lf 963853893275631750) (lf 1008905281503756340) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002857884217955877012) (lf 9297996778346138517550) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691900407449987383320) (lf 124805710831654) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2089201) (lf 8191048001141289992206) (lf 2089201) (lf 2089201))) (node (node (lf 122056529363094) (lf 1035953267681312868) (lf 122056529363094) (lf 122056529363094)) (node (lf 1432179320012849198) (lf 1144013269855060020) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 15101206689) (lf 1022420479572934678) (lf 15101206689) (lf 15101206689)) (node (lf 3260711) (lf 828743699457835028) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1253511) (lf 3309929) (lf 7969786161343779700768) (lf 1253511)) (node (lf 3959775267) (lf 1008919572671741980) (lf 3959775267) (lf 3959775267)) (node (lf 13624713357) (lf 8486511182484352008250) (lf 13624713357) (lf 13624713357)) (node (lf 1941677) (lf 124806918291512) (lf 1941677) (lf 1941677))) (node (node (lf 9731956877) (lf 125353386082332) (lf 7969930285327948841008) (lf 9731956877)) (node (lf 11216124826914795094032) (lf 8264979109117012951084) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1728659) (lf 123153356161114) (lf 1728659) (lf 1728659)) (node (lf 16980549861) (lf 6493974566855176880140) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805780629) (lf 139646903238710) (lf 10805780629) (lf 10805780629)) (node (lf 66524279119897) (lf 1026916379263713326) (lf 66524279119897) (lf 66524279119897)) (node (lf 8389402715) (lf 1022420478901846028) (lf 8389402715) (lf 8389402715)) (node (lf 3178761) (lf 6936768483318561112078) (lf 3178761) (lf 3178761))) (node (node (lf 2617548835) (lf 1144040758115811430) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 9372026952319524274228) (lf 13356277955) (lf 13356277955)) (node (lf 1099004218327990436) (lf 846761398985261082) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3473719) (lf 6493974572352735019030) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 286731) (lf 3293509) (lf 8191201127926667378710) (lf 286731)) (node (lf 6641602578041397330052) (lf 1144008871808172060) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630687899719) (lf 1135024762163740726) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121098313) (lf 124805307678752) (lf 8121098313) (lf 8121098313))) (node (node (lf 10403029131) (lf 3506553) (lf 7969930276531855818784) (lf 10403029131)) (node (lf 90673421238057828838834188) (lf 138546787336220) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 122609573945543) (lf 8855401038958056620110) (lf 122609573945543) (lf 122609573945543)) (node (lf 16040714415) (lf 124808529051710) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403111059) (lf 837764097616855084) (lf 7674737355146901635140) (lf 10403111059)) (node (lf 3959873587) (lf 1026915281094344748) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 9298185957018279116896) (lf 48934106488855) (lf 48934106488855)) (node (lf 139654554501334) (lf 7231916387398939181068) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 15944730714125) (lf 1008919575154917454) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126003273486385306) (lf 9372026949020989390894) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 15101321423) (lf 1022431474152505358) (lf 15101321423) (lf 15101321423)) (node (lf 3277077) (lf 6789077440436839301140) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597603) (lf 3178841) (lf 6936804518712649908250) (lf 1597603)) (node (lf 127005338427555) (lf 1035926877187244060) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466157489772093574) (lf 125352379449398) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941707) (lf 1022424878559035428) (lf 1941707) (lf 1941707))) (node (node (lf 11610988683) (lf 113258757996549) (lf 972867685371592740) (lf 11610988683)) (node (lf 1433647) (lf 1144040757645852700) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125265038) (lf 9372026966613175435342) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974947) (lf 5460875833932270125068) (lf 974947) (lf 974947))) (node (node (lf 12147957909) (lf 1026916381478387758) (lf 12147957909) (lf 12147957909)) (node (lf 101716973740181) (lf 95663551856686) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 1135032458745413732) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089087) (lf 6124985643284297842702) (lf 2089087) (lf 2089087))) (node (node (lf 10805797015) (lf 138547391594586) (lf 10805797015) (lf 10805797015)) (node (lf 16980091067) (lf 963869282344288308) (lf 16980091067) (lf 16980091067)) (node (lf 6510223393) (lf 1022431474555158548) (lf 6510223393) (lf 6510223393)) (node (lf 3277089) (lf 6789140490831622602772) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1237127) (lf 3375457) (lf 8191093047033168429088) (lf 1237127)) (node (lf 466985) (lf 927843783054671900) (lf 466985) (lf 466985)) (node (lf 14027399365) (lf 8265105217603160948794) (lf 14027399365) (lf 14027399365)) (node (lf 8389501029) (lf 1022418282294476848) (lf 8389501029) (lf 8389501029))) (node (node (lf 7600842263877932630150) (lf 117656804573212) (lf 7231952435987167510576) (lf 7600842263877932630150)) (node (lf 1071953480082866342) (lf 8855247897879028072492) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 16175079633) (lf 8855473100950141190230) (lf 16175079633) (lf 16175079633)) (node (lf 2056419) (lf 6936642381429482881036) (lf 2056419) (lf 2056419))) (node (node (lf 3825410071) (lf 1080962875541815348) (lf 3825410071) (lf 3825410071)) (node (lf 31339772698647) (lf 8412643134799017001006) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509721) (lf 1022399588180606988) (lf 123709622509721) (lf 123709622509721)) (node (lf 1974497) (lf 720654009865863182) (lf 1974497) (lf 1974497))) (node (node (lf 1318945) (lf 125353252028516) (lf 1318945) (lf 1318945)) (node (lf 1548473) (lf 9371954894725486215220) (lf 1548473) (lf 1548473)) (node (lf 811075) (lf 1022431474689376278) (lf 811075) (lf 811075)) (node (lf 3522861) (lf 7674692292762348781588) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1253509) (lf 3457387) (lf 7305739403486046912544) (lf 1253509)) (node (lf 12550774955) (lf 113257751363612) (lf 12550774955) (lf 12550774955)) (node (lf 15906414733) (lf 9371954898024021098554) (lf 15906414733) (lf 15906414733)) (node (lf 7584211023) (lf 1022435875017654328) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805715085) (lf 131948911755271) (lf 7674692312553558081592) (lf 10805715085)) (node (lf 97318524526737) (lf 9297996777246626889772) (lf 97318524526737) (lf 97318524526737)) (node (lf 14564352149) (lf 1080989262411497562) (lf 14564352149) (lf 14564352149)) (node (lf 16443547829) (lf 7305631306099873546252) (lf 16443547829) (lf 16443547829))) (node (node (lf 14563942553) (lf 102263507599418) (lf 14563942553) (lf 14563942553)) (node (lf 12416622761) (lf 1135002771931217966) (lf 12416622761) (lf 12416622761)) (node (lf 191321466421276) (lf 1022431474018287628) (lf 191321466421276) (lf 191321466421276)) (node (lf 3293449) (lf 828740400922951694) (lf 3293449) (lf 3293449))) (node (node (lf 11476983971) (lf 1144046255673950320) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 102260621656118) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 1130511268944838682) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277113) (lf 7674566193072293806102) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 548899) (lf 3227975) (lf 6789122479731647971354) (lf 548899)) (node (lf 8412526040113757855876) (lf 1008901980485435420) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217821732469624815622) (lf 131948912263222) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909421) (lf 1022425977802244128) (lf 909421) (lf 909421))) (node (node (lf 11476787339) (lf 3391869) (lf 6936768495413189017636) (lf 11476787339)) (node (lf 103915728511141) (lf 1080987063388209180) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609573945487) (lf 1008919572671840334) (lf 122609573945487) (lf 122609573945487)) (node (lf 13577312605488510795824) (lf 1022425980218163268) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161240211) (lf 1026915281966759980) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 9298194935630231552044) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215052822) (lf 9371981940512506298464) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1024123) (lf 7231952416195958210572) (lf 1024123) (lf 1024123))) (node (node (lf 1946378253) (lf 1135020364855738446) (lf 1946378253) (lf 1946378253)) (node (lf 33539064504365) (lf 837768490630168628) (lf 33539064504365) (lf 33539064504365)) (node (lf 17114587351) (lf 1022401787740766228) (lf 17114587351) (lf 17114587351)) (node (lf 3211543) (lf 6936669407425293664276) (lf 3211543) (lf 3211543)))) (node (node (node (lf 303109) (lf 3293529) (lf 7674692296060883664922) (lf 303109)) (node (lf 1035923583082487942) (lf 1144013269854748700) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5436416071) (lf 126451891093558) (lf 5436416071) (lf 5436416071)) (node (lf 1958091) (lf 1022439172210409508) (lf 1958091) (lf 1958091))) (node (node (lf 43433863553039) (lf 94567060045852) (lf 8191147093527231856678) (lf 43433863553039)) (node (lf 34637904994319) (lf 138546787581980) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396716473473078771784) (lf 1008923970718351446) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 811059) (lf 6493893502061884063756) (lf 811059) (lf 811059))) (node (node (lf 10256777027746147745798) (lf 95666438078510) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916265447573) (lf 1080959575597170734) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076770979996205891734) (lf 9372026979807314968678) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14093884496544365527102) (lf 7305577264003856629774) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14966595735) (lf 1026943869403299936) (lf 14966595735) (lf 14966595735)) (node (lf 16980091061) (lf 9298122882434240004148) (lf 16980091061) (lf 16980091061)) (node (lf 15101321433) (lf 1130488178931875862) (lf 15101321433) (lf 15101321433)) (node (lf 3195173) (lf 6936723450620822208532) (lf 3195173) (lf 3195173)))) (node (node (node (lf 204817) (lf 3408231) (lf 7674593220167616217120) (lf 204817)) (node (lf 11879653541) (lf 1026922976333217820) (lf 11879653541) (lf 11879653541)) (node (lf 6107553867) (lf 1008908577555562554) (lf 6107553867) (lf 6107553867)) (node (lf 16980517101) (lf 124806381420592) (lf 16980517101) (lf 16980517101))) (node (node (lf 3288473615) (lf 9060433948) (lf 7231970450385677025328) (lf 3288473615)) (node (lf 1071952929991475342) (lf 94564040228908) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 132506252353681) (lf 9298239994716249522262) (lf 132506252353681) (lf 132506252353681)) (node (lf 1728691) (lf 5903633720499123699724) (lf 1728691) (lf 1728691))) (node (node (lf 5972893717) (lf 1144013270325116980) (lf 5972893717) (lf 5972893717)) (node (lf 93696104703966975552176150) (lf 9298086850338686091310) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6376087627) (lf 1022405085738827788) (lf 6376087627) (lf 6376087627)) (node (lf 3227907) (lf 7969714093854136991758) (lf 3227907) (lf 3227907))) (node (node (lf 1297089471455658008) (lf 1144039658604183652) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 12416589985) (lf 9298185932829023305780) (lf 12416589985) (lf 12416589985)) (node (lf 1859779) (lf 1130491477735243802) (lf 1859779) (lf 1859779)) (node (lf 3211569) (lf 936830091722735636) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1384593) (lf 3457393) (lf 7674692299359418548256) (lf 1384593)) (node (lf 11745452171) (lf 1008923970718318620) (lf 11745452171) (lf 11745452171)) (node (lf 129756332376204) (lf 9298185936127558189114) (lf 129756332376204) (lf 129756332376204)) (node (lf 7449927727) (lf 882808887701962812) (lf 7449927727) (lf 7449927727))) (node (node (lf 14027071633) (lf 8053293063) (lf 8191291218610912624696) (lf 14027071633)) (node (lf 16174686383) (lf 8855401020266358947884) (lf 16174686383) (lf 16174686383)) (node (lf 16443449493) (lf 1080990361923141722) (lf 16443449493) (lf 16443449493)) (node (lf 8121147495) (lf 6493992581253686394892) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738724379) (lf 1026922978548154426) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638710399003) (lf 9298167915131978907694) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690034767) (lf 1022399588314824718) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244301) (lf 7674692289463813898254) (lf 3244301) (lf 3244301))) (node (node (lf 1351717) (lf 1144052852877934716) (lf 1351717) (lf 1351717)) (node (lf 1459221259681832964) (lf 1135009369000722486) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 1108016365720846502) (lf 1022439171539320858) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440955) (lf 7305658333195195957270) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155653) (lf 3309887) (lf 7305703369191469744150) (lf 155653)) (node (lf 88255274414894044026257412) (lf 94564040146972) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1646789) (lf 1135020364117164086) (lf 1646789) (lf 1646789)) (node (lf 6913040457) (lf 1130500274231050272) (lf 6913040457) (lf 6913040457))) (node (node (lf 7379454317793767374980) (lf 3473779) (lf 972865486348337184) (lf 7379454317793767374980)) (node (lf 33538393350181) (lf 1135024762163740700) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523106831) (lf 1135009369001230394) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194319) (lf 1022431477239513148) (lf 16175194319) (lf 16175194319))) (node (node (lf 1812111379) (lf 138547525812252) (lf 7969930291925018607676) (lf 1812111379)) (node (lf 132503030833297) (lf 1080958476085837868) (lf 132503030833297) (lf 132503030833297)) (node (lf 1098997070428668052) (lf 1135039055815114842) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8523800631) (lf 8191093036038052151308) (lf 8523800631) (lf 8523800631))) (node (node (lf 12550627475) (lf 102263642062906) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 9298185929530488422446) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232909938767) (lf 1022413881966198798) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244303) (lf 7305793436785970806798) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204359) (lf 3457359) (lf 8191093043734633545754) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 1144009971319816220) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118211393151171) (lf 1035951066443415606) (lf 118211393151171) (lf 118211393151171)) (node (lf 811083) (lf 1022439171941974048) (lf 811083) (lf 811083))) (node (node (lf 1155085) (lf 3359103) (lf 828752495550857252) (lf 1155085)) (node (lf 130304812884109) (lf 1080989262411497500) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609439662223) (lf 1144027563506221134) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175177905) (lf 1022435875957178438) (lf 16175177905) (lf 16175177905))) (node (node (lf 10182728842672787832836) (lf 1144008872278605868) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33538930286613) (lf 1144008871808794668) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110881943) (lf 1144037459111116896) (lf 122610110881943) (lf 122610110881943)) (node (lf 2089211) (lf 8191201122429109239820) (lf 2089211) (lf 2089211))) (node (node (lf 33537319477261) (lf 123154228576346) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860061) (lf 8264979113515059462196) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510338129) (lf 1022413882368851988) (lf 6510338129) (lf 6510338129)) (node (lf 3162395) (lf 6936696429023057936404) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1613957) (lf 3473755) (lf 8191291202118238208026) (lf 1613957)) (node (lf 3825541159) (lf 123151745204252) (lf 3825541159) (lf 3825541159)) (node (lf 598085) (lf 138546787582006) (lf 598085) (lf 598085)) (node (lf 2056363) (lf 124805710331942) (lf 2056363) (lf 2056363))) (node (node (lf 9961593105863866925062) (lf 98965106622492) (lf 8191201136722760400934) (lf 9961593105863866925062)) (node (lf 91277957943850287122169870) (lf 783720899202629676) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101206735) (lf 1144031961552732246) (lf 15101206735) (lf 15101206735)) (node (lf 2007267) (lf 7969633027961332547596) (lf 2007267) (lf 2007267))) (node (node (lf 118207768879251) (lf 1144009971924451374) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424759972) (lf 8412553062806469427246) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691792317210438467608) (lf 1144046255204139120) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1148555360443678942) (lf 6125012664882062114830) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14966513807) (lf 1135030260460388448) (lf 14966513807) (lf 14966513807)) (node (lf 69823216705591) (lf 1080962874132348980) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272273) (lf 1022413882503069718) (lf 15101272273) (lf 15101272273)) (node (lf 3162407) (lf 7305703368091958116372) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598057) (lf 3211625) (lf 7231916398394055458848) (lf 598057)) (node (lf 3154485291) (lf 1144016568389681180) (lf 3154485291) (lf 3154485291)) (node (lf 13893197963) (lf 1135009369000984634) (lf 13893197963) (lf 13893197963)) (node (lf 15906676909) (lf 1022439173015715888) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288604689) (lf 125351036682245) (lf 936845484885524528) (lf 3288604689)) (node (lf 11215841098488869093392) (lf 1144008871808253996) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107586579) (lf 1026943867054456922) (lf 6107586579) (lf 6107586579)) (node (lf 8389566565) (lf 693631312589963276) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780631) (lf 131950321729590) (lf 10805780631) (lf 10805780631)) (node (lf 66524279136309) (lf 963865985822670894) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232909840411) (lf 1130500272888872972) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 6936723447322287325198) (lf 3514795) (lf 3514795))) (node (node (lf 1319057) (lf 126452763656294) (lf 1319057) (lf 1319057)) (node (lf 1597507) (lf 9371981916323250487348) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260036) (lf 1130500273828397082) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3424565) (lf 8191327227616722354196) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286727) (lf 3195205) (lf 846759197478977558) (lf 286727)) (node (lf 125906229436579) (lf 1080958476085461020) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 1035945568885194806) (lf 1630279) (lf 1630279)) (node (lf 8121098341) (lf 846764697520144416) (lf 8121098341) (lf 8121098341))) (node (node (lf 1812062219) (lf 3408249) (lf 7969876233336327274528) (lf 1812062219)) (node (lf 90673421238059478307651620) (lf 126450683035676) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100949364644900102929465358) (lf 8265105228598277226574) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 1022439173821022268) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 783720902088310828) (lf 972891874627551294) (lf 10403094675)) (node (lf 1466419) (lf 1008900882584829996) (lf 1466419) (lf 1466419)) (node (lf 48934106587159) (lf 1144052852273938522) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114783975) (lf 6789194529629104635916) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143888236557) (lf 963883579015348302) (lf 18143888236557) (lf 18143888236557)) (node (lf 103916399583387) (lf 9298194936729743179822) (lf 103916399583387) (lf 103916399583387)) (node (lf 12913153249393756520526) (lf 124804099719182) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3178773) (lf 7969930266636251168782) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3260753) (lf 6936768489915630878746) (lf 1597579)) (node (lf 96218610196643) (lf 98962086723612) (lf 96218610196643) (lf 96218610196643)) (node (lf 7896134315035445444742) (lf 1144037459110920246) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958125) (lf 846766896543399972) (lf 1958125) (lf 1958125))) (node (node (lf 9887652997285959254020) (lf 3473791) (lf 7674692301558441803812) (lf 9887652997285959254020)) (node (lf 8707709976289488486540) (lf 1080990361923141660) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8191291231262545068174) (lf 9371954909019137376334) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 974965) (lf 1130525566220091472) (lf 974965) (lf 974965))) (node (node (lf 99516071190675) (lf 837765197128482862) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337364) (lf 9297969756748374245422) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609976631447) (lf 9371981942711529554020) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980549821) (lf 7969930265536739541004) (lf 16980549821) (lf 16980549821))) (node (node (lf 1946329101) (lf 8926462042) (lf 1946329101) (lf 1946329101)) (node (lf 68723570745373) (lf 927840485325258804) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332689952801) (lf 124804502372372) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178785) (lf 7969714097152671875092) (lf 3178785) (lf 3178785)))) (node (node (node (lf 319495) (lf 3342685) (lf 6936714450018637217824) (lf 319495)) (node (lf 335909) (lf 8053506076) (lf 335909) (lf 335909)) (node (lf 13490512069) (lf 9298086856935755857978) (lf 13490512069) (lf 13490512069)) (node (lf 7584194661) (lf 1022435873809694758) (lf 7584194661) (lf 7584194661))) (node (node (lf 13892706443) (lf 102263507337244) (lf 8191327237512327004198) (lf 13892706443)) (node (lf 96218744414351) (lf 7896017206044386557996) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709085573265) (lf 8855464093750886432854) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023651) (lf 5903624713299868942348) (lf 2023651) (lf 2023651))) (node (node (lf 1253401) (lf 1026919680013271092) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424645268) (lf 9371783754641110941742) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101272279) (lf 138001326563388) (lf 15101272279) (lf 15101272279)) (node (lf 2089185) (lf 6051252710184853962766) (lf 2089185) (lf 2089185))) (node (node (lf 122056529363086) (lf 1080989263820882020) (lf 122056529363086) (lf 122056529363086)) (node (lf 1432213954964668462) (lf 8486511179185817124916) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1013431976446263456) (lf 124804636590102) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3309863) (lf 7674674278363839266836) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384583) (lf 3342697) (lf 8191147090228696973344) (lf 1384583)) (node (lf 3959775243) (lf 1026933971449659420) (lf 3959775243) (lf 3959775243)) (node (lf 15906513093) (lf 8855446063959214129210) (lf 15906513093) (lf 15906513093)) (node (lf 1957999) (lf 1022424879901212728) (lf 1957999) (lf 1957999))) (node (node (lf 10805715087) (lf 126450682527751) (lf 8191291214212866113584) (lf 10805715087)) (node (lf 11216124826914660876304) (lf 8412553061706957799468) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134467) (lf 1135030259721961562) (lf 14430134467) (lf 14430134467)) (node (lf 2072821) (lf 6789122472035066576908) (lf 2072821) (lf 2072821))) (node (node (lf 12416393365) (lf 139647037456438) (lf 12416393365) (lf 12416393365)) (node (lf 11511025036863824265240) (lf 1035923578652672046) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510305309) (lf 124803965501452) (lf 6510305309) (lf 6510305309)) (node (lf 3211529) (lf 7674638246268285353998) (lf 3211529) (lf 3211529))) (node (node (lf 11208532131) (lf 1144040758250029158) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 1135006070466347060) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 1022420479841370138) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522871) (lf 6789122477532624715798) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548875) (lf 3342661) (lf 936831191234363414) (lf 548875)) (node (lf 8412490009117514285188) (lf 95661135872028) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56630687948871) (lf 123151745499190) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121098281) (lf 137999447212064) (lf 8121098281) (lf 8121098281))) (node (node (lf 11476770955) (lf 3187075) (lf 8191291205416773091360) (lf 11476770955)) (node (lf 97318390292621) (lf 139646433181724) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967751) (lf 963883578008715342) (lf 131405666967751) (lf 131405666967751)) (node (lf 9372026984762097385646) (lf 124809065988158) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12013723795) (lf 94566926204972) (lf 8191246189211708604484) (lf 12013723795)) (node (lf 12550840499) (lf 9298185928430976794668) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 9371972933313251541088) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131065) (lf 7674638245168773726220) (lf 8121131065) (lf 8121131065))) (node (node (lf 33537051025429) (lf 1008919575289135182) (lf 33537051025429) (lf 33537051025429)) (node (lf 9224218816401005428890) (lf 1135002771931463726) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17114603743) (lf 1022435872199081998) (lf 17114603743) (lf 17114603743)) (node (lf 3293461) (lf 6936651393026784149524) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 828746997992718362) (lf 7158066364012550996100)) (node (lf 783718705347707014) (lf 1080962874132037660) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8486466157489704943750) (lf 1135032458745249846) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941675) (lf 1022425978070679588) (lf 1941675) (lf 1941675))) (node (node (lf 11611021453) (lf 125353386082309) (lf 999889283538468900) (lf 11611021453)) (node (lf 34637904994347) (lf 131949449314332) (lf 34637904994347) (lf 34637904994347)) (node (lf 8781650092016033906830) (lf 1135020364117508174) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974931) (lf 5903597691702104670220) (lf 974931) (lf 974931))) (node (node (lf 810731505810817156) (lf 1035923580733145134) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103915996995749) (lf 1008901980485500974) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798002144061571270) (lf 1144039658134372452) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14093884496544902529118) (lf 6936642382528994508814) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10805797007) (lf 138547525812314) (lf 10805797007) (lf 10805797007)) (node (lf 139100906021045) (lf 8265105214304626065460) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332287299617) (lf 1022435872601735188) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293473) (lf 738671706910261268) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1368199) (lf 3490145) (lf 6494001599448057430048) (lf 1368199)) (node (lf 11342766245) (lf 963872580610506780) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 8855401027962940342330) (lf 14564270277) (lf 14564270277)) (node (lf 7315693613) (lf 846773493613166640) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187857) (lf 6040027141) (lf 7674674293757002055728) (lf 1187857)) (node (lf 8781442908838841073806) (lf 9297969755648862617644) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101206673) (lf 1035945570093285462) (lf 15101206673) (lf 15101206673)) (node (lf 2056371) (lf 666609714825691148) (lf 2056371) (lf 2056371))) (node (node (lf 5972893719) (lf 98964972961844) (lf 5972893719) (lf 5972893719)) (node (lf 34638307581975) (lf 8486430111093989425198) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272265) (lf 1022401787203895308) (lf 15101272265) (lf 15101272265)) (node (lf 139654890127584) (lf 7231844330904412749838) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 53328528777241) (lf 125352379449351) (lf 53328528777241) (lf 53328528777241)) (node (lf 12685025441) (lf 8486529193584326639668) (lf 12685025441) (lf 12685025441)) (node (lf 811043) (lf 1022435872735952918) (lf 811043) (lf 811043)) (node (lf 3457327) (lf 7969840197942238478356) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1384581) (lf 3285391) (lf 7969822190140798730272) (lf 1384581)) (node (lf 11611234443) (lf 1135020364117164060) (lf 11611234443) (lf 11611234443)) (node (lf 129756332376260) (lf 8486529196882861523002) (lf 129756332376260) (lf 129756332376260)) (node (lf 7584210991) (lf 1022439173552586808) (lf 7584210991) (lf 7584210991))) (node (node (lf 11879456909) (lf 131950455947292) (lf 7969840217733447778360) (lf 11879456909)) (node (lf 132503030849709) (lf 9371783753541599313964) (lf 132503030849709) (lf 132503030849709)) (node (lf 14161584277) (lf 125352379449434) (lf 14161584277) (lf 14161584277)) (node (lf 2007221) (lf 7674566187574735667212) (lf 2007221) (lf 2007221))) (node (node (lf 14564139161) (lf 102263641817146) (lf 14564139161) (lf 14564139161)) (node (lf 12416622745) (lf 1144009971320176686) (lf 12416622745) (lf 12416622745)) (node (lf 191323345518620) (lf 1022435872064864268) (lf 191323345518620) (lf 191323345518620)) (node (lf 3326217) (lf 7305739393590442262542) (lf 3326217) (lf 3326217))) (node (node (lf 12013854883) (lf 138547391594616) (lf 12013854883) (lf 12013854883)) (node (lf 1459205866317692932) (lf 1008908577555300406) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 131407143297191) (lf 1022425977399590938) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309881) (lf 7969714098252183502870) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 6936696432321592819738) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1026916379263352860) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 8053801014) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 892971) (lf 1022431475360464928) (lf 892971) (lf 892971))) (node (node (lf 13624270987) (lf 3416479) (lf 7674638258362913259556) (lf 13624270987)) (node (lf 97318390243469) (lf 123153356161052) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967695) (lf 1026933971449757774) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194321) (lf 1022431477776384068) (lf 16175194321) (lf 16175194321))) (node (node (lf 7748434236364146507923) (lf 1080958477495304236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 9371981911925203976236) (lf 12550824083) (lf 12550824083)) (node (lf 122610110882003) (lf 1080987063925211232) (lf 122610110882003) (lf 122610110882003)) (node (lf 1040507) (lf 8191183108030599725068) (lf 1040507) (lf 1040507))) (node (node (lf 4093878299) (lf 117656804606038) (lf 4093878299) (lf 4093878299)) (node (lf 33539064504349) (lf 98962086740020) (lf 33539064504349) (lf 33539064504349)) (node (lf 17114587343) (lf 720657310883774484) (lf 17114587343) (lf 17114587343)) (node (lf 3227927) (lf 8191048004439824875540) (lf 3227927) (lf 3227927)))) (node (node (node (lf 565253) (lf 3342681) (lf 7969840201240773361690) (lf 565253)) (node (lf 1035923583015338118) (lf 102258474139676) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973286983) (lf 1135033558256894006) (lf 5973286983) (lf 5973286983)) (node (lf 1958059) (lf 1022413883576811558) (lf 1958059) (lf 1958059))) (node (node (lf 9961448974183116652550) (lf 95666437472284) (lf 6936804525309719674918) (lf 9961448974183116652550)) (node (lf 61027123601455) (lf 139646433427484) (lf 61027123601455) (lf 61027123601455)) (node (lf 12396644407632502259728) (lf 1026938369496268886) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 679987) (lf 6789041407241773760524) (lf 679987) (lf 679987))) (node (node (lf 84023517546404981246148614) (lf 1135002772535476270) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 95665565122606) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061472918) (lf 1135033558257041510) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 115457101795695841518534718) (lf 8191020979543525720078) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14966595727) (lf 1035951068658057312) (lf 14966595727) (lf 14966595727)) (node (lf 16980091053) (lf 9371909858729212428340) (lf 16980091053) (lf 16980091053)) (node (lf 123710025179297) (lf 1022405086409916438) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227941) (lf 747678906165018644) (lf 3227941) (lf 3227941)))) (node (node (node (lf 335889) (lf 3424615) (lf 7969741125347505913888) (lf 335889)) (node (lf 12416524453) (lf 1035930175722176540) (lf 12416524453) (lf 12416524453)) (node (lf 1695947) (lf 1026922976333479994) (lf 1695947) (lf 1695947)) (node (lf 1974509) (lf 1022424879364341808) (lf 1974509) (lf 1974509))) (node (node (lf 5435957263) (lf 123151744991237) (lf 7305757426680649449520) (lf 5435957263)) (node (lf 1450033) (lf 1008900880973873196) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906933904) (lf 9372026971011221946454) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9224480056518695862450) (lf 8191029985643268849676) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3825475609) (lf 113258623778870) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730988573316399126) (lf 9371873826633658515502) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6376087579) (lf 1130491476795719692) (lf 6376087579) (lf 6376087579)) (node (lf 3260675) (lf 8191075022739054264334) (lf 3260675) (lf 3260675))) (node (node (lf 1297089471455658000) (lf 1144039658738401380) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1515697) (lf 9371972909123995729972) (lf 1515697) (lf 1515697)) (node (lf 1859747) (lf 1022407285701640218) (lf 1859747) (lf 1859747)) (node (lf 3244337) (lf 999880487445446676) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1646737) (lf 3482023) (lf 7969840204539308245024) (lf 1646737)) (node (lf 12550758563) (lf 1026938369496236060) (lf 12550758563) (lf 12550758563)) (node (lf 129755929673868) (lf 9371972912422530613306) (lf 129755929673868) (lf 129755929673868)) (node (lf 8523735119) (lf 1022424880169648188) (lf 8523735119) (lf 8523735119))) (node (node (lf 14027202705) (lf 9060679708) (lf 882808885621538876) (lf 14027202705)) (node (lf 11879686313) (lf 9298122878036193493036) (lf 11879686313) (lf 11879686313)) (node (lf 16443285653) (lf 126451891093594) (lf 16443285653) (lf 16443285653)) (node (lf 8121147479) (lf 6789140486433576091660) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738707987) (lf 1026922978682372154) (lf 50031738707987) (lf 50031738707987)) (node (lf 33539064422427) (lf 9371954891426951331886) (lf 33539064422427) (lf 33539064422427)) (node (lf 69825498701915) (lf 1022401787338113038) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260685) (lf 7969840194643703595022) (lf 3260685) (lf 3260685))) (node (node (lf 55528894341157) (lf 810742494416699420) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490495683) (lf 963883575726948406) (lf 13490495683) (lf 13490495683)) (node (lf 1071983720075411622) (lf 738678306463055904) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3473723) (lf 7674593214670058078230) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 548869) (lf 3350935) (lf 8191147084731138834454) (lf 548869)) (node (lf 99517145063587) (lf 1008900880973791260) (lf 99517145063587) (lf 99517145063587)) (node (lf 15369576645) (lf 1144027563506122806) (lf 15369576645) (lf 15369576645)) (node (lf 8121098343) (lf 828750299010629664) (lf 8121098343) (lf 8121098343))) (node (node (lf 1138699) (lf 3539315) (lf 999887084515213344) (lf 1138699)) (node (lf 26941055082509) (lf 1144031961552699420) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232238784527) (lf 1144016568390189114) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175194287) (lf 972880880249536572) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812127763) (lf 139646432673797) (lf 8191291220809935880252) (lf 1812127763)) (node (lf 16174686377) (lf 94566053789740) (lf 16174686377) (lf 16174686377)) (node (lf 134154513055892) (lf 1144046255204073562) (lf 134154513055892) (lf 134154513055892)) (node (lf 7986798679) (lf 747674508118507532) (lf 7986798679) (lf 7986798679))) (node (node (lf 12550627467) (lf 1135009369605242938) (lf 12550627467) (lf 12550627467)) (node (lf 94905178115550791936065562) (lf 9371972905825460846638) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825364451415) (lf 1022418280012775438) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260687) (lf 7674728318260832927758) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597575) (lf 3490127) (lf 6494001596149522546714) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 98959670804508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127007486173379) (lf 1080987063388209206) (lf 127007486173379) (lf 127007486173379)) (node (lf 811051) (lf 1130525562998865952) (lf 811051) (lf 811051))) (node (node (lf 80999653353768227677749252) (lf 3383707) (lf 7231952429390097743908) (lf 80999653353768227677749252)) (node (lf 6936768500368374268044) (lf 125352379449372) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405532684431) (lf 8486511193479468286030) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057660081) (lf 1022439174492110918) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10182836929063844724740) (lf 810743599364210734) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638464533) (lf 9372080991117006307372) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415303) (lf 9372081019704308629600) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056379) (lf 972854491232059404) (lf 2056379) (lf 2056379))) (node (node (lf 2214830093) (lf 123154362794074) (lf 2214830093) (lf 2214830093)) (node (lf 33538661785629) (lf 8855274923874838855732) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510338081) (lf 1022418280415428628) (lf 6510338081) (lf 6510338081)) (node (lf 3195163) (lf 720657308400746516) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1105927) (lf 3490139) (lf 8191327230915257237530) (lf 1105927)) (node (lf 335911) (lf 125351036895260) (lf 335911) (lf 335911)) (node (lf 5973352521) (lf 139646433427510) (lf 5973352521) (lf 5973352521)) (node (lf 1663147) (lf 1022424878693253158) (lf 1663147) (lf 1663147))) (node (node (lf 11745239183) (lf 3624108037) (lf 972868784883220518) (lf 11745239183)) (node (lf 91277957943849737030778894) (lf 8855220876281263800364) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16174948559) (lf 9298167937122211463254) (lf 16174948559) (lf 16174948559)) (node (lf 2007251) (lf 8190993956846249820172) (lf 2007251) (lf 2007251))) (node (node (lf 14429659287) (lf 927840488345157684) (lf 14429659287) (lf 14429659287)) (node (lf 9002857885867424759956) (lf 8855274920576303972398) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691900403601495359512) (lf 9372081028500401651824) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17114833121) (lf 6493947546356924235790) (lf 17114833121) (lf 17114833121))) (node (node (lf 87971266216078) (lf 1144037459580928096) (lf 87971266216078) (lf 87971266216078)) (node (lf 69823216705583) (lf 98964100300852) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709622460577) (lf 1022418280549646358) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211559) (lf 7674638249566820237332) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760605869320014184452) (lf 3228009) (lf 7305703374689027883040) (lf 79791760605869320014184452)) (node (lf 3959791659) (lf 963883575726948380) (lf 3959791659) (lf 3959791659)) (node (lf 14027415749) (lf 1144016568389943354) (lf 14027415749) (lf 14027415749)) (node (lf 2072813) (lf 846777891659677752) (lf 2072813) (lf 2072813))) (node (node (lf 5436088337) (lf 125353251864604) (lf 999895880608235568) (lf 5436088337)) (node (lf 11216124826914795126824) (lf 7600896322462261133356) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1761491) (lf 1035951066443415642) (lf 1761491) (lf 1761491)) (node (lf 8389566517) (lf 7969687071156861091852) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416393367) (lf 8926462006) (lf 12416393367) (lf 12416393367)) (node (lf 66524279136297) (lf 9298122879135705120814) (lf 66524279136297) (lf 66524279136297)) (node (lf 50033349713947) (lf 1022418279878557708) (lf 50033349713947) (lf 50033349713947)) (node (lf 3547567) (lf 7969741115451901263886) (lf 3547567) (lf 3547567))) (node (node (lf 15100813457) (lf 1135033558861054054) (lf 15100813457) (lf 15100813457)) (node (lf 4765294659) (lf 1080962874669400116) (lf 4765294659) (lf 4765294659)) (node (lf 1099008066820260004) (lf 1022418280818081818) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3408183) (lf 6936669408524805292054) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548871) (lf 3227973) (lf 7674692293861860409366) (lf 548871)) (node (lf 99517413531813) (lf 94566053412892) (lf 99517413531813) (lf 99517413531813)) (node (lf 47834058006599) (lf 1080981565829988406) (lf 47834058006599) (lf 47834058006599)) (node (lf 8121000009) (lf 1022420480244023328) (lf 8121000009) (lf 8121000009))) (node (node (lf 5033385995) (lf 3424633) (lf 7674737335355692335136) (lf 5033385995)) (node (lf 90673421184014633310388236) (lf 131948912263196) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912858300615) (lf 8412679181188222074958) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718415) (lf 124807723647038) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013707411) (lf 810742499986800684) (lf 999913472794427454) (lf 12013707411)) (node (lf 3691421747) (lf 9298167914032467279916) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721031) (lf 8486529217773582450784) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783959) (lf 6936768482219049484300) (lf 17114783959) (lf 17114783959))) (node (node (lf 33537319477275) (lf 113258623877198) (lf 33537319477275) (lf 33537319477275)) (node (lf 1126003273486450858) (lf 9371981913024715604014) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123710025162959) (lf 1022424877082640398) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195157) (lf 8191327224318187470862) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3342673) (lf 792718200973688858) (lf 1335443)) (node (lf 127004935774371) (lf 1008905279020367900) (lf 127004935774371) (lf 127004935774371)) (node (lf 8486430125394151096454) (lf 1035953265466703926) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941731) (lf 1022420480512458788) (lf 1941731) (lf 1941731))) (node (node (lf 9887652997286160605188) (lf 3506559) (lf 7969840206738331500580) (lf 9887652997286160605188)) (node (lf 8707709974640019669132) (lf 126451891093532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781587041621250719886) (lf 9298185947122674466894) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 958563) (lf 1022439175700070488) (lf 958563) (lf 958563))) (node (node (lf 10268876947) (lf 927837189676056622) (lf 10268876947) (lf 10268876947)) (node (lf 93091568025196665124454420) (lf 9371756733043346669614) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 118211661586583) (lf 9298240002412830916708) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980484285) (lf 8191327223218675843084) (lf 16980484285) (lf 16980484285))) (node (node (lf 4093878293) (lf 8053800967) (lf 4093878293) (lf 4093878293)) (node (lf 12685107381) (lf 8486430114392524308532) (lf 12685107381) (lf 12685107381)) (node (lf 6510288977) (lf 1022424877485293588) (lf 6510288977) (lf 6510288977)) (node (lf 3211553) (lf 8191075026037589147668) (lf 3211553) (lf 3211553)))) (node (node (node (lf 581639) (lf 3318163) (lf 738678303980027936) (lf 581639)) (node (lf 3825606697) (lf 138546787041308) (lf 3825606697) (lf 3825606697)) (node (lf 14027399367) (lf 9371873833230728282170) (lf 14027399367) (lf 14027399367)) (node (lf 8389533805) (lf 1022439172344627238) (lf 8389533805) (lf 8389533805))) (node (node (lf 113811198697611) (lf 102263641554972) (lf 6936804530807277813808) (lf 113811198697611)) (node (lf 131403384938639) (lf 810742496966901804) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206729) (lf 1026938370838528086) (lf 15101206729) (lf 15101206729)) (node (lf 2023635) (lf 6493920523659648335884) (lf 2023635) (lf 2023635))) (node (node (lf 1677910037) (lf 1026919680147488820) (lf 1677910037) (lf 1677910037)) (node (lf 34638441930791) (lf 927837186790375470) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384969) (lf 1022395190134030348) (lf 14564384969) (lf 14564384969)) (node (lf 2072817) (lf 6125039686479826386958) (lf 2072817) (lf 2072817))) (node (node (lf 122056529330318) (lf 1080989262411497479) (lf 122056529330318) (lf 122056529330318)) (node (lf 12685090993) (lf 8855446060660679245876) (lf 12685090993) (lf 12685090993)) (node (lf 827491) (lf 1022424877619511318) (lf 827491) (lf 827491)) (node (lf 3440941) (lf 7969822183543728963604) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1646727) (lf 3359083) (lf 6936804522011184791584) (lf 1646727)) (node (lf 11745468587) (lf 1035941170838618140) (lf 11745468587) (lf 11745468587)) (node (lf 14027366541) (lf 1008908579166224442) (lf 14027366541) (lf 14027366541)) (node (lf 7584211047) (lf 1022425979412856888) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456911) (lf 126452897726492) (lf 8191327243009885143088) (lf 11879456911)) (node (lf 97318524526761) (lf 8855274919476792344620) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134419) (lf 1144037459110920282) (lf 14430134419) (lf 14430134419)) (node (lf 16980549813) (lf 6936696424625011425292) (lf 16980549813) (lf 16980549813))) (node (node (lf 14563877013) (lf 927843786880041018) (lf 14563877013) (lf 14563877013)) (node (lf 11511308765289750265880) (lf 1080959575597465646) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8389353501) (lf 1022424876948422668) (lf 8389353501) (lf 8389353501)) (node (lf 3227913) (lf 7969786151448175050766) (lf 3227913) (lf 3227913))) (node (node (lf 11476967587) (lf 1135039055815114757) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 1144013269855305780) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 124804905025562) (lf 1892455) (lf 1892455)) (node (lf 3178809) (lf 720658407912374294) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 286739) (lf 3162439) (lf 999881586957074454) (lf 286739)) (node (lf 8412526037914533249156) (lf 837765192095219740) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98530627489893313900199942) (lf 125351037190198) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282160192310947151912) (lf 882793494539173920) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 13624254603) (lf 3219847) (lf 8191327234213792120864) (lf 13624254603)) (node (lf 95119232770189) (lf 1026943867054456860) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858267791) (lf 9298122896727891165262) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 122052435230782) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 94567060422700) (lf 8191291225207982391364) (lf 14161207443)) (node (lf 12148170915) (lf 9371972904725949218860) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151174) (lf 8855473106447699329120) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8120901689) (lf 7969786150348663422988) (lf 8120901689) (lf 8120901689))) (node (node (lf 1946378261) (lf 1026933973664432206) (lf 1946378261) (lf 1946378261)) (node (lf 1126002723126591642) (lf 1144009971320422446) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 140202699579599) (lf 1022439170734014478) (lf 140202699579599) (lf 140202699579599)) (node (lf 3326229) (lf 5903651739295679725588) (lf 3326229) (lf 3326229)))) (node (node (node (lf 106501) (lf 3227993) (lf 8191183115727181119514) (lf 106501)) (node (lf 8486285992611741450374) (lf 98964099989532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 1144039658134208566) (lf 1646665) (lf 1646665)) (node (lf 1958115) (lf 1022431475628900388) (lf 1958115) (lf 1958115))) (node (node (lf 774698310208405636) (lf 126452897726469) (lf 6789194543922755797030) (lf 774698310208405636)) (node (lf 34637904994343) (lf 1135039055815114780) (lf 34637904994343) (lf 34637904994343)) (node (lf 1712209) (lf 1144027563506466894) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 6051171644292049518604) (lf 974899) (lf 974899))) (node (node (lf 1237015) (lf 1035923580867362862) (lf 1237015) (lf 1237015)) (node (lf 103915996995733) (lf 1026916379263418414) (lf 103915996995733) (lf 103915996995733)) (node (lf 8191327264458147414166) (lf 9372081021903331885156) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14093884496544902529086) (lf 666610814337318926) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14966595739) (lf 139646903238746) (lf 14966595739) (lf 14966595739)) (node (lf 139100906021037) (lf 8855401024664405458996) (lf 139100906021037) (lf 139100906021037)) (node (lf 12986944728738332016672) (lf 1022439171136667668) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3326241) (lf 7231862348601457147924) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1630343) (lf 3375461) (lf 6789149504627947126816) (lf 1630343)) (node (lf 11879653543) (lf 102260621656092) (lf 11879653543) (lf 11879653543)) (node (lf 14564335817) (lf 963872582892437562) (lf 14564335817) (lf 14564335817)) (node (lf 8389500973) (lf 1022420481317765168) (lf 8389500973) (lf 8389500973))) (node (node (lf 1140973581) (lf 8926216220) (lf 8191183127821809025072) (lf 1140973581)) (node (lf 1071953480082866318) (lf 9371756731943835041836) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 16174948497) (lf 9298194958719975735382) (lf 16174948497) (lf 16174948497)) (node (lf 1859795) (lf 7674512144379207122956) (lf 1859795) (lf 1859795))) (node (node (lf 2214797333) (lf 1135006071070359604) (lf 2214797333) (lf 2214797333)) (node (lf 93696104730989123407855654) (lf 8855364992568851546158) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272217) (lf 1130488178260787212) (lf 15101272217) (lf 15101272217)) (node (lf 3162371) (lf 7305631307199385174030) (lf 3162371) (lf 3162371))) (node (node (lf 1297054836503805968) (lf 1135032459349426276) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1548465) (lf 8855464075059188760628) (lf 1548465) (lf 1548465)) (node (lf 1876195) (lf 1022439171270885398) (lf 1876195) (lf 1876195)) (node (lf 3522863) (lf 8191201126827155750932) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1646725) (lf 3375473) (lf 8191183119025716002848) (lf 1646725)) (node (lf 11745452195) (lf 1144027563506122780) (lf 11745452195) (lf 11745452195)) (node (lf 114362766885004) (lf 8855464078357723643962) (lf 114362766885004) (lf 114362766885004)) (node (lf 8523735143) (lf 103360737296444) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940557) (lf 8053293061) (lf 8191201146618365050936) (lf 14026940557)) (node (lf 11879702697) (lf 9298086849239174463532) (lf 11879702697) (lf 11879702697)) (node (lf 16443449541) (lf 1135032458745249882) (lf 16443449541) (lf 16443449541)) (node (lf 2023543) (lf 7969714092754625363980) (lf 2023543) (lf 2023543))) (node (node (lf 7969822190145161576596) (lf 1008908580038639674) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101716906541208) (lf 8486511175887282241582) (lf 101716906541208) (lf 101716906541208)) (node (lf 1826911) (lf 1022439170599796748) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 8191183109130111352846) (lf 3178765) (lf 3178765))) (node (node (lf 12013887651) (lf 139646903238776) (lf 12013887651) (lf 12013887651)) (node (lf 11953940559313576148996) (lf 1080966172666970166) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 135805189808295) (lf 1022431474957811738) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359035) (lf 7231862349700968775702) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 720660606935629850) (lf 1204357)) (node (lf 30239724216359) (lf 1080959575597105180) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821735768159698950) (lf 138546787336246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 909411) (lf 1130517866417356832) (lf 909411) (lf 909411))) (node (node (lf 11476885643) (lf 3441021) (lf 7969786163542802956324) (lf 11476885643)) (node (lf 103915728511117) (lf 1135030259721961500) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609439695047) (lf 1080977167783510094) (lf 122609439695047) (lf 122609439695047)) (node (lf 16175194289) (lf 1022435875822960708) (lf 16175194289) (lf 16175194289))) (node (node (lf 1220629) (lf 1080958476085460999) (lf 1220629) (lf 1220629)) (node (lf 837768498751226002) (lf 9298239971626505338924) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311441748167) (lf 9298240000213807661152) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007707) (lf 846753699920838668) (lf 1007707) (lf 1007707))) (node (node (lf 18143888187405) (lf 1026938371845161046) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860085) (lf 1008905279020384308) (lf 68723570860085) (lf 68723570860085)) (node (lf 1144037465621446862) (lf 1022405086275698708) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3277079) (lf 6051252713483388846100) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1155205) (lf 3359067) (lf 8191201130125690634266) (lf 1155205)) (node (lf 1384489) (lf 113254932594716) (lf 1384489) (lf 1384489)) (node (lf 598087) (lf 1144040757645852726) (lf 598087) (lf 598087)) (node (lf 1859787) (lf 1022418281623388198) (lf 1859787) (lf 1859787))) (node (node (lf 9961593089371192508422) (lf 98959536390149) (lf 828753595062485030) (lf 9961593089371192508422)) (node (lf 34637770711055) (lf 1144052852273938460) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396716465226540187664) (lf 1080981565830021206) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 111830139851395718072385586) (lf 6936615359831718608908) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10256777044238889312262) (lf 1144009971319816197) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 134702591025317) (lf 1135002771930923054) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 1144040757646000230) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783983) (lf 5903633721598635327502) (lf 17114783983) (lf 17114783983))) (node (node (lf 10403111055) (lf 1135030259721961477) (lf 10403111055) (lf 10403111055)) (node (lf 139100905971885) (lf 1008905279020679220) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101321425) (lf 1130491477466808342) (lf 15101321425) (lf 15101321425)) (node (lf 3260709) (lf 6789194534027151147028) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598033) (lf 3457383) (lf 6789194540624220913696) (lf 598033)) (node (lf 12416589993) (lf 1080966172666970140) (lf 12416589993) (lf 12416589993)) (node (lf 1663171) (lf 1035930175722438714) (lf 1663171) (lf 1663171)) (node (lf 16175177901) (lf 1022425978875985968) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731789) (lf 123154228576284) (lf 7674692308155511570480) (lf 2214731789)) (node (lf 26941189365777) (lf 1026915279751790636) (lf 26941189365777) (lf 26941189365777)) (node (lf 1728595) (lf 1135024762164019286) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 5903651734897633214476) (lf 8389599349) (lf 8389599349))) (node (node (lf 5972959257) (lf 8926216246) (lf 5972959257) (lf 5972959257)) (node (lf 1515577) (lf 963865983809404974) (lf 1515577) (lf 1515577)) (node (lf 6107586587) (lf 1022407284762116108) (lf 6107586587) (lf 6107586587)) (node (lf 3293443) (lf 6936714440123032567822) (lf 3293443) (lf 3293443))) (node (node (lf 1297089471455625232) (lf 1080990363332509798) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1515681) (lf 8855473082258443518004) (lf 1515681) (lf 1515681)) (node (lf 1876069) (lf 1130493676758532122) (lf 1876069) (lf 1876069)) (node (lf 3260721) (lf 7674737328758622568468) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1384601) (lf 3359091) (lf 8191201133424225517600) (lf 1384601)) (node (lf 12550758539) (lf 1035945568885194780) (lf 12550758539) (lf 12550758539)) (node (lf 129756332327052) (lf 9298194943326812946490) (lf 129756332327052) (lf 129756332327052)) (node (lf 8523735087) (lf 891816086956720188) (lf 8523735087) (lf 8523735087))) (node (node (lf 7674638256168252850316) (lf 138546786828293) (lf 936852081955291196) (lf 7674638256168252850316)) (node (lf 132503030833321) (lf 1008900880974168108) (lf 132503030833321) (lf 132503030833321)) (node (lf 134154915823812) (lf 1135033558256894042) (lf 134154915823812) (lf 134154915823812)) (node (lf 8121147447) (lf 738667308863750156) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738707979) (lf 1080966174076698682) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638576050203) (lf 8486529190285791756334) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690001999) (lf 1022405085873045518) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293453) (lf 8191201123528620867598) (lf 3293453) (lf 3293453))) (node (node (lf 88253503491431971867082756) (lf 94561624227868) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1614019) (lf 113255738097718) (lf 1614019) (lf 1614019)) (node (lf 9076870067985174806694) (lf 1022407286104293408) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506491) (lf 6936768487716607623190) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 6936804516513626652694) (lf 90119)) (node (lf 99517413499043) (lf 1026915279751708700) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369576645) (lf 117653784674358) (lf 15369576645) (lf 15369576645)) (node (lf 7584145481) (lf 1022418281220735008) (lf 7584145481) (lf 7584145481))) (node (node (lf 1006739467) (lf 3252619) (lf 7305793446681575456800) (lf 1006739467)) (node (lf 33538393350157) (lf 123151745499164) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232104501263) (lf 9372080998813587701818) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718439) (lf 1022435875286089788) (lf 17114718439) (lf 17114718439))) (node (node (lf 5570256915) (lf 139646903238684) (lf 8191327249606954909756) (lf 5570256915)) (node (lf 16174686353) (lf 1135001672419590188) (lf 16174686353) (lf 16174686353)) (node (lf 134154915709076) (lf 138546787582042) (lf 134154915709076) (lf 134154915709076)) (node (lf 7986798647) (lf 7969741114352389636108) (lf 7986798647) (lf 7986798647))) (node (node (lf 102264984453258) (lf 1144016568860000314) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178124557991190806554) (lf 8855473078959908634670) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825364451407) (lf 846754801915494414) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293455) (lf 8191237152325639897102) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204363) (lf 3178833) (lf 747682204699901978) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 837768490630152220) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023044291) (lf 123153356161078) (lf 127008023044291) (lf 127008023044291)) (node (lf 614443) (lf 1022408385884373028) (lf 614443) (lf 614443))) (node (node (lf 9887580933094851559428) (lf 3408255) (lf 7674674287159932289060) (lf 9887580933094851559428)) (node (lf 8707709976289488486564) (lf 1135032458745249820) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131406606491791) (lf 8855446074954330406990) (lf 131406606491791) (lf 131406606491791)) (node (lf 16174948529) (lf 1022435876628267088) (lf 16174948529) (lf 16174948529))) (node (node (lf 10182836931262867980292) (lf 810743599498428462) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 33538661720085) (lf 810743596478529582) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 1035953266674679908) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 999876089398935564) (lf 2072701) (lf 2072701))) (node (node (lf 4093911069) (lf 126452897726554) (lf 4093911069) (lf 4093911069)) (node (lf 68723570810925) (lf 9297996781644673400884) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690018385) (lf 846758100450377748) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244315) (lf 7305631310497920057364) (lf 3244315) (lf 3244315)))) (node (node (node (lf 122887) (lf 3539291) (lf 6493992592248802672672) (lf 122887)) (node (lf 3288670245) (lf 126450682740764) (lf 3288670245) (lf 3288670245)) (node (lf 663625) (lf 1144052852273938486) (lf 663625) (lf 663625)) (node (lf 9224444023323630321834) (lf 1022425978204897318) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13892722831) (lf 9060139036) (lf 999890383050096678) (lf 13892722831)) (node (lf 97318524510351) (lf 9371729710346070769708) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448465) (lf 9371954913417183887446) (lf 14027448465) (lf 14027448465)) (node (lf 2007219) (lf 5534689831825006821388) (lf 2007219) (lf 2007219))) (node (node (lf 14429642899) (lf 98964972716084) (lf 14429642899) (lf 14429642899)) (node (lf 9002839869819446395028) (lf 837765196256067630) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103972048137830297584074776) (lf 1144052852273938552) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2089213) (lf 693632412101591054) (lf 2089213) (lf 2089213))) (node (node (lf 999887088542466190) (lf 1035953267547095140) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 69823216672815) (lf 1135006070466101300) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101272225) (lf 846759199962005526) (lf 15101272225) (lf 15101272225)) (node (lf 3227943) (lf 8191147083631627206676) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1187975) (lf 3260777) (lf 7674638256163890004000) (lf 1187975)) (node (lf 3959808043) (lf 113255738097692) (lf 3959808043) (lf 3959808043)) (node (lf 14027415693) (lf 8412724206189379584058) (lf 14027415693) (lf 14027415693)) (node (lf 16980484269) (lf 1022420481854636088) (lf 16980484269) (lf 16980484269))) (node (node (lf 5436219409) (lf 125351036682247) (lf 8191237171017337569328) (lf 5436219409)) (node (lf 11216124826914795126800) (lf 837764094731173932) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728707) (lf 1080987063388209242) (lf 1728707) (lf 1728707)) (node (lf 7852564533) (lf 8191048000041778364428) (lf 7852564533) (lf 7852564533))) (node (node (lf 14563877015) (lf 138547391594550) (lf 14563877015) (lf 14563877015)) (node (lf 66524279136281) (lf 1008901980485795886) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825607806998102042) (lf 846753702403866636) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3383707) (lf 8191102044336818536462) (lf 3383707) (lf 3383707))) (node (node (lf 1843361) (lf 1135033558995271782) (lf 1843361) (lf 1843361)) (node (lf 5570650179) (lf 9298239976024551850036) (lf 5570650179) (lf 5570650179)) (node (lf 1062975421309026468) (lf 1130504671874973722) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3424567) (lf 6125039690877872898070) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155659) (lf 3260741) (lf 7969840199041750106134) (lf 155659)) (node (lf 125906229502117) (lf 1135001672419213340) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630151028807) (lf 117655797940278) (lf 56630151028807) (lf 56630151028807)) (node (lf 8120999977) (lf 87967574507552) (lf 8120999977) (lf 8120999977))) (node (node (lf 9597722763) (lf 3449251) (lf 8191246169420499304480) (lf 9597722763)) (node (lf 90673421238059478307651596) (lf 8053800988) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912858300559) (lf 8486466157483194499150) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718383) (lf 124807857881150) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161191059) (lf 94566925910060) (lf 999917870841004094) (lf 14161191059)) (node (lf 3959857203) (lf 9371954890327439704108) (lf 3959857203) (lf 3959857203)) (node (lf 52232775720983) (lf 8855464099248444571744) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781975) (lf 792710504392294412) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214830107) (lf 113258758094926) (lf 2214830107) (lf 2214830107)) (node (lf 1126003273486450842) (lf 9298239972726016966702) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101321431) (lf 1022425976594284558) (lf 15101321431) (lf 15101321431)) (node (lf 3227925) (lf 5903633724897170210836) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597587) (lf 3424599) (lf 8191147086930162090010) (lf 1597587)) (node (lf 127005338443943) (lf 1026919677798285340) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466154191170060422) (lf 1080989262411497526) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056429) (lf 124805576114212) (lf 2056429) (lf 2056429))) (node (node (lf 9731940491) (lf 3539327) (lf 8191201135623248773156) (lf 9731940491)) (node (lf 8707709976289488437388) (lf 1135033558256893980) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125297806) (lf 9298239990318203011150) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 958515) (lf 1130525566756962392) (lf 958515) (lf 958515))) (node (node (lf 12147925139) (lf 1008901982968873006) (lf 12147925139) (lf 12147925139)) (node (lf 101716973740197) (lf 963865983540707374) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976533143) (lf 9372026978707803340900) (lf 122609976533143) (lf 122609976533143)) (node (lf 1139548161054703804) (lf 5903624714399380570126) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 4093878285) (lf 9060679770) (lf 4093878285) (lf 4093878285)) (node (lf 12685107373) (lf 9298086853637220974644) (lf 12685107373) (lf 12685107373)) (node (lf 6510288929) (lf 1022425976996937748) (lf 6510288929) (lf 6510288929)) (node (lf 3244321) (lf 6493992585651732906004) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1171591) (lf 3342687) (lf 7305649331493499338784) (lf 1171591)) (node (lf 401449) (lf 139646432886812) (lf 401449) (lf 401449)) (node (lf 14564270279) (lf 963872580879171642) (lf 14564270279) (lf 14564270279)) (node (lf 7584194605) (lf 828759095103651888) (lf 7584194605) (lf 7584194605))) (node (node (lf 13892968591) (lf 113258757996572) (lf 828759092620623920) (lf 13892968591)) (node (lf 792729753094504590) (lf 8264952087519248678956) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 16174948553) (lf 9298185951520720978006) (lf 16174948553) (lf 16174948553)) (node (lf 2023603) (lf 6789068428839538032652) (lf 2023603) (lf 2023603))) (node (node (lf 2214797335) (lf 1035926879402246196) (lf 2214797335) (lf 2214797335)) (node (lf 34638441930775) (lf 8265069182209072152622) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564384921) (lf 1022398488668962828) (lf 14564384921) (lf 14564384921)) (node (lf 2072801) (lf 6493974567954688507918) (lf 2072801) (lf 2072801))) (node (node (lf 122056126677134) (lf 125352379449349) (lf 122056126677134) (lf 122056126677134)) (node (lf 12685090977) (lf 9298167918430513791028) (lf 12685090977) (lf 12685090977)) (node (lf 843875) (lf 1022425977131155478) (lf 843875) (lf 843875)) (node (lf 3457325) (lf 846758097967349780) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1187973) (lf 3391851) (lf 828750296527601696) (lf 1187973)) (node (lf 11611234467) (lf 1080977167783411740) (lf 11611234467) (lf 11611234467)) (node (lf 15906513037) (lf 9298167921729048674362) (lf 15906513037) (lf 15906513037)) (node (lf 8523751535) (lf 1022431476971077688) (lf 8523751535) (lf 8523751535))) (node (node (lf 14026940559) (lf 131950321729564) (lf 846777889176649784) (lf 14026940559)) (node (lf 11879702701) (lf 837764096744439852) (lf 11879702701) (lf 11879702701)) (node (lf 14564352197) (lf 1035953265466703962) (lf 14564352197) (lf 14564352197)) (node (lf 2007269) (lf 720652910354235404) (lf 2007269) (lf 2007269))) (node (node (lf 12416458905) (lf 963872583899070522) (lf 12416458905) (lf 12416458905)) (node (lf 11511308765289616048152) (lf 95665565417518) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8389402653) (lf 1022425976460066828) (lf 8389402653) (lf 8389402653)) (node (lf 3260681) (lf 8191147080333092323342) (lf 3260681) (lf 3260681))) (node (node (lf 12013838499) (lf 1135039056419192944) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 9372080995515052818484) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6912794663) (lf 1022424877887946778) (lf 6912794663) (lf 6912794663)) (node (lf 3227961) (lf 7305631311597431685142) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 548883) (lf 3211591) (lf 8191291199919214952470) (lf 548883)) (node (lf 8412526040113556504708) (lf 95663551791132) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 126450683035702) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196221107966115880) (lf 1022424878290599968) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 10403045515) (lf 3375485) (lf 6789194542823244169252) (lf 10403045515)) (node (lf 103915460059277) (lf 1035951066443415580) (lf 103915460059277) (lf 103915460059277)) (node (lf 131406606508239) (lf 9371909873022863589454) (lf 131406606508239) (lf 131406606508239)) (node (lf 7583965233) (lf 124809468690494) (lf 7583965233) (lf 7583965233))) (node (node (lf 12013756563) (lf 1008900883457245228) (lf 8191327260602071187536) (lf 12013756563)) (node (lf 12148170899) (lf 8855473077860397006892) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 9298194964217533874272) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872496543863466033208) (lf 8191147079233580695564) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 33537051025421) (lf 1135020364721520718) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548349) (lf 9372080992216517935150) (lf 1548349) (lf 1548349)) (node (lf 14967038159) (lf 1022399588717477908) (lf 14967038159) (lf 14967038159)) (node (lf 3162391) (lf 6789095454835348815892) (lf 3162391) (lf 3162391)))) (node (node (node (lf 172037) (lf 3277145) (lf 846761396502233114) (lf 172037)) (node (lf 1035920284480454790) (lf 1135006070465789980) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4899528773) (lf 1080990361923141686) (lf 4899528773) (lf 4899528773)) (node (lf 2056431) (lf 1022435873675477028) (lf 2056431) (lf 2056431))) (node (node (lf 1171471) (lf 131950455947269) (lf 6936768496512700645414) (lf 1171471)) (node (lf 26941189316623) (lf 1144046255204073500) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192783) (lf 9372081009808703979598) (lf 62128917192783) (lf 62128917192783)) (node (lf 811091) (lf 6124958620587021942796) (lf 811091) (lf 811091))) (node (node (lf 10256632912558071889926) (lf 1080959577006932014) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 99517816152213) (lf 1035923578652377134) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571222) (lf 9298240003512342544486) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14093884496544902398014) (lf 7231790287708884205582) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10805764239) (lf 1026943869269082208) (lf 10805764239) (lf 10805764239)) (node (lf 12685058221) (lf 963869284357554228) (lf 12685058221) (lf 12685058221)) (node (lf 123710025179345) (lf 1022401787874983958) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178789) (lf 7674584206371291693076) (lf 3178789) (lf 3178789)))) (node (node (node (lf 139271) (lf 3457381) (lf 747685503234785312) (lf 139271)) (node (lf 12416524455) (lf 1008908577555300380) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 9298122885732774887482) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 1130506872374657072) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731791) (lf 6040027143) (lf 846773491130138672) (lf 2214731791)) (node (lf 1071953480082833550) (lf 837764092583657516) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 132506252353737) (lf 1080981566367072342) (lf 132506252353737) (lf 132506252353737)) (node (lf 1859763) (lf 8191020978444014092300) (lf 1859763) (lf 1859763))) (node (node (lf 3825410069) (lf 1135006071204577332) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730989123407855638) (lf 927837188803641390) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008925627905540248) (lf 720652912837263372) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3195139) (lf 7674566188674247294990) (lf 3195139) (lf 3195139))) (node (node (lf 10625756950164750401552) (lf 1135032459483644004) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1548449) (lf 1026919679140855860) (lf 1548449) (lf 1548449)) (node (lf 1892579) (lf 1022405086678351898) (lf 1892579) (lf 1892579)) (node (lf 3178801) (lf 891794094777942036) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1253521) (lf 3408241) (lf 846764695037116448) (lf 1253521)) (node (lf 12550791339) (lf 117653784674332) (lf 12550791339) (lf 12550791339)) (node (lf 1062963874826322060) (lf 1026922977675739194) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7449927759) (lf 124807186726972) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879587985) (lf 8926461980) (lf 999900278654746680) (lf 11879587985)) (node (lf 11879702673) (lf 963864884297777196) (lf 11879702673) (lf 11879702673)) (node (lf 14564237461) (lf 1144039658134208602) (lf 14564237461) (lf 14564237461)) (node (lf 8523817079) (lf 8191075021639542636556) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269787) (lf 1008908580172857402) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 8855446057362144362542) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 1022398488803180558) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195149) (lf 846754799432466446) (lf 3195149) (lf 3195149))) (node (node (lf 8338730055520019054755) (lf 1144052852743716988) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1459221259480481796) (lf 102262634922038) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1108016365720846534) (lf 1022435873004388378) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391803) (lf 6936723451720333836310) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 7969714100451206758426) (lf 1335429)) (node (lf 30239724199971) (lf 95665565057052) (lf 30239724199971) (lf 30239724199971)) (node (lf 118211393167559) (lf 139646433181750) (lf 118211393167559) (lf 118211393167559)) (node (lf 909387) (lf 1022435873407041568) (lf 909387) (lf 909387))) (node (node (lf 13624369291) (lf 3473789) (lf 8191147092427720228900) (lf 13624369291)) (node (lf 103915460010125) (lf 1144037459110920220) (lf 103915460010125) (lf 103915460010125)) (node (lf 113813078204559) (lf 113257751461966) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507191877809) (lf 1022439174357893188) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 29139004497941) (lf 94566926450732) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 9372026947921477763116) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 9372026976508780085344) (lf 122610110881991) (lf 122610110881991)) (node (lf 1007675) (lf 7674692288364302270476) (lf 1007675) (lf 1007675))) (node (node (lf 33537319477269) (lf 1035945571099918422) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064438813) (lf 1135006070465806388) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843297) (lf 1022407285298987028) (lf 1843297) (lf 1843297)) (node (lf 3293463) (lf 6493974571253223391252) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1220741) (lf 3391835) (lf 972862187813453850) (lf 1220741)) (node (lf 2751782949) (lf 117653515976732) (lf 2751782949) (lf 2751782949)) (node (lf 5436416069) (lf 1135039055815114806) (lf 5436416069) (lf 5436416069)) (node (lf 1859755) (lf 846767996055027750) (lf 1859755) (lf 1859755))) (node (node (lf 81605370723237347941498886) (lf 98964972404764) (lf 7674674288259443916838) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169894) (lf 783720896786710572) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396716473473078771728) (lf 117655797973078) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023669) (lf 639588117061419020) (lf 2023669) (lf 2023669))) (node (node (lf 10256777044238822162438) (lf 1144009971790233646) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 103915996881045) (lf 837765194242801710) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 9372081023002843512934) (lf 1777753) (lf 1777753)) (node (lf 17114783967) (lf 7305586271203111387150) (lf 17114783967) (lf 17114783967))) (node (node (lf 14966546583) (lf 1135030260326170720) (lf 14966546583) (lf 14966546583)) (node (lf 1135011022429913260) (lf 1026919677798596660) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 123710025113761) (lf 1022407285433204758) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309861) (lf 6936768486617095995412) (lf 3309861) (lf 3309861)))) (node (node (node (lf 335897) (lf 3539303) (lf 6936768493214165762080) (lf 335897)) (node (lf 828759099802173604) (lf 102262634922012) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1663115) (lf 1080966172667232314) (lf 1663115) (lf 1663115)) (node (lf 16980484325) (lf 1022431476434206768) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288473613) (lf 123151744991239) (lf 7969840213335401267248) (lf 3288473613)) (node (lf 62125695688749) (lf 1080958476085542956) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107619411) (lf 1144031961552978006) (lf 6107619411) (lf 6107619411)) (node (lf 8121131109) (lf 6789095450437302304780) (lf 8121131109) (lf 8121131109))) (node (node (lf 5973155865) (lf 123154228576310) (lf 5973155865) (lf 5973155865)) (node (lf 31339772813353) (lf 8265105211006091182126) (lf 31339772813353) (lf 31339772813353)) (node (lf 6107521051) (lf 1022408384273760268) (lf 6107521051) (lf 6107521051)) (node (lf 3326211) (lf 7305649321597894688782) (lf 3326211) (lf 3326211))) (node (node (lf 10625756950164750401552) (lf 1080990361923141639) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1450145) (lf 1035926878395613236) (lf 1450145) (lf 1450145)) (node (lf 6778560549) (lf 1022408385213284378) (lf 6778560549) (lf 6778560549)) (node (lf 3309873) (lf 8191246162823429537812) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646745) (lf 3391859) (lf 891800691847708704) (lf 1646745)) (node (lf 6862972516324592599178) (lf 1080981565829988380) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 9298239979323086733370) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 1022425979681292348) (lf 7449731119) (lf 7449731119))) (node (node (lf 1204243) (lf 138547391594524) (lf 972880879511126076) (lf 1204243)) (node (lf 11879686289) (lf 1026915279752085548) (lf 11879686289) (lf 11879686289)) (node (lf 118761350267028) (lf 1144040757645852762) (lf 118761350267028) (lf 118761350267028)) (node (lf 8523800679) (lf 7231862344203410636812) (lf 8523800679) (lf 8523800679))) (node (node (lf 10404224881745549475850) (lf 1080966174210916410) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 94905178124558541550665770) (lf 8855464071760653877294) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701911) (lf 1022407284896333838) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162383) (lf 972855590743687182) (lf 3162383) (lf 3162383))) (node (node (lf 88255274378863047984037892) (lf 837764092583575580) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369543875) (lf 1008919572671742006) (lf 15369543875) (lf 15369543875)) (node (lf 7584145509) (lf 1022408385615937568) (lf 7584145509) (lf 7584145509)) (node (lf 3522875) (lf 792716001950433302) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p36182 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x499e027805305a5499632981fb0515498e38e871b1a154976930925ca43700ac231921aa4c3160492fc57b19414976654858719d5496e227845307dd4966341845b095d41d60d081a51dad41468288fad064a41d292bceef03563e927ebcf351fb2120c7eb5255a0fe3d4424190808ecf1c643b35253878a0f044b45251921e242c1e08910a49f1b8c133924b878a492a926c301055d492e33e87358e321cd28bec15722f9492637186510e531c643945247860209c415447cf90f61f3a922c03d0086134423e51858322375a898c26722613bf601f803d00823bf239ac729230a1cd2411c87b104543ee2ef90faa487161439952418fea3bb40c8901a8feb06240ce8ee08ecf1d9c3fa451d8a3a1b6a91fc71f04ce0f041bf4efd9f6641340ce8efca47b00f402082f304da0aa291dc7d30ff50e561638394a44b019491280ac90af1a042fc477f90f6215a05ec04711261dfc05e5239808e02f291bc1dd105621cc3d8476d910e1db40325235905a075c40287b4a467059404152318a3e149c0e6522f83ba482c2a3522d90621e5e449879690ff226c43f86bca457120c288898aa453075c904d2090f351f66419878d912a1e323bbc7770fb20baa913cad5073a2bca912d2050ed520d641a888724471ebc0ef4cab8fbe21343c34c97820204e2645cc8b0aee15e42bd8c969917322c6558583198d322e2c285871915488664c85891971487e661857d194548762bf8581191145de8bb8776a43710bc25944d989b2020a90cc3c7169147fe5fc91ff188d485e45487e7911e1f9a90ac6e71103223c44086bca427229c19487e191361f82908c8871069483e3d5920d91261dfa905c8352413221c3d751e9a41247a466052098b0a162465052078782311a902c8950eed480e0b880f7010548061e191ff878a2cf28fec0f9010547ee3bb88950f3147e60248799027147de2c28587191926de4db89b9010547d63fb87e4a3e715243b7c0650ede20da8f8c44502ba16cc2a484c1106a221c41451ef809e0b623ddc8870f75276e4ec89db010547b60778082a3d705cc04151e98b0e32528f3c307060a020a8f2c2f323c71a1416a4507848e07f227fc4ff0d8a141a1f6c3ed07d213f28f0c31b063246928efc71f0786214a417c88f105d477633785850e02448a8edc0fb01051ffe40387fea3b30bbc168518985de0b5242ec87b10b9228e38f83c323111cd645187f50e361cd435a837ea3af451c44b518b8b9e462a8eac6ff0cea1cca8e9c6c7063213f41fe8032a3a3116c23947a391261e8a8e7c7b1239b1dbc03247ef8f5e221c3f747f3909a1fca28bc4df0a2d470e2a591c290e319bc399462990e218a244cc68505a11d863b088988ecf1d9c44b8728a3971c9413b8390a39309dc32351c7819e12ba8e2c40908e5470e2728536a3831b1c36c8500a37f14fc280483d914a20f239cc71b0e711cbe392872e90a71c0c39b47638ec6214a8dec6eb0a0146ee27384e9006546e63928742a36f1c941ca453b85b61a6229ac53b0d9a14d28dac67d0e361c0c1e38734a367118c2308032a3631c6c37f86750e6917c62e785f0a35f175c34484290e1e17f28d6c45b2339179612985e4846b175c2ed8234a247448c399486d8ece21b431451ab8c52225c452886c908b1d8c42251a98aaa020a8d3c89b107d469622f845d0065450e8a1883e90b7216c45451a38bb2176c01951a18e021624399519fa23e21d28cec66922c9466e33791998e361cd28cbc5d50dd2197c2f2519583e608ea8c9c0cf232309dc16a47d5a30a228a3b2c7650fa9216e447885aa31f098c16f82bea31b22a4399486f90de18a28c5c4130be14626188837ea30f099c18883868e671c6c3995185914a225a3e9c87b0fa5460e119868b046d460602982330d1645428bfc03d021e04ca8bec36d00ca1fc43b7c8730edd45ee1f4842c8697010412981eb04290d061a086c7069502d601e829d016945e63c69177912a1eb2087c10f021a1b6a8bac313071945ce34280b50cb6025413c8646a2e31b3c36c85328a37146c29086daa2df093c128905ca2db00fc0b580828be7175c2f98646a2d707ac10951698de60d12844c25504a60a9a843d087087210dc8445087a11a10fc84351679c3210e470d449d83e209fa218c49d223210c4217849107d211ca88cc44b089a11ca24ec49d2231459639282710c8d458e0298257010545860858132a2bf09341b5515d821605ac09947d9912a1f628adc03d22b3042c19d8132a2af454c33482a6a2ab0f6c8305153807a02d23dcc8950f7145461299150879f0f641e790d6a2a3014c0f58236a29f014c12a8238a29b004c003800100ca10543b48815912620528a5c4cd0105452634884b2a28f22943fa51458e360c44381838722661cd28a1c761114d45062118032a27f1c9413883af07210e0e38d83c50cfa099c39c9133070544b62e686e70ca644b289ec3130691178e2ea85e28e5f0e3c1c886c70c661cba89dc3ff006544e62ea84090bd544de3728655074e1ca289ac71b0e6e1ce435586190e5144ce45387f791361fda898c30f06fd44be390872ea25b07ec2f0512b8e421bac332872ea2530e8c55551278efe224c41351258e3619f41318735224718a4453886f913621ba890c319046d447e45288a2a23b1bac397511b8ec622b288cc3eb0865) (ReplayFast.packedGroup 6 0x4cbe082818102721e6c3d346b18d621ae4996d199265744cc1bf5141a4da4c4c299814722814ca612c8214a64f053c98c81050f064c963cd8138802f4734032879d103e04ec00b8414a6471bec2a085770a294c8688391030b5641ea98fc57f0b0a338a35ac6b506fd4c760828136a637036406b9066a633022c91c4fb581ca036c7a744bf806e00ec01c8fb4897312e402e84bea62f3a8c2f78e4aa62b348c3008d12a62749b429b531184ce0b0a8a2c44b22894c3e0f481fca61b0a6c10952818bc64a048a2530b808600f423b530984e20e42983c78d0f314c1612591cca6071b3c8db53018ef61e4297fc277236d4bf637b8736a4df49bc1c652fb861a0d5a97cc6f30db54bde344870f085217da97ac30d11014bce3138386a5e30e7444352ef875e4a92976c3a3073a28ca975c26d05554ba613682d4a5cf09b432352e583f60ca2971c31324de45d2970c3890db54b7e8d98646a44b1bc491252dda4de0e4a96dc3a3156d4a5e261845b0d124a5a96cc6f10bc54b5e0478032a5ab1a3c3a152d38cfa2e1a6a1c7030dfa350a968c20f22714b3e1b18be8a59b1c3c2fc52cb8b9e1c1c44052c986260e3a8aac67f22a94b1e13e8390a58b02dc16a52c3841e17aa960c27725291dc63b88896a39f473c0ea52bf8b9a1b8c44052bd8eda1e0a95dc64505554ae61888380974b2e945f3839b18fd2e961d483a317494ade12b8238a56b4ad41d483a516394ad65f383ab15a14ace11090c0a563139428052af87fa13f2956c313068949ee93d8742a557083c33185eaa5530c3c1c252a786ba1c5a952c27107194a8e18986daa54309c494a529f84f64a7613e91baa537024c8a95299840e0a9a94bc42909514a561d69174a527201c414529180520c723eac7d50e514a3e34585f6a51b07bc108528b87d210aa944c6870e16113c2fb52878d0e1c2c2fb528589ca13f2941c3f310260192940c661080a178a93fc87f114d49f613b82d8a4f718ec1c8527985aa0b5c13a8236a4ef05ac099527584ee0e32926c10f0265491e071876b8ed61f7c1745225841e0d0a90dc40909f947c63ab8780a3bb1024272854b0dde13f28e9c4c308b6471633091c485ef0bdc17a8082a31f19848c3c6ef0812178a8bfc2ff05f6020a8b9c76b0fbe0baa8acc56f14912086410882f0a2945561318628895718e4255514587d210ba898c31b23a5325e01a9224914b1c6c8ee40218042486a44ac16922fd224e01e9172911f03948f8443180aa10c2446c3c322890e5639283948feb067c3fa48878e3e44c2442c049192d220e32e924c90fb197492345078072141a43dc673231d21e61e0918690a71c6c429487387ba4552433c16b22b1048601b8120840700e410141ff807207fa100c039040107f601c81fc87ef00ec1fb43f380760fca1fac03b07e902a601a80a8815700d405540a5806a0292053c035014d02b601a80ac8277012409d4139809204e209fc049027d04f6024813c826f012409b4125806e049205dc047017502fe02380be8187011c06140c1808e0302112c04b0449089e02582268447012c1114129806e04a21fcc03b07f108a60258228824f00dc0934123806e048a20bc04d082d10660268418882b013420a441d809a107220dc04d08351cde38d87368ee322943b8475b90e61d6a407c873101d1f2643987c88f7b21cc3de477b90e61dea432c87310cd1f7643987dc8f0b21cc3c2482b90e620aa40dc87310351d6644387589033221c432480d910e20323e3c8870f8d1e6e443879a8f1f221c3c74807910e20623f5c8070fd51f4640387d08c5321ec314486b90f621e2427c88f11191f8e44787e2900b2014427484b900a212a409c805102521a6402886a9077201441d482d900a20b240fc805103d213642688689007213440147df909a1f7a3e5c84d0f951efe42687be8eaf22543ab480b912a202a3d2c8950f491d5644987549003224c40047c391261f0a35ec8850d791dce44186bc8ee321f435e40658ee601923b5c77100c91da63b580648ebf1da4032401b8ebe006a3adc75b00351d763ae801a8eb31d6400d47578eae006a44dc8a7107f226c41f856686ff1c7c1bf43878e3e0e1a1c0c71f07010e1638f83848e771c6c39d45678e3a159a2f0c5cd0bc149a602a9268a4b7176492d48578bae215a92cc4c524b1491632d9244a3cb09b48f2519580a646528c0c2532301460e0299182816b03cc05a511d8e4244722f2c5d50bc945ee02a917aa3271a448c951a18cf646828bac72522e945ae129916aa2bb00fc8ae5161807e45828adc16b22b508ce0298232846f014c11b423b80a608ea217c055085d10ce02a8432885b0154216442b80aa10aa3a1c7230e8508e6029823884270104109512180a644820fbc5db03ed0fbe2ec83ee826700fc09940d1809e03422fec5d70bf9052602881488bd317542f445fb8bae17ea2fcc5d70bf117de2eb85f68423010410842198082086210ac0410429085e0208216871b1c941c6438f8e4a0e3a1c8c72507210e4e3928392a26f1c6489b45e78baa179a2f5c5d50bd5498e38c9262a47b197491e423580a608d23aac755003549ce04d8646a4e31b6c08d926aa4df18fc13e827b0db649b627584ed006549ae31f863d0142468a88dd0b7219a0d447fe48258e3619ec245873b22362092934c3eb0859)) (q (ReplayFast.packedGroup 6 0x127e24f84a50c8d4e4e0818195272552b621a8809096152ae2888138a953040c1928120a94f0a140544bd784862f5a905d20b0a854c1601c81530092112498254a580560342a51c4a30855528611f81e90401527e0a68101032a4d1aa4ed3070245526e40d91cd000a1052a14c0e32851526626d94978cb611ea163c099058e0342a4ac1a12927075c8bc8122a923112c251928aa91f00ec22091cc8feb022c05d418d8fea3b240c68ed0a70303749c0548d9d2616cc748548b812e468aa15d42b1529521e31f9486a8f751ec7148e67064e3692a44c0d71b21521e15693290555521634b8e1a975b17bc5d65483829a5206080813697af0d341b54bd38baa175c5e98bd70c0a2f52a3fc327261d51f68e6879102454d96020803d0559333631f86d70baa176c36182ab054e507c66647f1a39a1c543f8836ea65317542ed932899af039c06c8d90999b0d1410a4be58baa175c66b936519992f7e5f28bdea8f751ec6d483211b3d51ee19183251c5951e612582451c4d51dea3b819f031a3662a3bcda9031237aa6b8c0dd01ca35c2a3ad45b153551ce33386c3077644baa38c33b28b951be04780d0a8db093c1228e3a9187113c461546b8c521fec1c25469811e35f2a24c18f1bf150f62ea85d7287936ce0a781551ba6503c6d9522d827248b42a152938a1a4a4aa1ed43d28922a86302860b15412f962ff8be4a8cf03548e65465906e1522a31d16100d2507aa07c161281d518690680baa8bf45dc0eb545d8baa176ca12545b8baa175c54b86011529343e6878d0d0c163452687c6010c0a343aa2ccde51bb60c946cc5457892a10b2a2ac5df1c2d514e0a78138a8a301340248dcea89f038c8b9544d804e04caa25c6cb0daa175c2ec85390a6e124421654498baa175ca23caab0c022a8aa22c0c7095d510e2eb85db046d51062d885af1d4d230e2eb85d90a3e10ba45fc8bf1186020aa1fc3511b75507e01f941ea87b17542eb943b954a2acc2ff8aaca87311549b984daa86f019440983f8946317542eb8a33146217fc5175435914e1fdc1c0543380d24582a18c1a1034a353aa17ce290bbe39aaa16d42d1ab2063c0d08d5327e6353aa16c1a5033206ac6eb93f31b3950ae54b85ff153150a63b69408a84f05cc041825d04b60aa2a12c25b042948863988c8b2441508e7038dfd064a3672a10cea51d5a14446ea541f821602448d1541d81f6136aa0dc66f0dee4662a0cc5850af63142a0bcc4f0afe3162a0ac76f0a854a4e22285a70902105494984baa82718ac31982d4a823198c2f1533f82ce4cfaa07c10902655036274814893a71c542ef89d2a81714b429886daa8131ebc0ee540784ae08daa02c10902c20522a01c1eb042150060799152a7ff0af485b532389be4c8a9fec31927f709ec1c653f982d204ca9fbc66107fe17aa9fac66905594fce0b69160a7e33c8c857828521c10fee32d84cf07f611da352c6a707c11a7e352869f0c8d4fbe028804f039d4fb626f8566a7d71c0c8cc53e98e1e4b8a9f3c02d0429486e377921aa7cb175c38792f8a7c704748df52f989ca4be29ebc7d50e654f569eb8a1d0ea24f5450c53e18d1a166c8dc53df805a08ca9eec70b26ed4f6e29f8536a7b310a43878532a4871c0492152238eda488a9ebca1f0c16463c50d53d5a77628849e9c3b122554f46374912ea79f1ffc4579198a79b1bbc89c53cba33218841bf53c98e1e17da3b9c6290ee54f1e4118488a78b09941bf529d8db24e5c94e8392a587182c50f51d189864742561d2c324920eac1d483a30ada2b0c59f4b2787fa0fba561cb2725422b0a968c6f325a14f0e3678342a783102433085eb067e14129dfc33f09fd4b0e326856d25861ca436e8b6ea58715b41d583a9164e2da437884090cc24b0c56153bd8d9e0e4a107c20f0cc60a9a9ddc56f276d4ee62728556a76f15a450b53b58dca0e74394519fa33e1cca9d9c4090a094b4633192d0a5c71c9497153b183324cca9d7c02d004e050c98953ad857a088a9d5c32503f94ea60a493a7822a044c36d53a588b61a4497353a3882a4e8640f8788a73f09d49cec23127371a2c1685399a7121d7a23ec101024911d623e863108e948d6072923509754e5e18c827b07254e56090836b0fe61e4a9c9c43707ca048c9b483f2a7230b34973538f8bde08929c6c0e524454e2e1a985ef044d4e263cb8136a70f00d4070875ea70b037401a804902021da43c6937ea70718cc3228478a7030674056537f833a048a9bec1030312048a41ac8350a854dee37885eaa6f3207c3d044b187ca0fca255c4ab09614dde3438742a6a34d443db537580fa155a9b9c0770aad4dc607a84daa6df04dc00a8222a6db1afc3668500a6d718ac31c8478a5cf19a4973536990261e529b3c1710aad4d962ff8cd2a6c7020403c84daa6c3022c05e535f887a1db29aec6310c8a0a9a9adc37107c14d66233846f0c8d4d5e1248039009205448e644ef89de13d436d534d829a0404091934d24714d5624a80d0a6a7045c0488389030d4d463e18224a69f170c2ab534d8f1e1e0a9a5c1170db54d260808122a68f048c9838884a68b07bc10a5343866e04ca9a0c25304654cfe2938148a67b4c04091533b8776447299cc4910a5e10aa99bc55b265d4cd63df8792a667021c91c80a7240a1e02998c121260e04e28fdd1fb014d) (q (ReplayFast.packedGroup 6 0x417ca9190db089e132c86e80e5088e17d4a988ffd00921d7c9068797027204dc284842b08fe4af411982b10182033c7b452bda23605cca8a45f58996437422381e520be0394a9190db089e542c7df803700c600bc2fa842b08fe4d347fe811102ce40aca6d80c71ed2011c95e9318a69b039403180ff009251f22fac0e50a4e147c7fe90e10b56012491144cbaa46436c22781e50046007401784cb01de1254041842b02e6154435284da89973efc0f2905f2a46436c227950b004600747b484cb0106059c82f8f6901ae011c01794d31f7e071c0b981671ffa0684227806301fe00bc72a8e57022e153ca3e9481085e110c88d90d90bea13ba265c4cb1ffa03d4786808701ae00bc0d0844f01fe4d3423f842b0a1247ee8fd9452899701dc227802f0a4e132aa91c1e520be542c7df806301fe013421e953921ba11540d095231ffa059ca6d80d328f9548e7df81e520be54e486e81a108aa542c03180ff004600740168e551cae54ec06980dd2a46035c0418f0d026e3da40b9879f0f3243343e5878d02420c7c192909908de084414a848f28de0ac49ac82cd2a7d54ee0f2905f1f7e0684a9d553fa16e54f62f78228aa770134031843d2a163efc01b81e5239e417aa9ccfbf2a16079482f80e5006e018ca6e87af03ca417c072950b0b620772a61d0b706a6435a0f2d50b1f7e00dc031952921ba530c86d81e521c245360da81bb20563da406d808b090653743c1923883cb530c86d81e51ffa54a486e844702e2542c7df85130902453422990d907ca105440f87a11109453624085130092018c011801d0936020c78680d301d64e1c8a68f69241a52faa61c1e51ffa0124a9490dd088e05c4a85806300460074227849b01063c3406980eb270e3da490680872726530c8705393889e05c428f85bb0aad07960b88023003a4e4c86d844f0a4e020c0f28556a727044481581712a163efc01b8063004600749c990d908a654c424d80831e1a034c0449537a9ba1de4053539382224e4aa94c4552a51542e7df8157219a0554a8555358a1e1444870949121b554ce293951486df1e4c3f9836e855f06ac78642a5854a18cc15755318046044481581890322417c7868163093505060a08082aa5f03940c4815501fe16cca4944cb8856132c2ab552d852a4d62a95d205014d54a60b880f929b5549e0a680ff005a0f94a93847d063e08542ee83f52a4a2022a93c0ff0f1654963cb94aaaa47008c00e80d3010605cc8669521869e435a9c9d393205554269bc841880c7018c12890cca9c305c424d406384964264016823d00c6463c10a4063847a00b412290b7046e092c84c8023003a009c8dd806300be03fc72a8e57063e0c5c097832f27ca3efc2fa812521b61e2c3c8880f2a12437c0b994e10aae114c25890d8aa131e5ca848ffd00be03fca55551f8cc2178aa8ec17306e952c620c94b107e9482e90581dcaa3716cc2d490dd21c2546622684910855545e0c89500aa2b53842ab55138422504410a5509847a094486681652a120dd2a88c023003a11448fe550f8a1a06e4870550d81e2454aa84c31f02123efc088902b01fe094486695092a170f7482f550980be016c0c481210f1a1eb40ea5507846e42daa82c0e1014d540e38a94feaa03022405354eb82aa53aa2cac70d0b2a52baa7fc3dd219953f621c8414a453053c9148138a9f70544128813706da53e63f9879ea9030534a4e9480a9ef437424a8f68a9eb114c04154f3810e035491c54f182e6458aa77c44f08555386a7085b921c153b63d681dea9d70404a4a54e782220522a72c3e50a261052a70c5c720be538407294e6a9c353842e3905f29d6167ca7281d6a9c353842e3905f0aaa53b2a72d4e10b8e417c2aa94e529db06940c781a11e1a40ac7df810b012245848a9818706264a92a72d4e529cf170c86e54e58f5a1e343d5920d0a96171c82f94eb0aa6167ca7290d909ee3efc091937d001e040481594c31ffa06f47b454e58f6220ac3d6880b087e48d41f994d908fe0f8c21590daa9c3171c82f94eb0b3e034ca7280e901de3c3486e81a503ae1eb490280a7001e52547df84f721b210fc902880b29c1539606985c720be167c7b494e501ea437424294e703423efc27b90d9087e12ec4148827101a48341f980132471539ea7585c720be167ca739239001e525491a8fbf087e13dc86c54eb8b8e417c2a5855502aa053c7df8ffd29d304240a454e78f12483441687ab29ce12eaa72c5c720be3da406985530a96167c78680fd034a021c26594e5090e436c215928b07c643640538779240a20343d683f329cf01840eb54e58b8e417c0d29332a9c711542e28556a9c306941f98013014d537e0489156a9bb01349af54db803a008c041433d83de0c72197c33d065e1b6aa6cc439090212eaa6bc049239d535643f88590be1534e22a84910a3e10aaa68c00f014d533e02683e5250553361978214a9971a242fc54c9867249da9bec15526f9531e08c8186a98b0ce48ae4093812602543234009806e077c3d687af0f1a1db40048122a987121491c54c1857a02eaa01c253280552fe2419238a8fb00dca3e54bd94b228bc1ce8aa6a9770f942f78416a97303a48a954b789ca14f224dc03d01e2020a247c48f0936191aa5ac43707ca1054a59c3f32963202c40b54af8d1a1d0a252c6dd0e51) (ReplayFast.packedGroup 6 0x3bc013802f089a1254216946f08ce1a2c973915283cb002400290dd01de007486f81091ffa003482f814f01fe00bc09c94ab0a12143c86d90e1089a528a0b7c009000a437400e90df028243640848ffd001a417c0a7810b2056012403180ff005e03740c5816f03ae523c3ce813929561424a8d90da803b008c00e816d08aa020a0b7c14121b200ec00481091ffa003482f814f0092018c3d787b10eda523c21a90df02da536a0a0c00521ba00240848ffd001a417c0a7810b2056079486f818f0b5e11b478680dd0112517c0534005801a417c00481091ffa042c815806301fe039422381411e1a05bc01d90d9000a03a40f290df0b66063c91485092a690796011801d02da53d2002c16f000a0024223800d20be0394085902b005a3da40f290db0286120c3c18807055e105a0f2c16f00764364006905f01ca00240848ffd021640ac07f802f0896063c2d8922911b614240e38591085505be0178009088e003482f80e502123ff40a7810b2056012403180ff0ebe473490687970f6204e4284816f21b607947b4931908fe10ac22790df0b6607720f2c00902123ff4006905f029e012422380e500c61d7c0b790db021640ac0a08f0d0046007407481e521be05b4202c44f010507960318009021640ac0848ffd001a417c223814f009203948e687b10b66063c0eb416f801204247fe80ff001a417c0a78797026e52ac86f816d21ae0d3c866812f06e9050e04594be8283062c01a80e5022b053ca6b400d8012008c0b4811521ba0034a6d849b1e1a111c085902b01d63da4069814121b6120c9d84141821640ac0848ffd006a012403180ff005e050486f81530ebe48343cb9319027211fc284842a8283042c815939321c212149d8400d801a437c22790db001204247fe802d055e05040a894fe8283003486f844f21b6114c86c83e5007610d408a90dd001204247fe806301fe4534870851308324de409c400d886a045486e800902123ff4024810b2056018c016802f02a6003486d844b21b200ec0a085090a1e43842fa875f241a06ec7b490d70fea0ac4119808b298242da0a0c03b02123ff40a9804900c603fc09c879d0f42473441d934d21c2169ca40400d801204247fe8153022a437407f800d000a54940a090d902123ff4288840b02a614fc21a8049021640ac031882710621d7c9a690e10a6a101424085a70ab612e42a3860b19750036004811521ba04247fe851102a610d400688310b5a52020a0c1091ffa054c21a80ff2a4a0f9401d81091ffa14440a9804900c603fc3af934d21c21204a55937929f90456004816902123ff4011801d2a5203e4a8890df0106436421a844d21b614441f2800d10120fca006c02d102a54ea004c16f022240ac7df819502de00240b194ad03ca437c224950b1f7e018c07f8023003a51f4091804d008e00343c890db1ed2203c075808308960fcc86c4009a95a05bc088902b03ca437c224950b1f7e018c82f8189022a43742d98008822b3efc0b781112056417c0c494ad03ca437c224950b006e018c0a08f0d0112045422881432a561da20a1c023003a00bc026804721b63da424a80ef0856050c0414115a95a05bc08a81e521be1124a858fbf00c603fc011801d005e51f4026804721b63da4281844d092a03bc35f808326724ebc21541419f7e05bc088902b20be0624a5681e521be1124a85806301fe008c00e80f528fa013486d844d0281548e06b81c31ed152b6a9190db01a605bc0f290df0892542c7df80ff00460074a5680832a6205940b190cd20be1c5406b87d91ed214340e190e0a95b05bca83952321b6079486f8449005a114486c83e5295a2054a9c953b855e1062a9cc1e521be05bca9190db0a1a4384a97c1c31ed2035c0dc905eaa0f437407280db2a0e417aa91c16f028e05bc088902b03ca437c7df802f2a46417ca9780d721ba3da4a93c44d092a10aaa91c16f01a6058ca6d844d21ba036ca83c1b71ed14d1e29785f482df079486f84492a163efc03180ff005e3ff4024816f28fa4d1c284850f0a22438486d85f58bea1134a9190dc8fb3048c3ec8544aa07207c03244cba2360d4c1e742af8bda17bca83416f9ffa079486f8fbf02de436c28881a120be132c15790d88997079486f85110892542c7df83e52a4e42642ef83f5101620cca818544855f3efc26590dd08da0aba265c1e521be542c7df844900c6132aa40d5030a8d05be7fe81e521be1124a858fbf00c605bc226844b21ba4364265850f21c25204a91c0e5269a417aa40c1e521be3efc02484492a1600dc031802d239a1da43c8880b08fa0fe418f85dd0bbe085484c44cb809200dc265905f2a4643842d38543290220c2265c0e50995548e0248037269a1d7ca40c79711094d3606d81bb1ed105be7df81a102de417a265c5b3282905be26585091ffa01240f290df0892542c7df803700c603fc011801d02721e743d091cd1076034c0b7808289973ff4265802f0092079486f84492a163efc01b8063004600743ce87a1239a20ec06980830bea438428781a120be05be0b790cd257b1c542a245f588561244a5190dd01b63da2265c02f085611fc7fe804903ca437c224950b1f7e00dc03180ff005a04e409b850f21c21244a5190dd1ed2036c3af920d01820ac411994c283cb542c7df803700c603fc016802f03ca)))) (q (q (ReplayFast.packedGroup 6 0x150c12b90b7009647349a385a121c113d632b9138879f00641e790da883700247fe800500fa0204224953321bd0f3e0048ffd000a01f40409532803300247fe800500fa020472a8e57003210ec21b90df21b213d4a8a8529274d00660048ffd02123efc088902b032a00247fe81091f7e001400c90b704ae43341299099009a003401b81112056018ca54878b0f2220548e6858b21c217d420a83e521b20f3c20d45f5890e106a2c5c0091ffa04247df803700c601340068005003242dc129909904ae4334088902b29521e44a9791cc8033006420dcf6900123ff40e18147036e00247fe8111205604247df905f03124384061c55b14ed00660048ffd022240ac045858b01ae417c0dc90e121ae121c15e841b018600649d1458b80123ff4088902b0116013400681091f7e00dc031876d0f06530486b44b980123ff40848fbf02220654815441b897217bc20d43cf81b603541e744b980123ff4088902b0116013400681091f7e00dc03180ff102e20543ab875f07ca036c06a90d9079f43742368f0c801b00247fe81091f7e001403e808102b2437c0a395148013001403e808100121424006815306dd003600480050102142403e800d06df545486f436d864a0dbc09242298856532c217413f82324d2a006c0090a120124002808100c603fc01785110a1e436c870842b0bea124486e8445001a40ac0858fbf006e47343ce8137027e095ca6141e5835605be043816e827f4334004850f21c2144486d802f000a0204284842b092243742228063009217d4006902b02163efc01b91cd0f3a03fca908136801b002428790e10a22436c017800501021424215849121ba1114a518f6908fe17d4024813500c603fc98c87830f361db409b80392132096c129911a8013002482f800d027e4332006c00d21be054c07f81390f3e1fcc00690df02a6018c86b834f0e2a0db20a0c661279900360f28f69028243340a8800920be0034002807d00c603fc0178e551cae04e43cf879d0f961fcc11494d321b6435c1a7836b063e538c290843d079e42dc129909926ae0c9406a8fbf1e1a13e444a43cf857a54f2114c0ff028243340a8800502721e743c2879f0fe61f2c0f28f69026a0204031802f21c20f3c7df90d7069e0dac192909904a642dc9d682bd0022030c114847f090e17b421690da879f042c0e741e582824334004905f001a1714002807d1caa395c0d981bb2056435c870834f29c6527c7df84f709f24364087855b0e1a14946098c1f21b61604a5a416f81aa029a0a0c00920be04fe1e7800504ae42dc12d909903d200340408063005e0d4c09f879f0f96089c9c593ad0bda436ca2b8f68827f03fc09f400d8012417c00280ff21ba0034030814d02a2054c7df90cd21be095c85b8141079e0d4c09f4141800a096c84c8799101613dc86c85df07f10036024806301fe05047df844702de04e43ce87a1001a20ec86c84f721be16b42a1416f82823efc085902b0012417c002807901fe009c07080db1e1a3da49a6915321c219a409c87a1100a05bc85b908904da079406842af803207fa0b7c0ff01b63da40708f0d02823efc004905f02721e84402879f0f96435c9a690e1021640ac1a9816f03cb11fc157416f800a01e40408063005e51bc15882290bda10b40f241418012417c00280790102018c07f802f028212e407080db1e1a3da4a3781b303760ac409c902b21c2435c3cf87990f3a1f2c3c6881b02de42dc1a98229044617b400c842d21b6132e24094fc897300dc024800500c603fc26584b904ae094c8669099064a111c8e687910249132e3ce803700c6162a25cd0b70012417c09a80ff099604ea0a0c0370092018c0a084b90b17111c8e644b98012417c06d8f69097206cc81544b981b63da423f800920be03fc09c87a1100a06ec87082af8b46156c2c5416f800a095c12990cd21320654a5441418f3a2212004c0092056042c7df814f01fe0684a4e94528013053c07f817728a61e7c3ce87970f96206c3d580091ed2063c0a090dd02de0174157847f0932125487090db082a004c99b42af81ba3c340a782af03b110fe0f48222855f167c0e88135000a01e40318027005e395472b80d126c60ac4342865b08ce191c16585af216e435c0e490df06a6534c11481e58bde436a0b7c14121ba01240a780ff28a61e740c78799240a018c0b790d90076110c8e6416f88da5404786414181fe063c07285b12451003601d843f239900260c780d7264e11fc07f94530f3a1e143cc880b240a0014040802f24520abc870800921b610ac28f85af21bd0026045814321ba029c786846d21b20f9421b83f2800b03fc004810b021240ac7fe800d20be001486e816f1ed2035c04581e50282437c00e80f51e1a062c8fd816d0a125452157c08b01ae053c993932f0af248a20a0c1e5001a417c0b78f69001204247fe810b2056050486d80d7029e03fc017818f0b5e075c91487ab0a124834215847f26310506006905f02de3da406b800521ba00240848ffd029e012403180ff295610ec3ce91cd291e00d486c8f0d01ea05020f2c00d20be05bc7b480d7000a437400481091ffa053c024806301fe113422a845121b6437c86c94ab291e1e720b7c00521ba002472a8e5701de050486c801d21be05bc78681e50f32202c15790db07ca10d622083f2855f) (ReplayFast.packedGroup 6 0x1314aae9572aaff19bc32684d8aafb1fe4abe46b18d621af444087ff2afb22a49e546b18c4a1ac2abdc0b7058955e60e681c9012e0342abbc685239102a604380d5015153de26294f6aaeb1c342cc91b8a61701d4021803d00de526498555738cb61314a9c5571898a116c23b50e98b6243a2ab7c59b295d551e8fe9546aadb06a476e556baa2217da8fcc757029a47e2ab4c70d0d1e5592ab3c59b27b955962cc8742aac7010c02085eaaac31c34299555f80ce00caaaed4b909590036224800caab7130c2e546b98d720e12a92c5912a4955662ef83f4aa4b130ca9247dd8fba1e72aabc67f0c511f263e487b0980319c460045fd80a601542fe55558c8a0aa2aa9c2230f921e723d9c7b304015546110887aaa9f4514254554da41e075aaa5c3ff0bc555260488186aa8f04fc0c3553d8fa654f415f54d7862a535aaa2c6870e1617e29c6c76d2719535e13794d6aa8718c432282ac8de3116c378554184ea08c40fb553f808200f4152553d843617e2a9dc4c32a73116c23c46b98d7218a2a9ac6310d514bd637e92f490af1c3c42b5533a972072aa98c4590acd1bc626184ae84171bc4105552f9a8254ae69686011a6d54a63058d3a88e311a42388646aa4b116c8e355238c56548631c8472841719842f1820b2271495e032882d09753b4e92b81a1034a3b4aa8dc1f9227154563058d2aaa2301542138032aa1f03d41e7550b8bfe34fa695c6051a55027e04f809108f1541e028804f039953fe2c18cdaa9fb11d423c8043234944ee2c880cf0395082e105913aa38f1a448e354f788b6196c92c94b908f11fa6133831104420d5415f87d30fd14f0e35f93c2a53309bc94c54f584ee45d2a6bc20703ed452e269914a843f0c4413388a7043e1fdc1c3546b8cba4f1613882a6a4cb1c7ca3547d584c649923e8c68504da0bcc32e82d106960a9a3d4c3a704c60b7c89b92650fa2228226cc7d52331135e26b84d88eb74ed48eb92f087cf0c3c1cc93c4843f22ac45486290fce22040468355020e15941f3821f0eb61ea40c054d58b9e535200bc049002d45062cb9140a5bb1c9496e526f8e4a49ba898c6d92261532e32694caa9270554a4954cf886e533a666c62d199952560aa9494a72b055c9ca53cf8e064f3a9d6c44527594e9e22493a686db1bdc1b654198b4a53aaa0bd419282d4e160a79384a7831bc49e052818cc24a02358c61d0d6152fe18894d6a7d719bc9f5413b887604ea9a6c44926994cde0ab9336a1b7014486d54a982ae52a20a1c0db0285529e06f94a6a977036ca5f54ab888652eaa4fc153295551fe11f947e9b6705746d9537f82aa4dfa999c0d526654e3e122938ea75709249d553778e164dda3c2c167293d0ece1d98784a9c705c4a71429588be0a52a66c25b29994c3e11f930e87f711741fd54878c5a521a99cc44d26714c3612c930ca637036c98d4fb581ce3ed2442c14d110921e638f887890cf00fc433546181b20ba4a3087d6942b4f5450a54b9811e52e2163c0ed058d51be074946ea5571bc4955528b88964a2a8c0c1eb230145ee225917aa2d701048b553cf87864f3c45154d784ca0f0c1bf51f5862e47d2a65c7d527d54bae17992eaa987186430d932ca9831bb41dc912ea6ef16649bb54ad987e31fc1e08b8ea3d709748f554a384b20842a4fc5290291527637785e8a9371994897548f90ca20daa40c4f309f61b6a09dc50d0902105200bc0172936000c3ce813aa813020403f823327a300b40a453cd8092054c3b652d984224b6410953b18b2e14d29d7c279059a49ca9d6c5a7090a12ea9d3c2512717057c3b653738cba1aa29a6c15f0e2a15229a5c0f3079d4d1e89384baa68318ec32284b2a66f0c9409453278c5618ec15347b38f7e1eca951c7dd0f6148a607780d0a3fb027c04e8646a3f7179411b51f5862a00ca8a6c1eb2681446e341845b0cb6191a86dc16323f94366188835b23ea0dfa85bc72525453ff62ec85d70daa1b2c2998e57889a10b272ac0d72811201627f84fd0de6458216bc07b26e50b3e16b863b059d0b0e33982c28fb3197c9e84785a2ea1bb4319912e8beb22bc39c458b914e1fdc95c4113822611ca2a3c3a114ad12e617c91e2891b0e6c1c0441b81e20f3e048915286df19349da436d8dba4f5a14ac0b104e60282114c2671119044e334915308e9018e0a6934880334f94099400da39a002641b8546800b0014040807d003214241b780090876106c86d4009803200340048ffd02123efc03180ff0226436c026850d21c212e4a3e95232a1e417a089c00d00123ff40848fbf00c603fc08982291ed2011c25c947c8453044c017800501020064284842b001a00247fe81091f7e018c07f84952946437487085a70452048ca3e8795009620ec85b854904ae1c54866422980123ff40848fbf022240ac0c481b720bd044e0048ffd2a0e00bc00280810032142421583cf1e1a00247fe842f0bda1a2400681091f7e044c03180ff005a395472b848d092a3da41b6825b04a612e423790cd0452048c32387150d7e1e4414a834510ca085c2ee861686db00247fe80d720be001400681091f7e018c07f90990b16095c866871506d9162e00283dd04bd0f3e07080d529ed006625c83cf21be006486d841b001a00247fe81091f7e00dc002806301fe00bc09187d90f221e5438a883b219a)) (q (ReplayFast.packedGroup 6 0x187413449bd887a488a30ed4350746583436e8ad107861bf447988ef14164bb430e8a1d04da0bbc33482a70556081c05891bb0de6079ca9295ed07c222a41ae833b109e46fa30eca8d25a22a8c2e686510c39209632d84cf0d5109ae134826b0ea21bf41e186dd286a0e741d1960d140a28b49688a950b9a194430e8a190d0a0c04b0191e514d202dc2c38459104a12d49b9461d86221c7cadf82291156584c45444e1a5e6159a135c2690ea250d41d18a8684d357dc1348d1d2bee340c55a817904522e3c56883c30dfa0c440f3826b163a0bbc136960307c257cc45387f7070206b40d386692c02575c80e915b054d09ae0bc83c304ca56ec44687fd0cea19ec66c8d37252e32ba134d5f72c1e1d4454e95f715a21bf4188817904522de417c82691a22195c1358b0d2b5a09b492e8bcf054e477c1b186e10736484a135c17904522de41e182652b7622343fe961684d357dc0bc822916f20be44e089bd15a20f0c37e83110e3e173436f861d161a197413682a703f249748ef88ab1152229c3bf88810fee138c27083870c3609ac13492b8a4bb580c92e461d82f208a45bc83c306221c7c13295bb111a1874b0bc6750cf6331468b81db1951585637e83110e3e4634adf8229073e22ac4548aa70b9a1b7c329961391021594b0451bfa37e1c5ab08c13f0639583eafb875119d558361d09434ac1718e423d56098e3e19f41338628abef2b4489553d98b2e4f62abec8a70fee56ec45487e70fc60f0c37e831106c61b841cd957d06560d541ab918d2bee0ca2b03c6672239581638f82650c9e18a2953d2a707c158060d781a71ddd55f61e186fd06220d8c370839b0e2e213cabe55fd88a614129f1c13101054ae63aa85e1101218341f9521383f2484a92fc26d054d2b461cb93e3286a2b441e1925f2c0257f42bd92b923bd58061cb83c306221bf49f1957d109e1f9c3f1918d2c01580e06782ef0d224ba2b00c3630dc20cac194835706aa1c5c12295f78a822f34af8c79f11092f360f48bcca4bf0e5c9f194350dfa0c448c68ad104ca52fc9e787ff0cea19ec45791df0afe15ec92f8cc116e2076c67e55ef83b62a0a9f1cad1072e1bf49f194352bde2f3c1cb8311231a2de41db8b0d04ca52fc9e787ff0cea19ec4578d171952477c675858503b63312af7d5ef072e50d49f186fd0622463456895f12bfa57dc0bb8179144257fe0f3913aabef2b449f18397286a57bcaf895fd0dfa0c441e183810ffe1ff4457941b23be46c42ba95f709ca152c9ec8be1076e2c62afecbc7076e2c1aaf8c397297e1ffc45791df0aea09949e786750cde57bca1a8ad12be21614afb84e50a964f643a88d36abef1d4466c55f1872e0a04a1a8ad10ea257c2af7c3970dfa50d49f18ad12bfe0e5c1e195fd0cf6466495cc8a70fee4ae4af795f6abff0e5ca1a8ad104ca4f3c337867b0ea232baafecbaf076e2bd2179c26d0d0a0bcc16847fd8ffe22bc3fe884509be161439d95fb8c3e159aaf7c397297e0edcaf78a0eabf314dc387917a8c3b1ffc45787f909be161430e8880abef2f1c0bc8a36abeb13942a585350a6e1afc387917b0a0550d637e86dd2b994f8e37095f4a6a307a49a88200979b1f2c3df82250c0207fa568c39707760ee45e686e115a12f361dc83bb072e0f0c18886fd2afa213c3f186b109ba1bac9f18ad187860c443a7874d15a20994a5f93cf0ffe19bc4578bcd178615ec8ef4ad1959a27ec5688179286a506a9f1c36306564f8c38b55f5872e1bf41e183110d6255f442787e70fc60d8c195871706ae04040a684490a1648b2af9d41b233219ec65755f1960e340caf4c2652bd157be1e192b9297e05e458355eda8362a3453795eb8cf6161c39d55cf8cf6162439d55cd86220f0ca6187292b9a573aaf4c66f279d579e387868b0bf1579603c807706e9578e1cf8a20abc31c3c2108532abbf1a042fd55dd8e1e1a0421085f6abb72c1cadd8a90abb30f0cadd83e7146d08a633e8228abaf3e940d38fcea52f163494b5599a4da4694acc8032aba719848d295d30065575609a870f0a6d56ce03b95b2aba70ffc23955d18cfa195426c52fb86c64beaae7d4c309b1573644b8621228e228a146c26305be0a329e4c68b2791572e3988752a99719bca65530b8cb6010c01e95712615572631595c8a3131a3c8c455c9a6d611ec22884daab8f09748b655c580ee0c22ae1c3b124ea1b1ca4d55c180a2013c0e255bf878e5602adec2ef2b5956ee1cf94be8ddb1bb41dc949aab7309949e755b784421fe43f38354ab6b22a439d55b3828a0784abc44298e9a31aa0edc597019e10a20ecc1d900b2076a214c42908b64522ad8c3a709b156be8a882d0ab5b09b4107461d8c3a1ceaad5c6f710e1450e8a19242ab5319bc92155a7a3fa061a35cc39f04ca193c35c532d861e1bdc8c6c3c50cfa099c99645598e361dcc4408559231956960678691238e191416a555788b2555aad1c0cf0399568631d82aaab3f19f41b6559d8cae178aacdc30107c15666a8883ff07dd565e32e82aaab2b19d42f8524b8742099432a924a9a1b182c6864771861e1dc49da55938c9618a2ac8c6c30baa45ac1a1558f8e1a1b6aac6c041007e0d229edc13527b5562e06782ceab1309c488d55878d06561626286a88d631c6c3585583819e4962ac0c67d23314c5698a8d18aabb) (q (ReplayFast.packedGroup 6 0x23460e55ed98fe023461f55db8ca64552aecc42309511fbe0ad81df0fde0daaae7c39f15c157360468a4cab7f4b049ea55bd87425732addcb3b07862d1a437c26310dd1cde50f91b514951ad639c87370c421ad2adbc7030e7543ee87d90a8ab5b0f1c60d5595a36a303aac8c5cd0742581444f9248aafb19bc39c42c385be0b0aabbc56f14bd55c62b58ab8aac71c0cae6555b884614f2aacd2950c761d0aa66c3ad071d532e32d91a8a89f1a1417c86a8a86b19ec2c38732a83719c43398b5aa7c718142ff8d30a77f1a342545399889e10ba63ec3012b2d31a62bf88718e0221c262ec6f70e65296e62e8c6914b61d3c63e4c5da732317299dc6672675296e52d8c5ca75b0e5c8954a5b8ada296a9ccc56b14b54dbe014802d030d4d463cd87c726dd4cc604380baa6230a749a5530b88a6010c02780ed23d50ed61da9606a5e705a48b052ed9dd606ac7d052df88b6131423952b98b4e43c294bc69d0125497e0798474a4bb196c97f86d723c246a291fc14108124efa916c11d0a09486e43587faa4270404a3e51df847e4d428dfc6d72b2146a63929576a2b7110caac50758cc2552a80ec0db275938561db95bc9c1f1c04ae74dfba48a4c2a6cdc6ff2b29355e32d9570979b07bca664ad180964e62551c2ef24bd29ee3008d2e945f2d945c5841316b128a6abc80ed0399275e83a8fad03563bda4e0c3112b6e184a472c841108e22043ff8625070923061cc8b24917b175c34086a901260c04a00465f8cbe558a42ac3c116591b7e3058aa88c270c4491f458d8b1a556a2b2c10126611386133837e843f1124a0a41279a3a15ec68141078fee469c270408d87861bf4afb8127011a087c8ef91b1020e15ec930857f19fa076c660421f843e023409395f707861bf4188871f115622a445387f72bb615ac5078265070e463c47296150b9a1b7c3298a211102137c2b286290cea19ec45e44dd8d0612b2134c4b70d31087e18886fd2bee049c046821f0c2608a48c6819b06221bf4afb8127011a463c472821f020e22a4309871f0dbe173444082290aba2a4210fc08d024e57dc10f83110dfa57dc093808d231e239436f85cd05de2b4438f88a910aa09a444084dd0c16238c136868524ce19a4153820d055602cca9f86f326e611b446048e599ea15ac55348e39a0615ac55a48d78b3e1d4a45ecaaf2bde29ca42ac6e106c6463c04681272bee0f0c37e831111521f9c42783550e2e086c12285412afa2a0c55395e70f4f18045574613944218362b58b7084d32f1c2b58a36843f477cb019260820f477cadf857b16e10236a1a960d0746023445e8a02811b184c134943507461b740938ad10dfa19a4968875d060222f4544865110aa180454586810d521314046858114cd0236a1a83a3142e08a438f83110b9a1b7437e95bf1152220408386511156582404688ad0ec61f4c33e88d311ae09a4b068127078612d410f818106ce1e9c307860d0e2a16d43b6944f01ae4c4242ad2d1151223643348301253254fc1e1868504da0a9c15581f9041a02cc05891bb11c6215488f919923be46c433d857f1516299c0ed8a7691c71bcc2f083f126e6230628284cf27c522f62b481268ebb15a45464613824e15a4a1a83a3073a28aa2acd18f145d142e95181d489e705cc1f0448d899e020a1bdc68325bd09a60938569286a0e741d18a2b25a250d41d181270ad2182c5444127abee1cc41348695024e1d4a135c1532459049e1e182692836229c3b0866f2bee1bf418883770a1609ac24686dd299619349da83a30c2605f40bd837b0aba156c2ac88bd25a2174c2e885cd0502238c47288e711d21d5c00d875d0eb21d540f387ad10261efc3bc878b03b20fdc10180ab024e388470a8dfb1aae366c2dc820d016613cc35848bd8ba617442e688bd118252f43ab801b03ce10243d6881303b20fdc70a4613891a1b7413483c329960e8c18886fd0a161934a0d88a70ec24ed413587f7115257dc568871f04520e1c13086251102137426f86130c164b444728a1b11d229ec17786690a960a9c155820d01661ac2309c4df09ba0ddc514860b0a96486ca5e448d84d6142c13495f7091a182c8c78aa6891b0f0ca0d88a70fee57dc568831102f21234114838704c2189c309860b0cd24b449b28b8313ae0bbc15382ab041a081c05880b323761ac42a991a88d631bcc27e850108064f8a309d41b114e469c59586130ace137426f8bb90a96182c90d8bd88c27161cb018bae84d70f0c134826b0dba532cb0683a30c16463c503426b8a160f0c134941b115619bcafb871f0c26283c132864f0c162234553817d02f6079c135862908b2474c539426babee23f448083c30ba2174c13546138786506c45387f72bee56ec305918f1625142e1e182692836229c3b0850b0dba532c32693b50746184c515860b25a22a22309c6dd0786532c1d1960d1405142eafb8a910c2609a428595f715a21bf418889c10d62066c8c649c18c2609a428595f715a208a4358cb712b7a18763058cf48c2709a4afb8a910786506c45387f72bee56ec583450b8786506c45387f72bee576430e86e10786506c45487e706221bf41b1835506ae184c54888a9109e1c5c3f1839b231a0ca4358832b179a142caf8461dabee2f1a246c179091909ae3aa87ab03b2383a134c269286a0e8c1358a9904d6) (ReplayFast.packedGroup 6 0x2ea41d18a38ad075a0c1d4839b190d5a0e55e839d14c559ee5cb8b2d0752288a913c6d7118249d456393d5074a2cb2460d227190e23045f7494397c6132436b86c30686250c666cccd2cf65a0c56383ab22562e5ab41c6c309921b5c1a1965b0bae4544b3f567b8dae59ec531927514455a066e085ef1b9d59fe31a863f05a159ee666967b0c5a1b0c8978abcacf70e845084ccd8bae1b0c26486d7068645441a2961d0c6a18fc31685db0bb251cc106966f055633341c9967b05a6023c0978032acfb377c6db83511bc959ee5cb8b4b0746288ab37c2ef060259ba4a1c5d722a218d431f85d50bb601ac027894304260bbc169543fa87e37fab3cc1fb1c51158e2b191aaacb3507c03383ceac9b15b467f4dab8e9a29ea5f1c5d70bb60ac411d8a7b0ea21d3498a8e430baa175c1108d3f0ade366a264c5d50bae59841e8967717c659341e08e771c8613241b9816b28ba2f6c6d583271c5d593631a83db0c7e598416885d50bae362e5c68b851a7b18045ca4be38dae0f4431f838d163717542eb8c7b14b6180464244c9acee1b5c1e8863f071a18d41ed966105a2175c69e96751cee29ec2eb863507b618fcb3082d10dae0f441c68d3d2cee59d472c82b71b160884b39896b0c5a1aa43a68d3f07420e7458d8be32cb20aacb2684c928dd59de2ea85d7186a30f43008c44aceb0f04b394d3d8c6a0f6c31f966105a217542eb8b8d170a180469e567394b608845a55671acba2842a85d50b1a8959be2ea85d7171a2e442ff8b849a7b34f46228221172959b67118db51aea4e146ea566b8bfe347ab32d6651d41598eb318e18acd311fc8bd4a7b9a5617542eb87fd14f634e2b33c449088e3a9ab32c5ef1c91598e2f78dfeacc3175c2ed940693d7522c97f496b92d627ac1108942ac7f58fc55b550b8baa175ca85548b830606148d14be99a5e522c5f4485590aa2ea2b2fd65d164a28441d18af2acbb597464383ab14c559761d0839f157946168c2819d03163662b21c5d50bae590c58a53158baa175c98a565b8baa176cb1d56579c020a0c7065227acae489ab2cc63f0c5a0c041535657874e0e845d456559ab238041428dfcaabf176c2ec806f2abd594e6ed8de1050a354a8c2d1851b3959467178e69064a36aab27c4550dae1b0c1a2816d2c9b010431f862d0556083407a8082ac9716c475056498bae1764293842e9c8b389c2ef8e44ac8f18f43168472ac8b3a1c38a8e66ac872c8c3008b1aa8ab51546fe5641894645eaa85d50b1a6958fe2ea85d7156217fc554563d81d2020a699c30f073a0ca2695c5d71a56182c2ff8d3c9a5717542eb8d2b1a650a662ea85db053258ee12c8212a90b5214700548b83f62c7a9bfc00f26fd4b8e71985df1d3147b6088948a97db115426d4bdb97da2f6c3008be29b372aec554860115613176379958d25c526265588abb0c0a2ada4c1c58f0a6925de22a91ec92e7475442d8d9a92df23fc1d2895491bb0e9c1d588be91ab237447f856911a925b627291bc8a2b26244bb854b009e015462e898912ee58ec4b6853f12de25cc2c18515130558ee26184aa931326244b955df8d1a116c2594c5d92e616e44bb89898ad623324bdc67b18b9145628a898912fe296c300918f12f525fe343870b0bf9145637d84df00aa014c33d9243115220bc28a841314b6577c8c7897f0c1625eab13c44f08aa12a2b12c3a9279521be32a886eabe7113c99f8527005e10aa778cef11db24cfc77a523980a2015429e51f1a3e248e2a98c2ef0551474633491d0a99b1214999518b8b2e0722202c055080945f60758d01abca0f82559c31329991ff668087fd0ad62aca2f0c8a70fee22a43f188ab0f9e1dfc3298265061e0e6437381fb11460a2c19495f3065a1784221824f22f9350622d84c30959348e2ed823b1c990afe33c82be8ffb1ff439a4d21874209941e28ce98cfa1aaa3fec7fd19d22aca68dc6552b6133a62b68d008ffb1d3c6a04387874e4f5a083c58509be1ff40838387114e188439d4c6d89be54c2585c44d085d2a6e382918a8e6b1cd467449c18e0e270239ad6251a462a6c690962718da58ec1cb83bb16160994b1e87351a3558f654d874d1a4158ee54d912b1a4158e623180cb0965564e2e69592a357173432891ab24911d9e3b38384a6571adc2b347358cde1cd2613c3370a091cd69e78c268d571cd435586af26551aae8cc86ab0e6958de1e193eaa7971934394523b8e064f2a15fc3c10c26088491d82bea3b309b48ec56358de645341198257068558ce097811aa72f4e5c1c783910d8e1b3c18d86330c7609f42f185f707d200cab18c31904f646dab17c093016958b622e94caac4b1d1cb12562b83420caaafdd11f107a137c2c295fb2485462e33b918aa2731cb489c56298cde4f5ab13cce927a658928ecc68f23b1589654d8d20ac4702440194a9b8ada2a6ab10c1f9023a0cb2b0fc1c9012e0732b0ec6f3008200fc1a35445898e51129f4c6f3062656349f4521f9916487ab0dd1d709c158662bb857d17f907f62bb857d1941002e12382e30fb61eec3b6800b03f9585e34085f6abb71734aed52eb8cba4baab0ac1ed04fd584e32284728aa3163c36286bf0aa2051429b560f87b60d02b06c751156d58265fe808d18912feea928bfaac0b0f1c26c55f78d0612a2af9c29101be0a2aaf8cc632bdf))))) (q (q (q (ReplayFast.packedGroup 6 0x36b431a863d0c7e18b423d941f1bde063c0cd8e171cf60f4c0dd8e8d1cb60b546c682b916cd103e31e862d17b629ec6d68d4912d618d431f8d6d081e15bc4d9941f1bde063c0cd8e171cf60f4c0dd8e8d1cb60b546c682b916e1103e6b6896b0d861b5427e88c31d3229ec6d686350c7e1b5c46c941f1bde103c70b81bb1d1a46dc6c68a5506f239ec1e98e5b05aa0ae450b440f8d861b5427e862d0c7a11cc22a88d914f636b401f816d1ada03d4041823d0bae2a2c46985db0bb2103c058803301fe04246e6814f14f636b401f917f1cb6038c08a81d508222e32207c23d1ada29ec6d688d9283e37bc2eb8a8b11a60134a5c8d3d1b1a035c1b88e6b02b607548e787ab081e4d826a4ca7b1b5a18b4a398d191c2e362c6b696591bde063c6a44d8b9a32385c3169473034a3526a608d3d9406175454485db1456085c0fd8e309a3318b43618c7b87ae44ba4b5c63d0c5a25ac23d4be98e9a2a424b5ce9f17d237bc2ad863d0daa29ec6d6803f0d9618b42eb85db0bb231ec027808f297200cca398473021237344b58cc10a7a1134a2b4cc1997229dc2b78cc098f718d431e8d19095e12cc2268c7b0daa1b0c695d64909f934666c68e9f14f636b436a86c318f6503c27e8d19090a121c74d8e9908aa592268cce9f17d237bc2ad862d1932299c2b78ccda982328263dc1cf17d318f436a8e9f14f636b4365863502160d845f48d6d283e024402880552472061c6e684b3237225ac645899a986b18f4316847a97d318f43168bdb814611ea5d4c5a5034a053c0eb4361809e0d82585c5d70bb22c2a5c6d20928a52d2e2ed85d9007a588a596c255059208d2052c08901be029258dc24f29b929ee08e89e98daa1b0c282496b8a12175c2ec850f0a263a749cc8e989283012c1228768927b1b5c3618299068a4ca2460c08f0169215612183510445142e071850b05c5180e06b80e31b05132630085ff0ff90aee6e181091b450ace0c491ce8017175c2ed86031182002c1598855046e01cc1af8b1a8567180c15882b3057636ac1cb92268017230430182b3057659dc00584c90c6a18fc36b821b06a60d3416c8ba91b8a06f48db48c18c060acc15d8dab2cee002c26486350c7e0ddc460893d04360d3416883d51ccd24f615d8dab05660ddc264800b2cee230442a89eb0c6a180c31f82d5077e0f8473381b7069e372242ac6030c6a18fc59682d08c07176c15d85d50566085cb3b800b0bae08ec3018e27127a0ddc1e08d2b10a9180e2ed82bb0baa0acc10b9677001613241a68e290c06175c4b59677001618fc36b9675044246dc4f4948a927b175c2ed823b0576175415982172cee002c264863f0dae38f4713834f1b82014449e91b7281e522c6d0832512b124f642a894103f62bca159c2bb2cee002c26486d70bae176c977893d0476215453d8b4b2ce638f41a78dc1056630d47138321165b0f547204a7b801659dc1e0893d0bae2e342ea800b2cee1b5c9778d3d128331ec1e08b84927b0aec6d5863f0baa18b424682ef0552250449e967b1a6a2aa42b78d1292830aec2ea85d717b524f62eb82bb091a36acb3d893d2c7e542c2b7966b1a3124f626496771b5618d42ea862d0bae1aa498a8d9b08da50bc1b1856f1a8d180e6958b2c8ac718d431f804f00a60b62246c6350c7e175c8a8932905a10aee2eb85db17d208ecb3b800b0c7e175494a848d14f60d3c1a68dc1186a38ec1598b8d127a2e144a082bb17d2175c2ed823b0c7e002c94a967714f60d341a78dc1091a014461a82b3199a390215dc24d067e0f5c6d08dff02ae180c2ff9246856738ec6a48dab2cee002c26485d507820acc15d82b9190e31ec6c081bd038606dc6ef8e4d07c231941cb8562986b59dc00585d50bae596c180966f0782296c63d85ff190129ee5f485d50bae18fc00592952cee176c11d84c91869123631f929517d2362c2468a7a9b17132400596770bae176c11d85d5186b38f4b3a8d8a891b1b0c26486d706860edc1a385d70bb62fa411d961d2cee002c31a862d069e0d346e08e2700a205841ea825f0d5230d46af80f5091930d671d82852c852fa626486350c7e1b5c2eb86c317d2499c16882d522a20d0c1a383b706c252e41eb85d50bae366cb219655031e594a5f4c4c905de0f545f44ba995e6175463d84c90bb6085cb3c8ba897d318d431f86d70d8646fc1a1965b05a1250ea468e108017002c62285d7001630f42ea86011869002e4a183d5001527ae2eb85db04aa08da1afc35f00a627aa5f1d43f1c0d27ae31a863f23de0d7e36b89ea80170d7c73b894317c6132431a863f0bae176c2ec967f1cd20b5472c823722a2033c0408e2f085a0f5c01c8e8f1c2210f40ad80e300160a04a5c85d72cfe39646b59151050a38ba1afcbe902ee0d7c264863f0dae39a48db836319092fa631f86351cee499c26485d705a20b546f691512ca20d8601f85db0bb2025c085803286bf0ddc5f48943063e0efc1408e7717c6132431a863f0bae176c2ec83d71cd20b4472c8e1106be0d8411b915101c6020403e96511c5e0b8ca07813300721f6c6e580ff0f36537409c8e8f0a1210bab3dc75114f539de5f18a2317c62fa45cb856d16e52fa64a183b917d134ae5c281fb158d2fa62ed94730baa085c717874d1a562fa24a1ce7712862f8c36b8dab2cf649d4b42d68317de) (ReplayFast.packedGroup 6 0x12ca05fc0d908a211b40218d53017e354498c87830f1e1e6c65240bf9aa6022c12780d9087a03e402380b700a2436c0b1926b01fe04246a7947d02ae35948b1825b1abe357415b81e9017e4e3c3e58786994f156c289932e994b018c0828d4f293e13dc6b94c9988764e2a535ce1b08da4ccc6ac4993802e18f42058635016e12d425685d714da175405eca6b0c0229c200bc40f002e02f46eb899308da386c06d81951b3a13dc70f85ad088a28bc70c84831c6128be06d85d722f611fc64949939bae06646ac40bd802e02f41eb89931aa606bc6f54993833606646b4411f80861b5403e806900ee05c408f45bb8ad63302283c63f0c7a028402186cb0daa1b5c36885d70bb61b0c02a914524d6051c8a084f724e102f605b840f0c6a18f42eb846d017a12f68bd91450b2e12ba05ec40f002e12f423680bd1d4237cc06d81951b5e13dc75184451b9902f600b80bd081e18f42368635016e12b425e862d0d86141c2dd8c7b104f328464c856d1951141e36a863d08da18d405b84ad097a1b2c51780db087206e429c85070b3e12ec41488270f3648340a194bb1bee36dc007949e8a0f141c2ce411f8d62047a283c5d70e8e1d242838993194315bc2b58ca0932732943028ca68a0f32cc2b68c9e823f1b5436184030a0205a4a6d8132817b103c23684bd1c2e047c27b80bd0daa1b2c299863d0c6a02dc25685071d423a8c4c991272039141e2838ea70a1a156c644450781b6050c3c4882d0b46536205ecdf71be637d406d9293203a004c05e8826823f103c70b846d097a03c40238e3b1be637d46cc80db0b4610e40d684bb1bd620a4413882d0f764834a5d8037010a00448a980b505020a7c6f08ddb048e141c08f80649c7706546d88daf01b6168c21c8e31a68e050a70bcdf91c2e06546da4e179bf23a942368ea90872036c25e84f71d5a37362d68c93a68e264e06d9318897b11b425e8992945f11b44c9cdf503360f5c74144bd8bae11fc8bd84831be6066c1eb8e7e802f02dc20786350c7a175c00b84bd1326385c23684af22f6324c3658e1717ca1b542eb840f0c6a18f405b846d095e45ec29e841b28e638c45178e3b1b9928be3658be50daa14f420d94731b6a3a940d68e8b2622398c05b86350c7e175c74b82d5057228bc2b68b4c9c771cc42eb840f22f632342e38dee9c6318d431e80b7095e32242b68c949c530f140054e179c2e353c0d783d71b51385e0d581ad07ae35a26f7c00b0d961b542eb917b0a7a322c6c5d21d2441324e6d58c8f9d52120c7524c8da8423234286850f1b9d323675185131ba5264e25e8017016e103c31a863d1c46367426384af1c3612142eb917b1c3236742638e1b1c4606ac2d18d5913262f946dd85130daa1b0c280854b19192f960288be493271b2c36a8def132614f45f2c1111695131e23684c6897b005c20784bd08da06d45f244bd836a005c023863d0c5a367470d80db1b16230c0df91671c3236ec23c809f035a120c0a681011c1a02d47008c8f105212f2647c0370baa176c3c7876d024a08f4123831f042a37f2646c5d7191e17546468601192512f6a4284bc9b17005c666c6d50d8614025f2cd9d098f06ac6ac4017881e010c31684f70216131c00b8be5036a333404f91a2999b386c70f80b70c6a18f402880551b1636ec256922b1c312f9600b8e23131705a48b0810b0c7a18b423c809f2cb20f4e9508186802f13dc02385d708da005c8bd898b1d5a35d47118ea5006a021c06a81af02d210ec7459161298a0cfc7398e3902be09243b68779294e0f4c731498b8baa176c0da8e1f1ab2386406a81af08763834a628e0702be2f9403e8161026208544c54be5836a5314703815f087645840df833f131736ec6fe851126ae20dc95e401788da13dc05b847f098a262c2488597036a387c6ac8e19006a021c06a81af1c1a5314703801702c236ec288871517c9005ea628e0702be10ec02385d70bb645840df833f1b7637f428882490eda005c3c18351017e37fc158823a931713dc36586350c7a1b542eb8e23096606c429b9144898f15d4085840f0d9618d431e86d5098e507c0488055247211b40c384a91b5646e44c5898f0b0a002a263c575081e13dc2ea862d0bae36b4263953b09a245ec7fe85c91c3e3864243850d191a32443058c92898f11442ba84f70bae131c8bd8ffd199a121c70c8ea301f2168426d92210e92002a263c4510aea13dc02380b700861b2c31a863d0daa175c25984c700aa4514284853702c2020c11e81b11c3e35642d0803501aa06bc70694c51c0e057c10f4ccd8aea042c7fe8def0b4233349fc8e1e9bdf15d43658635244237363a1800a999b18b42b7856b199936b631e862d08f136ae24284871d4136362e19646881f18b431e8473142e170c2074d8b8d961b5402880550a71269e4d389bb0ad2279a6b6c04f25ad352698294649a7b0ae4a304d0f82da29ee22a8556942f1b5436184fc881f285c2078a7b17b717542eb8d0e94f7103c53d943c8f4f04248d1440f942e103c2ea85d70e9a2f6ca2d85690f4e2a9a5edc5d50bae15ac2b68d170c0234425c6c7350ad255c250bc735142e103c3a68b8d0ad22ae25c6c73514f715ac2074a17881e1cd42b5943c92d717542eb856b0ada345c68885ff1a39234e0e1853888230c7ca07440f881e2694543896b14f6)) (q (ReplayFast.packedGroup 6 0x70c71141258a8a37f41258039009e010c2eb85db1c36111c09284f71c3e1db4700948516a2039c41487bb279a36ec08491a3011e5954a038dff08224c3a414c0e7105213dc70f85ad09811db609284f71c3e386c02780430bae176c2ec8b2d1bfe1db40708d59011e00cc2d681091b760f6c703871506a21cd461c85cb2c82598a3b6c5451bfa2cb46ff812509ee387c70d8447049600e402780430bb617643b68d59011e00cc07f81091b76054c486476d814636b2092ce1b088e36740928d5901c21db448e815702b2381c9858e1e923b15146fe8b2d1bfe012c125803900861da4902891d2a2e375a48ecb2d1bfe013c2ed85d9012e47b40198dbb01fe243656883531c211db670d81251ab203846ce84470a8a37f41258039009e010c31a863f0c5a3804a4286a92caa0aa448e876d23da36ec0a691728edb35648c28a0a824b367470d804f008618d431685db0bb203a4047803301fe04940a58157029a05647038dbb1c3e47b4229930b1bae3804a4286a9032a24342cf85a30aae148c7114125809e17642ed8043011e00cc07f8d9d1c3615146fe86d50d8604940738e01165a37fc0f4876d0562255c8f68dd7032a264c090878b0f864e3c4a68e1893270f6ca1149579c2237f45968dff01fe367436a863f0dae1b0c6dd811b06a64c449c48e0d06920e343c587b7064e51fc090839f17311db65968dff009e17642ed8043011e00cc6ce8dfd0daa1b5c361946f0eda36ec08d93111c1a0d247088327035a0d4c512476d8c6a18f42eb81c3028e553a092c5451bfa092c01c8e1b088e264c3b688290ed21e3402785d90bb6010c047803301fe367431a85d50c5a175c666947d024a508ca5c930b28e6255ca4286a92a5615bc26049938daa1b0c02680491c3236ec4a6c44b2c9214022a2c04f008618d431e85d50c5a175c2ed85d90a8a386c223894d1c0e09444c98d9d127a055c70094850d5211e4073808f006603fc5a9947d13be13244e64b53835a52e414f8e0c96a3381c38a89569327253470385450c7a175431685db09ee387c38a8957261a11e24abc6350c5a521435487fc929b151412d9471199a013c021863d0c5a114c0b9963d08f1151602780430daa1144077854504b6517404181730d6115162eb86d11c3210f42368d59006a17542ed8e070a8a0a04b2d821722d6380418f8dff01be0a1c706833f1b3a131c0ab81290f1a25022a2ce0704a2175c3688e19087a01342368d59015613dc6ce893d098e055c70080df192d02ae2368d590daa175c3618e1f0a0211240af871506c2375c0cc808901561de4908934d0a8a16842848e23228a386428881c31b75249e27b8d9d1ab2010c49387910ef61ef405680ab01be004470093ab2616381a493cd9d009e18fc31685d700c64cdc6dd8e072c92059ca1391632cc62822486ce1b088e175c07384c110521e3c09180630296055c6dd80831c0e592412b9663155516fe2ed85d9009e023c2df46d1892a45ea2dfc03307b31b5436b81b70366046a05fc5d717be2f4a05ecbdb0e69005e2078017017a02fc2eb840f08fe45ec36586d507b236ac64785bf09ee1b440dc85390b3a1d24a1e46d18bae11fc8bd8dab0b82323a2dfc6d50d8614042eb847f22f636ac647943d0c5a114c0da8171008618d431f86d70e9246dc005843b23ce1aa228aca25011a289a21dc8cd11f6023446343d9881e0f6436a86c30a02264c228847f0b8a05c42eb917b0d9610ec2ba853d0aad10ee36a86c30a02264c22880f908fe171426d846d0a2a10ea2b1c3c30015145607c847f0daa1b0c28085c509b61d2400583dd07ae158c035863f0dae175431685db0d8644bc1c68515068a0854a43947b124e24344ab894d0ca60e84927443b8d2a1b54361850102e2175c23f917b016e010c36586d70da2020c938823d23ce06d42df843b1cc629ae0439460932711442e2846d0362014405b804324d6051c9b345bf816e18d431f85d705aa398c15b8d22887735bc2438d7487b3103c23680b700860f640288109036249aa1ecc40f09ee114423680f90bae11fc8bd86cb0daa14e41ec877902de35bc243843b1ae90f6620784f70bae11fc8bd845108da010c2df85c9191a1b54365853901f211fc26d8a7714f215e47528d7507b23ab22dfc4f70bae45ec36a86cb0a72114407c843b8b7e136c3a4859c87b3035401a816901f2011c21d8993279a32646e2947122c636fc6e081e91b821f1c9c782b7057a0f624c9c16901f217542ed823d0106014ca3c946d0602084a05fc5d708fe45ec02186cb0daa386424184871c36388c228846d1ab200d406a816f0ef21e3c90880bf09ee387c21d89931b7614e428893cd02a629f43048544932702dc0288109037e49aa05fc6d50d86367428080630b6e36ec0b385230aad02f600b80bf081e02f42368993266635ba4c9c5d722f61314a1e40bd881e02dc31a863d0baa175c25e84ad017a29b225ec6350c7a175c25e40bf802e103c4c98a6b017e18f42058635016e12b431f85d71d222d444f596651c920b6415e8b5296a33a4405b86350c7e175431685d70d52397c16a82b916a22d4c2ff8b54817f4ccc05f43d987b2396205fc46d008e02dc21e83df1ac2036412780bf036211b46a88ca51a9e37360a69212994b11b46a88451081618d431e84f71ae6512c2888a65036a) (q (ReplayFast.packedGroup 6 0x3cc236882908a6005c0218db10b6203941ec805102ce59248f580831b5e369411e804d0872056c91143d9802e103c11a84f708da36c407285b10bb617549868d9f1052365c1ec947b1b4a27ac1248da106a21fba1ecc017029e103c11a84f708da36c42d880f31052114c021930b23d601546d7843907b120a6207823509ee005ca1884c7262220a40d38da89053068400b44c7881e08d427b84c7002d1e9e2ea85db28da4c34a3c476d831654022a4c189020651f22a2c089006a54da11ac017046a15142a481a5123915262a28017034a151436a86c30a92140411a80171ae605740c781a71aa635a41b094c51a9a011c06b8d651ae617542eb84490e2a094439a91f309a2278426489ce8a8b15142a480170b5e50f426894748c1f175431685d7098a54eca1546098baa175c026804711ce23ac6c785ff22f6131447842238022088a2a2c6d50d86152428082351ae6005c06e876d240a182401a860f121a4c5c725854512811db6053816f0112364c1b08df68a8b35cc31f862d0bae36cc2a2833928e20ab47438e3705122822307c549046a35cc304890d1d46013400b80dd006a103c36a86c30a02010c029876d1b2603bc1b08b2d1bee3984044824f014e249c3bc940f0c1e1ac23b6c0dd006a175c2ed816f0ef208dc307c23d04ae1514a6e4609881e175c8bd86d108fe4ccc6c945499b5a08d600b840f0daa1b0c236823501ca038c2838e5f011e02d474181a70a02013c021808f234604b4518943c846b1b5436182350a01131e0c781a11b3108d6207846d002e08d41b0941f098e01545f288292cce51042a4876d0c1220b441d84c11d4e3a846e885110a85182602285d50c1e180430488b300c9183e02285d50bae272445a860f00c91db62ea85d70c1618144e4454980aa2f94414966728821db4416883b0a923a9c6c98ea3090612ea3b6c63d0c6a01542568053008a2f9441496670c5a175c3d386a928da019445888b7116a1db4b3247a797ca20a42ea85db261a4c44a3c8065034e00e471644c780aa014c2ea85d711da23a498b96650c0217fc447423593be103c23684c728e208d4a078133146250f400b8db32cce5104207818f0bae37dc6ed8db70072092c02494150a1214448a28df2846b131c00b8339046a100e0c78a52846b18b426394710daa103c2369667002e51040218635287a1aa412e80f3131608d441480510d6108d631a862d081e11b435480f304ba51c400b8235132651e43d3804f080645b23d3cd7f0f4e36024c9c25d2885262e12e85d70bb637dc6ed815d04961e9c11b8dde8f4f00e402592228edf01443d344c7881e11b400b94411316131ca1e80170a8a103c23686350dae175431685db0d861aa49868343016a023c4e644c7881e11b400b84c70d2a063c4c944c7802e063c4c580170a8a103c2369667288237dc6fa8de5098e069c12887fd1bd61a5c19f8de11bb602d401c808f1af6011c3b7934c9317005c2a289df081e11b4b3394410baa176ca078133146250f44c58a3f042e0a7c529c1a71bd528c62368043080628c251fc18f002d28c601380230c6a18b4354940101e60bf404149df881e11b4b3380172882010c36a85d50bb61764361807d00d201dc0a586b10a0204b4a07927728c60854019808f13162736b338017287a1a544c982351b22364c6c28715111d264e6fb8df5098e223a4c5c0171316063c6fb8ddb1a9236da4c5c18f098d255e95182e2929b038c06e8d60924f20a49118769240a029c48ec5af1ae5243621e84491d4520a60ae814f1ba51db634b8d83090639722dfc04d0096391a2a2c15d02b639c211ac047002e103c2eb854503ae0ac43d587b1241a4c6423f917b046a473401c8e35028638ca11ac23d046a51e22a2d54d0fe9141e072948887b335dc6d78db1023f120c91a40ab806e00e46cf4017881e02ac08f8016868b02041094125887a373a08fc0eb009e010c36b85d70bb61764361811f07ae141c27b845307be020c1ee83d9068a00cc09280c90476097a283c3d70d9618d436a85d7036e06cc0dd85370e8645140058c8d07ba1b5c31f838d0c5a1b0c8978507150232fc2b68cdc8a0f1044263819b2c89131e6fb87151bc9104651f808d14a5049631f85d50c5a176c10b85bf055502fe2eb8bd3017e13243058bdc802f02ac00b840f024a35dc36b862d0d8610441ee8d8507ae36248978345035a0c8c25eca37145a15a451544118daa1b0c2e38500824b175c27b8d93082245146c781250a1a14446ca81b91af1104627b85d7082245ec22584bd08da512c0d8850688231b2c36a8539037214ca092c62d0d8631ec2eb91451b1e13dc6c984490c6a10446bd84c70b9235040928d90898f364c1ee8cc11b0a1c545c644118d9618d431e898b036206d42e48d950e8612cc6f741258b5a04946bc81b91b2a156c2408c88824b041413540ab802e103c6be804f024a114407780ab0822571c2368d5906c2375c0cc84f71c3e175c36880ab165a598c7038715155910462a2812501561a9c36a86d70d86367428084c72616508c1a38a3081571144077846d0a8a37f436a86c32caa02ac6ce8501098e249a055c46d1ab2380406f863f0c5a151415496550bae1b4470c843d009a11440778dfd0496010c27b83611c3e02ac6eb8e07033205ac64b916302a6598c6dd8b010ab6) (ReplayFast.packedGroup 6 0x53c0038da301c636c421c85b1015648dc26040bf881e08d427b8017000e368c0718daf008a36c421c85b10156130441687b503b102ae003840f046a13dc34b8da2808b103c11a84f708da353c00b9431000e368c07180ab1b4a59840228da101de35dc0b782b70eea483499840ab887a001c207823509ee368c127846d1a9e00d400b9431009a038c0ad94dd24461de42d2816f0eda36d46bb81c11b310116003840f046a13dc6d1846d1a9e005ca188453008618fc31685d702e6458c6d085ef008a35dc0278977284e096c6cf828514110116207823509ee114c0b9804322c636842f78d4f002e50c40038da30c6a18fc2eb80b702de0adc1698779126a1f1c041938f04b607a46cf4007881e08d427b8453008618f431680ab08f203ec00380bf1b5e011412882451b4a53c46d040bf8156103c11a84f7000e353c316863d08f220a42eb917b0da211fc08f4045802e001c207823509ee01146d2815b0156353c06e8035047e20a402689bc808b005c055840f046a13dc0038d4f01ba00d4229862d0c7a11e407d882900864c2c8f58d7700a2011402a816f1b2e36bc3bc814f26bd001e11f840f046a18b427b863d015611e400b86d70bae1b0c00380dd01ae35343688b2d261635bc6af893d068e35942f78d5d064a2f2c26880be800f20a4003801702aa08fca2f4007847e18b4207863d015611e441485d70252001c6b7860f22f5001e09483d9002e0554207823508a618b431e80ab08f220a4021856502de029c0428007001e51f42569419024a0144b2491a3022237ca092c5d7024a1b446bc44ad846a103c2eb85450da212b46f945459b1e230c6ca44ad8bae1b440e08ea48253013400b8155006e18b420782350c7a02ac23c80fb1052114c021843d07b237343b4947d0f1a003c09480a7063e354499480511aba47ac99b8d6487b318b420782350c7a02ac23c80fb08a6010c128824b048a0f646b294f11abd0f66414801702de4e04140965b28f22cb46bf423f881e08d431684f70c7a02ac23c801703a2010c2eb85a507b2013c3688b2d261624f4a3c823f038247b4752843d2cd908fe207823508a618b427b863d015611e41ec8b2d261624f4a3c85d70da2005c2d2823f02aa167c07d88290d4e136c24c8df91aea3a9406e854487b3005c11f80ab046a152446184ad07b235346bd856581ba4df4980876c87b3103c31682350c7a02ac23c882908a6005c304823f02aa03ec02180d707b201440b3926b010603fc11e812328fa1e443bd816f087a35ba2a4c0170b4a08fc2cf862d081e08d431e80ab08f203ec41484530c6a36546ba86a702de136c3bc84b30f1e59240318dd4895b08fc207823508a618b431e80ab08f203ec00b8043118606fc1ec8d4d1b1e35e421e938504a209146c294f11b010f6611f859f081e08d4229862d0c7a02ac23c80fb1052005c06b83d9266611fc35384da87b351446b78d51087a373412289eb1abd08fe2cf862d081e08d427b863d015611e407d882908a6005c6a785a51b6a1a9c26d847f0932047e9998d768157103c11a84f7002e11b4055811f0b6236c208fc0ab002e16c400b840f08da047c283815501560f6498885db0baa4c3411a8e351b2237d42d280471d52230cb25824b087a152208fc01702aa02ac1ec931101e6103c2368829046a114c27b80430daa1b5c027808f165a468c07f811b02ce592404185bf2c9608f408f843d28f9047e00b81551052103c11a804f0086023c8d180ff02461e4c3f9930b0bb61754986846d01ca22cc71a83251cdd02ae1ec9311081e11b4414823509ee005c02186d50dae02ac07285071b6237d4027808f26fa468c3ca811b109615c42ad81c31d5102ae1ec9311081e11b4414823509ee005c08f8db11b3202ac6bb823f0f12483441687ab03ae018425d8a2f090636ba11fc40f046a13dc2eb8143263259a46d740ab8bb61754986840f046a13dc08f8d9f08da36c41ec9311015620a4229801700861b5436b804f011e2cb498591a31b42369408d804b047e056cb248daf08724e3208fc40f1052005c021811f009e023c8d180ff2925047e1ec931101e6176c2ea930d081e11b4414823508a6005c021811f23d622dc2b287ef1b6e176c2ea930d081e08d427b80f30086114c8f583d9262251642368df50dae1b0c1a386350c7a175c0b39649010612b412a8ddf1be6120c5d647ef8206524a2b2c01702aa103c11a84531b0a35ec6c88d7f1af20924b248d8f009a10e42a4411f802e05540288055116a1fbc00b8dcf1af210e408f43d981e6176c2ea930d081e11b4414823508a613dc00b80430c6a18f436b86c306920f64458930b23d6141c0288055095a159445a88b71b9e35e46df8dc909060c9c4a248b7802e1fbe0aa87ef00c522d600b850729d637422b2c63d0c6a01542568051002e0554207823509ee1b0c36b83490bae592c45a8e351d0637441938565129e104c4a248b58b62005a458c017116216c400b83d902aa176c2ea930d081e08d427b947b105204a43c987f3116222cc3c880ab08da39bc71a85a504923aa446189eb0b7e3a8421e91cc9167103c236801700b603942838e6f165a0dac724834d1d2122c6207823507b220a400b81550bb6175498684f728f604a4447c78d0f5a07623f7c78d29d90f66207823509ee176c2ea930d0156)))) (q (q (ReplayFast.packedGroup 6 0x46dc52d81c301921d0c7148b7c82430374009801701ae35345968d5f1ae201146b785ef000e1b2c31a863f0dae17542eb8121053235742ef8d6b236e296c0e187430ac630b2090cd531a9e06245968d5f0c7e1b5c6b48393024235ac2eb837914b617bc06581291add04865968d5f009e175c6b583791196296c8d185ef028e2c2c6b74013802e039400385d50bb64c340098e350bbe03942ed80170baa4c340098e350a0e2cb4724804f007a023c8d180ff11823a0c02c8e91024a1edc3de879102fe37445f2876f28ee36c4193812082ff01641a99388824b07a402d81ff05025002009c01713d6035c009817f024a363c00380170bb617549868d7f0bbe36042f783db1b2617542eb8d850e2a349a0bfc0d7002604946c78007002e176c2ea930d1afe177c01e80d30bae11540bf8d7913d636042f789c923d636141a88c2c82ff115400380d7002604946c783e5002e176c2ea930d1afe177c01e80d300a2059c8f580831b0a09546c085ef025a20448ad412d83d2017402d87cb0f7e213411394a106c6185a092c007002e035c00985db0baa4c346bf85df01a62c2c22681290922365402a800707e21b5436185a51a5600f436586350daa17546bc853723d636144f58d8106a21bc461040138026011624a81288027005c0098007009e507c36a81c117ca00f404791a301fe2cb42ed85d5261a1b2c2eb853d008a11fc0928d971b6a367c6d08daf0bbe17bc2898cc8824b016402e80070342048c3c58791102a203c1fc800707e24b8ca558e44808b005c04780d301a20bbc9a5401d8e060c440834013809e00f404791a3002e2cb42ed85d5261a015c06986d70bae004c00e80d105620e540948045024a389c6ed8e331c5e17bc52d837907aa38b2022c0ff000e175c6db8dbf1b82373cb4081e907ca4e3c52d80450f8904a62eb85d91cad049600385df011e034c00e80d1002e013c01e91a3165a1b2c2ea85d70ede070c0a392d51616002c09481251b6a36840968dae824b023c36580d301a24b5400580070bbe013c01e91a301fe2cb42ea85d7024a0c9c4608e8b1c8239fc096d1f70bde33ba094c0b528ed049602c805b0baa04843c587910f461ef4a5082011bbe393400891f7030100762ed80170baa4c3423f8499092a007459680070d9618d431f86d70bae377c6ed8df3295607a42f7881d0e8646dc6f68a5b0f96002c1e2938e803b033c2ed80170baa4c34047804f007a468c07f847f0932125400e86d70d962cb40e88059000e0fc431a863f0e8607248db800b0ede04946d78e471c664b8c0c4812d0f7a1e4409094a9064e04a2096d4a1064e0c94094ce7f079a39b2092c04f007a023c8d180ff002e2cb42ed85d5261a015c02c805d000e0fc41f281251b4239140c481290f16205420a850d263e170c7254129965a176c2ea930d1c4e013c01e808f234603fc09094a9064e38f41e68e40824b001c1f285d70bde52ac52d8817008a38bc1e283c3166d0116003803b0baa175c0f485df0eae05f4677401d8dae005c5968057000e00ec31f85d50bae393471c8df91d4a07a41f285df0bde52ac67788170eae46dc0be8c728027005c047804f007a468c07f8b2d00b2017406980070026034423f8499092a00747268e4707ca144c0228138803b1b5436b8135023603fc00b805901a60494a298137191a0d4400e825d1ce6144c736412580ba1e743cb881b0f5604940c781291d4a16940ec4129a956001a092c0071bf253946f940138bb6005c2ea930d011e013c01e91a30daa1b5c09a811b165a016c15881250f3e004c3e58ddf1bb604a421f412581fe005c596804f00b2034ca2981370a122c2c092835306a23a3c734949f04ba05ac4bb8e92824b03fc7218e47069e527c71e8e4b04ba0072009c18f002e0ac404780b5009e00f48d180ff165a176c2ea930d00ba016c003879f0f321f2c3d2880b024a04a47218e4106f205fc00983f28253176c2ea930d007a016c069835306a238bc73481e904ba05ac1128083089a17bc747412590061f2c09481251c5e10fc72141299c8210fc716412586f20f22055d553026d01163ce881b0829005e071894d0c06013c05380e51cbe005c01e808f234603fc00383f10daa1b0c28284fd025a02ac0228e6281571154047805900ba034c00386350c7e12642db88c301a2397416883e51cb259841f98e510aae20241a785090f2e04f2053c1a1031e368ca0f8de0808b16940ec87ab0f2e514c28485131616397200bc04f007a023c8d182bb1b862f946f08189002e223c9be40179b86070c2d28e62800f103c00b8007008a253423680aa808b029c00b8045017f05540d081d4814f005c02287ad0342103c02280170f1a4df405f80a700c60494236812917ca16c46e84129817e005c2d88df4824b02fc00b8d531aa216940df8d74817f005c0228155006e001c207823509ee02fc236894d2862049409487ad0f5e029c6b08b1b1add04a600b840f046a13dc05f846d2862001c4a6804502aa077a092c0bf081e175c8bd84c5098602f208fd4ed014f48143c6937f014d02fe00b8045034218d431680070d5250f2055c007002e03940718e5e808b103c11a85d7008a45142a5801709ee230c6da85a50e6a45ec00386350c5a56145ed4045802e103c11a84f70c5a18f46d7804508f202fc2638be51b2e) (ReplayFast.packedGroup 6 0x1b944a948b38cbe252a458c57f0e65223e245803d008656048cc867b1aae24b2416c3c525e120a601f80410de60eb489e481b8de600fc01e804110360234411913d1222220c4be4823876e0eb4488481b807a01043fe891f076e220a407c30d0c1d200e38195bc8fe7010402185e88fdf01246e647cb8082010ca4e47c58cd254c23dec3a511ed1ede1cf88f68f6b00f40208043214a3c6414290d08f4b0b548c182ce8f47261404689668f3f275430589ee89171e24245479d86c60c3419447938af656aa2dfc58112f5122e2df87310dd61d4c3b6923d00820504245843f007a010c6ab85bf0f2602344af856912b91e4e2df83d90f26263448989710cf64b041b683a7128d1e4e2b688d48917196c17c86850d5212d401e80431aae16fc4df89970b0219ec4bd88ab12ce208c4d8808d08b22614245827725891e462c0867b27ad1e3e30289c68edb1bac4f987350ad226aa2dfc5bf0eda1e3a3c4c03f007a010c3c4478f8dd600fc01e80430ea61e2627f85c308e91b46038803f008601d436846eb80e200fc01e804300ea1bac27f850508ea13949a7477b80e201bc020804300e601d4305949d13b51db62df87698ed21bac4fb9245136a15a44e2476980e200fc021807509fe141492293b88da313fc9dc85048cbf010402186ef0cae17aa263c4c708f5183e2e692148c130a1c84f456380e200fc02180750d7e158a2dfc74b0b7d180e2a086fb0e2d16fe038803f008601d4ab485be8bdf1d244f745bf8aae13fa2b2c6c70a89158e366870d0aae140a2a4d049064e41b22a2c6d90a09141e35f86cd0a09131e22d84da83173b447d1818b1f3112c60ad8fcc895b25e41e68984891b25841e68966887f194432a8918882b259c4aa836313e50f661ec89a30b022632207c959129215ec4a343d98af6161c4c843cd8dd2197a16cc053009e191431c82d8855f177c157915a872b255c0ee439383060c6c97f4361806a011ca3342bb856e0b8a14ed18325d208ca14cd20903a908d627884f90db507a60928a5682ff2984092c56914a9030e52a80c314ae1bac2b48a608187297c3a886ef14b2182c52e40578ea22972022c045222a120c8894045890e121488840238026008c6dd80451ba2039c1ef8dc2808b004c0118dbb030205c400b803d0c7e18b42eb83df07ae0f746e18dc91b8a372c06c8d79009e0114a5c8977036642246db8dc12d02066c1a68a468047015c05c85c9002e008c02b80b901a6454c013818129c605c400383f10daa175436185050266030c3768129118653dc05e943d046a15bc4b58cf48187034c00b802302fe142406183cf2972016431a863f0bae176c0f4880905aa1e5c11d8139027a0414b3e402382fe02e402b8017007a001c1f886d50dae17542ed86c3030211540b88505024a4c3414e917f0686008c0994125800e0fc436186d50a0a015c0c080b902fe005c02c94e30a12049409c8799101607a402a80451186507c0e742358bae02f4a1e84c90ade25ac67e41e980ae017400386cb0daa14f40dd84b103d10496a7181710daa51cc36586d70bae1b0c07f8105024a04cc1db83432c9e454402a89a7247207a40da85ef1bbd07a672e80d91b1d060600383f1142d05fe1ee805681870f7c02b40b98c5a18f400383f108e502d666b8d8301b6397a02bc00707e218f43168473002608d46eb810502fe1c9c00b80d30daa1b5c02b80270236454c05a8e0101b235f40618013000e0fc4a2a80b88187011414f8e0d0336030c24c946f025e1232061ce190d961b54711853d0a26030a05cc00700261b546eb83f10baa1b0c05c856f0ada338c27e85b7039102e600383f10daa17543618a8909fa156c2b48e230b6e2a5205ac0271bae001c1f8863f0dae17542ed930d016a51547068393033604bca5e40578026375c00b85d50bb604946be80d9011638049868dfd13d6060400380131c320f9402b805b007637fcb3181e900361d5c40f87c5295602e41124235802e004c00383f10baa175c2ed82351696049402980551afa0364700930d28aa598c4e44235800e042c11a423f800e08d61f889e882ff005c069817f079e51cc00383f10daa1b0c11a810b0a0908d600985d71696014c02a966313cd05fe00b817f024a07120c0c1c7092204a20bfc6d5002e05fc01386d70236004c069915328e6375c00383f10baa1b0c27e812f030208d414f9471069638345f1819b149908d6009800707e251520c0c5d5154e33d42b5855b1a2216dc711417f8026375c00b863f0dae386c06d80e71afa380459694b9118237fca398e0d072638441a9837917f1049601e85db0bb235b2090c6cb0daa14e4226944a802f001c1f88c3480270174069800701ba035c00b80131ae235345968d5f008a35bc1f285ef024235440928d53020a05fc20c937928a505fe0228d6f000e0fc431e85130a2235d46b984990b6e1154a4c4125800e01146b783e506c207046a78d750a265424442412181ba004c00b8d7101ae35345968d5f008a35bc2f78125009e47b40904125800e17542eb8041024a271a090c01301ba005c06b8d4d165a357c6b880451ade17bc31f86d70bae354c0908d690726296c1bc8d6a824b177c6ae4121824200fc3b7801301ba005c06b8d4d165a357c6b880451ade17bc00382991aba177c36586350c7e1b5c2ea85d71ad6)) (q (ReplayFast.packedGroup 6 0x129e25384a10c8d0d1e37983468dd70624a5442b3806e038c15946d188f611e422880ef09b502961438197014919261f2843707e9158e01a80d50ebd151623684fe895b1c9418993e4894b033c348927c891b1bdc37f8cfa891700dc01a8eca8043025c010443fa9f204f220ac2ef25d20b3c8c09326879b193c13182df05150ef600f86d323c24722194c30d06c60f32156c02b005e061a066c0ef26a90286334827301620aa203ac097030d01ce3798317069101c60a9813880df09e406680a08087007c02892328083036c24180c0807f0d3ca41403d8c5618ec156401f891a1bcc01f804300de0ca4038801f0e9625a200fc041007a12b49248897228e01d4039848b003e08cc309841480eb122c49c861312c901c624686f30da101be1cb85452b190106375898109160ca44c38073003e08cc01e86012a8a296a01ec6eb091a1bcc01e87f312f100f62468329091601c4037803f007a007c020804300e601d432483bd2556276c1db8563046625841a0888305b60f041ae89cb2a8a19cc39c89c6877b1924256848d0082010c21f83bd26f624641d089610c261ffc45089d1094a12b21dec48d0de60ef43f98918877b10fc25683a10c92122c00f807304660ef43d186130ffe228439486dd0f3e27423d1c9610cae258a1dec48d0de60ca4038806f00e601d434a87f313b62744aa283bc8c931234379848b0fe624c221fc4ad091a0104021864926f610fa3cfc041008612349bd8657095a1dee36e87fc8dd720a424645ef9e9e0af482945638ac61232256c6eb065227dc24686f30fe612b42f74563876e54fa256c6eb13aa1bac245832913ee007c03982332a8a17fc4f2448d80de01d4256848d0ac61d2c26d803d008611d223bc64508ed158e194848d0ac627c23b6c2df0fa9158e194877b13e912b61948563091a27c43b689230f3e12b23b6c3290ac61bac4fb89070eda15bc4e2476d807a010c261845b0ed91e7e375832913ee122c49f87a90f9627623c7c64d0f130f043ad47699ee20adc85e45638e96158a39cc7070fd1197e19290468ac7158cab744ad92a612344a880410c1605044a5448d8e920ca43b444158652122c49f86012a8a24ca15fc267057d0ef61de878e879b1b9c9724045808a3e147c384811f050ef6305860113b90ca632f83cd06520ef44a983bb0cce4d941388981082a0e6c47b44158e72197c1e683290776199c9b2827113020f1431d82612a7e0b6c1de89530cfa200c44386f50dfe1feca9e89e2879b0ca448f8739082a0f3419482df0ff90f361de832912a60ca448f84150cbe0ca41e6806f091601cc184804103f612343de9098891b197c020803d1df200fc7d7839707620f5c411819d208d0f361e689d086530ef432f83cd082a1ce4245807100de00f40208073091a0dd419483090f3e0ec425689cb1232252c16f8363219a425c1448f0a895b1054256860b00e601c41ba803d0082254448d81fb06c642841438efa895b01bc20a848b00e60c2403883750c16254448d83630f110ca6246808d077a197c194866707764d9413884ad0f451236194848d082a258a3d1c6f7082a1ce44be895110060e6c47743bd882a0ca441483bd0f3e258c246c60b09191e7e20a8329011a25f4256c60b09590ef632f8829077a1ce433e891f12ca26043db95b88edb19a423b465f865227cc19484150f961e7a20ac3290eda1d343d187b512aa197c3a68329082a1ce447f83d71dfa0f1c4b344158e9a0ca43d187b512aa1db420a865f83f6197c4ea441586521d343d187b500e201040398375082a42823d1c3290e9a1db401f8041072e27cc40d89550de644f43d1481b8652206a411c73911964cb447b481b863e25ba401c30f23191ed639c876d04c619f4194882912ce4f3c4c2478980821ed42ef90968edb1db4194803d00821d3444189208edb0ca43a6892113e60ca401e80410eda21f44c2476d8dee0e5c39c8329231a0c3c1db8954877b00fc02083bd2c1e54fa39cc48b06521bac49d4727873a1aae1e288b486530ca434a87890e4e572a1ecc70111610ca619486ab10360f64922882287b31ce49228803078a1db41ec48038916200a3b6c03d008221f239cc76d0c321944459803d0086355c245807100de010403980750cbe49144988995136e160439c88a70fee20b443e89788edb1db492289490ad2251a3b6c03d00821b943b6888f114e1d8439483972a8637ea3b6c6f70ed9206e35583290082254448d81410cd2272c32888b710361bdc3fe48b7891624dc1e3896290371b9424589370cfa1d6c26c897d072e09c49b246ab8652010402186ab0cb64dec40d4823922615a448b481b891620a440d8397076e208c21f890b24a222d61338ce8903700f402088831036243a355c3291036258a194c48b00820ca435589370282272c371924b105225f2401c8bb0ade24ba355c65f091620a43558931125624a437188028d571954398867d04c649141ec9253081f0e8435543d992ea15a44b843298caa122c1ec8703065224dc4a883c70cfa1b94ad843298916010402188b50eda103c89b830d06c60e9c44e88970fc6447c19491b503f65274498476da48a1db21ecc963081e491489b8897223e00f40218d570eda256c1ec897a881f1954398848b00e201bc0398075124a254c33e9245081e23741b648b58dba) (q (ReplayFast.packedGroup 6 0x4b9c54a959114092c463ae860b0ad22c2e8c78a8895ff15a45454ae38c0a291a56ec3330e8e0df43a5874915ba0f045044add94962b745244a09a76e2862465c4b709110df652683c114410d663a38aa686670c2c57183c10786288c1be8397066a0ccc1db83b914222af4132865515fe2aec36e87290ece22740bb87e7105e213c1ac80c912120c5418b803315761bf436c86cf0d8e4fdc46585030a7e1c5c1a78d9b251e102c99f893703922a142ba851891970fa4465435995761b1c1ac8d9b09ea26221acc1cb0aea071409a86fd0d9e0c2c34585f9251e086c2058a0906b22a1438a851895ff0f5c1becaff06fa2c26895875295ff2b8c1e1874d157a0df454f831315c9199e32e86670ea52bce06b8f7891974a3c6cd437d95c60f0c0f38af315761d3c55e86dd0782288c3a88ab70c9a0c4c1858aff14ea19c44e2845906fa232c50882652cba1d9a465c6d90dae1b3c369826d0cd20bbc153832f07c10df61bc837d11962c068c78aa895ff2b8c1e183c12a4a288a579cae307860f045118af32a4a29d2579cae307860edc508826507722af43a88ab706261b641cb89c514ca4f045544ae395c62924579875114852bce3768aeb95a22932572c56913892b8e5258add8c16463c5224ad18ad22902563c91123392b0613685d50cc6191a1dec6d70779103e132840e957f451c88f8311078648ea532c4590ce2232a529c66f146128fe32a8d20946309941d093ce9293013c4a44a2f8d8e1b6427e4a1782b205740af8fa08287120c0a193a1082d28260e5852f0389281e0ae88348ee31c643b849e180fa5712083c179020d277634889dc934f00a44f049a39346269a0f9c1f3046d28061e08a4e93ef3d5c82c82b720cd27d681a8f9b064a408a4f9ca790b0a2a1a4f8cb5f0b0a2d9a4f7c02d026527ae0e281c9019e16724efc30f13bd269e4d38af293d30b7c15f417583c205d2076c0ed0105275609f89d493cf587c0c349e59dae3c6c1928f0293c707d413f89e1804e0c724efc30d17e52776067927883df07bc10b49db827e276636d89d5a522061a4e8c1a903463eb24aecfdb22023c9c0d4895c939f273c2bd857f1761273e5de8585176527065e88bc90aee2eea304d3f10c120a0c1448f168c131824781495d9fb64404859895d138127362c2858714c9272e1e38a14938f3c8c7ea819d20f927165498a55078629024e0c32713f526fe14485df130d26f603d8081061126de1428f209217242c7ae82851d7926d60679412934f2b041e38ad69347268c4d349b1807600e401a8efe935726ac6388c2b07822dea4d5c9ab16820f1c5f949ab878a0f0c59943558e060d52461cc8b1b16230c67649a795c60f0456349a3878a0f0c55f49978dca0e74ab149958736200a4c9d0a921de0c947e7498793262c4c56e8987162a2c4404693d315d5264e503856d15fd26461c7839104fa245a4c3c9870e962c224c3c747130e2c4a4c6d17b2ac1262e36d84fd07e2001a4c3c56f140d26169e388428b17162cb1b49818636060c1c7497d9faa0c94857497986c61bf438b49778e9a34124bad0d90a2617c24b8c57f0b0a33aa4b7d5fd0a0125ae248859c92d319d433792d28c370e7430d4967875a2352055c843108e1ffc35c401184824d443c180bb001e00440554965820a143c09c4963890a03024b0c2590685257e28f859c92bb3c9c14490b292b7283451a83e714bd25663a58d1492af031c0f181cc92ab078c0f0808292a711741f74951826600b4108494f8062253648783ee92971984392864704fa41d4019428d8c9e0a3242dc3c710b50a3601a8039051922ce0a8834f11de53e48af4821857222ca3b7c24106a20c8c9ca4705847208ec04080310859122638284130cee160c22c84df1042122200fc01f0edd252600f897686bf007c1af4947803e522a4a2c01f272d101600f8404927f007c92e46b1803e1ac249ec01f2b3124ee00f956a9273007cae94937803e5442105c01f041524d600f914a89af007c26b4933803e436a498c01f23e924be00f91ea925b007c94f492b803e4a72494c01f2281249e00f92dc924b007c9894923803e49ba490c01f24d90bde00f82f6923f007c8bf491d803e480a48dc01f23c1246600f91e6922f007c8984913803e46ca488c01f2349243e00f91ba921b007c8b14033803e00ca041c01f0105216e110885a92170a1c1418eb4920f2b9457a83a3140123feadd83c7078a2fda47bc7232b1d0dee00f86d306360c64138837a90b72a6c42d8e0e8dcf1734373830d10fd23c600f845523b523be0a88136897712142d184bb224e53ca475c0ed22f90aee06c82ba855f092c15748dd81ba2ea246ac31318b921be38c886e91971c648d541078e02041a461c59f243d206e341881a91831b9469948bb8c7217e245bc6e52c4922d622d944488c70f044e0406f88c601ba459c0d70fe922c62ec962c911f19bca0d488381aa4cc243ec6f3255920b637990b686871bcc1a143498de60d22414c301075e51aa35cc71f0d71208e31c95c89037116caae47f38e3a555a3f4c6e125e91f5601d94ce8f9709b48c4429b85364d2a3dec3ab074e28e230dc7610fee0c3c9da861b06fd1ede33186ef081205040fc8209065a48b43dac01f081213a48dd91a5016211ea3d1c9e70ade23b23cfc15d02b61c5a39cc5ad2125) (ReplayFast.packedGroup 6 0x18c495d42a98c565682151c2a9054606b40d78eca8553069c0d081a51da10a8e77681ab1f450a863918695055216e439f82d717da0a8427c84f702da0edc0999647021d0a8615482a105460a5c14f814107d60eec6a847c58d2a1f126a8c5b919df372c6778b1087d74a241f54d339a6635426e5cd290ade34326cbc7232a8d2a86391816727511f16550943a85430aa42dc873f0e820f5c1ea8dcb054207148c783b71b2e4764136834b0f89365e34a82d717da034404d8dae85430ebc16b823f0d2a2fb43918d970542569c08b84ef08e9365e34a82d717da365a6e5c2a90b721a541ea83b705ae2fb410a8d969b9305b49264dc182ce155ca06896e97cb4f7434795ae85531d2c16b83b707ae0ebc15482a3052e37045f28dc3a81e07225f2c6950392059c2ab8be508a6141ca9087429b831c8c04881870216044411f95790d1e4b54238850685531d2c1548dbf89ee36de687847485531d2c34a82d705521b346da42a98e960f5c1548db712de155c0b381c89b2f365c6d74db78d2a0b5c35f8db590461d0a154c74b075e0f541eb83b705ae36d4154896f1b6e155c367816725aa55e2154c2d70d9a531c96a8743013a18ac1544db78e961a541db83d707aa0ebc6da823f05ae1c8c4b786db0aae136c39e807d231e36bc3188d9727ce569a6dac2d70d7e4b543a1862b0c760aa615482152af136ce04894c69b6313bc23943eb8e46551494383eb0be536be33484789b5b539c0e64dab83563ba26d4c26524c91da61b18769219d369613283a114c9368e1fe85649b3f367c9434da1a13243341928fbe9b3f147c9ee4d9d863600ca6ccd00721de0d4c85d4d978c6255526cac155239d25364a6803299df3434694860b0c0a15a4677421582ce155c040845327a2544c37782148a9315247ce8fa106423e8a6c7cc8b22f24df26c0cd8f1b023f4419290aa9b27059ca73465f9f3e197c82e4d91a1263d5c243908c9b1f360419183211f6d362e7e290d3064a426a694d3e32a5234a2244cb5916ca2e2c2448b709b131b949e54d81a14e3f2c19390f08bc71bbc28387430c56178a6a4cd491b0131ce0268c72848f09341238fb09aa335447c781511f41360e11e8239171935260718d489b03352407380df1de535fe2ff860b187126f62ca80cf1379131e22a84c69adb12ac2278d6c99d333a46bf80e30d2e44347ec9419202535fe34b90809af705cc6bcc25b06e935de6bb9009069a3fea6bbc34f06a642fa6bac34f06a641526b9c59b28dd2f9622a80f517ca136a6b8c6332c2526f64de89e10aad309e074808f184d35be01d80391fe935b634684af08c312ac230842e9ad7039422392229abb01246ae4d2781c6349a579c0e515e5357e9ee868f24f130ae6af8fa88fdf30ac3f74d69869a3f9a3f7c7ef1f3d33266648d26848b30ac1224d658b2a1c349ee8d649a6705546994d65a2f614f2615c697211a3fc46158fa89ac3091c12690489993039c66441ef83de085c2ed86da9abf1a5c7cf43eb87d610aa2efc0390bbe110ca1b4d5d809a012c7fc4d538092354a6acc05304aa020a2a4c54906460c948254b41968214e26a9c0471e791fc612887f08963285c25842459f3e414c12287ee9a1b343439a4d5182ae05540a68fea81db013c0764d4f80a6020a6a6c20d06e20d026a4cd4901ba03947894d499dd203848334d419226452268acd151e9e035477445718ab615c23f7d0671fd2111c3f74d3382b6053c7c84d2b809e03a40414d27a6363ed47b54d0d8c0a3432691c8f70e421d4a690c5af21d1345606e80d71d7133a678790e51f8241847ff90e301c25062317c62f0c8211e266bc27924e60b4a664c0d91ead329602a844b010532660f991510691325e47b86350e85323e3879150991705540ea4c7b850a261a639c0471e7d317606c80df1d6530ae21e87ee984f4b540684bf78ea62f962ca855697c7176c31686d725b20d1a3f8c4490fe12f7e15a82b91e6122ce0b3814890ab04144594015802a21525eec5690ade2a4a5d9c65b25bd273e5d989cf1c3a168c712457f8afe15dc54949cf8b4a16c475549c1939e27025edc885260e018a5e9c44f0a4e2f2e0b38556979318dc31786a8977715ec2c09609193d2ece2cf83df0e4618dc31787210d521d4a5d6c60913452ea61e183c516610cde37983370db52e6602580471e992e361278251048a42d25afc323064e428a5aac1d5241e02ea5a9d3690c912d4608595a6969710149474b41837e14ca59bc2c916670954119436b829a0d3c01f94f906d52cb69638032928b435434b90f8831b062c0d1818c8bfb0d8c1108354832f0e3c1c889450d9e18ec2fe41938326065c765418ba482062a008c2b700212c6e3c194f29627023455b48cd8af629da268c74715750d66189835906261b6436384d116362962268c31314be2c4c52b8317119a0c54488860b14ba134432d847307fa24c436b86d30c16180452e8a5b09a2196c340809308f12c6e0a08409184d0cce1fe803283d30ccc1898a5f03d2297458ad18f0c162962589c31302492b763028a5a86b31bb453041e986660c4c3a68a610ea207a2199c3330e921d1c56e8ab9156a182c8c7835895bb0ccc3a5874715ba2c465c68a8e95bb1b3c19987490e962b74347956f062a0c5c36b86d3162229a454c88e1150e19c422c8911231e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34543a18df89b3f27540e6852909ca08fc70b88c91b3d385e39292e09b3f1a5470b87531b3e33ba70bc7210dda276a4eac69509ca2fb4033823f0b3214846fc87530a0a385c39086ed13a938b675981ab1e5d387677782852099385e3928389128e146a5adcb5b0b0215ec5a64b5b96e615e45ad4c8b8f56322a6b0cd611c2e29d42bd8a669c2f15e42c08a929ac32a7c5348587150d339615b8f04988b345c2b68ce4928b12042428f38920b0154019890f07d21412464c6ef2765231648288c5011a232224ecd61208e092482e42cb8596127247fc8ff128a32141e08c44928b23fc5ca403f928a385c01f8e1c9c5310ec48449cd9c522734533858914ed38a65428a930b0629d26c7c08d18290bc67088d8f05e1389e8e894b89c3f18ac31982d09b1f363c07280e321d5363e83580e7212527ce0aa812285e3385c178906b1b1e40ba393ca9d0c9a1c9a466c56f0c191a5e34b818f034a3b9a34bd02103323bda178ce170d2e2332176c2f105da020a466d0931b1e410a2bfc8cd153e15fc54248cd93e615fc4664e1da00a1a5c80b4e1b9c36066c0d390209c3741f40c7903c9bb729040468a548a0f386c6ed850703363e5270dcddb0a0e3e8a70bcfc70d2e3f82708ce11204206547d64e11831e06847cd4e0fa892388a706d13f253646da6efd14d04760c541a149579bbe255a6ffc10b27e60c4c0c34dfba6960a8a6fcc72b0ea537de3a983b922c23746a0781c49b3b37446ce8edd03563e526cec199032a3b2a615c70110051fbe8b787ee89e7071c34b8c2b034213ca498c931077e58c46ce4df5a33e1a62325c64b0c9e261a393ca9f14322a7452b8727145937be4c08ab3026537060ca8dc083e300a40f8915686fb27142b4837d14c137b689f929b072137ae08581868b8b03e42e28bec8bd708242f54da198de0e6c5e74d158c6a13bc69346078c22181c5564c5d98ba3452193c3271b4137960c283190065376e0d68507032a406a193c3271f7a0c847d740a7814e38026e8c1a1031e06947644c5d81c631726e0c1ab035a3b826c5c6690555349e315960a9993349c664436b9f8a362c869836b21c526f6192836a92af3bcc0d79078916750140e2476f80da01a42ab45078342069c0c78f98885720b46e4421582021dba0b8d29b26b10086459868d0b3610ac6c9874b12ae3544010816d0216155c8b084052c4e58e43229295030d008621581711166364c2cd868d0e861b2c36686bf0e961a549ee872312de141c9b38557004207340b980cf137a0f8410a846508d6191c1c5827f005a01d210ac45b042906a60d48dd11d9a068c7df41a9a0be3ba40d48f9e842b166c34684a927ba08543a1442b9166166c346842b03921d2c3a194050d7e37024f1c04f07fa13bc235893113c6123a215c42b116500460a880109ba306740cf8f0c88ef18cc23b48b38e9622ca6d8c1411bb6471239ec7230c5618e439e8db091671a546e8817105ae3794459912b22a600aca77845f238a4a1c67748b385ae454c01383cf29720f5c45981c49bcb170ca1c42a1834e0a826f0c19b035e3b726efc1a7034a3c7a0e3c1c7034a06847664ddba80622ea6eac73f2751374e8c787c49ba31a543a582d717da374423a928b250d37463a58747231e33ba4eac9d509dd0cce488833312992cb69fe89811659373649891689aff50140e44c73a2a207cc1a143279b420c9c1919096898f4ff4019401186a200420c9c04918e506362638474831706340c581932ada3e526a8c08126e930c60ad87d496a335fc616860518610a860d2818f1dc108d611a83351b9105c63a58170842b4514283417182e21a346a8821502da0a842ab4215842a35440b88b510e16141c23691451a1b116c9df4b5182e23544a5742159aa205c4215868d0e46343427c816d29d2155cb1386310c7a3734aa182150d9e07249528b509b9b05c46a88d0d02da53a421583b722c20722686cd5102e21a34391823f08b619a49d2962708f6191c2ab840907fa09cc137807d00d200cc9ef95450f8a551468687470ade34a26dbca2d153a0e7452b4dab9572297c1ce8a34985730ac0e3869703563bca6a8c59b02e1178e706819b1bad171e15a82b91e9913ce0d28ed488571a342e3859b26ce0a8622d9626838f36ac7cf4171a31e05c42dc82a10856071c944936709e6155a0e3c1710b720a840e3442b82e216e415082ef05f6071c94492872a8a10ac0188232838f581c6774171854205c40b684f7038e1d2c16b8d0f0aae4a242f18db728de023c08991d922a24d722f1c16d29d2343c0e7916102164a840c3809108e90a4e316863f055508560b6810f268608d20e3c17102da53a41ef82ef145105c60b884090bc505c60e382a1042a05cc0b883e0842b1d2c34a82d717da155c22982151aa211d210ac74b0aae114c28385650d2a071c16b8bed05420a4c6e68dd107ba45a40e78743042a4c9a6e8c2d70aae114c2838dcd03950a4e34a8bed08e9071e14983df0d2a1d2c16b8bed1ba2155c0b381c71aa219a423c845f05de03426e8c74b0d2a0b5c5f684530a0e374461384749ba30a4c1ef81ca85274f741ef86950e960b5c5f6823f05423744229855702ce374c391829308e21a3cabc4dd385461f126e8c50708ea373604881131b9718e43a14d51847e1c8c613946f0e7a141c23492e687d7) (ReplayFast.packedGroup 6 0x444048950f030e11b413884670e4a4ff40de94e726b20e34723818d00fe1b649b8849312a502b61bd8739015a1df435287528efb4574750875289ab245c977437d82160244173437b815a042c2ce82e7012236ba173c18727fa125c48b833307fa0e344b58d70815b0dec39c84ff08da0a8c2bf80ad0d4e1d4a056ce8b0e7213fc2368ecb1c4a0a8c235846507fa13547668ed5050e037c056877d0fbe0b9c36881cc85cf1a5434d82e723fa0ac424b837c9da31a543a9437b8b3a0dec0398dafaae61d4a039c4ff08120ff4048934b079e0f8403c8077092e4dbc0c3821300e60dd224bd3fd130200ca1bdc4ff0b3a116c23f81c12c060dec6d782a3092e3b448d6837c86f711b4144859d2c061d4c1bd8e3d06f93b5687685af20d53abe7ad85af1f19389675785af1c493b4676885af1ea24ccc7774ed19efe4ccc7924ecd898a1d4a765cef70b5e3cb275fc69105a93ae636684fc8733298451b8399141d3ade52e8ab51d530e845054e8b9d523a2a208c41115013a7e4ff83c313f934866908e9f20cd3ace326864f141d3ab655e87bd142127de4fb8d210b5e432415b8f8a9d3f16b48344ba5974a28cc55a839d14b90a2674f85ad0b5e4202141c2831e2a0a2484e4283850e0a0c7804eab9d56038c06b8f6c9d5741a406c8f58937f3c9488489bf21613aa62d085a521051fc60af87f09d4f44743a944b984ee12e2751d29728013a861b98371099d0fbe228844d07dd081610283429d3f442c2d8908285a708c41694ac987562b2274ec3a113c5289e1d083a7144d397e5308e5f15712e160468a5a966b2e1459a8b43011a2e0274dcc83172608a46214e998cde450c2b34e97834a41da745d0850b5e443a741ca7914d22a54380867b0ca24f5a39cce990e7113567458e82899f135426780829d0f3a1c2d785b1220509be13780328e733a5c39c90949d3316842d285a321213a5e2d785b1222d0dee2ce865d06f64a92749c7250aea230cac494f69d2315d4a7b88c29d1f116444d94349d1b116444d95ea9d1716842d2907a9d0f41ec2d690789d0741f42d7910685fb04bc098803305fa4a6273dcced0ada2a7a73bd5fb112d39c6a0b8c708beb17d46374e478d36391a737c0070bbe1f547194e6d8c7e1b5c4a391b69c7b15ac2b78e3c9cd72e5c9038c869cd302841994b1396261ff2733c9d7079e384207ec4d501f905fe0bf8e5f17ba15a46ed46418c82525a589ca5d16262922731c0b10665376e6ed8a8e9cc302345204c679a26319c0468c209cbf573455e4e5d8ade15ac68145f58bea349268fcd1f18d602346124e5b953e3966521808d14ad339667282b505723ada672cce51d7d394672882b505723d0a728cf47056e409a5efcbdf1f760adc79a4e4da49215b46714e4b8cb6191413e8d7108f613548a94e4988f21a6c3234e478d42191a720c6551c81391622a86a89c8719543c44e4184ca1d9a71ecd072be2342a71dc443000d17d60468c2889571ffc2fa4303809e015425542fd85fa0c0c0414e398c26292271bcc5f16da184c60c4e1d9c3a4182341c6832a6a12a271ad36b0d5138c632d95869c5f317c1e18c189c2f52e40e24c018cda30026fbc64d0d55120624284811ea900fe1ea803e969f2d6c5a741438872050a6f2c937296d294653a8a7114a2023451e4ddf87ca10dc20c4db58b9e36a25c6c24b04a22e341a590969b3f1eac3d68797240a534409c4d83820a514a6aec6dd09b1353629096110a3535261d783ce86f71b5c1bd4d2381ae075a68ad2b71bbd33a60c18de489630554258496381b6258a4b2c15d12c9158e02385628577090415d42cb81320b2a23ec14d08f932ae1db8d4c992f19cca9e46e98dd244e249dc26d2a612316387893a8fdf1e5c4424285a0920a14775403f87a200fa294d5e5079d06360e69507022200ca01fc18d007e1a5429483d70fde1d4c347868d28de0a62294c18d07ae00fc178c3bb29720a620c6c18d05e213dc23a418d85e200fc34a818d09ee349c3f7418d8d2a199427b818d01f22312178c2f1007e14a434a85950ea61cb4a9c49e3941a27fc04689fc85e30f5c01f852926d61a5417887ef8ea6147e386956485e3139401f8529119236749b587471ac20bc4290851f0bee1f12294c6950a521fba462c0ef053114a62cb823f09ca0f5c14c80cf019616540e485291bf21d4c1d883bb0a0a1c844f147ef8d2a1cf44ea82988e7b1154303c0f909b50a660e285230395091636e93ca818303640608cab05c500fe34a873d038200fc386956f0e86309c4ea936a807f1cf434a8df90ea61cb41d883bb0772153c8b0823f0d2a1d4c3908097037a06cc0e08187005a04fc38785251a6652e401f80cf04fe360c11d848f1aba35242798ce9048a23fc4628607239d00fe699869513aa35242798ce90fde358414c803e93ab03bc5f6473d87ae1a5439e816d22c21bcc19a84e502da27646fb8599192d1cf64ea92311a2a08fc4ec89d50d2a348c3638df90b321cf43a14d23847e276427286950a0a367c9a98d2309dd367e11f89d501fa13944ec86951c5e367c6da87529b3f385c6cf4e2f89ca385c2cc87531b3f1c841dc89da9a2b165c25549d98a4214a40e649d58d2a139411f89d50b2e16540e68df90ea604442948e170e420ee44ec49d593aa1a5422a9371039a14a46cf86c10d8e)) (q (ReplayFast.packedGroup 6 0x10ae0bb8735076a2a7436e8a79153e0b9c10882d7193214fc1e78a872bf6222444b871706ba463c54a9249072e566a1dac21108560ed432c911c876b10ac1da8211193213c40c5861909ee355a278c42b076a0b5c6f6887088570f5421544a7838a12640e4442b876a08443b78c990c821aec73683ad09ba367425384f909e210ac31993028d772c4410844dd85ae52e48a980950ede35440e281cb02ce2f4c2ce84cf09b90b9e37b82e68c3f06847eb43b584221d3435d82d70c3e0f3c3b78c99076a060c0c293fd0066243c15193f302da4a542ab864524b51aee108874d076a0eb49f9838b0ede251c39282d70c3e084464c911b0be9187e1088d5119320c04320874d076a4a8430f464187760ebc43844a79b3a50b468784f7281e07140e484970c82129c2ce46198b3a3a821dac2d7076a0f3c64c86191b7e0a8a30cc2d7076a0f3c1088c9907aa196c39795730beb16744618e66876b0844180865d02ee1cd464c83b50c3202446d9872f11921aec3e8837d0bea34946388bd116f6344c36e830f04ce19443b3472f9a1e13dc6d084728d771bcc3b7896f0a0a155c1fe81731b9917d639a86f704220c0464c853f0d764b442fa8c670dba492444e884f254d1aee1088d5119320c0430fd51d07c1186632e82a3055205b47228556876b084439a8c99076e4fcc30c8db3076a23246638d2518e22f4468986fb0dba1734328877109be33b230cd5730b3a27421dac397076e4fcc0bb8735193202446d988c9030e044463786f7076a17d437b86dd1972393439988970c42186430f883d0ece1aec187856717790ed62ba88c31382568c40189f084231d4c89583b10e6a396c3a98211076a0ec439743b599320b5c3a98211076a0f3c1d883b327e60a8a108c2111dce1d4c3908c992256199437683bb1dd227ac6ce4ee985ae52e48a981c502ce503c2ab823f08aa114ca91809293d705b42ce87210e5a0eec1dc8133281e50b4016802713d6071413f84a69dcf1d4c64c8ee1a2561bb41dd8edd8392072ca0794b91b3908469b787531aa21cd489586ed077608440a08d1f0c16319a76ad13f15661df2766c70906222202215c72508553b2e36793a89973229c2b6876119713316117939a9973492467149c7997215b4662497d92fa43d20cfc19f138d274646189d6833f274477b819f1dad3abea5c818a9d43230c34b4dad9b5a072a5efd0f71d4240520cecbdf033a3392755cf7d21ea4044870801121853a861a890c69933538c64c4e259f0243dc8729015218e004606c80109c370ae415e90b8993332643a48c991c3638940c1818507be0f5c6d093fd26ce1dbc2278453129938961ef83d71c49386e64c8b118e6a1d345884c99993239ea637ce1b18dd32660108c989d27033c4d54e7b87ae2c223bbc77721ad38d681b8fcf03223c72712c4970721386e2b68c589bef33b40bc8c709bd7339c2b68d1c99332a64673856d0e8e34725c6c25719320dd24c5c24f17190a4e149833705491b0e36186d70daa262a63dc07f00ee136a3bbd0fb215231ec78e4287811634f2052c2870eee02926d0c6310c721aa2495c65b1c691cee2d790448dcf43847be82b72185125e319863b0d5102b61a788ee803b06048958da1003a3a4c3a9401d9b42007405684971c36498c54f8e1b14f22a1c8e593d50cfa290c1e387010e76229c26f892b1afe4db4464882d152a1b9c516496b830a254e48792af0065125e6d08185092e245c1fe8753071a4a94725477d8efa25ac4a94c7d84e231f2411c2ff104536de3728ac18cfa4f5a1f5c72505de49d41f082a507d60aa45608bcc959f2b3c54f4dafa41e07724f8c9f116f5368605688709a4302446f54ae9a0fa06947914acf94f21624534401da25600724c8d20f263125ae3be83a907562b3a2a3c54712d60eac1d18ae892d72c341cf8c6e86fb36dc6d080739b6e0e8c1d48ba2803b02b4039837d1a422644393896b0a0e50144f589ab003a15b462c8afd19ce304c1d195e89a4316745d983fd165a21c6588873486fb1c9c931859d0aea44fcb018af313560df49688871003a15b462c8ce716ce0e8c6fb401d99d633146378c2902f20072438ca9d14f2295c5218a99150e2a5426f8701062221c42e686e324fd1c9e73d8d2486fb1c9c1be856d18b2339c6098b670f1e2ef21becceb18de05e41be4b119cb617d473d856d18b202346094af3860238c24fbceed0332406a2f5c6630bd525ae54e8a9f140a295c54c8a53148501ce039896b0ea526de72d87348a8f2a742a38a0492d755cc2ce47758d460f82250c33b07c10e0e1d186aa86fb2a746378bcf1a4a2de41cd838285cf1bec6634073815a02442ce81bf06fa07042a282e700e604644c096031356140425086f30eea36da4a9ca2d074e28123becb0d153a0e945e747278e4e2a623bac1ad2bad128683b900b1f9e2bcca75449382a6124a0b8c0f502e102b689580ac8927057c7f542839d5641a47ac90731fe6004482d417f850642b44db90de818f0ae415a8f64815b02b4063940502fe13fa063c0c7015a0722063c0ad0b3a071424c80c701961284089817f87fa2cb471e817f16210dee69089f70b6216b47ac82b720b502b605681bf0e720dec74581bd280a0a8c2bf87391d963abc27f80d5010e4ccc0b7845108fe1dd490680bb05723b54353941c86f7) (q (ReplayFast.packedGroup 6 0x15b4630860b12e51aae361864d07461aac23f89c7112e2afc5fd8b2e8d870e8c380856d13a21b9436e8bc518360f0c36149d18ada1c041d1957f2a4a2ea24e3c64d07461aaca928ac2932b15b462f4973a3a6316a4b5cb6b0c0a2dba4a8cd8f19e5251e3a8801a80e7006c3a88072927f2cf40468b92925b1bdcac048e582ee02de05b8135039d01ce00d874b00e5237e2b68c8891b71cbcb26856d0c0a3422458ccf90c0222268c78cf09083463c679407380e62104670856d1985210642088890ada313a444c56d197e211e0468c069083315c608808d19b901ce039801a8d87193433784d9081e1b8c36e8b0525a233ca35cc5830d8518963b886dd074618949e5872e8c4b0e8c44b856d228e184c5b94381978e26545b84107874619348cd86ab114e1d8456140738c4a01cc1c08107190e351c65b8d450ce2342c0bc84590b061b0c42188470ffe21e435c8b97164a38543058d348f6f15b463243818f6e079c1c086270ada317c337864d0ada58242c4836d0756182c57392d118b5189e2b68c608703023418883a307861ff49f588a70fee0e040bb8195031e06647d290771dde50141db8e1680e718943848073020e32dc6438bef1a8e5a0c68584df02f2160c31386c2820f041c63f8c830c16463c63c4107811a0c441e181071a0d01ce31280730f6f1dc4397856d0f6b182c8c78cf68ee315b468440738ee215b403991a1114e1d8462f88b7174101ce2b680728ee31c24046831107462afc1e1856d2986225c9da8bc48c4b1894623877117f11dfe33487b48ee3300c8d08589114e469c3618c1c8c4b18942a3472f8ada3412312c6250ada2fc2312c6250dcf15b460c462587461934337856d17fa16241b68c1a8a8f15b460f43b596da2d345b7864d0cde16241b6437d8cf608462c493d680e72eac6518c4907520ed200dc0730e9201cc00d81fb0e6a559c54b86051531006e0fd801b00e629e43a487471532084454c8a9d14d22a1c2c1845909be1c7447085d70e161cd437d86dd08ee28b4521830d06fa210444e8567279605dc76a437d8c1e137200dc0730e9207ec00d8a9904232a5c3028734803701cc3a381fb14d22a740398a871532193422c8a7909be1c2c3388a570e3e237c47088db04221cd436e86fb0dce28641be8a4306221894502854704ca36943b98767152a17442e9817b02fa48fc204801b1cf2204c1fb4625876e19a417787cb23b24a6406280c9045e243c358437d95322a743268a7909be295c516837d0c4a1dc2373ca9d0dba2a645348a5704ce0df437392d10c162a52373ca9d14ae28146d284dc86fb2a7454c8a5714d22384516837d06de0c3c532889d152a1f8c3db8db10282102463d936312a213fa0fdc1fb0e8e01ca320c177156507ee03987491bd61cd40fd860b11c911de94a892d105911ce3028d1683f715b40fd42e78ff61a1c64b41fb8c16463c671407380e64f4c173407383f601cc173821111c21bcc1d68ab327fa26044b5407383f62a7454f8a790e02238451686e500e60b9c76a913f140a19542bf9629153224fc5608a1885cf07ec4db407383f62a745168a9f14f205dc5438073140a39dc89b407383f601cc0c2821111c21352039c17703f62a7451686e514ae01cc18782e71c822812173c1fb153e29e454e8a2d14ae0c3c03981770dca1c041738a192c062b3c5348a8709be1164397856685cf2a7c6158a7883f70b9c9e981fb0e4d0ef6200850285b309dc34282f924ce24fa0fdc9730e9a07ec17386f304220eb49fe8ab31302061416c89c312a50d7e27392ae85b315b44d2895285230ff423b421b86be0e4ca6593fd05b224420fdc9730e9a271c173897308e6196c0fd827707261a1425c82f91162499c8c983bd05a2032401988c30436500caa088270c8231120fdc70112e611cc373865b0efa3a444448bcf16f233ac33e8263248622ac3bf87cf230e34442e681fb0ca644b43f9829107e232a40518d56911319542b68bbd1b6e2d9a373c947161911ce17389730e4a0844138865d25de44fc4148301075e1b5c0c282ab2236230c2ce84730d0a499c1de4473a29a51bc23988890ada270c48b44738dce11ca4e0c0db192525ce3a993d305cd251e2b68afc91cb463c688447388e62de2444cceb07522ef2214c6e52c090b9e43882e718e239c4214483d831e159a214c4290e6a314462c84df0e3656ac45487e322561bb41cb83d107ae2e8c3708bf313be1fa41b1962b1c090b9e58882e68c4f0c3c370872e85cf1cd417388710422189c6638df719da137c41e86ed17a120f638f839b061e1b8489583bb161e09941c287f90fc6183c68984090282588427f472f8e3e2392313c73510e2023468f8c13181219bc0bc858509be490c45391a70fee4cec2b38adb0dda189c1cf92a917391b0e0bc8c6c8d771b2c361465982f2304a320c41312e5186692487290caa261a239c56d16cd0ed6372956284230ed4239821089bb463c54a447380421d2454c43b5876a1d1c108442b8392072ca028eae812b454c0b884710cb6025423943b5842200843a48dea84230ed43a68210876b0ed4215857f0e6a2a7436e8a9f0422186426e9573231e3a0a26ec735076a10ac64c82111cb644fc26e46198e6a3b5472d442b876a084439a8177085629e454f82e70afe2a1c26f95731d1e29a2278c4591135) (ReplayFast.packedGroup 6 0x30fc66c8d031a6e1b8426f828a89e308a41be842b19ba181466a442b89be1614ad488a9114e183c8d385670c46220437091d31a610df6683860519f906a611495071cda1a242dc819f17722fac5cf8be716562f1c56985852b520f1c327826305be22ac74a90e5192e182c89283d50d7e2f6422b93fd1302252a0cfc229033e2d9459e8b71171e2e4c26f85852b520c3437088a9114e22048d38623107a38820cfc19f0ffa30fc66c8d03078e46d426f858506f9067e27885bd074a0b7c0d486250df6161433a83d513c2260421581332696067a37dccdd06c6304233ac2df074a19f42c2924320d622ac3e781a5051d189633a83d521ea18948774675a19e4354312c3c70c4916f633e8afb16422b8426f858524860f1c1bece9506f913c66838c1d160e0d8c1e383a505be06a487783d5219d1236685926303ce16443a8848d094b16f417a448d97de351c62383631a8a338426f8b970c0a34fc2dc89f1164a0b7c0d4848d1cca0f54727448d8fd21f343b641a987b60f44af28005085649dc1e781a886fb1fa4454428b84420f1c33a85cf061a1c041be887f29aa1f94289835a84531c041144261807a0a2c2b6801b0ea201cc17a88db04c22f145e1860517810986130896b16d9098637283a9091a13c4252860504c2306497783af078e08848ca90c0894b1ff42528c1a89e333e460b84a5878e55fa17ad193094a0f5417a912124e90a2e00d803d00e60a2c3a885bd0b724ad413043b58dba1ca42b68655160509863fe86dd04c2336c5b08c0d15f208a41e395d084c31b74397856d16da2c0c60c83c70cfa1954130428b8c9a006c01e80730b7a16e427883b50df61b743948897223e15b4661828b16b91bee66f8b63176e22dc44b911f2b2916f62c881e72a0e0e4c06784a5227608c40c2818d084a3502278c01b007a01cc2dc84f10ada16f4305918f16d116f632686dd13d61ca444b911f0b7a46d43da45bd8c9a1b744f58729113e1f3c5cd8ad90f520a3c60a80a30cc254ea278c56d09e116e634485d7235913c63268d0916de2f1433783a90dca56b4130403d80361d2c01e44d9a31e1b9a1dac3a907562b2a1bec67d078e0c3496595b4851746d460342618e02136201ec0730036079c3a8803d0b7a4a541d692c11566098413e827b130205dc1be828b0ada0ed422c84f119b21ff46a284df0b06226c4bd44f188b2498c44784f119ba2bec6708b650c9e47a4ad588ab114e16e48aa44f188b2137c2c185670f6e210c4fc9593041634d21dac3b5195d0a2e94a827b04fa098496086f30ada0a2c66c87fd1a8a32bc26f858309e225ea145d263111e0ed422c828b19ba2bec6708b650c9e47a4ad588ab114e1fcc2dcd1a726550a2e22c84df0b06159c42188450f9e564c45695a9164a27e45cb8d350c9e0b7c145803303f24fda1dac88f192a32dc4cc8cb315ea2d64afd864f05be182c43a8699195a12d449c437da52a09f43a8837d076a341c2dc8d02876b0eac5828b03122a182c105898686fb4a5413d827d25820eb43a8837d076a341c2dcc9b30c16082c67a437d86fa32f21dac6f3111e1bec4e383b5133632fc305820b19750ed632691a1076a1624455836d0f9e2c144d7828f12a6028c2dc8ae88df7327c4c7860b0416326a2dec01b00e600f43a889950b7a4ad42b6894708b227c437d85830f6d27c65f783a516491ede26f87b72b51251e5d783a515e916f600d80730ea200f44ca85bd0ada337466c860b231e333a2dec7510ada16f43fe8d4517ce32bc58e91a111521f8c8c78d2d065230fa2ded2630ada16f46a3860b231e34d23b6c3cd0eda07e40a08d348b7b137c0f385850e0256a445588a9114e1f3c3f191a713e211642b3819502ee0664b1895c1128e16f450c8a290c160a3c54a839325fe2444185832d238a2f62196c6e106560cb41b181f9028230ca54ad18f170528a6305918f130d28665908beb051e2e4c1c992ff12220c2c8e2860f1a6127c6659860b231e32b24cac99513d62c1c1d28bc693d70eac1d48acc932b265465f8cbd0c16463c65d499586fa26544e3c7b51a1126564ca85892342229c3b089c71a0e2746305918f19e9271e337864d116e0db45e24995993e25ce305918f1935251e0e4940f1c2120fe0c78ede8df72ee41d28afa87d71a2c16a437d8ffa2c0c6818d05193a1bec36e865506f900f60f3827125420ebc89f92ef0d8e0ef401e83eb05de10541f094df009e19a45e6954b19d100f695083af25de1b1c89f818527fa260401e85b9238250cc4a943bd85fe340201ed2ef0db21b5c36383af27fa260489f92a103ce541c6748ac7007a51bc0e694051b26140201ec6d90d8e0aa401e82fb14524d14a028d9307790a3e32782df04c60a3a3dbc8a7033620fa35cc26504ce2b122a3c08d183102ae3388d0919be2c8c0bc845901561ae2039c01b0e9e01ca114c6f70e06303a039c5470452006c0398c830ea231fc8e9860b18f108a600d874b04511dee0cc903685a709d41694229803601cc2a382288dcf34a4a9746c3a40239aa355c39b073e2b4a114d525045118962c28c108453474c3a8862502f21aac114893e8d57351c69a860b1a8908a674d8229187e182c61946259a0e57bc685454780361d2c4a386ab003601cc3db95250c4a151a355c6ab132a1dec1d195630dcd1aae00d80730d56)))) (q (q (ReplayFast.packedGroup 6 0x43e17888db067a00f4295810f1bf24fcc0b6942d0ea604cc390810d0a360982087c52b281e0e5c17888db067a00f43a983d10e421cac39683bb0762139435d84fd116e12340e2918b021e1c3c0fa856b063a21146848b0518c2306caf487fc908b211c38a81a51e550c762d885ad1dea066480f41f58e6a211468f89df06c6300456d8c1317fe2fcc611864f08b205e46da410f89ca503ca40810f0a7249344d3831d22f601dc0fa939d01a122de8b0810b26de01a4a7e452b85e2236c19e803d1b3a14ac6fc803f285a1d4c3fe83d10e420ec427288810a42276a440ced3094a275c44092cf188114ae46d833d007a25b43a942f191b60cf458488b711b60cf401e852b05e21d4a295c8b7007a24fc1dd94b903960714295940f237924fe46d833d0ea522de46d833d0ea622dc89548d787c205cc46b4915a2ba0f8245bc8db067a1d4c390803d26a60eec1d8872b2972552469088b7122a08fc28d4915807a13b419e88db237a1d4a46dc03d0b1e152c2e5451d8a4a147246bcd79113522f67f7907f1f4e41c44de904e890312046c848b7839a072c0a39548915b541c0e6961f29720ebc97793fd0d9e2492006c7150019226e1e895e51bda0f3c13894de8e8b013402387451f123d7c4e98f82861349d49528308912324dc11d487fa5d2460416748478e2a42421cac19d072912c62588a1710fd1ed611d8239005201e406846ab8a6a0154387884703910e6e355839b0f69124e0ae8492911f00c4016842d00fe04ca39dd1c30e1e57d4216807f22c1027e6c0897d0b4e1cec04f488b8e1e379231ac4950c69220668f857b1c5d211e048884690ff41cc0ab815b1f5521d68a691812321211e9b78925028e061a422c73517a22e740468ba2908735a47f5483f87ba0a6241ec06b00d20dd23f9cb5f1f660c847e447b79eee402c00890c083e30ae47b141eb83d607c23b6c25723050cf63a4803d0b2a0cf22fac6050c162df219ec03d067a1664ab495b30e8e1d2c9bb876d0f6e45842fa803f0fc339746f547b7807a1c342cc81c90396503c6138d9c8edb00f42cc95072ad256cc9bb870d0eda45842fa82a30122309c0e69231028e061c9fe83328edb00f42cc81c90ec7503c2834745809a011c7b9473d8b52169c83c433d807a165419e46fba7fa4dba31ac44d09b50cf601e874b07be0f5c37d81b1028e503c01e93770e1a16643a1863b0722078c39185f50e7a18d431d936b2a4613bc4d3833d22ad1cee7e9832521591bee1eb803d0b3255a4ad9870d0e8618ec37d8981071a04cc36386d91aca141237dc1e3007a1c342cc93772ad21394a5b8537089e10b401580d1055a073a2fac4e5131a13fa270d3ff1ed10df607c83ef09b506467df8f0d032240aa114c47109fd02ae87a809fa57243ca01ec0ab013e1fa401e809f0e8e44ac1d8856b189e211c66140ab807a1d3c0fd409f807a1d1c270803d06fa027c3fe822927a6321499d80aa845310ac270803d013e1ff42b5912b072e0eec1d88b0518c257a460d409f885613842a0842b0b3e08a42ce803d06fa15f489583bb07620f5c04f8739212a31ec0c781a10e7645847f1409f8cca167416b8ee117da17d4085809f030d13863a6803c874b15044bc437d885615ac01e82290e9a327c4b98c9c807b00f437d432da20a16cc83e403d84521d142708229074a0df401e856b1a0e1d24681860b096e1504370857d183a0c344bc888b11221f843b185b50342069c19643a584520e92270c4e10df70df411486fb0079138611484e10e8b16ec01e44e1845200f4270837d074a15ac68386e1234222a4427854112f215ac60e44e18452183c01e44ab878a12ac270472f889a52621d2cca100790df6114856f007908a61d28747074a1d24ab382290ade15ac1be45e199062c843fe8b93188627a469d437d86fa340a218c6e112f108a600d874504510e9639784310bc21d341d246258e3619f41319122874b10ac3db842b0c4a1db41d293d30fe61ff462a95e9181d1fce2b58847189d1fa62b58cbe8edb15ac57b46258eda10aa2f0c42b0b7610c621584310bc215ac5e2874d1786182c8c78bbe8bc31cbc31284310e9a10ac2b585e127a61fa22f0d12b0e9a0ec43fe85e118d11fa62a3860b231e254462d45478a8e317a2f0c9ad13522c1463085e1108110c62158e3d0e5e1fa421587250ade15ac4e88e5d103653dcab984c50cb622f421847e988561f362b7856b1a0d1ed61d18ac88c4b1894215856b1a121ed44bb472f95e61cba3dec93f16911ede2b58bb08e5f4cec397476d8ad6330a397c8d7085516ee2cf85ba8df715ac5e340c1856e0302355c39b0d562e9a1cdc3a507360ea457843818702318a33ac9f10f7a0ea456a46258c1e10aa311cb7319fe088460f460f8ade15ac68545bd89be3a622dcc5b90b0e161464845b9993a162465e448d891a069441f448d891a4062278d05d03423ef2252d2ed03420694767448d83323baa215c01b05171d3c11442618392503c6ce422980361d2c0cfc01b00e600f40cf859103ce541c1d68981252a09f413d80330c7e18ec18992c12c6a08a43888476845310942fd41a9a97249620cfc03d00e6006c1308751094a123493181e70b2206a40cf8beb17ce18145f0419f8b22079c0d48229033e44fc977817706160a2c5b28b7108562e3a145c4f10ffa) (ReplayFast.packedGroup 6 0x6747a6419382960a5c0028011075e0e2c1c483d1072e02840e084b9030a060c39281b5037e00f42cb858f0aea1a5419e950f22a601e4aaf882709ca232410c821f0a42257c27782eb032612740d0824709e209247d74193999234cc0c9829d03423ce43ea8f36853b34cc45e87d51ea5064e25f8193199234cc14e82b90c3e0b92175c8cd0e6a2de45bd8cb912f50b9692a908709610a76699849306d6120c7e181a120c9087e27284ff26da11c45a0868122f5052e14b800500220ebc1c583d10e4a02840da81c1037e00f434a850922c24fcc27686bb00fa052c62e829d1c8e463c23282191316087c17281a51d6a3aec7618ec113a6177a172cd531e96177c7a9421f808e0b9402389b105d6069410f8f010bbe3ca210fc5af043d0bae02389b1091612c470e82ea85cb0b940d28ef90bbe3c42172d0470bbe418a157cf0f034a418214ec005036a13b449580a0802306140c18725014206d40df803d27fa0f848ae883d2bca0a8c1e788d7113609c4008893928490a5e0508005038200f42c7833d052e0efc8f28380852f001405081b5038200f42c7833d07c24574af2829705450a6612b829c850f1ef45cb41218a6e0bc436c892680231a6c0909358800b001400881e107ae4fbc0c88def071e368c596419181421d4419e810f9c7a21c2057c5810c1d00460028011227e3b72008c00501421d4419e803d03924fbc0e58147028a503c2838d9d077e03a41c086850aa220940419373045615145e98e62800b00f400280af03c2078c1ee83d7037606e46f78ded23960e44087863b0d8a370400881af03363b22057c005007a165c05095c11cda02bc6ce940f038a196c0c8828705b248a2143c65b0e4a117c13e8e4883234e0c23c891b236d02be00295c12c6244fc01e94b9038a0a640a3940f0a5e470419980af1c19029e34d8170800b02843a88695067a001405381e307ba0f5c0dd8297021e0e04975839b032238d412682871b823e6214bc3810237479494d91e2814f001401e859701421d4419e85071b3a0efc14f82972b82197437886850aa247940e184e5104a1b044af854f1a5608ac3548e6908da159408d400581421d4434a833d281e029c15781e107ba0f5c0dd813301fe0e0415892eb23c60e6c3228005231e525c27b898b05ca0a1c81d8fe50dfe40c2143c199050e3af2172cf7714d63c72157c0a10ea20cf413083bf0cba0e04179893b231e0d2a053c0a10ea20cf405381e107ae06ec09980272a1a10541c040a7a81e00f42cb80a10ea21a5419e86f907a20efcae081c505020a7c14b946f05621cac0b684f909ee14844af854d026634ac07f823d014e37241578de7031e3822157c2af02b6063c6dc8de31be2377402480e30bbd0abe7098dbd1c0602b43ee82e4814f001c0538e3b05ca1f6c3dd880d055e0fcc1f28e328e5751bc36085508dff0d3c38a94fa8d8351bc32d84e50dfe1b0427e846d289d1bfea3786850d764e449ac8da08df3503c01e859701420714a5c946f231e1f42378c0a10ea20cf41c0c871067a1f342b7856b0c1e1bdc1c040c78dee1c0c06340119f263ee479980111f7d1b169fe8981072208ec13e88c48d571be461e41f1856a07c231ad0ef0f6e435a2f9d0c121ae0adc7bb4551859e0bcca5c4493a0021f54801432da6421cf419642eb85d645cc3ed8003264a35ba141c49303a60a0a29cc147118914ae29a85370e1e10b2276d16100ee24546a48d2089630ae43b544a78efa19d4930857b13d512361ef83d50392503c0c5448b8892110c845441f883e14d2233d3ef165a0e442119340884f00cc490955a83eb14d402a89248143028419e81f51cf50e5623a95231c4e1bc2178c6bf0d8a14da0fac1e70141043e0878199032a3b3a087cedf03563e5a063c6ff1871028601e810f0142031c0fa940f05e2071425389d485e3503c6e880ef0c6a4ec463d84db0266114427685390d7e13f20fac0c70142043c19e803d0a0e367407a81f517da1d4c2cb83bb2a650a86469853283eb043c05085451b39031e01e858f0142370c0508d9d021e170c2a240a1867a028458480c722c200f49f9940f0b1e154429a83ed0b1a1cea063c10f01420a8c01e833d018e11bc75340c788ce543c2c785c309863ff40639549055a051c0fa40c7aa0e02449fe8981115a4bbc8ce8033037a45c421384150d250286087833d007a02843a983b1018e503c8b0810b18f6061c2cb961e818f0cf4050875307624dbc3958721007a043c15083d1018e00fca1687fd1a9a2202063c33d01421d4c39592b100790286087803d0b1e170ca8380a1281e470c085961f039a14d435f870f07da00cc24a888e814300f408785c3256200f419e810f05420f540e383d1094a09342e184b11da6163c2cf86bf0d8a14dc5a08135028e06f42058c5d018e0a041d78187014221fc8a688ff072a1c547d581ab1de1031e01e810f0b8616343a783bf07160f5401e833d021e0a84362858f0b861afc29b81bd18ba2d0436081c707a2129412684b11da6167c28484ff22f6119423583eb0be60bc4063831d069a3c1c0d2905a863b2cf42b68b3085e31c54224934d245e20dc2458b9923990a86a8783bb075e552415681470ea607d62c785c30986133429a86ab0859043e08788db03e9043e1ea88db021e07d2130c2a11bc227da0fac33d1611)) (q (ReplayFast.packedGroup 6 0x30d407a818108aa0bac31e862d0bae176411f816d1a1e507c041823d06ea16941c0943d176606a40098523281e0dc41b5401382b6175c316863d0bb2001c1f882eb186a08fca0f81812c8e343c22a816d01ea020c11e83750b4a0e04a1e8bb30352110c009803b067a02d43ea81151b9d0cf631f941f01ea51c414f9157011e20fa0adc5d70c5a18f42ec800707e20bac61a823f283e0604b238d0f08aa05b407a8083047a0dd42d28381287a2ecc0d48013042e0cf4737815b0716148c08494c91ce50e2e1e880b486eb1424009800707e230d4365863d0daa18b42eb85d9017a51d45d983750806063c1c081a91be614f4a5a87d5003e0424243815b011e53246c24381a8920dd6007840286d7004c0038ea5186239ca1a5c05500a21b2c36a85d50bae48e43b78c8d13422674300899e853f03ec22a892e852f18fc31682a7000e0fc42ea8296842f17542ed829f042d0cf600383f10baa013497188e6842f0cfc10b42eb8302001c1f88d8c853b03fc0a442979bfa5154b2b8986846f100c2f14235a3fe1b0c90c41758b3e163c03941298e9200140948ab3046904a6094800f000a05d4189838d254218cc31d950f26961aa20bac1291a42003c0ba83011bf505d600780050122531c379850508da0f845e48091298e001437982370d9e05d211bc50112de05cc14e41298e92003c130823707b6003c002874d046e0c0414b812902161dd434e82eb0686463cb1d93fd2b4d0bae18995a6852f1c940874237801e09840078005046e45d49c18005001e0f849ad823702521bcc433874902d61d3427a8297095a133c141856b0ade26ca14bce310b390a0e39a89b90c0226ea11bc749046b1d34087419d8106577411b41298546003e1eb800e816b02d470381511b7502d60a7815b1b89003e1ea8129001e17542eb819d000a0edc1dc800707e217641e887530b36070c2cc843303f60a0c11e8d5126c633344a180b5067e007c3a28085046a52147008d3d1af90a0e00383f1280a2f8a11ac1d31cdd04a61ea800f0172003c2ea85d7033a00141db83b90bb608d463d93630252084c11b83d10ea6166453d81fb0506070419e4283a8da514401182831cdd08d60ce80050772166c3a9419d800a0eb41dc82ea815b1a1493c400f87ae003c39180ac801f0674002800f075a0ee414b86f305d61d4c39f8599046a07eca02833d838a52e40d685bb0a821f32175c749021d0a7628d8556833b001400783ad0772042c05687230b3207ec3a487412b4e19843f087cd0ad615bc30e400f815a1c8c0078297000a16641d6829d05d652e40e286f30e821cfc550819c85d71c8c00286f30e7e05d2007c29d000a36740e081bf001e16640fd83d5000a08a476983b9038e0ae43a082d511990b963798eca853b0a5c172929b00ee190ca5c800507721bcc14e82eb0ea607142cc8dd485d7190c319863b05ca58bc14b8171092d0a76319863b0c860a5c17281712c5e00141d683b9053a125c3a942e5815a19143218633000a0eb414e8d9d066a1cfca40847a853b18ec31986f3053902b600283ad0772043a007c3d507721d4c34a800f07a21292007c2291da6071c15c80ad049a003c69e429d8e7e365a0fac43f22bd02b60e3824d1da6317411482e91a7a1f6c043879b015a07d476c4297876e0012123c90f0a0108b636981172b4d08a61238e2c843f41bc1a8905684331f5473f41f780fe02041ba41f583423b1a0f8c03f004106b60d68ee5034a407a0d6c18f03323bd20d4d1190859067611f822883270f5c8954191965a0614019418783e213820c1c4e5296e101429b4175827e5522090c6fd0d5503f6138929a802300440c293fd071a1b3c0fa40118a6a01540084045808a36648058351218102be2c0857b193d028658282df16dd00f611c823b00fa27ba00bcd090af232d2008d3bd024100160088005014200f41ef83d50602541c00b8dfb281e042c9f9961f0a6a0bc41f68079898e061a00bc0a1000a0c041ef8011039652e424640118022028400286a30d4e1a741ef83d504c20a8c8b0810b00d2005c31784792706569c48d838c808b36641a7834d1fed004600283df007a165c00280a107aa0be4180946f26961d8c0e2400581421d34008800501420cf401e875101fa011403c8191030606140ba83d7036606c49fe8c7d0972222cab9823b03263aac31a80af029607c48664193835e06b42538ed682eb00f40508005002203f402280790ea20cf425289d7015f55cc41380af0e6a1c9c2c38c1306c62ef20a5cb4f16b62d9c2c38b7a80f30f441ee82a2808b0014048803d0142004407e87510a12139411f81910e4a060c0ba814b07ae0e241c583af2a0e52e40d4950f22a623240e684b9104e087c03c8bd30f0a086419984ef03ee011411c85ed03260f9421b94b30831064e0c981a11fbe25147ee41938902423a0bac09107a20f7441e852911ae13520a5c18309ca02449fe83e10362106c97786c70d9e241429e40fda81e4bcc9f984ed09ca14d4178853709fa1c3cab9917a802300140da81c1037e00f42cb858f0aea028419e82970e4a060c25c8011072e0f441c5814b032631742528ed3038e093441384e5047e196c07e88c91c920bac31c82b5057220940ce805302ea21d44888083045a1aa43828465053a091e0d281a11d6105d62a78174833b) (q (ReplayFast.packedGroup 6 0x1b2c35d804f0daa3074361c6cb0b2a0084ab3859b0782181436146d5850217841cf8ab88d770b7c2bb85690daa0f0488790e50a820f7c8a78d3b04421aea36acc3b0c0a310a365d5670d9503f6ab380fd0d974eec5c58605172503f6ab380fd0d960d6c61d46cb8c0a310c362c56f14950d6e2b78ad081fb559c02780fd15ba0d6c07e46c399aa33f42a08577221d0d6e2cd83c10b2a0084745860506220f04ab786cf2ace1d241eb83dd06b62abc58c8005244a1b9a1adc63f15fd02de18883c104ce1d943f582c5016e0d6a360c3110782099c42c885f0fee1d943f58879058a23941ad46bba0ae431c2d490c481fb1654010859b2ace013c3e68aad141a297c55c82210f1e0f0434f83b71a2a431c2d090c4809f1a34aba874b009e006c07e856f0d5715a454740fd8d1a55d402780fd0e96006cab3856f0ad212ce3028a8a81fb1a34aba874b00361d242b7875c809f1a34aba874b0e92006c471956701fa013c00240fd955e181455c404f8d1a166c45a957500424f84ab386bf252a0eb4319827d04f603f44c0845b08f64514259804f12a51aa62b487348d3f001451a42f18a6a0bc427295f9250919de34891908c8f11349b84401880209ba037c09300dd0ec689583b10e8e26da31fc64d0dba0e8c31ed61b0e5118be35f8eb88c5b2d4c091461fa7464c6230ec351029e4c7230ac0050b3917f60028ab68beb02240cc8ca68bdf0c7c00245ed81ae264469145e3827e55220f2c1ab267a07922efd39f126d1246248928a8bb7278c50845d984c60b7c64b4223a41a1f0c11180ba8baf04141a9813680a70ae4029439b8d221a2c8bd428387360a0a2eac5550aa624622e3c6050bfe31da2dec3af278916ee2cc801a8b6b163c2cc85b50b7a1bb42dd45bd8b1e16d42de800f225516f62c783771cb1157633b85cf08b21c7c32a82651b5215743b945bb800a2a7a2dac58f0b3216d454f8377021d16d6046858f06ee30a4609856d1cb116762da8a230b3a28522dac7471442282450a874b14461676509808d143d00561a7815117ae0af43f687970f86005447742d3a1e240e486e8855201908fe169823e8b03066c77145658caa1ca22adc67110d9151e22c818c8a8b07e437445218ada2cfa282c5210b3e1d2c3a78a150a0a067a294c54b03ce172a28dc51b09922e1c3058b888a431d442c8837723a6130c2cf81e70b96152c0398a1b2586287228ec3a12bc5146e5c085f516fd14162a5850183ce1632217d5670b2a10ba27cc54b0b1909be139826e8733171c2f7428385060e6227ac46b08ca0e2a278c4ef1446280453144ef867a28ec1e28a1289db244caec803289c358ec1a144d5a80a45a2263c5d30eb112fe37e92fa8977025c914422d89ca5582003c00704590b9600382e48253001c09444b1800e1472053c007014d0256003809488ef001c23b4337800e0cda255c0071d4505c60038170894f001c723449f800e392224ec0071b2d124e0038cd6891f001cad3448d800e54b2245c0071295120600388f688f3001c8d44471800e47f222fc007275d10fe003911a8877001c4164093800e024a219c007091d04fe003813e881f001c24f432f800e0cba201c0070d3d0fe6003940a87e7001c97c43e5800e22521cac00711250e3600391648717001c3234381800e1b6a1bac33d149508de11b87fc86d70f9420c434b9cc22a3a19ec3c313950bae37b870314950b4e1d183ab15dd0ace2008212852f167c2c7819e801321940044283944e27fc1ce89fa83234ff40c8423f99060e7c59042378a8e341203ccab3075a061403c421994be0f0c5254217a33246c43818a4683a719bc33d8a6e8353130c1ca418d8b0a16f20c0c67d0955056e1388e4a80ab0c3402a402580560092009c07f0025048637b8120822b1a2c16940bd875e31f205cc70912e902d60b98bf6814b06340e54055878e17f2029c0d716a90096012894e80a3038425d403f82aa0aca011cdfb0a0d004e0408b4a801719542074007800e0bac0c086d50d961dbc91c80130c7e1b5c2cc8d19036a002c8db810f0875001e0098d19007e060405c801305d61d240058e6d096a14fc0e8800707e2175c0878bb30046358452885b510a2447c2df91d5155900fe0098d190026060417580b901f2538c5f685950ea5008e72c8734803f037c0524013800e0fc42ea85d70bb60bac009806b00a6015400f966313762724a2a821328e61e8a00fc0130baa175c00f88e911f61804476401f8026014c00383f105d6175c2ea8283186a1e9c0288023069601540d381d3001e0862009c00707e2591c61a80f503021154175863d0c5a175c2ec8013088608fc0b68d0f283e020c284801f046e50f45d981a91c320f941f98809102a1064b3182531ab20a5a00fc181000e0fc4b238455186a03d411f816d010608f41758013283e375c6878443007618f42ea862d0bae176410b803f28aa0fe4408884d0c2a007ca1e8a8911ce2ecc2ad81a91c463864b31852307ca243401180b52505007e00383f1002608fc61a821728aa0604b2382eb1a1e00fca0f80bd0c7a175431685d70bb215ac6788bb30352007c64d40bd8026001c1f88c352c8e0604175863d0c5a175c2ec80bd28ea08fc5d98d0f283e06a428482371c3252d400fce1905d61b2c36a800f1c1e14f42439469003d004e00383f12c8e) (ReplayFast.packedGroup 6 0x2a12374c7511ac1156e38e84590ab51b6e2cb94f6893f127c232892a8daf073c0e480eb01a114860028a8c8773167430a8b470a422d243a683b9168a182c3ec8b4284d3486c13446d580721fc2365c0050afd1b16340822f25991b0e37086f71a351b060b3851a86ff50a46b58698816b0c441bf406780ce02d22eac0670ba91afe033896684df019c13744ed80ce13b20c8c06703210a7e033829e80f3019c03c419d80ce0672123c067048d109e03384268d77019c4aa447780ce11da35cc0672b8d1ac6033895285fb019c17e468d80ce398a00ec0670039133e03384ce85db019c17645f180ce37322e3c0671261166e0338b2c8b27019c4a6433380ce0cca2a3c0671a81122e033848a8a3b019c3bf451b80ce23c2281c06729c1136603393e889af019c35844c980ce24f2105c0670415126e033893488c7019c26b446180ce24ba200c06709350ed603388d48767019c494438780ce248a1b3c06712410bde03382f686cb019c48f435b80ce2472181c06712310b760338916852f019c488421f80ce243a019c0670065020e033808282eb05d46ba821e82eb210c7f6404f8e8e1d2c027882680db001414b83b302e9019e036806705af1bb4002406d80da019c14b81e72a0d0a5e2c9829680db019c03689c30ad626ca036c0670ade15b44d2406b8dda1d4a034c66f1be9019e033890300d21d1c714406980ce4f4c481406785ae242416e88f300ce05dc46c856911c2079ca83858f0b2223442a388ce80cf0b5c48482dd11e619bc326806900ce01ac03688c70e060c0c559913f27de22fc45c85750dca0e1a181c2d71c510b763a888e10ad2236216bc2d70e9223ca16bc8fb12fe181447642698ce209a215fc2bf15590b1668a804482ff279c0e440fd8b8e296a05cc747009d02d620092aa809f1d2c2ca801b0b36559c2ca8749009e03f405a8461017205fc16b80050ffa2e9416242d7800a2972162ca330b3a0d8c2318aaa82ff0b1405cc0b50e9203f402780b9072e0f5c1db817f22b2166c3a487fd0dba1c642ca956708c255bc37a82d714b62bb45a285cf0cf2195413185650442227c42e86290be2115c20593be85af1b7435c82d70c261ffc45082dd044204d216ec3b515550b5e562859d0aca225c2b691471c6d04d61e08679026905fe2cd83d7072e1654ab380b508c203f4ab786f50e92013c5c78c7f295a30fc69b82670cf2088409ac61321b21fec09a87d32af6073205cc59b0b2a559c05a846101fa1d240278d15017205fc5c78c7f295a30fc69b8b1d044243041cf8eb682ff02e4ab3859b0b2a02d42308d150e9203f4ab786bf009e05fc16b8a5b18a62bb45a282210d76430c1d58eb685af0c0c16b82dd16c10c0e5c38b1707820e8487e85a322010b7618887fd0dba1c6416b8ac50a3a159444e92cb09be2db216bc3c1044243041d18ea882ff1ff436e871917ea2ce461b8adf0d7219e42e786550742159444f862908ae4efc26491452a3e30ba05cd2d10172559c3a486e68173013c2cd87490b2a559c07e87fd016a118496882dd1a2a0d6cab3859b0b2a02d42308d1529ae55bc36783030e96354416b8d6d019602e48b4812f026213dc4898405129902e61b984051a1902d605c817f076e02d20bfc74901fa013c0028a5d01fa05fc00283670e921ff4ab38595058a0d945b08cd1176a0d8c1ce846286cf1d2455a43658e9203f43fe8541058a0d943a480fd02fe013c3fc856917860e7471b4365800a213c2188a32858b00143a480fd149102d605c817f0e9203f43fe956f0d9e559c2ca874b009e4b4468a80b5058a0b741adc35b2ace1d243fe859506ca33443008cca86cb559c3a487fd0a82146c1e090c521fe088489442dd94b6180463a40b982fe166c3a480fd0ffa55bc36795670b2a1d2c02785030172345416280b505ba296c6298bf5168a08842a086bb21950b763fe82dd15be0e8436242dd85ba2be45b08cd107420f0495942dd8ffa15041b283c121fe0b741d08b1686cb1ff4562851d0d890b7686290ff04420e8456240b588aa343c05a9168858b1d24ab384d8817305fc346859b0e9203f43fe956f0dea559c2ca804f08fe1c8c1cb81710d862e3c63f94ad13da30fc66c8d37163a099c231861304420afc33c836706ca1fec36085f101720b743e994dd1e4e2c6c16246c38d861b142b78a0a8d8b1b742b28897228e15bc71c859c8d8715bc52e46bb8aee317a281c17f0e9203f402780050b3a282c5248a3314ba390c55a417f8d1a166c3a480fd2ade1b3435f95670b2a1d2c39180cf02fe0f7cad181cb1b26140a0bfc0cf2c061ff44ee958b00fa095c6a891511b5a0f5c9e18171000a282c53f854102fd03f6ab786bf0b36559c2ca80fd019e1aec4ee958b136a01f4115825722a247ec6d683d7278600143e246bb8b361654ab380cf004255bc36686bf07be568c281d4052bbe45142814461819e471cad2846107be01fc6d640fdaace013c07e8a5b0c0a55dc64140fd8d9603f42cd956f0d7e559c2ca86bb0d8a33743618c108d8b0b7c1d086d719a60afc60746bb81fa1b2c16f85950042166cab786bf2ace1aec36a83a10dae1b1415f8cfa8d8b166c2ca95672ade1afc36286d787420b7c339864f0dba18142b2860b113e225c43591470d32184c25a8c2d2502343236ac59b0e92559c2ca802101fa))))) (q (q (q (ReplayFast.packedGroup 6 0xb472980011d02039c0c4810300a6022c02e4053820600d47058189005a394c0008e8101ce014c02ecd8703863a242d5949280a706240168e5300b2014c73a403580023a040168e530ba617442e781b1037206dc6f48e751d12361c0a182b9008e022c73e8963267e1e0407f81090eae00dc6d34001805a394c22880011d0a00d47058933036208f46f481b71cea361c15c80d9011602ec3c188070f761f1c08f8e3f04ae094c7328e2b02be0184a028da6806b00047428451006a167c5e580011d0a148c2d28e88806b00047428035009b13dc6d34035806a39f40168e5301c6000474281a100b2075c3d6878d0f5620540b385d10b9e524c9be80ff1bd205240df81bd0a123a246c38487083900d60168e5301c60004742816708a24cfc29380ff0212155c6d3859f292900062288001009a00dc01a8da71ace058407a8082809b11240168e53049e000402e8e0b01c6114402c804d1cfa0fa499c8e890b5202fc2848145010603d40778d671b0e0d8441b807e817f0164a0295271b4e361c0d080472445013602680e300b217442e791cd0ebe1ec440a84190a12501405f8da682ab00d40aa411f8ba6173c08f4001805a394c02e80011c15047e11282b51ce9000611e80e300b2174c2e68449000238fc12b82531cca38ac0ae886310321ee43d782010bde0752000c0e300b2174c2e780011b0e070c7448e750b520ad411287c903b9000602585d30b9e0adc11287c30f8e1d7c3c18001017503b6045875480bb114449981b11bd208f40168e530ba6173c0db8e751b0e036415c87f50f061f1c40c82251c7e095c021c15d1cc900b62e985cf005a114407d80431cca017470581631266356411e8e3f01da3a140ae88610f86089c1a68e7481db03b4a71405d805a010c732805d280a369c0d0811f1d0a1b046c9823d04b237a471594a9266a057a08fc02d00ba50146d381a100b216bc2368d6701ba047a02ec02d0086399422880ed1d0a16bc02e40ed81f6059c3608d59047a096471f84e31c55010e12e804280bb142402e844900ff01642a1405d8a7e03b4284805924221ebc03f805d03bd01fe07681d1005a01fc06e815588da359a004c50901f601640b086b901063564732823d04b238fc71584e31d0a1c54224800902b903b601680fb08a206846d386b91cca13dc742815d291e4d32016ce8102aa382c07280ed1d0a11142d9802d0a12054e02c920a80ff3a147058059106900b60168d87008e50146d3803702aa382c74080ed1d0a16cc07283db1cca01649d387af03ae001443e8072805b50146d381551c163a040768e850b66111407283db1cca39d4016814900fe0fdc0e18e7d0b960fa4945842f03223a4a016c037005a044459b8de91c7e062402582431b2903b60aa8e0b07b63994740845302ce039402c85d30ba20944223835b1c56096404180ed01e6361c6b38047006a4e1c0438153053a1d521adc2510072054c6c994051bd2369c0af93350dd505561ed8e650b9e17342398e8508a60d6c0aa825104b238fc71584e3280a06dc6d38e751b0e0c9415e91de89c700e42e785cd00c2054c096881c88e703dc0b183db1cca3a0402c844508e635640418e3f047a09640258e2b02ba00e4434806501b606dc6c344738ba2112c73e815d10c2205409d81b91d110fde7428e810b6603940e181bd1d1237a42868189140d09560028a068087114407d804282bf174c2e68325040105762e785cd0e2a0944224861682af17442e683f482ab09541ad41538a4e39f4026805900c210f4a81414d81ca038c7408e5304aa146a030c5d10b9e14242938e7d087a106202fc5d10b9a0fda02cc0591c16053c6e381551b4e04240ae8e8500c217442e785cd280a4cfc28484f71cfa52c473c405980c2017c2e885cd00b206c46e3814d02a2369c73284730f82204c0a9405980b201842e88de907ba39940af815702a23a146d38dc70372501474481b70a12149c6c38e7d090e187a0a9c15307ea3a1426ec4f71cf111ce2e985cd25e6219c18f83f3840238aa051c0a32c023a5a1d8c4e50a6e14f42a6842c826b0b44ab493770e921cd409a8b750c0a2dda09ad56926ee0014391870d0e8e166439a83f3232a55643a4813518de001423982670e461c341f9830b0c9a1b7431f83a30ece0f0432c41359a3a25646128c6b0e0e088413383a3078204d41eb90c085a31cd40628a990c161372062ca87003603142cb8a6908b216ec54f85750a121bd438c87350dee16d44bd8a571152229c3f3884f0ec2290c1688a2d0862112426e9249101e0e5c271821b04d60cf497d42d18b2e29a42ba85bb153e1bd439a897b114e16d452b867b095a4a8454b8a050b9e21bcadf40c5818a2a5c39a860109b9031600d86ff14861d2454f80c5067a1394381870f095a28b416888a90fce213c39a92fb27b610c2168ca430e922a7c19e859d125a1cd2062c6ff00361d2454f8685258212e413b839305f2032406780c505a235841d895dd273e222c66281451a9d0ec6534867b07621bd48a88829140a1df432a836d0e691bfe39a87491cb50bb6176826d0cd2362c15380b3041a020a1acc1e900160d6228bd22302ba053c28b46f587622a72378c1ab00c519463288b0088231bc453c84110e962a12378c6f10dea2a0a378c7470de11be64c081908deb15a453b46f18822) (ReplayFast.packedGroup 6 0xc74280091cf201340008dc7005e37a40828e8100b200dc0ca81230f161e54425802d1d12168c2b8402f80063a140048e7908a600046e384f71b4e00d46b38503083600bc2848cab000a2f6a01ac0031d0a002473c80011b8e13dc6d3810100b207940d98d86805f000c74280091cf213dc6d3803708a63a040008dc70092016428181b308d208f46c380db005e39f421c950300a100be94591450d124e4c2574003805e382c740803b1b4e05a422280011b8e01642d68041000604146f492f3063e00d42a1850f036a3a2201ac5ad088a002473c80011b8e012402c8831106620dc40a9205105600d473e844b008610046528d6701a603dc07591cd1ca6361c26082e10151010e41c87bf107600046e3804900b2174c2e6823d00ca08040738e2b04b2394a020ce810b5a11140008dc704d600bc70580011b8e1424287801b0b823a2201dc0091cf200046e38049006e04040208e8900861424288803b1cfa361c94580db08fe014c04581b51bd1014e2e985d123e1010e0008dc7088a22143d0883b0b5a01fa020c0011b8e0404222850f0b4e09aa017ce8101ca16cc0178da7000253ac6e3403b801239e40008dc70a121444a488e7c805f3a040e8853f005e172c01785b301ca11140048e790002371c0a985090a2239f42c8928a806b17442e78511083100be2d980091cf213ec2e782d10036063c00281a51bd204bc6b39549293612b4622400980be110c0048e0b10121e5c40887bf0002371c01a8e850086369c0b6802f01a6038c072814d0082394c7408e3f1bd20a7c30e8e64805f00ec40980011b8e012402c8065005e093c729402f8002371c0248059102600ec032823d006a3a140218da702da202c28d8e81005e361c4a0824b1c7e38ac164914c805f00d474280431b4e05b40048e0b101a1de440488150076014473e802f01e6359c04381a52a0901462e885cf0906105a021c0091c16204c3ca80011b8e01640d09348806b002470588130f2a00046e380351b4e04040d089f2806b2044426803502d6010a020c5d30b9a016c07180dd1ca6359c1e7829b050207fc71540358076202440980091c1600d46f483f10082359c048853f145e201410f93fb298d01060048e0b10161eb402c80dd0b5e06940eb40358f2e00046e3804900b2174c2e88d83020a259428887551d1239f4042808b0112361c6b384a301d2034473a85d71c7e0b2472980e3049e0192004c443001100be40988110002371c02480590b9e17342278405047a01940738e531ab2118412c8e3f1cca04b4715400990261e540008dc70012369c03185ef08f900264048797007600046e3804900b2174c2e88169001203fc08587551bd2022c6c380eb005a04e409b8e891cea144c1a783530a1e39f47328e3f1d0a095c2024009807605a440887bf02660024742802f1bd200d46b38809241a204c0008dc70092016401681b31d12361c73a80d51106014403282b91d0208f428d8e52806b0c7c2e985cd01e2106c14082031c56083410384050d1900be18f88090f2e20443df80011b8e012402c85d30ba217340828755011602246c38d6729720a0410181371cea38ac1a7833b1cc9002601d8809001200b4744400990121e5c0008dc70a1e0022016c0011b8e01242e985d1036a06ec6f48d87020a03b2004c0011b8e01641ee8e65027a0d3c73a400180b2352c2e985d10b9a000473c8009005a3a240178da70212501428480351cfa4cfc298852d1d0a11041fa881110161efc41985430b4e3a0422693f912660c7c19b823d07e500d60178da7280a14240008e790b9e17346ef881710161922017c009036237a40008e790076174c2e88103036e361c023808b0eaa202402f402d837200260008e790076174c2e88e0b005a369c0048e89038606fc6c38de9008e035c045810303121d54645402d800239e42e885cf0b9a501428480091d12148c2978e851cfa1104a584009801216947054009806a37a40178da7280a0024284802d1cf900be01a8de9037a361c0008e79005e3a142208e0b00b2055c40587ad0342348a01ac0011cf200bc74284411c1600d46d3815726d24df201ac0011cf200bc74284410ba2173c2e694050a120024a588e7c80135014705803501c603947298e81089a002201ad4050a5a14c428480011cf200bc74284411c1601646a585d30b9a095418f86f3066e0fe471583311cca09243d981dc805f059c01a94e71bd2382ca028da70312052407f802f000239e402c80411cfa57cc23f85ed1b0e549c74080e52929010602c85cd0c5900d60008e790ba2173c2e685090a4e39f421b94b0805b000473c84370b9e0dac4038e0b00b206f472a8d86800300b472980011d02039c02c8035008206c40de81bf1c16361c73a8e89065a0ae46d78962808300d4742802d1ca6000474080e700b237a40208e890372070c7058d871cea16cc6d78820808337a40008e81006a3a1422285a7008206dc6c38485138101060208e7d00023a0401a8e850b4e15d40168e0b0b960fa42258e81088a394c07380591cea166c0ee87af2422150c284928b2b4a10bc4d5404180023a0401a8e850b4e111402c85d10276143440a88310a8500d60208de9006a0132020c0011d0200b472985d1037e04446c981bd1d124cfc73a85091b0e39f415c84cb2742010201ac0351c16)) (q (ReplayFast.packedGroup 6 0x1ba012c0250b023c72012c1af0ef500565228015186615b460a4015948a1d3c610856f05ae30ca001c74900ca009434a8313063e1c941bb92c10d361a9c350875101f20f74950917525924ff4053834304fa06c40d981b5024611dc1f18003229a1c4411e85fb084a0fa4461801481f31d443a48065004a007206fc003006501f61b98371010501968ba87510c761c94138817104fa09ec1b386450df20fbc964802500ca06c40da80f90a6a108c1f49498802b389400a807d017b386c7b382b51edd00567628f1b1e12005476d407d80fa1f5c40480bd21da10d487340bd81be0ba203ed20d1002220c1e48f671eea0d447a0406584fa09ec1b386450df20fbc032830326b6133a001c00325b101961b9807d062621f41a1812b0d421a6c39280650d4e02f49fe821325b2082c13e849e82a704bc27b8592819b095c1298342804b0c4c379872529ea45d437c864504fa054c0b684f7004a033425884550aae538c2db8dac82a7115418986f322d20d240b9825b0106118c4a480f90aae27641c3414d84ba25820a1c16d003904f627284808277001407841398d2a31ea09bc2790926117c16a406384e20e4409492a50d8e1c9418986cf07ca0c6418d809100c504a61388d8a821b1f14a2387fc818b04341c74023800a0f7c18383d50ea21d24011801d09ca0c1426b40238e92008c3a6812d033d008e1ef875102520c041ea80230d4e1a8c34e83db139e1ce4062816d04c20c0c238805d02da458437d8dff09c104b62a7854d0605048e0f69615006617c40858ab2823f0bdc1f04109a5e6042c20d809107a503b608f80ff021203b43a38a10823f03b43a58a10822315a407f40ed81da282c8c789870c162832084c0e7141d03b607680ff0ad2283c9e989e2820b297c1d08ab882072ae43058ab48203500c2fc40f581ea2a3a07fca8f01ee03d454640f78e922a4c54780f717660ff450180ff072e1d3454883a1074e2954078898100f103fe07b84c508b647145448a030ca653dc2ba865b0e9a2a441b6867d289e167207bcbe9140619545338749152619ec07b80f1074e2a3c374836c81ef2a3c5338749152619ec50183590caa1c6c32d80f714ee27348d0836d11560e5c1d08a550e4a4b049fe859d148258d442d8a8b0d02463c54495db08ae17ec1c5928b02b503de54980f714aa28c452040f7895a2a2c3008b0a81eb182c58540f38e924ddc55a8605155d02ce379835f0cd21bcc94c80b304e609bc0978246816719a494c82a70556083405880b3043e135a078c69f01d703ac077c69f14564f4c51b80f101de28ca078c60b0ab103be3a880e681db1d4416840eb81d6145451c40eb8e8e1d2c25e40e78ad20b42072c5b105a1038e86390e5056e3e0206ec2351cd5018602c806081af1c7c76640d58cea3ab2069c3c30b15031635184aa80bb1bbc02e40bf8dc21e72037c47100dd02a622e8b26812b04d400d407b8da60b92009c07b002502261528776810f197417e407f8b2e119a038c29709150196246817080c724141994061947629341d089fc80bf28ec512839d14990176203959c80b71b7c55d405980b20e8cae7405995ae0eac5fc4053a5360252028c41b1bd901363f989928093397c74e9670808719cc3368b8a80834f7405c803b28de4544551403f85de1284551403b81724764a3740378102153426b40358a960bc2018c5cb096212a2017c317068500b62e48606801b1a549b14009a81e13ec19a83f92809000e01882b2800300046e3800d1b4e04040168e85005e01c43cc80011b8e00346d3878d001239e4001846d0de2359a016c02d001a369c00180411c16068401a8d6701ba00ec73e80011b8e01642cf85b703ae3a243d585130fdd00b60068da70006010470581a1006e00b46c3803b1cfa00046e3804913aa03142d28e8903821a9c6f48e53087a093c01f4041805a361c01d8e7d006a359c0008dc700b206cc6f481bb0bea3a2201bc003005a361c01d8e7d0002371c0068da70ba2173c23f84991d12144c20e881f0f422212016c5d10ba600046e3800d1b4e04040168049006a359c04387570f321e043aa803b1cfa000c02c8037110a520c441840d0562158c10e8e3f229a38ac12782491ca60a7c73240378002371c0068da7020200b40248035006e359a01dc0351ace00046e3800d1b4e040401680091cf201242e985d107d200eca7785090082361c04391f88083010c0048e7907d200d46b3800329a63a2401d94ef0a120102021c0351ace000c0048e790076352c06e80df01aa382c7298d8708ca17141638402808300346d381ab0002371c02c88851b3e1e6446e92051c16545c0d98de8807700046e3800d1b4e04040168003009211fc24a8d87006f03540438052801b002473c84f71d0a00bc0008dc700b200d46b3800d1c1616bc06e81a51b3e075a006c0091cf200d46b380371bd200bc001845100b2174c2e680f902d24bcc0da8083063e3a2411e85a1001a38ac10087c1107611242a1400d847a00bc01680011b8e012402c825b04b2399472980df001900de017802d0002371c02485d30ba2041404487570f3201c201ac0091cf211b4001402f8a12000c0048e790002371c28785111d12124473e402d801239e40aa80038006369c0008dc7020200b47058e8101ca16c4a4a400380063a1400484dc805b) (q (ReplayFast.packedGroup 6 0xab400981e103c6060c0f3875307ae0ec442b8681019a196c003402983ce1d4c1ee83d700260f7c0f181cf00520d048b486d30d9e1b6418a83170a7a02dc0458857005e0ec402394a48053004c0e781e70ea60f741eb83df03c2078c01484e5030604bc29b806509ee01fc044808b01a2026ca4b408b8196109a044c315040901fea5c946f011e197494c842680cb060c04081cf019e019417694b880cb060ca5b80810d8a45ec93494968053004c0e781e70ea60f741eb83df03c61b249e1870f22a200bc01480c9113209d402381530a69011e8a88e1f0aa2073c067917b0e5e513a014c1e307be004c0f387530d920f5c1ee93c30e1e454401781cf259200a4319863b03da026413f86d7041a1aec722841e80531c3c9e186c90ea61bcc25380470a6a10fc068946f22f600ac01495972b3a0d1421640478a4a57dca37892a805f073c31886450136226436b840f08661a0a012c2530339005e1a7815103e9004e1eb8025005e06dc1ef8013059e005c0d881b903ce011c16880f909e201fc6b040538e8e4f4c2784047a25606c40db83df00260b3c00b81e7008e025446680390336061a023c1b1000a2acc0db83df00260b3c00b81e7135615bc06e4025836e0f7c0098017036206e40f383d707ba02f4167859d000a2acc01280950e8e2332012c0bd0772167405e802507862dcc0bc9029069a40d2012cb3102f200947a440399ca2409415e8f44804b40a4817903d04820092017c1b707be004c16780170372078401c80bd0b3a00bc002403983c205240f3801b007200140db83df00260b3c00b81b907ae260407c84f080730784017c3d707ba01ea009c3d70025009e7ba8f3b064a3d82009c1b103720f7c0f18013229a009c01793dd256e08ec68a81eb2c6204eca078747054a0a0c4be402f804e004c8a68017036206e40f383df03c2078c01c823b0466095c02384f1000a03341a086d30db2014c03d802f27860a4c99388c50cce024a029d14d1346182489587530d02014a023c391130218ec13e88c5029100e68a681eb2c620a945d64027802606e40f38027012a4f7468a800501f1009e009914d036e06e40f383df03c6009c15281eb161208ec8a693270cba0a9c13992590a72230a013c013002e06dc0d881b903ce0f7c0f081e3004e00e44864027a29a009c02380050276503c365859d064e4bdc03f82b90476268c0f5890a808f01ec97b8d14804f009c0028d60804f2acc4d58bbb02422d6c1e08c650af23132009c017036e06c40dc81e707be07840f18013010624341158253004e55a40448047000a0f7ca0991cb2982043a023c22f04a610548e580651ac2011c0f480cc808f04eca0780468113051c348854705aa149c29882790765011e8e589f512fa18241bc8283023629748cb87c4804f06dc20a81b12396005c0dc81e707be078400d9405029201ec013813b2a1a011c05c87490e8e155c3038283013d011e00280650d961822009c1b7082a0f7ca0981b12396005c0dc81e703c202046af83dd008e001409d940f01121b2c0408d5f002627746b0401387d6190c0094089a80627d44be83790506030c89740659d3e2842023c0811abe01ec02387530e4231cc009d4130d1604543878421026e004c1b38532808f0204aee80ac802f0f7400b4039a56e50242a684e52bc1005e01c800507ae078400b807a804b0364111839f0fae0aea00bc1b707be005c16783d7036200e40028ab30372079c01280950e8e011c466819b0be5011e167902d1ca240dc1dc83a30c19009600282cf156600940239027208240cc8168e511e8e052c12683b908fe0e7c0604047800a2acc0cd8025859e440481b8f7721de435c860808b056e0934a3083b902961a540bc847f235e188c59880c112d256e200bc039000a0f5c0538017191e4f0a00bc0a707ae00e400281b7036206e40f381e309ca02dc1a186d3002e149c0028025008e34542fb93dd2c2e18aca608752808f4b5420a839500d5005e0f081e30372029c1eb8039000a139405b834301e6020c18a86d307be06c40db86f3063e079c2998047024608ec96a9413082a179400b80650765005e1ef842d22f6005c015950d011202bc4df4123800a0c7c02393dd27b2005c05790ff033640fa057c7152066066c87740178e6a02bc00b40479f02439487b90b3221e011c06c86d482432eec60f8579180903ce27280810a9a57840f940b784a645348a886bb00265782053c039000a0f5c037c1e100f500e601c83d703c2029c1ee83d70372079c0f0806f21ee440405b813b00f701ec26a40b7863e0c8ca078fda80df0b442bf80b900dd00e605b83dd07ae06dc0d881b903ce0f7c0f181211f02439487b9101008e03640798415229a42cc152932700720c840f5813b04764f0c3f885f70a4e443a079c1e303c20f7c0dc81b1036e0f5c05b81232202079c168912b01fe03b4082856901e6397a091cab3227e37bc43a8ded12b9048616880f91ac201fc16881231ac22aec97b8ab10c0a496458940b787ba079c16883d7036e06c40dc83df059e167407180f91ac215fc8d7807f0246298c5498abb1562293c38f81210b9e19e41108311204e42f405b85610e261af2091c57b1bb503e63a480b927ba03e42bc8a6f14da181453840f9951e12cc54640a782922604208406f8afa15dc53340658d22) (ReplayFast.packedGroup 6 0x7541e082e7016906be3a58735035e010c23b8735000a1aac0c341afaaee05b2049c74b0125064e3a581930e69068e3e985d92aa204aa0c9d3bb024101fe34583932322032403f4173a36a1c0ca1a8b6e82e32a043f4828b0e6904262b780728203010c96a40938ade1cd2028c3a10ab9010e3a5870d0036010c0fe8101008605c4049805102120eb40024109821205cc1d5856b0325040602181010a82292c2b7812282e71cfc88341718d9e4bba028c6cf25de1c3401080430e92014407c4109820202e4b0c40438d9e4bbc02180518ade011a021c73f0e920404385804302aa061c0ad8541017205a4465815680870404385870d0d9a1b3c97780b9000a078c96083ad252a2acc68a86f90c7619140e7804f008612dc00983dd17be0df46bb404382ee078c3918021009e010c25b81090a8204ac028814a8213443c84a9107219606bc88b82bd034612ec0b88ec482030404386874b00350406080856f0e1a2a04385870d14fa1d24386860514fd0406386870b021205cc3a48605020108261c09411251a17a2103cab70bba016a102c3c70771080e18b963280cb1bbc032410397ba04da060c56b018100460088102820b004408240438022010a02cc01100b10806008967083ff0044b2f4049802201220fec01115d507d60088e5e83e7004411f41ef80220a0a0f6c0112bd9035600880d483d70044b4241e580221f820f1c01103f90786008828683bf004418e419f8022067a0eec0110dcd075e008860e83ab00442f040dd802203720e8c0111d65073e0088e5c8387004446641bf8022171a0dcc01119dd06de0088d28835f004424441ab802225c20cec011120d066e0088cc0824f00440934199802247a20cac01111f9064e0088c1c832300446254189802232520c3c0111571060e0088b2082e7004466e416d8022320a0b5c0111a3905a60088a9082cf00445074163802229320afc011150505760088a6082b700445574157802229ca0aac0111569054e00889008297004468341498022318a0a1c01117cd04de0088abc8257004469d41238022310a090c0111725046e0088d46822b00445bc410f80222e5a084c01119a904060088cd881f3004461f40f7802234b2079c011195d03be0088b8e81d700446a240e380222c9206cc01118fd03360088d028197004469b40c380220efa060c011160d02f60088af0816f004458e40af802233d2056c011154d02a6008810e814f05a40a1409f80223b4204dc5550aa60d9204cc0991bb206646ad4099831e06946aa40618d3a1a8c23840398ada152c01c8501147900e652586dd0ea2292433782eb1482161c22c803923ba173400a40398022023c32a862527ae167403083a7007203ba047c01115c2023c56c409380222b842b789fc811f15b44fe408b8b2e13b2044c3c3297e44cc42940878202050203fd5e7279208c449b4067aa4a1412032c7e32a3602fa031c3df00c5017e30592d10029014e0c385f280a311642098583130a4fb2026c0bd01c500f6347919080734b04376806080531d4c008c6ed000a004200fc60b002900460088665003e5304075401fa7a6007c014859d00221bdc01c93ad100500e633280c3225e1d3c168801f0e9a29740088a550f2622ac3e780290b3a0e5c1dd89ff0c160f342a28a588053570c008801f0e621d34589860b231e00a201bc529139900a652c808d14890096033820e803f1d1c00f866529820014580401f8e8e1d3400f86ed0bf9007e3058011804a007c9e980110431009600884d0803f1d1c0088abb27a60044547933b0e9a1ff43a787350af655f445387f700221bb44ad40118bde1bb434f400787ae44ac0f380110ea61a5401281bb036a165c003813b000a0f741eb801307be07840f180290e4a1be49fe898104364c246f7838f072237b401584eb07f6167436386cf0c76020c83a88c5047a07bc8ca804d064e33940c3801f007100a616883df14a2397c37280290b3a13c401b863500be1da46d5403789e2167432d857505a24534026803d0e1e00dc15382a50c860f94061830f0eb60e740c08650806f15a407b40299cbe10542ed82830caa00a42b48a92804b00440f38007000a0b4409d83d703c2078c01b805103261d4c10d865b14a2397c37280250bb60a0c32a91370052227455d8a4f0fc60ca458040258fa20bcc551820900490146ac18b08806f0f7c0f383d7002200dc8958e310ea500de0f181e107be079c00983d707ba001c00280111ac200142ce813b006e014427880bd294a1be2028d0c7220243dc80a8e2521ca0854068944d1fb500de8a68037220243dc19090b2806f13c402986f927fa26043a9802b04762244387961680530bac3c840118172004c00880370051004628f863b0b321d2405c83d700260f7c0f1806300a200442e2936a806f1c342cc93dd0172004c01583b080531c342cc93dd2ad21b5c15683b0800f004c0038599017255a49ee870d2ab20ec401582ad0dad001e37684e507ae001c0da92c90376165c0f3875303c2078c01b80830052257c0548065052a021c655402987be00a2032c065008e397a032d2c9021d011e08882d080534b2408782d11cbe02cc088400787ae00a437d81b303ce1d4c1ee8013000e1b3c8b481090216496432d829705e200be27b847a800f00a40d981e70ea6496401484e50876)))) (q (q (ReplayFast.packedGroup 6 0x309c36780e903924f740589169069205941ed8b8d17ca00ec94d409b808649ea02cd60100b207fc0bc820480bb01744c086f927fa007402480b90e960a5c04d80fb26c605b436c8308813701749fe8981052e1be401583fd24be044a02ec04900b64ddc00e918f0219012600e83df00460174014805701da099407f805b0a9616348ee8b1303ea01245288a6501ea2aa202ec0230df200aca00801d00ba0ff423a85c30051017637c84e71302008c00e805d13c20ff4030c62f09fe10ec099405d8df200ac4c093fd24ea1b1c3584023803a00a404d82ef0b3a0bfc17d802300b6015c2788b1303ea1394326875b09ae03c2011c01d0052026c37c92ef00560b7200ec3d50ea200743a4812d00ba0c0401182f907be0f6c35282d11d0e0a2406a833d03f900761ef874900c21d4400e40618046016c030805d06024ff4a5180f1060a0f7ca8e85d50d4a15240728d8080c3008c02d806102160312030c05d0ea21d24053813280bb0c04011830507b61a8c02e805b0e4a4ff4559887d0626018408580df0685017602e86a307b60c04182872527fa2acc1da887d00c2042c06f93c280bb008c3a882d1025a1d2435386f300ae4ac417c80230b3a04b41ef813106060174aee8289078a366a0bcc0dd0742268a0b7c377009105b61f7941c82bb001c02d411b8316016a068c8eb01a10366abe92fd0ff902de1cb80f902aa00141d683b7016e022406c4027804e2794828816f22ee0762026c56b0386066c2b781d703560132088c1931575036e1d08e4081af15b407640b1800a016a033c79f1ad5016e02d841080cb2aec09b864d00b6104402b86dd00ca2844100826501b615942ce889709ca181455881db14ea2a4c6d2855b15524f0400040658d2a019202dc05b0ea20b4400f80110205016e008801f00ce016c032c20725a22aa202dc01f00222adc55d813700ce015c07881eb06de227402d866300bf0194527401f80be2a3c02f8a4b00ae007c2ce83c50e0219f48cc88a7002207d430d80f11152019c26f92d1154a173437180d680bf00440fa8057011a02c400f859d078a1c0433e9199114e186c07880670ea2017c58940b180ae004405881f481eb00540468aa4803f00440fa8057003e02c616885690695007e07a80670e02004402b871f2c061d445288b130b12468405888a901e2385400f808d06222a3c55284df257d007e00f8a4a81eb03d408882d100222b92088c06700ae580c1e1870100221d440e98b1303ea086451e864d02361b741084107820e061a033c16d02ba04442cf805701da0994033819502a605540e880ff02f2055c22c8573031a2294424817b02fa17442634179a3a602b4a92860b0061019e088815d01da015c51f87010022142403381d30caa0e84132871f139a1ccc9eb88ab114e1ab435787f70c520e142af80fe82db1d44088415d80220444b0680110257463c02d411185a2044407ac1f500231d243a582d100221d7407a874b05a215a4008c749002204968c780ac82470234524412185b602ca02bc12100ae2c5452f405780ae0b42090c12502b9046e58a83a101da1d2c08d80f10d2a4b44090808d003d04861038aa88237046c1ce8b14823718140ad831f03de07d49bb80210c1602b437784090bd6147427e41078c0a056a082c08d15c5036e1408201026e298c36e8565112e451c3098a4e8163186c453839d0d6a475c89a40a18d6e1acc89140938cd216f41d782711b1602c40f392a507c235ec16e408b80f6001404581212542024c59d83b902422e5447f8703020d022e04580a10e961cd42b5814a8143024c045c00500f64a840c98673011619341c186268117046c0b681230296099c0bc888c80f700c450681830ada0282018c03100f60b7c2ce407b811600c4082869500f604ac01480db06ea2aea06dc6f901b6061c1d3869f06e60dc494a817587fa126c6b840db87b6435a045c031020a022c1cb8031020a193c1d68abb0b3a292c0c382eb0d3e19bc214407b8d2a00c408282810052167c0f3812b27fa0f844f08b330b3a061c5478173115622a445387d310d620bc3b091370d3e2aec13188f911ea292c327866f05d60f1c161887b2aa21a6406d821d155a111c26c817100f6161428b817482e71cdc55d412b80620414045cabb1496061c5298a5e806306bc0828695000a1bcc04582df172a048459d866f158628c444b83b9223e1c94189929502e600a431d864516ae167c0f3842b098600c2045c005020a193c34a818f02562e540908b3b0cde2b0c3818a310052227c44b83b90b3e21ac88f8ab327fa4a544c0819f16de1a64a1a81850c7612d40458b56831f001408283ad11fe0f5c1ea9061055e063c0d0902d1a423f02095c281020a04ac34a81a30052079c0e788ff20ee028c0c79036839f00a40f380051566028c0c9856d2b59028e86b80a326963c720d1c6950052079c091811b078e46d445587cf01460a3a095c00505020eac0f9812302360f1c8da9295029622ac31d87d303465544095870f0ad6067a0d7c1050d2a01b401441938ee2046a082c1af06ee064c16f874b0e6a0a0434a81cf0e1604141cf856f03a904161bb8a4b020a0afa0e7c1af06ee064c13182df0e961cd432780b9039e292c0828a71078209a405a41cf835e1d2c39a839f0ade06bc1bb819304c60b7c14086950246) (q (ReplayFast.packedGroup 6 0x15c0ae81f507c20d7446081f9054a11bc02d815d03ea1b9402e8057061e0f841ae88c103f202f40a380e903960a94551946e81df451c02b826507ce156c4e240e983ea015c0bb954901b60a942ed40bd839205fc15681190a5502de053800500b6163c168805d00c1029e00281ef0276015c1ce805b03ea022607480b480c3001402d859f00c2022400280b502ba02e41f080a703ee579405b408980c2001402b8089026e058c1e181690af64402044c00500ae2f74046813a80c3001409d805b0aea16640ae8057061e02f409b83e106ba06040b183c30e0601841ab8355011241dc86b814f0482142a05ecbdd011b15a44cb8a4080f701ec0f082df011e023405e40e38b3a0b7c0b3407381c60b7c087401f80e6007a014c6950051010e34a8042807b1a5401e40938d2a024a075c69501e903a634a80e881631a5405840e78db6007a04dc6950135000e001801e805b1a54016401d803a007a072d44f003d037e25c801e81b31a544c440d785b2007a068c479003d033640d801e8197197400f40c98cae007a062c6950d2502de34a84da816b1d2400f40a18ea2007a043c749007901ce94a801d0006125a035c06b0ea20282035c61500d60eb401486f90de6152c1af4029807a00a2035c03d0b3a070c0cf404380d600f600f8043020255a40108087007a03240e091cb227e4bfc363835f037d010e039804308ee1852050c59d0386045401c8b66812718e4315911922f6349c9b8952280e701cc043c3d500ba0394002407380e603943a58005008e1d2c04a80b90562007c97783af227e014418c80e9030a0f841de802101a20a640fb84db06f501ce072801f0562010c00281870c1602b430286610282056c8a6868711760e3404340638b0e3a32030c3c301d501563a5811080a30ebc031404989d2080a001c3ad000500fe1db803e807315a42b682d0803f007c05b8c410072007c5244039803e014405b80e70b3e02d402a8005033e4a8401c401f81be02dc55b801f14de012407380510b2202dc02a833d0b3a1ff436e892d114e06a41fe876100c21be41cb80ca8093014405b919307aa0122028c0b7016a03dc02a401f803e039c028874b016a015406b8061875e4a84002802301250146073801f00a2015405a87fd00c215b40914061816a01542b6805680a31d2c58f8c8100e6028402891d700c1028696d805480e71d2c2cf8073156d01863a5854b1882184c5c882ef00c20edc05940618e9617f2028c0552492031200fc06101ce007c02a8655016a01442c3867b01421ff41b683ab0b39028633d80b50b0e015432a87fd06da0eac1d083a700ae4b0409d405183ce1d2c23f805519b62e442a5858f05e203bc6208145028e1ff436e805119024b042fe405189ca02d402a831101b601440bb8d3903961c3caf082a101920bdc2ef401f81ce167c284801f0e96028200fc06101ce19ec39880b50b06137c28480550caa11642cf819f0ffa0db44bd8397074e229c8d3856702ee007c96491cb165102860cf8ab680c3018405080e6816f1d2c07340a188fe167c05a874b033e02dc55b87fd04c619fc02a8655016a116438c897b0dee567c51f80a10c4a229c1d385cd234e033406c86410acd0186073874b0a9613942c7867f08fe1ff401a8145028e018402a874b016a03de2b68b1280c3018407b83fd00f103de0028055156e04ec52483c70d8503d6ab480e9076e1852077c7fd0dee350c62040e7816a015407380df816a15b402a40d9a31e31d2062d18f1a5d02d607780290ffa02d49ee88b0816b03bc67380df197a1ff460c80550dba031406c889d109e0e945e180e518be180c44b9147105e227c42e85410dfa15d407a8b0304ca02d405c834f069a327428c8a9b08164a1c67c40f58ffa01540778ce70dba037c65e8c19018a036444e884f112e451c1d28bc301ca38dc301835d076e0bbc3e581bb07c103960218476818b01540728c5f008611dc06240ef8e96167c06f80ee81e7042402d40ef833e2a32075c7e50fce1fdc45488a30c4256da06fc0df183201540758d050e0603bc58186550a4212b49608a8d12d22db41d587fd078e3572077c0df25421482075c0df09ca1c3421d852081d3001c05840df98be037c072c05507462a3206fc0d9112e451c5468c5f00aa0e8c11b95691c6d036602a9249111103368c78bd4819701548c78618818b2f0c1d48a8c810f1c2c3438086816f16e4a7f8cb08163166404d405582aa07943a580eb0ffa07b405881550e9603ac02a80b7000a03e4a7a83c701dd02c607c874b01d6015406c88a90fce02c42c787fd23ba13942a580f7018a050c25686010195031625f95d503b90156066805502d6049c2bc80eb017203ca02ac0b1019a1d2c07587fd0b0e03cc02a870f03da055400283ad156607744c081850415015605887fd0e9603ac07c81ed25ee032c17a86bf01de050c8da921700a902c605880c501d502c606680df016205aa06fc7310b3e067c0aa40c58e9607940aa40b18ad60552053c74b026a029c2d885a320f9029e83c85a52209026e38687430c7618ac2ca874b0e46026c053822d0c8e1ce409a40a789ca029c2a783e1054e0cbc6bc40a78a9e15341b2409b8e961c342ca874310460aa201dc03b0a3e18e431587490172072cab4946f0e961b4201dc0b90396026c6bf811b28de) (ReplayFast.packedGroup 6 0x1ce4a02835f1cae08b200dc0050de6027c01e873f00721d0424e8095017200bc334803b12ae3a1c25b801a80770014379809f007a1cfc01c8741093a198415685992a324a1c0dc403980720984007809f00461a5c04a85a1035900e602380050072027c01d80610b3250140e294b90cd200fa023c5071b3a00e60078037839600cca5c4031821601d2011c1f1013d007604a80a88037002c0ce83ab073e0642001c01100361be4005800500624a54950800329720a4200dc0310016001418993fd004658d4035801b003a0e640d380528063009c014401b87ae4ff41ef80270046021c003800b003600141898ab32c6a06cc0da804c80574db48e14027804e00461d68010804f167c04393fd0df226040058005033e1afc01380050de6167c0cf854b07da260a013c02b0016001437987850d61008e9608011800a002e008802303ea002c0508023030e008c008813702c61c0c005803102be05a401b815708b250d445588a9109e009c2ce92c101be035c07881c1037a10c429f82f0804f008c0ab8011026e1c6c01381672bb6049201bc0230062057c013800b01cd00c60118011026e058c38182d1004e002c2a08031115220bc427843101e24b045598169067a05dc26f932300c6102c06681568063002c00e8023002204dc2df83d902ae19f48c9859c804f002c05a802300a207d2011c0230062290401b80f1004e002c0288a8f140644dc1d3889d112e1f8c88f8329017e46d454481f90b3a03242f380d108ca039201bc00b2542028402340319bb6009e00580b51526008e00580a10071002e013800b007a016c3798023027a0c5418b82970e4601cc3a0874b05a200c42b480ff0cd20e2c3028273118a2a2a011c00b007a016c38680570062193401386f325aa167403986dd027a0c2c0f4863d072e0e8404480ec8017002c02d8027075a1be48ba805d013e079c1f0935b06e605d2005c0310c9a009c04f858f006e19bc0258057000e152c2e582eb096a002c10c84ef138a04140ed8a510b0e0db40348397024205ba005c09f0a9600dc013804b00ae19bc018800b0bb600cc01180b28097027c013858f000e152c2e583ad0d7e01748ba86f90d9a0f8432283ef09a601f201bc02700ca2aec1d684d90c0a2ac2018c1870c160492013c00100a201dc07880671b12225c88f80270b3a01c48da808f000200f404f859f00e2009c2ce867301e201dc0338d89113a213c44f886b0fa61f3c37281d1051a0b7c13183cd051e00c434c824b01c21bdc1b68611096a15d401b847f03ce172c29f871706d2495ca66804b058101c6013859d01e2019c000803d14221ea458040378aea00da013c001007a04ac33780f100ee019c0e88001007a01c41b6809f1ba615d46c4889f10d601fc97b81e7019e009a03fc575007a2734003854b0b9612d429d807e80e3019c03880f100ee362444b911f05d62a3cad4943502e24bdc538407181e201dc6c48897223e000406382f5151e50d45384067830e025c000803d026e061c04f816703a201c42ce80e3011a167407886e1000200f409b86f70b3e19bc0ca815300ee22ac45487cf10d6213c1e686990496019c000803d026e03c40f3816306c60cf4439906e80e303c40c386e1000200f404f859f026e041c0b3866f032a054c0e8807704ee01c41eb83d507a2058c1f5939b061a0d8ca5c9403013622ac454886b0fc6213c05f832b0862092c08e815908920dfc142865e813756ac8c9807f033102368da816280ef0004078807700a20e9c0764077830e041c046815f00ee025a046c397011a025e30580ac811b00049fe8197130206142644077800201441cb803d01aa041c03880e3030e07441cb8001032e05dc0b486f70b0a06340348457096a4712038c00124ea472c34593fd0d8e045c038402780b602341ea86770e96273402d81cb039a09dc028859f1b5a501403b8165079e025c93a92c107aa03c416a82cf2302009a04bc389011b09dc02e93fd05aa0b3c3b683e080f74b440db407380f601cc67d85ff1081020e01980b080e701cc3a586a880f74ddc039803d01e501ce3a5814b0e6a15ac0c340618b3235cc459405180664bbc89f8087254209c4002805100461be41de83e10252537c12d86d90d9e1b1c01992a104e21c9433482a7268a0ffc1044033876e0182017c03d004255a42cc870d0e9607c439180010de601cc03d936f0bc60ab409f8033012e4f743a1809b0c56020c01782a28107000468a80570b3a03b402e80530742041a03dc74b004216640f8803a80e700842cc870d1b9501861d7800080bf01ec0394001800a04ec02d80570002030c030805f0b1e0b4408181f5011a015a02fc00500b600040ae813b072e030c02b8061014e017c2ce826d05de580c0fa8a511b1219c444b911f013e152c2e584cd09a602f40a28083198a036410b81050431029e05081f50dca015c01c8a412ac62a4a02fc057056213c444387ff114222bc05380cb03ea015c15884f1110e1ffc45788a10ff205cc924932d00be2aa2053cd89026e4fac0b140618e9602d4075937705a2041c326878915a1000605b80a70002001402b813b061e01740ae806105a21d2c05081f50dca36243268897228e0f840fb80e90bb6036c1f380ef02ee13c4aff8a5081d3016c3a5815d0a9607d40508d89113a1f8c2e5858d00ba))) (q (ReplayFast.packedGroup 5 0x72c3da82cb059a13d2007c1e70001003600081e7000201b400480050de6000400182610a964a1423685ca801300043a5859f033e002400080070a9600340d8940f037a003c3928d210da6190c39280010b1e172c272874b09a6135c8ee801307aa00cc16a80150116182c4c382df1669005670181a51ac5004e0a6935a801f002400080070a96163c00681b10b96503c379928502160d7c2358079091d0026003800d000247742a5858f0362172c26184d30c7618dca0786f3250a11440b081770e964a5403e800922e24f94062811f072e003c02a80fd01a62d42007c60b002a18145c295148013001c006940f0c764a54000854b0de64a142c781b10b9611b48ee84d309ca135c3358637096a1d2c298800907360cdc9ad93f505b6192c02c80a30d32037447f88770ec20912006c00103ce163c2a585cb098600d2003c00103ce001c283800d1b39001e000806d0006001c0de854b0055001e000806d001e001c0098091055a4dbc0524013801e000403680370a0d003e1518011000236749b782ad02ee08a4151800300da00141ea8ed300660f440e38c5d057202942528085013a093405d87870fbe0b8c0078ebf059e1e941f5808104a610b427983470b8645c2007c0010e9623fc02f83b90dba036c18881de801b00040368036800f009c00040038b3e0a2a000c00307ae027c0398003000e000c00983df07ba027c01e8001063e0074398802100de00342a090f3201e43fc86f834f10aa05448af903b0fda06cc4008f7b05720f2a006c003013e004c01883dd007a000403783df063e0074007800d002e12dc46f8188802f0b4c87e400d80de00b4226800d250e005c6398044802f1814605400f8006027c009803107ba00f4000806f00420f7c18f801d036606d49ee800f002e00346af82c50472014c5974017815643f486e80172019004e011801b0026027c01e93dd00f60002009c09f007a0074011801b0002000c1ef8013036a15ac024860b004a02ba011c09f007a007400d8023073e0302011c56b0291006e04f803d0ade0072007c09f003a12dc02740038006006c00794b90cd2027c0198040803700a400180050de600e404f87230e7e178a007c00f005e027a007c0030072003c39c809f2a1e02e404181cd0272539a007c00500860072001c0050036000c1d6801c8007008c001801b001e00e439c809f01724f740e6813929ce147c049822c8047008c00d4003800600c605c809e800700e40de801b001e000c17881fa800700e400d800f0e723a2c04f84bb00064b54018936c803700e4151810b013e00f403a809f012a02e401782a3000a1bcc00d81cd27ba) (q (ReplayFast.packedGroup 1 0xe00080a1016a02a2000c007001a001419c8335067e1bcc000800300da003c004854b250a04bc09884f90b9611b424d809900320f54019801104be) (ReplayFast.packedGroup 0 0x1600140018001003d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36182 : (runProg 6 (evenMask 217) (s36182,get4 s36182 0) p36182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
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
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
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
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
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
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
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
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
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
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h46 h52 h64 h78 h79 h91 h95 h96 h102 h106 h109 h124 h128
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36182 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3606,Z7230,(R u1 Z4 1)⟩,⟨Z888,(R Z4757 u78 78),Z888,Z888⟩,⟨(R u106 Z1746 106),(R Z5459 u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u52 Z2668 52),Z6302,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u68 Z173 68),Z3837,(R Z7455 u95 95),(R u68 Z173 68)⟩,⟨Z1076,(R (R Z4873 u78 78) u124 124),Z1076,Z1076⟩,⟨Z1982,Z5583,Z1982,Z1982⟩,⟨(R u117 Z2833 117),Z6545,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4043 u78 78),(R Z7738 u95 95),(R u1 Z389 1)⟩,⟨(R u96 Z1223 96),(R Z5167 u109 109),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R Z5832 u109 109) u124 124),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u57 Z3011 57),Z6801,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4410 u124 124),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1470,(R Z5300 u124 124),Z1470,Z1470⟩,⟨Z2409,Z6050,Z2409,Z2409⟩,⟨Z3384,(R Z7006 u95 95),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3683,Z7304,(R u65 Z24 65)⟩,⟨Z935,(R Z4782 u78 78),Z935,Z935⟩,⟨Z1799,(R Z5488 u91 91),Z1799,Z1799⟩,⟨(R u53 Z2729 53),Z6337,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z225,Z3879,Z7512,Z225⟩,⟨Z1120,(R Z4889 u78 78),Z1120,Z1120⟩,⟨Z2018,(R Z5730 u109 109),Z2018,Z2018⟩,⟨(R u128 Z2899 128),Z6630,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z461,Z4182,Z461,Z461⟩,⟨Z1299,(R Z5190 u124 124),Z1299,Z1299⟩,⟨Z2221,(R Z5850 u124 124),Z2221,Z2221⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6843,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u46 Z665 46),(R Z4612 u124 124),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1509,(R Z5332 u109 109),Z1509,Z1509⟩,⟨(R u46 Z2455 46),Z6118,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3430,Z7071,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3737,(R Z7367 u95 95),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z976 4),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1833 4),(R Z5505 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2749 117),Z6410,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z306 u15 15),(R Z3987 u78 78),(R Z7588 u95 95),(R Z306 u15 15)⟩,⟨Z1152,Z5059,Z1152,Z1152⟩,⟨(R Z2056 u38 38),(R Z5794 u109 109),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u121 Z2931 121),Z6723,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z520 79),Z4251,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1335,Z5228,Z1335,Z1335⟩,⟨Z2248,(R Z5869 u124 124),Z2248,Z2248⟩,⟨(R u128 Z3245 128),Z6914,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u79 Z746 79),Z4667,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1564,(R Z5392 u109 109),Z1564,Z1564⟩,⟨(R u128 Z2490 128),Z6182,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3496,(R Z7109 u95 95),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3793,(R Z7425 u95 95),(R u4 Z156 4)⟩,⟨Z1023,(R Z4824 u78 78),Z1023,Z1023⟩,⟨(R u117 Z1909 117),(R (R Z5563 u109 109) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6474,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4024 u78 78),Z7649,(R u4 Z347 4)⟩,⟨Z1195,(R Z5100 u91 91),Z1195,Z1195⟩,⟨(R u57 Z2100 57),Z5816,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2950 57),Z6769,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4346 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1397,Z5281,Z1397,Z1397⟩,⟨Z2308,Z5982,Z2308,Z2308⟩,⟨Z3331,Z6956,Z3331,Z3331⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4697 u124 124),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5410,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2585,Z6246,Z2585,Z2585⟩,⟨Z3564,Z7160,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3632,Z7242,(R u1 Z9 1)⟩,⟨Z897,(R Z4763 u78 78),Z897,Z897⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5474 u91 91),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u52 Z2675 52),Z6308,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u1 Z180 1),Z3858,Z7462,(R u1 Z180 1)⟩,⟨Z1093,(R (R Z4877 u78 78) u109 109),Z1093,Z1093⟩,⟨Z1998,(R Z5717 u109 109),Z1998,Z1998⟩,⟨(R u117 Z2844 117),Z6557,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4048 u78 78),(R Z7771 u95 95),(R u65 Z415 65)⟩,⟨Z1231,Z5172,Z1231,Z1231⟩,⟨Z2189,(R (R Z5836 u109 109) u124 124),Z2189,Z2189⟩,⟨(R u57 Z3015 57),Z6815,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z653,Z4420,Z653,Z653⟩,⟨Z1479,(R Z5304 u124 124),Z1479,Z1479⟩,⟨Z2418,Z6062,Z2418,Z2418⟩,⟨Z3390,Z7017,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,Z7329,(R u65 Z29 65)⟩,⟨Z942,(R Z4790 u78 78),Z942,Z942⟩,⟨Z1808,(R Z5492 u91 91),Z1808,Z1808⟩,⟨(R u53 Z2736 53),Z6358,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z251 u38 38),Z3883,(R Z7522 u95 95),(R Z251 u38 38)⟩,⟨Z1125,(R Z4893 u78 78),Z1125,Z1125⟩,⟨Z2024,Z5736,Z2024,Z2024⟩,⟨(R Z2908 u116 116),Z6662,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4194 u91 91),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1310,Z5204,Z1310,Z1310⟩,⟨Z2225,Z5855,Z2225,Z2225⟩,⟨(R Z3180 u64 64),Z6858,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z669,(R (R Z4637 u109 109) u124 124),Z669,Z669⟩,⟨Z1519,Z5339,Z1519,Z1519⟩,⟨Z2461,Z6130,Z2461,Z2461⟩,⟨Z3446,Z7076,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3745,Z7400,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z4809 u78 78) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u52 (R u4 Z1838 4) 52),(R Z5534 u109 109),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨Z2753,Z6426,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z321 79),(R Z3993 u78 78),Z7618,(R u79 Z321 79)⟩,⟨Z1161,Z5074,Z1161,Z1161⟩,⟨Z2062,Z5802,Z2062,Z2062⟩,⟨(R u121 Z2935 121),Z6732,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4286,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1339,Z5233,Z1339,Z1339⟩,⟨(R Z2268 u42 42),Z5903,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u128 (R u96 Z3299 96) 128),Z6929,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4676,(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5396 u109 109),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u128 Z2500 128),Z6194,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3503,(R Z7119 u95 95),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3799,Z7429,(R u68 Z161 68)⟩,⟨(R u53 Z1041 53),(R Z4852 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u102 Z1957 102),Z5567,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u117 (R u102 Z2789 102) 117),(R Z6498 u95 95),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4028 u78 78),Z7673,(R u68 Z361 68)⟩,⟨(R Z1207 u32 32),Z5108,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5820 u109 109) u124 124),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2977 121),Z6781,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4366 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1410,(R Z5286 u109 109),Z1410,Z1410⟩,⟨(R u46 Z2351 46),Z5990,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3351,Z6972,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z814 1),Z4706,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z5414,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2610 u116 116),Z6253,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3577,Z7190,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3639,Z7254,(R u1 Z13 1)⟩,⟨Z911,(R Z4767 u78 78),Z911,Z911⟩,⟨Z1773,(R Z5479 u91 91),Z1773,Z1773⟩,⟨(R u52 Z2683 52),(R Z6314 u95 95),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u65 Z206 65),Z3863,Z7474,(R u65 Z206 65)⟩,⟨Z1101,(R (R Z4881 u78 78) u109 109),Z1101,Z1101⟩,⟨Z2008,Z5721,Z2008,Z2008⟩,⟨(R u117 Z2848 117),(R Z6578 u95 95),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4134,Z7797,(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R Z5180 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,Z5841,Z2198,Z2198⟩,⟨(R (R Z3050 u91 91) u124 124),Z6821,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z657,Z4526,Z657,Z657⟩,⟨(R Z1497 u95 95),Z5309,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u79 Z2436 79),Z6078,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3417,Z7042,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3725,Z7343,(R u65 Z33 65)⟩,⟨Z956,(R Z4794 u78 78),Z956,Z956⟩,⟨Z1816,(R (R Z5496 u91 91) u124 124),Z1816,Z1816⟩,⟨(R u117 Z2740 117),Z6370,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u102 Z264 102),Z3930,(R Z7534 u95 95),(R u102 Z264 102)⟩,⟨Z1129,(R Z4897 u78 78),Z1129,Z1129⟩,⟨Z2028,Z5749,Z2028,Z2028⟩,⟨(R u57 Z2920 57),Z6713,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u106 Z482 106),Z4230,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1317,(R (R Z5214 u91 91) u109 109),Z1317,Z1317⟩,⟨Z2235,(R Z5860 u124 124),Z2235,Z2235⟩,⟨Z3211,Z6888,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z732 79),(R Z4642 u109 109),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u96 Z1530 96),(R Z5382 u109 109),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u46 Z2469 46),Z6146,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3472,Z7084,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3758,Z7408,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u52 (R u4 Z990 4) 52),(R Z4815 u78 78),(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨(R u68 Z1857 68),Z5552,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2758 53),Z6450,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z330,(R Z4016 u78 78),Z7635,Z330⟩,⟨(R Z1177 u95 95),Z5084,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u102 Z2070 102),Z5807,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u121 Z2939 121),Z6738,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4298,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1349,Z5262,Z1349,Z1349⟩,⟨Z2275,Z5962,Z2275,Z2275⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z6937 u95 95),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨Z758,(R Z4682 u124 124),Z758,Z758⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5402,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6210,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3534,Z7131,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3806,Z7437,(R u68 Z165 68)⟩,⟨(R u117 Z1058 117),(R (R Z4856 u78 78) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u102 Z1969 102),Z5571,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u53 Z2809 53),Z6514,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4035 u78 78),Z7691,(R u68 Z371 68)⟩,⟨Z1211,Z5113,Z1211,Z1211⟩,⟨(R u106 Z2166 106),(R Z5824 u109 109),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2981 121),Z6786,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4390 u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1431 96),(R Z5290 u109 109),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6006,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3357,(R Z6983 u95 95),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z849 65),Z4718,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,(R (R Z5423 u91 91) u109 109),Z1712,Z1712⟩,⟨Z2639,Z6264,Z2639,Z2639⟩,⟨Z3585,Z7196,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3645,Z7296,(R u1 Z17 1)⟩,⟨Z916,(R Z4777 u78 78),Z916,Z916⟩,⟨Z1789,(R (R Z5484 u91 91) u109 109),Z1789,Z1789⟩,⟨(R u53 Z2721 53),Z6322,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3874,Z7502,(R u65 Z213 65)⟩,⟨Z1113,(R Z4885 u78 78),Z1113,Z1113⟩,⟨Z2012,(R Z5725 u109 109),Z2012,Z2012⟩,⟨(R Z2883 u64 64),Z6602,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4166,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),Z5185,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2214,Z5846,Z2214,Z2214⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6831,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u46 Z661 46),Z4548,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1505,(R Z5313 u91 91),Z1505,Z1505⟩,⟨(R u79 Z2446 79),Z6106,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3424,Z7058,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3730,Z7356,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z968 u91 91),(R Z4798 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1825 4),(R (R Z5500 u91 91) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2744 117),Z6390,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z291,(R Z3980 u78 78),Z7575,Z291⟩,⟨Z1137,(R (R Z4901 u78 78) u124 124),Z1137,Z1137⟩,⟨(R Z2051 u38 38),(R Z5789 u109 109),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u57 Z2927 57),Z6719,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4242 u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1326,(R Z5218 u91 91),Z1326,Z1326⟩,⟨Z2239,Z5865,Z2239,Z2239⟩,⟨(R Z3235 u64 64),Z6894,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u79 Z738 79),Z4652,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u96 Z1539 96),Z5388,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u128 Z2486 128),Z6172,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3489,Z7097,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3786,Z7417,(R u4 Z152 4)⟩,⟨(R u68 Z1008 68),(R Z4820 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1885 53),(R Z5559 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2781 117),(R Z6458 u95 95),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4020 u78 78) u109 109),Z7644,(R u4 Z340 4)⟩,⟨(R Z1181 u95 95),(R (R Z5094 u91 91) u109 109),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2076,Z5812,Z2076,Z2076⟩,⟨(R u121 Z2944 121),Z6749,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4310,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1365,Z5266,Z1365,Z1365⟩,⟨(R u46 Z2297 46),Z5970,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3321,Z6941,Z3321,Z3321⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4690,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u96 Z1649 96),Z5406,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6236,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3546,(R Z7139 u95 95),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3829,Z7447,(R u68 Z169 68)⟩,⟨(R u117 Z1065 117),(R Z4869 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5575,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u53 Z2819 53),Z6537,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4039 u78 78) u124 124),Z7720,(R u68 Z378 68)⟩,⟨(R u96 Z1217 96),Z5161,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2178 106),(R Z5828 u109 109),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z3001 57),Z6794,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z609,Z4398,Z609,Z609⟩,⟨Z1450,Z5296,Z1450,Z1450⟩,⟨Z2403,Z6034,Z2403,Z2403⟩,⟨Z3375,Z6995,Z3375,Z3375⟩⟩,⟨⟨Z864,Z4732,Z864,Z864⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z5429 u91 91),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R Z2661 u116 116),Z6282,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3593,Z7220,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3611,Z7231,(R u1 Z5 1)⟩,⟨Z889,(R (R Z4760 u78 78) u109 109),Z889,Z889⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5462 u91 91),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u52 Z2669 52),Z6304,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u68 Z174 68),Z3839,(R Z7456 u95 95),(R u68 Z174 68)⟩,⟨Z1087,(R Z4874 u78 78),Z1087,Z1087⟩,⟨Z1984,(R Z5584 u124 124),Z1984,Z1984⟩,⟨(R u117 Z2835 117),Z6546,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4044 u78 78),Z7754,(R u1 Z392 1)⟩,⟨Z1224,(R Z5168 u109 109),Z1224,Z1224⟩,⟨(R u106 Z2186 106),(R Z5833 u109 109),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z3012 57),Z6803,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4412 u124 124),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1471,Z5301,Z1471,Z1471⟩,⟨Z2412,Z6054,Z2412,Z2412⟩,⟨Z3385,Z7009,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3684,Z7317,(R u65 Z25 65)⟩,⟨Z938,(R Z4783 u78 78),Z938,Z938⟩,⟨Z1802,(R Z5489 u91 91),Z1802,Z1802⟩,⟨(R u53 Z2731 53),Z6338,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z228,Z3880,(R Z7513 u95 95),Z228⟩,⟨Z1122,(R Z4890 u78 78),Z1122,Z1122⟩,⟨Z2021,(R Z5731 u109 109),Z2021,Z2021⟩,⟨(R u128 Z2900 128),Z6634,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R Z462 u42 42),Z4186,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1300,(R Z5191 u124 124),Z1300,Z1300⟩,⟨Z2222,(R Z5851 u124 124),Z2222,Z2222⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6845,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z666,(R Z4622 u109 109),Z666,Z666⟩,⟨Z1510,Z5333,Z1510,Z1510⟩,⟨(R u46 Z2456 46),Z6122,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3441,Z7072,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3738,Z7385,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z4806 u78 78) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u52 (R u4 Z1834 4) 52),(R (R Z5506 u91 91) u124 124),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u117 Z2750 117),(R Z6414 u95 95),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z307 u15 15),(R Z3988 u78 78),Z7594,(R Z307 u15 15)⟩,⟨Z1153,(R Z5065 u109 109),Z1153,Z1153⟩,⟨(R u102 Z2058 102),(R Z5795 u109 109),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u121 Z2932 121),Z6726,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z523,Z4252,Z523,Z523⟩,⟨Z1336,Z5229,Z1336,Z1336⟩,⟨(R Z2264 u42 42),(R Z5870 u124 124),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3263 u95 95),Z6919,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u79 Z749 79),Z4668,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1566,(R Z5393 u109 109),Z1566,Z1566⟩,⟨(R u128 Z2497 128),Z6186,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3498,Z7111,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3794,Z7426,(R u4 Z157 4)⟩,⟨(R u53 Z1027 53),(R Z4825 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1913 117),(R Z5564 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2786 117),Z6482,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4025 u78 78),(R Z7654 u95 95),(R u4 Z351 4)⟩,⟨(R Z1203 u32 32),(R Z5101 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2102 57),(R Z5817 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2951 57),(R Z6770 u95 95),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4354 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1398,(R Z5282 u124 124),Z1398,Z1398⟩,⟨Z2310,Z5984,Z2310,Z2310⟩,⟨Z3337,Z6961,Z3337,Z3337⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4698 u124 124),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1659,Z5411,Z1659,Z1659⟩,⟨(R Z2607 u116 116),Z6248,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3566,Z7164,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3633,(R Z7248 u95 95),(R u1 Z10 1)⟩,⟨Z899,(R Z4764 u78 78),Z899,Z899⟩,⟨Z1765,(R Z5476 u91 91),Z1765,Z1765⟩,⟨(R u52 Z2677 52),Z6309,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u1 Z186 1),Z3859,Z7463,(R u1 Z186 1)⟩,⟨Z1098,(R (R Z4878 u78 78) u109 109),Z1098,Z1098⟩,⟨Z2001,Z5718,Z2001,Z2001⟩,⟨(R u117 Z2845 117),Z6558,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4122,(R Z7782 u95 95),(R u65 Z418 65)⟩,⟨Z1235,(R Z5175 u124 124),Z1235,Z1235⟩,⟨Z2193,(R Z5837 u109 109),Z2193,Z2193⟩,⟨(R u121 Z3036 121),Z6818,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z654,Z4520,Z654,Z654⟩,⟨Z1481,Z5305,Z1481,Z1481⟩,⟨(R Z2423 u15 15),(R Z6066 u95 95),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3412,Z7022,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3692,Z7333,(R u65 Z30 65)⟩,⟨Z944,(R (R Z4791 u78 78) u109 109),Z944,Z944⟩,⟨Z1813,(R Z5493 u91 91),Z1813,Z1813⟩,⟨(R u117 Z2737 117),Z6361,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z253 u38 38),Z3884,Z7525,(R Z253 u38 38)⟩,⟨Z1126,(R Z4894 u78 78),Z1126,Z1126⟩,⟨Z2025,Z5737,Z2025,Z2025⟩,⟨(R u57 Z2914 57),Z6664,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z469,Z4198,Z469,Z469⟩,⟨Z1311,Z5206,Z1311,Z1311⟩,⟨Z2228,Z5856,Z2228,Z2228⟩,⟨(R u128 Z3197 128),Z6869,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4638 u109 109) u124 124),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1520,(R Z5365 u109 109),Z1520,Z1520⟩,⟨Z2463,(R Z6134 u95 95),Z2463,Z2463⟩,⟨Z3469,Z7077,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3749,Z7401,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u52 (R u4 Z986 4) 52),(R (R (R Z4810 u78 78) u91 91) u124 124),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R u68 Z1848 68),Z5540,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2754 53),Z6430,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u79 Z322 79),(R Z3994 u78 78),Z7624,(R u79 Z322 79)⟩,⟨Z1167,Z5079,Z1167,Z1167⟩,⟨Z2065,Z5803,Z2065,Z2065⟩,⟨(R u121 Z2936 121),Z6733,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z546,Z4290,Z546,Z546⟩,⟨Z1340,Z5234,Z1340,Z1340⟩,⟨(R u106 Z2269 106),Z5914,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u128 (R u96 Z3300 96) 128),Z6932,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4678,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R (R Z1578 u15 15) u32 32),Z5398,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R Z2502 u110 110),(R Z6198 u95 95),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3505,Z7122,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3800,Z7431,(R u68 Z162 68)⟩,⟨(R u53 Z1043 53),(R Z4853 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u102 Z1962 102),Z5568,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2806,Z6502,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z365 68),(R Z4031 u78 78),Z7675,(R u68 Z365 68)⟩,⟨(R Z1208 u32 32),Z5109,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2123 121),(R Z5821 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6782,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4368 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1415 u32 32),(R Z5287 u109 109),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u46 Z2352 46),(R Z5994 u95 95),(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨Z3352,Z6976,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z840 65),Z4708,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),(R Z5415 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,Z6254,Z2611,Z2611⟩,⟨Z3579,Z7191,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3641,(R Z7259 u95 95),(R u1 Z14 1)⟩,⟨Z913,(R (R Z4769 u78 78) u91 91),Z913,Z913⟩,⟨Z1782,(R (R Z5481 u91 91) u109 109),Z1782,Z1782⟩,⟨(R u52 Z2684 52),(R Z6316 u95 95),(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u65 Z207 65),Z3866,Z7476,(R u65 Z207 65)⟩,⟨Z1105,(R (R Z4882 u78 78) u109 109),Z1105,Z1105⟩,⟨Z2009,(R Z5722 u124 124),Z2009,Z2009⟩,⟨Z2857,(R Z6582 u95 95),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z427 65),(R Z4158 u109 109),Z7800,(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),Z5181,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,Z5842,Z2207,Z2207⟩,⟨(R u52 Z3067 52),Z6823,(R u52 Z3067 52),(R u52 Z3067 52)⟩⟩,⟨⟨Z658,Z4528,Z658,Z658⟩,⟨Z1498,(R Z5310 u124 124),Z1498,Z1498⟩,⟨(R u79 Z2437 79),Z6082,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3418,Z7043,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,(R Z7344 u95 95),(R u65 Z34 65)⟩,⟨(R Z964 u91 91),(R Z4795 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1817,(R Z5497 u91 91),Z1817,Z1817⟩,⟨(R u117 Z2741 117),Z6374,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u102 Z270 102),Z3950,(R Z7536 u95 95),(R u102 Z270 102)⟩,⟨Z1131,(R (R Z4898 u78 78) u124 124),Z1131,Z1131⟩,⟨Z2029,(R Z5750 u124 124),Z2029,Z2029⟩,⟨(R u57 Z2921 57),Z6716,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4234,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1319,(R Z5215 u91 91),Z1319,Z1319⟩,⟨Z2236,(R Z5861 u124 124),Z2236,Z2236⟩,⟨(R Z3232 u64 64),Z6891,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4644 u109 109),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1533,Z5383,Z1533,Z1533⟩,⟨Z2472,Z6150,Z2472,Z2472⟩,⟨Z3473,(R Z7086 u95 95),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3762,Z7411,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z999 68),(R Z4817 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1859 68),Z5555,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2760 53),Z6453,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z334,(R (R Z4017 u78 78) u109 109),Z7637,Z334⟩,⟨Z1178,Z5086,Z1178,Z1178⟩,⟨(R u102 Z2071 102),(R Z5808 u124 124),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z2941 121),(R Z6739 u95 95),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4302 u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1358,Z5263,Z1358,Z1358⟩,⟨(R u106 Z2279 106),Z5966,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u128 (R Z3311 u124 124) 128),Z6938,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨Z771,(R Z4683 u124 124),Z771,Z771⟩,⟨(R u96 Z1646 96),Z5403,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6214,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3540,Z7132,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3823,Z7439,(R u68 Z166 68)⟩,⟨(R u117 Z1059 117),(R Z4857 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5572,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u53 Z2810 53),Z6522,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4036 u78 78),Z7692,(R u68 Z372 68)⟩,⟨Z1212,Z5114,Z1212,Z1212⟩,⟨(R u106 Z2171 106),(R (R Z5825 u109 109) u124 124),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6787,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4392 u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1432 96),(R Z5291 u109 109),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u46 (R (R Z2374 u38 38) u42 42) 46),Z6010,(R u46 (R (R Z2374 u38 38) u42 42) 46),(R u46 (R (R Z2374 u38 38) u42 42) 46)⟩,⟨Z3359,Z6985,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z851 65),(R Z4722 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5424 u91 91),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2658,Z6266,Z2658,Z2658⟩,⟨Z3586,Z7197,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,Z7297,(R u1 Z18 1)⟩,⟨Z917,(R Z4778 u78 78),Z917,Z917⟩,⟨Z1790,(R (R (R Z5485 u91 91) u109 109) u124 124),Z1790,Z1790⟩,⟨(R u53 Z2725 53),Z6326,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3875,Z7506,(R u65 Z214 65)⟩,⟨Z1114,(R (R Z4886 u78 78) u124 124),Z1114,Z1114⟩,⟨Z2013,(R Z5726 u109 109),Z2013,Z2013⟩,⟨(R u128 Z2893 128),Z6606,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z436,Z4174,Z436,Z436⟩,⟨(R u121 Z1280 121),Z5186,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2216,(R Z5847 u124 124),Z2216,Z2216⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6836,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u46 Z662 46),(R Z4592 u109 109),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨Z1506,(R (R Z5319 u91 91) u109 109),Z1506,Z1506⟩,⟨(R u79 Z2447 79),Z6109,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3425,Z7065,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3732,Z7357,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z969 u91 91),(R (R Z4799 u78 78) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1827 4),(R Z5501 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2745 117),Z6402,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z302 u15 15),(R Z3982 u78 78),Z7578,(R Z302 u15 15)⟩,⟨Z1138,(R (R Z4902 u78 78) u124 124),Z1138,Z1138⟩,⟨(R Z2052 u38 38),(R Z5790 u109 109),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z2928 57),Z6720,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z517,Z4246,Z517,Z517⟩,⟨Z1328,(R (R Z5219 u91 91) u124 124),Z1328,Z1328⟩,⟨Z2240,(R Z5866 u124 124),Z2240,Z2240⟩,⟨Z3237,Z6898,Z3237,Z3237⟩⟩,⟨⟨(R u79 Z740 79),Z4656,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u96 Z1541 96),Z5389,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2487,Z6174,Z2487,Z2487⟩,⟨Z3491,(R Z7098 u95 95),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3787,Z7418,(R u4 Z153 4)⟩,⟨(R u68 Z1010 68),(R Z4821 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z5560 u109 109),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z6462,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4021 u78 78),Z7645,(R u4 Z341 4)⟩,⟨Z1182,(R Z5095 u91 91),Z1182,Z1182⟩,⟨Z2081,Z5813,Z2081,Z2081⟩,⟨(R u121 Z2945 121),Z6761,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4326 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1367,Z5267,Z1367,Z1367⟩,⟨(R u46 Z2299 46),Z5972,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3323,Z6943,Z3323,Z3323⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4692,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5407,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6238,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3547,(R Z7142 u95 95),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3830,Z7448,(R u68 Z170 68)⟩,⟨(R u117 Z1067 117),(R Z4870 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5576,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u53 Z2820 53),Z6538,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4040 u78 78) u124 124),(R Z7733 u95 95),(R u68 Z379 68)⟩,⟨(R u96 Z1219 96),Z5163,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 Z2182 106),(R (R Z5829 u109 109) u124 124),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z3002 57),Z6795,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z618,Z4400,Z618,Z618⟩,⟨Z1455,Z5297,Z1455,Z1455⟩,⟨Z2404,Z6038,Z2404,Z2404⟩,⟨Z3376,Z6996,Z3376,Z3376⟩⟩,⟨⟨Z882,(R Z4752 u78 78),Z882,Z882⟩,⟨(R u102 Z1739 102),(R Z5455 u91 91),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2662 u116 116),Z6293,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3594,Z7221,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3613,Z7235,(R u1 Z7 1)⟩,⟨Z892,(R Z4761 u78 78),Z892,Z892⟩,⟨(R u102 Z1750 102),(R Z5463 u91 91),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u52 Z2671 52),Z6305,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z175,Z3841,(R Z7458 u95 95),Z175⟩,⟨Z1088,(R Z4875 u78 78),Z1088,Z1088⟩,⟨Z1986,(R Z5585 u124 124),Z1986,Z1986⟩,⟨(R u117 Z2836 117),Z6549,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4045 u78 78),Z7756,(R u1 Z398 1)⟩,⟨(R u96 Z1226 96),(R (R Z5169 u109 109) u124 124),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z5834 u109 109),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u57 Z3013 57),(R Z6809 u95 95),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4414,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1472,Z5302,Z1472,Z1472⟩,⟨Z2413,Z6058,Z2413,Z2413⟩,⟨Z3386,Z7010,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3686,Z7320,(R u65 Z27 65)⟩,⟨Z940,(R (R Z4784 u78 78) u91 91),Z940,Z940⟩,⟨Z1803,(R Z5490 u91 91),Z1803,Z1803⟩,⟨(R u53 Z2732 53),Z6340,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z249,Z3881,Z7514,Z249⟩,⟨Z1123,(R (R Z4891 u78 78) u124 124),Z1123,Z1123⟩,⟨Z2022,Z5733,Z2022,Z2022⟩,⟨Z2901,Z6642,Z2901,Z2901⟩⟩,⟨⟨(R Z464 u42 42),Z4190,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1302,Z5192,Z1302,Z1302⟩,⟨Z2223,Z5852,Z2223,Z2223⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6851 u95 95),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4624 u109 109),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1517,Z5336,Z1517,Z1517⟩,⟨(R u46 Z2458 46),Z6126,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3443,(R Z7073 u95 95),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z88,Z3739,Z7389,Z88⟩,⟨(R u52 (R u4 Z980 4) 52),(R (R Z4807 u78 78) u91 91),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R u4 Z1836 4),(R (R Z5507 u91 91) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2751 117),Z6418,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u79 Z315 79),(R (R Z3989 u78 78) u91 91),(R Z7600 u95 95),(R u79 Z315 79)⟩,⟨Z1155,Z5069,Z1155,Z1155⟩,⟨(R u102 Z2059 102),Z5800,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u121 Z2933 121),Z6728,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z526 79),Z4272,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1337,Z5231,Z1337,Z1337⟩,⟨(R Z2266 u42 42),Z5871,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u128 Z3293 128),Z6920,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4670,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨Z1568,(R (R Z5394 u109 109) u124 124),Z1568,Z1568⟩,⟨Z2498,Z6190,Z2498,Z2498⟩,⟨Z3500,Z7112,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3795,Z7427,(R u4 Z158 4)⟩,⟨(R u53 Z1032 53),(R Z4850 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u102 Z1951 102),(R Z5565 u109 109),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u117 (R u102 Z2787 102) 117),Z6493,(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4026 u78 78),(R Z7657 u95 95),(R u4 Z352 4)⟩,⟨(R Z1204 u32 32),Z5104,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5818 u109 109),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2953 57),Z6774,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4358 u91 91) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1403,Z5283,Z1403,Z1403⟩,⟨Z2313,Z5986,Z2313,Z2313⟩,⟨Z3339,Z6966,Z3339,Z3339⟩⟩,⟨⟨(R u79 Z793 79),Z4702,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u1 Z1663 1),(R Z5412 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2608 u116 116),Z6250,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3574,Z7178,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3635,Z7251,(R u1 Z11 1)⟩,⟨Z901,(R (R Z4765 u78 78) u124 124),Z901,Z901⟩,⟨Z1770,(R Z5477 u91 91),Z1770,Z1770⟩,⟨(R u52 Z2680 52),Z6310,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u1 Z193 1),Z3860,Z7468,(R u1 Z193 1)⟩,⟨Z1099,(R (R Z4879 u78 78) u109 109),Z1099,Z1099⟩,⟨Z2004,Z5719,Z2004,Z2004⟩,⟨(R u117 Z2846 117),(R Z6570 u95 95),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4128,(R Z7784 u95 95),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),Z5176,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2194,Z5838,Z2194,Z2194⟩,⟨(R u121 Z3037 121),Z6819,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z655,(R Z4522 u109 109),Z655,Z655⟩,⟨(R Z1495 u95 95),Z5306,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2432,Z6070,Z2432,Z2432⟩,⟨Z3413,Z7028,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,(R Z7334 u95 95),(R u65 Z31 65)⟩,⟨Z947,(R Z4792 u78 78),Z947,Z947⟩,⟨Z1814,(R Z5494 u91 91),Z1814,Z1814⟩,⟨(R u117 Z2738 117),Z6362,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z254 u38 38),Z3885,Z7526,(R Z254 u38 38)⟩,⟨Z1127,(R (R Z4895 u78 78) u124 124),Z1127,Z1127⟩,⟨Z2026,Z5741,Z2026,Z2026⟩,⟨(R u57 Z2916 57),Z6678,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u106 Z470 106),Z4210,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1313,Z5207,Z1313,Z1313⟩,⟨Z2230,Z5858,Z2230,Z2230⟩,⟨(R u128 Z3199 128),Z6875,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u46 Z671 46),(R (R Z4639 u109 109) u124 124),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨(R u96 Z1527 96),Z5368,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u46 Z2465 46),Z6138,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3470,Z7079,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3756,(R Z7402 u95 95),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z4811 u78 78) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1851 68),Z5541,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2755 53),Z6438,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z323,(R Z3996 u78 78),Z7633,Z323⟩,⟨Z1174,(R Z5080 u109 109),Z1174,Z1174⟩,⟨(R u102 Z2067 102),(R Z5804 u124 124),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u121 Z2937 121),Z6736,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4292,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1346,(R Z5260 u109 109),Z1346,Z1346⟩,⟨(R u106 Z2270 106),Z5954,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u128 (R u96 Z3305 96) 128),Z6933,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z4679,(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R u96 Z1643 96),Z5399,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6202,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3530,Z7123,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3801,Z7434,(R u68 Z163 68)⟩,⟨(R u117 Z1053 117),(R Z4854 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u102 Z1963 102),(R Z5569 u124 124),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u53 Z2807 53),Z6506,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4032 u78 78),Z7679,(R u68 Z366 68)⟩,⟨Z1209,Z5111,Z1209,Z1209⟩,⟨(R u121 Z2125 121),(R Z5822 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2979 121),Z6783,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4380,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1419 u32 32),(R Z5288 u109 109),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u46 Z2358 46),Z5998,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨Z3353,Z6977,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z843 65),Z4713,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),(R Z5416 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R Z6258 u95 95),Z2613,Z2613⟩,⟨Z3581,(R Z7193 u95 95),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3642,(R Z7262 u95 95),(R u1 Z15 1)⟩,⟨Z914,(R Z4770 u78 78),Z914,Z914⟩,⟨Z1787,(R (R Z5482 u91 91) u109 109),Z1787,Z1787⟩,⟨(R u52 Z2689 52),Z6317,(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨(R u65 Z208 65),Z3868,Z7480,(R u65 Z208 65)⟩,⟨Z1108,(R Z4883 u78 78),Z1108,Z1108⟩,⟨Z2010,Z5723,Z2010,Z2010⟩,⟨Z2859,(R Z6589 u95 95),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z428 65),(R Z4160 u109 109),Z7805,(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),Z5182,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2210,Z5843,Z2210,Z2210⟩,⟨(R u52 Z3072 52),Z6824,(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨(R u46 Z659 46),Z4530,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1499 u95 95),(R Z5311 u124 124),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2444,Z6090,Z2444,Z2444⟩,⟨Z3420,Z7053,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3727,Z7350,(R u4 (R u1 Z36 1) 4)⟩,⟨Z966,(R (R Z4796 u78 78) u124 124),Z966,Z966⟩,⟨Z1818,(R Z5498 u91 91),Z1818,Z1818⟩,⟨(R u117 Z2742 117),Z6378,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3954,Z7567,(R Z275 u78 78)⟩,⟨Z1134,(R Z4899 u78 78),Z1134,Z1134⟩,⟨Z2030,(R Z5751 u124 124),Z2030,Z2030⟩,⟨(R u57 Z2922 57),Z6717,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z493,Z4236,Z493,Z493⟩,⟨Z1320,(R Z5216 u91 91),Z1320,Z1320⟩,⟨Z2237,Z5862,Z2237,Z2237⟩,⟨(R Z3233 u64 64),(R Z6892 u95 95),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4646 u109 109),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1535,Z5386,Z1535,Z1535⟩,⟨(R Z2479 u64 64),Z6158,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3475,Z7087,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3775,Z7412,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z4818 u78 78) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1862 68),(R Z5556 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2762 53),Z6454,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4018 u78 78) u109 109),Z7640,(R u4 Z335 4)⟩,⟨(R Z1179 u95 95),Z5087,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u102 Z2072 102),Z5809,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z2942 121),Z6742,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4306,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1363,Z5264,Z1363,Z1363⟩,⟨(R u106 Z2281 106),Z5968,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3317,Z6939,Z3317,Z3317⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4686,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5404,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6222,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3543,Z7134,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3826,Z7441,(R u68 Z167 68)⟩,⟨(R u117 Z1062 117),(R Z4858 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5573,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u53 Z2817 53),(R Z6533 u95 95),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4037 u78 78) u124 124),Z7694,(R u68 Z373 68)⟩,⟨(R u96 Z1213 96),Z5146,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2176 106),(R Z5826 u109 109),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2999,Z6788,Z2999,Z2999⟩⟩,⟨⟨Z595,Z4394,Z595,Z595⟩,⟨(R (R Z1444 u91 91) u124 124),Z5293,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2401,Z6018,Z2401,Z2401⟩,⟨Z3372,Z6989,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z854 65),(R Z4726 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1736 u42 42),(R Z5427 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2659,Z6270,Z2659,Z2659⟩,⟨Z3589,Z7207,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R Z7298 u95 95),(R u65 Z21 65)⟩,⟨Z922,(R Z4780 u78 78),Z922,Z922⟩,⟨Z1791,(R (R Z5486 u91 91) u109 109),Z1791,Z1791⟩,⟨(R u53 Z2726 53),Z6328,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3876,Z7507,(R u65 Z218 65)⟩,⟨Z1116,(R Z4887 u78 78),Z1116,Z1116⟩,⟨Z2014,(R Z5728 u109 109),Z2014,Z2014⟩,⟨(R u128 Z2894 128),Z6610,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z440,Z4175,Z440,Z440⟩,⟨(R Z1282 u91 91),Z5188,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2217,Z5848,Z2217,Z2217⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6839 u95 95),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z663,Z4600,Z663,Z663⟩,⟨Z1507,(R Z5320 u91 91),Z1507,Z1507⟩,⟨(R Z2448 u109 109),Z6110,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3427,Z7068,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3733,Z7359,(R u68 (R u65 Z62 65) 68)⟩,⟨Z970,(R (R Z4802 u78 78) u91 91),Z970,Z970⟩,⟨(R u52 (R u4 Z1828 4) 52),(R Z5502 u91 91),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u117 Z2747 117),Z6406,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z3985 u78 78),(R Z7579 u95 95),(R Z303 u15 15)⟩,⟨Z1146,(R Z4903 u78 78),Z1146,Z1146⟩,⟨(R Z2053 u38 38),(R Z5792 u109 109),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u57 Z2929 57),Z6721,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4249,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1329,(R Z5220 u91 91),Z1329,Z1329⟩,⟨Z2241,(R Z5867 u124 124),Z2241,Z2241⟩,⟨(R u128 Z3242 128),Z6902,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u79 Z742 79),Z4665,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1544,(R Z5390 u109 109),Z1544,Z1544⟩,⟨(R u128 Z2488 128),Z6176,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3493,Z7107,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3789,Z7423,(R u4 Z154 4)⟩,⟨(R u68 Z1013 68),(R Z4822 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z5561 u109 109),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2783 117),Z6466,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4022 u78 78),Z7646,(R u4 Z345 4)⟩,⟨Z1185,(R Z5096 u91 91),Z1185,Z1185⟩,⟨Z2083,(R Z5814 u124 124),Z2083,Z2083⟩,⟨(R u57 Z2947 57),Z6764,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4338 u91 91) u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1394,(R Z5277 u109 109),Z1394,Z1394⟩,⟨(R u46 Z2302 46),Z5974,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3325,Z6949,Z3325,Z3325⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4694,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5408,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2560,Z6240,Z2560,Z2560⟩,⟨Z3548,Z7152,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3833,Z7450,(R u68 Z171 68)⟩,⟨(R u117 Z1069 117),(R Z4871 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R u102 Z1976 102) u110 110),Z5579,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u53 Z2821 53),Z6541,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z384,(R Z4041 u78 78),(R Z7735 u95 95),Z384⟩,⟨Z1221,(R Z5165 u109 109),Z1221,Z1221⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z5830 u109 109),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u57 Z3003 57),(R Z6797 u95 95),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z619,Z4406,Z619,Z619⟩,⟨Z1461,Z5298,Z1461,Z1461⟩,⟨Z2406,Z6042,Z2406,Z2406⟩,⟨Z3378,Z6998,Z3378,Z3378⟩⟩,⟨⟨Z885,(R (R Z4753 u78 78) u91 91),Z885,Z885⟩,⟨(R u106 (R u102 Z1743 102) 106),(R (R Z5456 u91 91) u109 109),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2665,Z6294,Z2665,Z2665⟩,⟨Z3595,Z7228,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,Z7238,(R u1 Z8 1)⟩,⟨Z895,(R Z4762 u78 78),Z895,Z895⟩,⟨(R u106 Z1752 106),(R (R Z5473 u91 91) u109 109),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u52 Z2672 52),Z6306,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u1 Z176 1),Z3854,Z7461,(R u1 Z176 1)⟩,⟨Z1090,(R (R Z4876 u78 78) u109 109),Z1090,Z1090⟩,⟨Z1995,Z5586,Z1995,Z1995⟩,⟨(R u117 Z2843 117),Z6550,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4046 u78 78),Z7760,(R u1 Z405 1)⟩,⟨(R u96 Z1228 96),(R Z5170 u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R u106 Z2188 106) u110 110),(R (R Z5835 u109 109) u124 124),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u57 Z3014 57),Z6813,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4418,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1473,Z5303,Z1473,Z1473⟩,⟨Z2415,Z6061,Z2415,Z2415⟩,⟨Z3388,Z7013,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3689,(R Z7323 u95 95),(R u65 Z28 65)⟩,⟨Z941,(R Z4785 u78 78),Z941,Z941⟩,⟨Z1805,(R (R Z5491 u91 91) u124 124),Z1805,Z1805⟩,⟨(R u53 Z2735 53),Z6350,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z250 u38 38),Z3882,Z7516,(R Z250 u38 38)⟩,⟨Z1124,(R Z4892 u78 78),Z1124,Z1124⟩,⟨Z2023,Z5734,Z2023,Z2023⟩,⟨(R u128 Z2905 128),Z6654,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R Z465 u42 42),Z4192,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1305,(R Z5200 u109 109),Z1305,Z1305⟩,⟨Z2224,(R Z5854 u124 124),Z2224,Z2224⟩,⟨Z3158,(R Z6853 u95 95),Z3158,Z3158⟩⟩,⟨⟨(R u46 Z668 46),(R Z4632 u109 109),(R u46 Z668 46),(R u46 Z668 46)⟩,⟨Z1518,Z5338,Z1518,Z1518⟩,⟨Z2459,Z6129,Z2459,Z2459⟩,⟨Z3445,Z7075,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3741,Z7399,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z4808 u78 78) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u52 (R u4 Z1837 4) 52),(R Z5508 u91 91),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u117 Z2752 117),Z6422,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u79 Z316 79),(R (R Z3992 u78 78) u91 91),(R Z7602 u95 95),(R u79 Z316 79)⟩,⟨Z1158,Z5072,Z1158,Z1158⟩,⟨(R u102 Z2060 102),Z5801,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u121 Z2934 121),Z6731,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4282 u109 109),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1338,(R Z5232 u124 124),Z1338,Z1338⟩,⟨Z2267,(R Z5872 u124 124),Z2267,Z2267⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z6923 u95 95),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u79 Z753 79),Z4674,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1571,(R Z5395 u109 109),Z1571,Z1571⟩,⟨(R u128 Z2499 128),Z6193,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3501,Z7115,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3797,Z7428,(R u68 Z160 68)⟩,⟨(R u53 Z1038 53),(R (R Z4851 u78 78) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u102 Z1954 102),Z5566,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u117 Z2788 117),Z6494,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4027 u78 78),Z7664,(R u4 Z353 4)⟩,⟨(R Z1206 u32 32),(R Z5107 u109 109),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5819 u109 109),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2955 57),Z6776,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4362 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1404,(R Z5285 u109 109),Z1404,Z1404⟩,⟨Z2321,Z5989,Z2321,Z2321⟩,⟨Z3341,Z6968,Z3341,Z3341⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4704,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u1 Z1677 1),Z5413,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2609 u116 116),Z6252,(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3575,Z7189,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3637,Z7252,(R u1 Z12 1)⟩,⟨Z908,(R Z4766 u78 78),Z908,Z908⟩,⟨Z1771,(R (R Z5478 u91 91) u124 124),Z1771,Z1771⟩,⟨(R u52 Z2681 52),(R Z6313 u95 95),(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u65 Z202 65),Z3861,Z7471,(R u65 Z202 65)⟩,⟨Z1100,(R (R (R Z4880 u78 78) u109 109) u124 124),Z1100,Z1100⟩,⟨Z2007,Z5720,Z2007,Z2007⟩,⟨(R u117 Z2847 117),(R Z6574 u95 95),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4130 u91 91),(R Z7788 u95 95),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),Z5177,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2196,Z5839,Z2196,Z2196⟩,⟨(R u121 Z3039 121),(R Z6820 u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4524 u109 109),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1496 u95 95),Z5308,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u79 Z2434 79),Z6074,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3415,Z7038,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,Z7340,(R u65 Z32 65)⟩,⟨Z950,(R Z4793 u78 78),Z950,Z950⟩,⟨Z1815,(R Z5495 u91 91),Z1815,Z1815⟩,⟨(R u117 Z2739 117),(R Z6366 u95 95),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u102 Z258 102),Z3886,Z7528,(R u102 Z258 102)⟩,⟨Z1128,(R Z4896 u78 78),Z1128,Z1128⟩,⟨Z2027,Z5748,Z2027,Z2027⟩,⟨(R u57 Z2918 57),Z6680,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4226,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1316,(R Z5213 u91 91),Z1316,Z1316⟩,⟨Z2233,Z5859,Z2233,Z2233⟩,⟨(R Z3209 u110 110),Z6886,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u46 Z672 46),(R (R Z4640 u109 109) u124 124),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨(R u96 Z1528 96),Z5371,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u46 Z2467 46),Z6142,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3471,Z7083,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3757,Z7404,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u52 (R u4 Z989 4) 52),(R (R Z4812 u78 78) u91 91),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨(R u68 Z1853 68),(R Z5551 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2757 53),Z6449,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u79 Z327 79),(R Z4008 u78 78),(R Z7634 u95 95),(R u79 Z327 79)⟩,⟨(R Z1176 u95 95),Z5081,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u102 Z2068 102),Z5805,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u121 Z2938 121),Z6737,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4296,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1347,Z5261,Z1347,Z1347⟩,⟨(R u106 Z2272 106),Z5958,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u128 (R u96 Z3306 96) 128),Z6934,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4681 u124 124),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u96 Z1644 96),Z5401,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6206,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3531,(R Z7128 u95 95),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3803,(R Z7435 u95 95),(R u68 Z164 68)⟩,⟨(R u117 Z1056 117),(R Z4855 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 Z1966 102),Z5570,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u53 Z2808 53),Z6510,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4034 u78 78),(R Z7688 u95 95),(R u68 Z367 68)⟩,⟨(R u96 Z1210 96),(R Z5112 u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u106 Z2164 106),(R Z5823 u109 109),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6784 u95 95),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4388,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1420 u32 32),(R (R Z5289 u109 109) u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u46 Z2364 46),Z6002,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨Z3355,Z6979,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z845 65),Z4714,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,Z5417,Z1706,Z1706⟩,⟨(R u52 Z2623 52),Z6262,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3583,Z7195,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3644,Z7280,(R u1 Z16 1)⟩,⟨Z915,(R (R Z4776 u78 78) u109 109),Z915,Z915⟩,⟨Z1788,(R (R Z5483 u91 91) u109 109),Z1788,Z1788⟩,⟨(R u52 Z2690 52),Z6318,(R u52 Z2690 52),(R u52 Z2690 52)⟩⟩,⟨⟨(R u65 Z212 65),Z3873,Z7501,(R u65 Z212 65)⟩,⟨Z1110,(R Z4884 u78 78),Z1110,Z1110⟩,⟨Z2011,Z5724,Z2011,Z2011⟩,⟨(R u52 Z2878 52),(R Z6590 u95 95),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u65 Z430 65),Z4162,Z7834,(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),Z5183,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2212,Z5845,Z2212,Z2212⟩,⟨(R Z3075 u64 64),Z6826,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z660,Z4546,Z660,Z660⟩,⟨Z1500,Z5312,Z1500,Z1500⟩,⟨(R u79 Z2445 79),Z6102,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3422,Z7057,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3729,(R Z7353 u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z967 u91 91),(R Z4797 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1822 4),(R Z5499 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2743 117),Z6382,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z281,Z3958,Z7568,Z281⟩,⟨Z1135,(R Z4900 u78 78),Z1135,Z1135⟩,⟨Z2038,Z5752,Z2038,Z2038⟩,⟨(R u57 Z2926 57),Z6718,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4238,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1322,(R Z5217 u91 91),Z1322,Z1322⟩,⟨Z2238,Z5864,Z2238,Z2238⟩,⟨(R Z3234 u64 64),Z6893,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z736 79),Z4650,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u96 Z1537 96),(R Z5387 u124 124),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2485,Z6170,Z2485,Z2485⟩,⟨Z3488,Z7089,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3780,(R Z7414 u95 95),(R u4 Z144 4)⟩,⟨(R u68 Z1004 68),(R Z4819 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,Z5557,Z1871,Z1871⟩,⟨(R u117 Z2780 117),Z6456,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4019 u78 78) u109 109),(R Z7643 u95 95),(R u4 Z339 4)⟩,⟨(R Z1180 u95 95),(R Z5088 u91 91),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2073,(R Z5811 u124 124),Z2073,Z2073⟩,⟨(R u121 Z2943 121),Z6745,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4308,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1364,(R Z5265 u124 124),Z1364,Z1364⟩,⟨(R Z2293 u124 124),Z5969,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3319,Z6940,Z3319,Z3319⟩⟩,⟨⟨(R Z780 u15 15),Z4688,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5405 u124 124),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6234,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3545,(R Z7138 u95 95),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3827,(R Z7444 u95 95),(R u68 Z168 68)⟩,⟨(R u117 Z1064 117),(R (R Z4868 u78 78) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u102 Z1973 102),(R Z5574 u124 124),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u53 Z2818 53),(R Z6534 u95 95),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4038 u78 78) u124 124),(R Z7702 u95 95),(R u68 Z377 68)⟩,⟨(R u96 Z1216 96),(R Z5157 u109 109),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2177 106),(R Z5827 u109 109),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3000 57),Z6790,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z599,Z4396,Z599,Z599⟩,⟨Z1447,Z5294,Z1447,Z1447⟩,⟨Z2402,Z6030,Z2402,Z2402⟩,⟨Z3373,(R Z6992 u95 95),Z3373,Z3373⟩⟩,⟨⟨Z859,Z4730,Z859,Z859⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5428 u91 91) u124 124),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2660 u116 116),Z6274,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3591,Z7217,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,Z7302,(R u65 Z22 65)⟩,⟨Z928,(R (R Z4781 u78 78) u124 124),Z928,Z928⟩,⟨Z1796,(R (R Z5487 u91 91) u109 109),Z1796,Z1796⟩,⟨(R u53 Z2728 53),Z6330,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3877,Z7509,(R u65 Z219 65)⟩,⟨Z1119,(R Z4888 u78 78),Z1119,Z1119⟩,⟨Z2016,(R (R Z5729 u109 109) u124 124),Z2016,Z2016⟩,⟨Z2895,Z6618,Z2895,Z2895⟩⟩,⟨⟨Z452,(R Z4178 u124 124),Z452,Z452⟩,⟨Z1288,Z5189,Z1288,Z1288⟩,⟨Z2220,Z5849,Z2220,Z2220⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6842,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z664,Z4604,Z664,Z664⟩,⟨Z1508,(R Z5325 u91 91),Z1508,Z1508⟩,⟨Z2454,Z6114,Z2454,Z2454⟩,⟨Z3428,Z7070,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3735,(R Z7365 u95 95),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z4804 u78 78) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1831 4),(R Z5504 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2748 117),Z6409,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z304,(R Z3986 u78 78),Z7582,Z304⟩,⟨Z1151,(R Z5058 u91 91),Z1151,Z1151⟩,⟨(R Z2054 u38 38),(R (R Z5793 u109 109) u124 124),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u121 Z2930 121),(R Z6722 u95 95),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z519 u15 15),Z4250,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1331,(R Z5227 u109 109),Z1331,Z1331⟩,⟨Z2242,Z5868,Z2242,Z2242⟩,⟨(R u128 Z3243 128),Z6910,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u79 Z744 79),Z4666,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1551 u78 78),(R Z5391 u109 109),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2489,Z6178,Z2489,Z2489⟩,⟨Z3495,Z7108,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3792,Z7424,(R u4 Z155 4)⟩,⟨(R Z1018 u116 116),(R (R Z4823 u78 78) u124 124),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z5562 u109 109),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 Z2784 117),Z6470,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4023 u78 78),Z7647,(R u4 Z346 4)⟩,⟨Z1186,(R Z5098 u91 91),Z1186,Z1186⟩,⟨(R u57 Z2095 57),(R Z5815 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2948 57),Z6768,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4342 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1396,Z5278,Z1396,Z1396⟩,⟨(R u46 Z2304 46),Z5978,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3327,Z6952,Z3327,Z3327⟩⟩,⟨⟨(R Z784 u32 32),Z4695,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5409 u124 124),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u52 Z2576 52),Z6242,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3550,Z7155,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3835,(R Z7454 u95 95),(R u68 Z172 68)⟩,⟨Z1070,(R Z4872 u78 78),Z1070,Z1070⟩,⟨Z1977,Z5582,Z1977,Z1977⟩,⟨(R u53 Z2822 53),Z6542,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z387,(R Z4042 u78 78),(R Z7736 u95 95),Z387⟩,⟨(R u96 Z1222 96),(R Z5166 u109 109),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z5831 u109 109),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u57 Z3010 57),Z6798,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z620 u15 15),Z4408,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1469,Z5299,Z1469,Z1469⟩,⟨Z2407,Z6046,Z2407,Z2407⟩,⟨Z3382,(R Z7004 u95 95),Z3382,Z3382⟩⟩,⟨⟨Z887,(R Z4754 u78 78),Z887,Z887⟩,⟨(R u102 Z1744 102),(R Z5457 u91 91),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u52 Z2667 52),Z6298,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3596,(R Z7229 u95 95),Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36182 ok36182)
