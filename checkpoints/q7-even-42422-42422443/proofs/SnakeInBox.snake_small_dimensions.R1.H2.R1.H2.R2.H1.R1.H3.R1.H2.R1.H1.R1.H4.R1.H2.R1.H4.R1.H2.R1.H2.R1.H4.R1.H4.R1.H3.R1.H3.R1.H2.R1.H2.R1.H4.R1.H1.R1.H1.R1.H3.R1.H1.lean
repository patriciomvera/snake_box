import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s37908 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3178773) (lf 7010555471708161441828) (lf 548869)) (node (lf 99517145063587) (lf 1135009369605242938) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973286983) (lf 139652607492186) (lf 5973286983) (lf 5973286983)) (node (lf 66527500755017) (lf 846773496364531724) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1138699) (lf 3293509) (lf 8191210153817619808312) (lf 1138699)) (node (lf 34637904994319) (lf 1144039658738401380) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929465414) (lf 124805575901204) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449731119) (lf 7010555459613533536270) (lf 7449731119) (lf 7449731119))) (node (node (lf 14027202705) (lf 3408249) (lf 1153049062452035672) (lf 14027202705)) (node (lf 1098979476296319140) (lf 1144026463994478636) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48934106488855) (lf 138001327095844) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131061) (lf 720660604922314774) (lf 8121131061) (lf 8121131061))) (node (node (lf 120958896832666) (lf 126452897726508) (lf 120958896832666) (lf 120958896832666)) (node (lf 12819325087) (lf 7600977394952135344186) (lf 12819325087) (lf 12819325087)) (node (lf 2072797) (lf 127558584074344) (lf 2072797) (lf 2072797)) (node (lf 2072827) (lf 1153018271965249562) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597575) (lf 3211553) (lf 1153035864822644772) (lf 1597575)) (node (lf 11745419427) (lf 13825531982) (lf 11745419427) (lf 11745419427)) (node (lf 15638077641) (lf 9372063007504822370404) (lf 15638077641) (lf 15638077641)) (node (lf 16712016073) (lf 1153025967607234572) (lf 16712016073) (lf 16712016073))) (node (node (lf 1155085) (lf 3342673) (lf 1044939579771912254) (lf 1155085)) (node (lf 105015105904783) (lf 1035914782559272990) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092566125297862) (lf 124805307432982) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040730801) (lf 7969849201842958352398) (lf 16040730801) (lf 16040730801))) (node (node (lf 84023517438318590189256710) (lf 3408255) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3825639449) (lf 1144052852273938476) (lf 3825639449) (lf 3825639449)) (node (lf 1108004270019068102) (lf 1022435873809694758) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8121147495) (lf 855774093314916374) (lf 8121147495) (lf 8121147495))) (node (node (lf 34636696870935) (lf 981880385338818606) (lf 34636696870935) (lf 34636696870935)) (node (lf 175926021586976) (lf 9372062984415078187066) (lf 175926021586976) (lf 175926021586976)) (node (lf 140202699612367) (lf 140752723673156) (lf 140202699612367) (lf 140202699612367)) (node (lf 2089087) (lf 7010501426313609642016) (lf 2089087) (lf 2089087)))) (node (node (node (lf 122887) (lf 3457325) (lf 1153042462026727462) (lf 122887)) (node (lf 11342766245) (lf 14630469639) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 1022425976460066828) (lf 1679437) (lf 1679437)) (node (lf 2056429) (lf 720654007852515342) (lf 2056429) (lf 2056429))) (node (node (lf 96217938927759) (lf 3195229) (lf 1153029269497610302) (lf 96217938927759)) (node (lf 3288702993) (lf 8412553054010376405022) (lf 3288702993) (lf 3288702993)) (node (lf 14027432137) (lf 1022407285701640218) (lf 14027432137) (lf 14027432137)) (node (lf 1153051262549885104) (lf 101158828032020) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 50029859659795) (lf 918821194462494750) (lf 50029859659795) (lf 50029859659795)) (node (lf 11585104751532957909018) (lf 9298140893534214635566) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1117012018962432152) (lf 1022439173015715888) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 66527500640313) (lf 120958896275478) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 122606218076303) (lf 927840488210939956) (lf 122606218076303) (lf 122606218076303)) (node (lf 11953940559313576148996) (lf 9150611993433217990732) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876195) (lf 1044959923018727518) (lf 1876195) (lf 1876195)) (node (lf 141304359002361) (lf 8191183119025716002848) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1106053) (lf 3309881) (lf 1153025970023153712) (lf 1106053)) (node (lf 12550791339) (lf 16912523388) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323533) (lf 103363623280654) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693613) (lf 1153006176531857422) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957263) (lf 3309929) (lf 1153042464039993412) (lf 5435957263)) (node (lf 1466515) (lf 9372062969021915398174) (lf 1466515) (lf 1466515)) (node (lf 14564352197) (lf 1022421579755667488) (lf 14564352197) (lf 14564352197)) (node (lf 2007251) (lf 999900278654697492) (lf 2007251) (lf 2007251))) (node (node (lf 102815008776331) (lf 1144001175831429150) (lf 102815008776331) (lf 102815008776331)) (node (lf 139100906021045) (lf 9371864822732938641460) (lf 139100906021045) (lf 139100906021045)) (node (lf 9224371956933029609626) (lf 140754334187576) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641238745) (lf 140751447654422) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1335331) (lf 918836587491065914) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 9372081009808703979598) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 999876089398591500) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 8191210140623480274976) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286731) (lf 3293461) (lf 8117396144929766834212) (lf 286731)) (node (lf 810740302977712260) (lf 13691314252) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047028805) (lf 9372081016405773746266) (lf 7047028805) (lf 7047028805)) (node (lf 13282196222757367775272) (lf 8117360102938608271372) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1812062219) (lf 3227975) (lf 8117504242315940200504) (lf 1812062219)) (node (lf 91277957943850287122169894) (lf 1135033558995271782) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609573945547) (lf 12617277460) (lf 122609573945547) (lf 122609573945547)) (node (lf 1958063) (lf 7231952417295469838350) (lf 1958063) (lf 1958063))) (node (node (lf 5570207763) (lf 3539321) (lf 5570207763) (lf 5570207763)) (node (lf 12819308711) (lf 1035945568885194796) (lf 12819308711) (lf 12819308711)) (node (lf 103367511432038939215151174) (lf 1022431475628900388) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980582645) (lf 990876586591076374) (lf 16980582645) (lf 16980582645))) (node (node (lf 1302559) (lf 138547525812268) (lf 1302559) (lf 1302559)) (node (lf 140200551866527) (lf 117660227125306) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825364451415) (lf 1022424880303865918) (lf 69825364451415) (lf 69825364451415)) (node (lf 2072701) (lf 999902481704796186) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597587) (lf 3178789) (lf 6789194543922755797030) (lf 1597587)) (node (lf 8486285992611741450374) (lf 1117005966346223694) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107537483) (lf 124803965157388) (lf 6107537483) (lf 6107537483)) (node (lf 893027) (lf 1153035863212032012) (lf 893027) (lf 893027))) (node (node (lf 9887797121270128132100) (lf 3211609) (lf 140750777450566) (lf 9887797121270128132100)) (node (lf 7010555477762724118670) (lf 6862972508620426952734) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781650092566125265038) (lf 12617277462) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17248919761) (lf 1153029266276384782) (lf 17248919761) (lf 17248919761))) (node (node (lf 3825410071) (lf 3539327) (lf 3825410071) (lf 3825410071)) (node (lf 11511308765289616048152) (lf 9297996778346138517550) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426882121) (lf 140754334040102) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986798679) (lf 103365904564246) (lf 7986798679) (lf 7986798679))) (node (node (lf 52231030431771) (lf 1026916381612605486) (lf 52231030431771) (lf 52231030431771)) (node (lf 4765294659) (lf 8486430127586663841868) (lf 4765294659) (lf 4765294659)) (node (lf 122609976598687) (lf 1022439174492110918) (lf 122609976598687) (lf 122609976598687)) (node (lf 14093884496544902529118) (lf 846768000148488224) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1171591) (lf 3457327) (lf 8191183127821809025072) (lf 1171591)) (node (lf 11879653541) (lf 1117012563415990362) (lf 11879653541) (lf 11879653541)) (node (lf 51132727140421) (lf 1022439170599796748) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056431) (lf 855761998686896142) (lf 2056431) (lf 2056431))) (node (node (lf 113810124955787) (lf 3318163) (lf 8117504245614475083838) (lf 113810124955787)) (node (lf 97318457376912) (lf 113260301500446) (lf 97318457376912) (lf 97318457376912)) (node (lf 6107619411) (lf 1022424877887946778) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 828750296124751892) (lf 958515) (lf 958515))) (node (node (lf 10404368998033136959498) (lf 981871589245796382) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105016045559987) (lf 136351119769646) (lf 105016045559987) (lf 105016045559987)) (node (lf 104576584825608357357961290) (lf 140754334122032) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 113643491687329514818043960) (lf 936853181466918934) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 999887088878043278) (lf 12080685108) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 13758963909) (lf 9298276018015710412876) (lf 13758963909) (lf 13758963909)) (node (lf 1876069) (lf 639588114377064460) (lf 1876069) (lf 1876069)) (node (lf 141304291885304) (lf 891816091050360864) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1646727) (lf 3473723) (lf 1153030368069730352) (lf 1646727)) (node (lf 837765199679471754) (lf 17046741118) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8117504253868195217548) (lf 1022424877082640398) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941733) (lf 846764700405596174) (lf 1941733) (lf 1941733))) (node (node (lf 3288604689) (lf 3457387) (lf 1153035867104346182) (lf 3288604689)) (node (lf 31339638464533) (lf 918833285130780716) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443449541) (lf 1022431475360464928) (lf 16443449541) (lf 16443449541)) (node (lf 2023635) (lf 17181409300) (lf 2023635) (lf 2023635))) (node (node (lf 10805797005) (lf 102263507337260) (lf 10805797005) (lf 10805797005)) (node (lf 1564735) (lf 8486466143189543338036) (lf 1564735) (lf 1564735)) (node (lf 68725718605901) (lf 107764756799556) (lf 68725718605901) (lf 68725718605901)) (node (lf 141303956185273) (lf 140752387293206) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013838499) (lf 963872583899070522) (lf 12013838499) (lf 12013838499)) (node (lf 118211393151171) (lf 126458199326806) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563297027211302) (lf 882782497342144524) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3326217) (lf 8560172043696106668064) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227927) (lf 999902482375884836) (lf 77978150488493595035746308)) (node (lf 1026919682362613892) (lf 1035940073541779532) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 13490512069) (lf 139653278580836) (lf 13490512069) (lf 13490512069)) (node (lf 16712016103) (lf 8191183108030599725068) (lf 16712016103) (lf 16712016103))) (node (node (lf 11476770955) (lf 3457357) (lf 1153042463234687032) (lf 11476770955)) (node (lf 105015240155307) (lf 1144050653720461432) (lf 105015240155307) (lf 105015240155307)) (node (lf 122609573945487) (lf 124807857881108) (lf 122609573945487) (lf 122609573945487)) (node (lf 17114718415) (lf 855787292823371790) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161240211) (lf 3391869) (lf 14161240211) (lf 14161240211)) (node (lf 104465954128038) (lf 15435874348) (lf 104465954128038) (lf 104465954128038)) (node (lf 119311441748167) (lf 140752723410980) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549861) (lf 828750296124751894) (lf 16980549861) (lf 16980549861))) (node (node (lf 52229017165851) (lf 810743599498428462) (lf 52229017165851) (lf 52229017165851)) (node (lf 140200551768223) (lf 9150566947541339553850) (lf 140200551768223) (lf 140200551768223)) (node (lf 69825364451359) (lf 140750239850558) (lf 69825364451359) (lf 69825364451359)) (node (lf 1711436586065690716) (lf 1153025968546758682) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 106501) (lf 3309861) (lf 1153022670817132582) (lf 106501)) (node (lf 3825541159) (lf 14362386518) (lf 3825541159) (lf 3825541159)) (node (lf 14698520779) (lf 1022407284762116108) (lf 14698520779) (lf 14698520779)) (node (lf 909387) (lf 78066802130958) (lf 909387) (lf 909387))) (node (node (lf 918813498284261508) (lf 3342681) (lf 990910677894529112) (lf 918813498284261508)) (node (lf 8781505959783715618958) (lf 9371729702649489375262) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396576851988690042896) (lf 124807857881110) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17248886961) (lf 8191291195521168441358) (lf 17248886961) (lf 17248886961))) (node (node (lf 5972893717) (lf 1089543) (lf 5972893717) (lf 5972893717)) (node (lf 16711622825) (lf 9298077843139431333934) (lf 16711622825) (lf 16711622825)) (node (lf 12691900403601495359512) (lf 138001327194160) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2040055) (lf 855785088431357974) (lf 2040055) (lf 2040055))) (node (node (lf 52231030431759) (lf 1116988374160179246) (lf 52231030431759) (lf 52231030431759)) (node (lf 13624729795) (lf 117661435084876) (lf 13624729795) (lf 13624729795)) (node (lf 1004422578034032798) (lf 1022435876628267088) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 115457101795695841518534718) (lf 8117360113933724549152) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 598021) (lf 3309873) (lf 882808892869345328) (lf 598021)) (node (lf 15637815465) (lf 15301640197) (lf 15637815465) (lf 15637815465)) (node (lf 59929625468941) (lf 124804099375118) (lf 59929625468941) (lf 59929625468941)) (node (lf 1859755) (lf 999877188910235662) (lf 1859755) (lf 1859755))) (node (node (lf 7600770206283894702214) (lf 3424613) (lf 1153043563148984382) (lf 7600770206283894702214)) (node (lf 3959840803) (lf 125354929586206) (lf 3959840803) (lf 3959840803)) (node (lf 1728707) (lf 1044959918455324698) (lf 1728707) (lf 1728707)) (node (lf 974899) (lf 990882084149297172) (lf 974899) (lf 974899))) (node (node (lf 14698143899) (lf 1026907585385365534) (lf 14698143899) (lf 14698143899)) (node (lf 105015911276699) (lf 9371981913024715604014) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825607806998102042) (lf 1022424879901212728) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141303956299993) (lf 140750239547414) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 999903581552459918) (lf 1026919677798285319) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630279) (lf 9298122896727891165262) (lf 1630279) (lf 1630279)) (node (lf 107598678076771388835266596) (lf 7674485122781442850828) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260675) (lf 999902482107449376) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1646725) (lf 3375425) (lf 8191345257408394657840) (lf 1646725)) (node (lf 11068262641749675245580) (lf 1035953267681312868) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854109071898083468) (lf 1022439170734014478) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676941) (lf 8117288046444081840142) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805715087) (lf 3482023) (lf 1153043563685855302) (lf 10805715087)) (node (lf 11363716797751741415444) (lf 1144013269854748716) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 134155184308434) (lf 1044959918857977888) (lf 134155184308434) (lf 134155184308434)) (node (lf 2056371) (lf 140750239547412) (lf 2056371) (lf 2056371))) (node (node (lf 14832328845) (lf 113258757996588) (lf 14832328845) (lf 14832328845)) (node (lf 4228243487) (lf 136351522422836) (lf 4228243487) (lf 4228243487)) (node (lf 14832853197) (lf 114361826566224) (lf 14832853197) (lf 14832853197)) (node (lf 9445854497302812360888) (lf 846764701210902554) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1351717) (lf 12483338298) (lf 1351717) (lf 1351717)) (node (lf 7896134315035445444742) (lf 9371972927815693402198) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870068535266394310) (lf 6789122472035066576908) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260685) (lf 8191291205416773091360) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597573) (lf 3162395) (lf 8191210142822503530532) (lf 1597573)) (node (lf 10847144904496058220550) (lf 1144026464598868044) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399365) (lf 138555109113976) (lf 14027399365) (lf 14027399365)) (node (lf 16712016101) (lf 999902480765272076) (lf 16712016101) (lf 16712016101))) (node (node (lf 13624270987) (lf 3178833) (lf 936853188714823742) (lf 13624270987)) (node (lf 105015240155279) (lf 783713199668428830) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609439694991) (lf 127558583386132) (lf 122609439694991) (lf 122609439694991)) (node (lf 16040927441) (lf 140750105985038) (lf 16040927441) (lf 16040927441))) (node (node (lf 10182836929063844724740) (lf 3506557) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135252682408102) (lf 1135032458745249836) (lf 135252682408102) (lf 135252682408102)) (node (lf 122609976631495) (lf 103365233893414) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443547829) (lf 972865486348091414) (lf 16443547829) (lf 16443547829))) (node (node (lf 34636831121423) (lf 927837189676056622) (lf 34636831121423) (lf 34636831121423)) (node (lf 4228259873) (lf 136351925076026) (lf 4228259873) (lf 4228259873)) (node (lf 69825364353055) (lf 1022431477776384068) (lf 69825364353055) (lf 69825364353055)) (node (lf 9445872513900345131228) (lf 1153042461221421082) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1155205) (lf 3260711) (lf 1153030367398641702) (lf 1155205)) (node (lf 7046766629) (lf 1135024762902249558) (lf 7046766629) (lf 7046766629)) (node (lf 13893197963) (lf 103363489062924) (lf 13893197963) (lf 13893197963)) (node (lf 614443) (lf 990869989521260558) (lf 614443) (lf 614443))) (node (node (lf 81605370651179753903570950) (lf 3473755) (lf 140752253845596) (lf 81605370651179753903570950)) (node (lf 3288719405) (lf 9297969747952281223198) (lf 3288719405) (lf 3288719405)) (node (lf 14027448525) (lf 127558583386134) (lf 14027448525) (lf 14027448525)) (node (lf 1153052362330144944) (lf 1153042460416114702) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 12416458905) (lf 810734803271188510) (lf 12416458905) (lf 12416458905)) (node (lf 1531963) (lf 8486466139891008454702) (lf 1531963) (lf 1531963)) (node (lf 14564384921) (lf 1022424879364341808) (lf 14564384921) (lf 14564384921)) (node (lf 16577781975) (lf 999900278654697494) (lf 16577781975) (lf 16577781975))) (node (node (lf 105014166282383) (lf 1144009971924451374) (lf 105014166282383) (lf 105014166282383)) (node (lf 1613893) (lf 126457528238156) (lf 1613893) (lf 1613893)) (node (lf 827491) (lf 140754334384208) (lf 827491) (lf 827491)) (node (lf 9445881521099734106334) (lf 7010591498306157215776) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 335897) (lf 3473717) (lf 7305766433879904206896) (lf 335897)) (node (lf 3154485291) (lf 15436144742) (lf 3154485291) (lf 3154485291)) (node (lf 112713566560397) (lf 1022407284896333838) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023323630321834) (lf 6789095451536813932558) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1187857) (lf 3408231) (lf 8560226106682844512324) (lf 1187857)) (node (lf 12148170915) (lf 139648580960286) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 1022413883174158368) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 140749299908628) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14698111115) (lf 1116979578067157022) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150619963546) (lf 9371783757939645825076) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245066907) (lf 999900278990553144) (lf 122610245066907) (lf 122610245066907)) (node (lf 136905775325369) (lf 999907975236206614) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1297054836638023696) (lf 1135006071070359604) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 98530627489893313900199942) (lf 126457662455886) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041039229092) (lf 738667307118788620) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3514795) (lf 7305766425083811184672) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384601) (lf 3522881) (lf 855787295641944120) (lf 1384601)) (node (lf 11068532859376786243596) (lf 1135032459483644004) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 52232238784527) (lf 140754333843470) (lf 52232238784527) (lf 52232238784527)) (node (lf 7449927759) (lf 8191093037137563779086) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456909) (lf 3473779) (lf 1153042464845299792) (lf 11879456909)) (node (lf 103916265447589) (lf 1144016568389681196) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 1022413883442593828) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 990906273405468692) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832607393) (lf 360455) (lf 14832607393) (lf 14832607393)) (node (lf 69823216705583) (lf 9298194940028278063156) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832853197) (lf 124809335242844) (lf 14832853197) (lf 14832853197)) (node (lf 1024123) (lf 1153009475872096282) (lf 1024123) (lf 1024123))) (node (node (lf 55528894341157) (lf 1026922978682372154) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466157489704943750) (lf 125358956118106) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 1153009474932572172) (lf 1908841) (lf 1908841)) (node (lf 3211535) (lf 1153043561135718432) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 90119) (lf 3195157) (lf 8560081973902582349860) (lf 90119)) (node (lf 125905424130211) (lf 1135009369739460666) (lf 125905424130211) (lf 125905424130211)) (node (lf 7047028807) (lf 9150621008329054142554) (lf 7047028807) (lf 7047028807)) (node (lf 66527500754985) (lf 7010555458514021908492) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1006739467) (lf 3342661) (lf 8560172056890246201400) (lf 1006739467)) (node (lf 25841409253391) (lf 1117019160351539302) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929465358) (lf 124805710135316) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958119) (lf 8191147080333092323342) (lf 1958119) (lf 1958119))) (node (node (lf 1204243) (lf 3424633) (lf 1153043565162250332) (lf 1204243)) (node (lf 1098981675319574692) (lf 13825065004) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 47834326425623) (lf 1022421580024102948) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389566565) (lf 792718200033984534) (lf 8389566565) (lf 8389566565))) (node (node (lf 990895282853200012) (lf 136348368306220) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 17114325179) (lf 112162668904506) (lf 17114325179) (lf 17114325179)) (node (lf 16980353229) (lf 17181409379) (lf 16980353229) (lf 16980353229)) (node (lf 2089211) (lf 7010591495007622332442) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1335435) (lf 3244321) (lf 8191345250811324891172) (lf 1335435)) (node (lf 127005338427555) (lf 1026933973664432206) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638143177) (lf 9372081021903331885156) (lf 15638143177) (lf 15638143177)) (node (lf 16712016041) (lf 8191237151226128269324) (lf 16712016041) (lf 16712016041))) (node (node (lf 9887652990688889487364) (lf 3424599) (lf 140750240579646) (lf 9887652990688889487364)) (node (lf 105015105872015) (lf 1134993975837818910) (lf 105015105872015) (lf 105015105872015)) (node (lf 8191291231262545068174) (lf 124805575901206) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17248919785) (lf 8117423154432903200782) (lf 17248919785) (lf 17248919785))) (node (node (lf 10256777027746147745798) (lf 3441023) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8120639541) (lf 98967723868206) (lf 8120639541) (lf 8120639541)) (node (lf 1108007568621101254) (lf 1022439172344627238) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 8121147479) (lf 990882084149297174) (lf 8121147479) (lf 8121147479))) (node (node (lf 52228882915351) (lf 11678031918) (lf 52228882915351) (lf 52228882915351)) (node (lf 1441185969377509408) (lf 9372080998813587701818) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 122610245034143) (lf 140754334285892) (lf 122610245034143) (lf 122610245034143)) (node (lf 69826975227999) (lf 8117306070738196004896) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 188423) (lf 3522861) (lf 846777896827027504) (lf 188423)) (node (lf 11879653543) (lf 14630838362) (lf 11879653543) (lf 11879653543)) (node (lf 51132458688581) (lf 1022431474018287628) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941707) (lf 792711602964185102) (lf 1941707) (lf 1941707))) (node (node (lf 113810124972175) (lf 3244381) (lf 8117459209618201296958) (lf 113810124972175)) (node (lf 11215841098488869093392) (lf 9150422816960100646942) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027432081) (lf 1022413882771505178) (lf 14027432081) (lf 14027432081)) (node (lf 974965) (lf 104457765568532) (lf 974965) (lf 974965))) (node (node (lf 50031738740763) (lf 927828393583034398) (lf 50031738740763) (lf 50031738740763)) (node (lf 11585104751532957843482) (lf 9371927869829187059758) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1794139) (lf 1044959919931719728) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466164312) (lf 122058407919638) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 122608365592731) (lf 963869285364187188) (lf 122608365592731) (lf 122608365592731)) (node (lf 13758931139) (lf 9298185946023162839116) (lf 13758931139) (lf 13758931139)) (node (lf 1892579) (lf 140754334498910) (lf 1892579) (lf 1892579)) (node (lf 17249067261) (lf 8560118000500578123808) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1187975) (lf 3359035) (lf 7674728336952530599984) (lf 1187975)) (node (lf 11745452171) (lf 16912449543) (lf 11745452171) (lf 11745452171)) (node (lf 121509793800333) (lf 124807187382286) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501005) (lf 6051252710184853962766) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214731789) (lf 3359083) (lf 1153043563551637572) (lf 2214731789)) (node (lf 12550824099) (lf 11677319212) (lf 12550824099) (lf 12550824099)) (node (lf 14832787653) (lf 1130507970812559392) (lf 14832787653) (lf 14832787653)) (node (lf 2007219) (lf 1044936275599491092) (lf 2007219) (lf 2007219))) (node (node (lf 120407194820747) (lf 95666437472300) (lf 120407194820747) (lf 120407194820747)) (node (lf 16980091067) (lf 113261777895476) (lf 16980091067) (lf 16980091067)) (node (lf 9224362949183415074970) (lf 104466221916222) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 136905641238713) (lf 999920069864292374) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 2617548835) (lf 918836587625283642) (lf 2617548835) (lf 2617548835)) (node (lf 113812943986883) (lf 119861129461846) (lf 113812943986883) (lf 113812943986883)) (node (lf 57731273252903) (lf 720652908340887564) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227913) (lf 8560145022098342395936) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548875) (lf 3326229) (lf 8191183121224739258404) (lf 548875)) (node (lf 1026913085091496068) (lf 1026932874152804428) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973352521) (lf 126459138850916) (lf 5973352521) (lf 5973352521)) (node (lf 13282196222757233557544) (lf 1153018271025725452) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 5033287691) (lf 3260743) (lf 8191291218610912624696) (lf 5033287691)) (node (lf 91277957943850287122169870) (lf 1144040758250029158) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858300559) (lf 15235252244) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718439) (lf 8117396132835138928654) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (node (lf 16577454265) (lf 1144031961552699436) (lf 16577454265) (lf 16577454265)) (node (lf 103367511432038939215151126) (lf 1022435873675477028) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114405) (lf 999883785980035094) (lf 16712114405) (lf 16712114405))) (node (node (lf 18144022454295) (lf 139646903238700) (lf 18144022454295) (lf 18144022454295)) (node (lf 12819226783) (lf 9371909862027747311674) (lf 12819226783) (lf 12819226783)) (node (lf 52232909938719) (lf 1022431477373730878) (lf 52232909938719) (lf 52232909938719)) (node (lf 14020088513050675347548) (lf 140750106083354) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1597603) (lf 3195173) (lf 8560081975002093977638) (lf 1597603)) (node (lf 1384489) (lf 1135020364855738446) (lf 1384489) (lf 1384489)) (node (lf 6107553867) (lf 124803965173772) (lf 6107553867) (lf 6107553867)) (node (lf 893003) (lf 8191345237617185357836) (lf 893003) (lf 893003))) (node (node (lf 9887797121270329483268) (lf 3227993) (lf 990906279848018000) (lf 9887797121270329483268)) (node (lf 8781505959783715651750) (lf 7527055295275178770462) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092016033906830) (lf 15235252246) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248919729) (lf 8117459183229922230286) (lf 17248919729) (lf 17248919729))) (node (node (lf 5972893719) (lf 8925839367) (lf 5972893719) (lf 5972893719)) (node (lf 12416622761) (lf 9371783754641110941742) (lf 12416622761) (lf 12416622761)) (node (lf 66526426882073) (lf 1022418282294476848) (lf 66526426882073) (lf 66526426882073)) (node (lf 17114800375) (lf 855780690384781334) (lf 17114800375) (lf 17114800375))) (node (node (lf 34636696838159) (lf 1035923580733145134) (lf 34636696838159) (lf 34636696838159)) (node (lf 13356277955) (lf 9150512914241415659596) (lf 13356277955) (lf 13356277955)) (node (lf 140202699579551) (lf 1044959921408114758) (lf 140202699579551) (lf 140202699579551)) (node (lf 14093884496544902529086) (lf 7010510433512864399392) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1368199) (lf 3522863) (lf 8560118009296671146032) (lf 1368199)) (node (lf 12416524453) (lf 1135026961925505114) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 1044959917515800588) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958091) (lf 936826793187524622) (lf 1958091) (lf 1958091))) (node (node (lf 113811198697611) (lf 3514795) (lf 1153035866567475262) (lf 113811198697611)) (node (lf 1466419) (lf 117658348077086) (lf 1466419) (lf 1466419)) (node (lf 6107586579) (lf 1022425977399590938) (lf 6107586579) (lf 6107586579)) (node (lf 1007735) (lf 103364830691348) (lf 1007735) (lf 1007735))) (node (node (lf 10671579283) (lf 10604290078) (lf 10671579283) (lf 10671579283)) (node (lf 105016045559979) (lf 138550143057966) (lf 105016045559979) (lf 105016045559979)) (node (lf 104576584825608357357961242) (lf 103366441852984) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872496543862660726840) (lf 972881979022753814) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 999903581619609754) (lf 12080021511) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 15369576645) (lf 117661569302606) (lf 15369576645) (lf 15369576645)) (node (lf 57731139018789) (lf 5903597691702104670220) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162371) (lf 936852087324147744) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1187973) (lf 3506491) (lf 8117504237917893689392) (lf 1187973)) (node (lf 26941055131661) (lf 17046683655) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707800064226900869260) (lf 1022425976594284558) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2072813) (lf 7010483402019495477262) (lf 2072813) (lf 2072813))) (node (node (lf 5436088337) (lf 3506539) (lf 1153040265150922822) (lf 5436088337)) (node (lf 11363716797751741530148) (lf 12080021548) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16443482309) (lf 1022435873407041568) (lf 16443482309) (lf 16443482309)) (node (lf 2023603) (lf 882809985133166612) (lf 2023603) (lf 2023603))) (node (node (lf 12684894363) (lf 102263641554988) (lf 12684894363) (lf 12684894363)) (node (lf 4228341807) (lf 119858847760436) (lf 4228341807) (lf 4228341807)) (node (lf 191321265094732) (lf 124807724630084) (lf 191321265094732) (lf 191321265094732)) (node (lf 141303956054201) (lf 140753058463766) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 11476983971) (lf 981886982274367546) (lf 11476983971) (lf 11476983971)) (node (lf 127007486173379) (lf 136353804124246) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407277777095) (lf 936825693675896844) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178765) (lf 8191246169420499304480) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3277079) (lf 140750106165284) (lf 1138821)) (node (lf 1368103) (lf 1117004866834595916) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 136354877866086) (lf 14027399367) (lf 14027399367)) (node (lf 15638257833) (lf 8560117989505461846028) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624254603) (lf 3440975) (lf 1153043562746331192) (lf 13624254603)) (node (lf 97318524510351) (lf 1144050653854679160) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405666967695) (lf 124808529051668) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718383) (lf 936852086116188174) (lf 17114718383) (lf 17114718383))) (node (node (lf 115460667555987) (lf 3416479) (lf 115460667555987) (lf 115460667555987)) (node (lf 1107989974287270054) (lf 16643981356) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 122610110881991) (lf 140754334023716) (lf 122610110881991) (lf 122610110881991)) (node (lf 2072821) (lf 103364830691350) (lf 2072821) (lf 2072821))) (node (node (lf 18144022421519) (lf 837765197128482862) (lf 18144022421519) (lf 18144022421519)) (node (lf 1144019321196232862) (lf 9371927876426256826426) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 69825364418639) (lf 140752723623998) (lf 69825364418639) (lf 69825364418639)) (node (lf 14020088513050675347548) (lf 8117459189826991996954) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 172037) (lf 3162407) (lf 855787294433984550) (lf 172037)) (node (lf 7046766631) (lf 14362402902) (lf 7046766631) (lf 7046766631)) (node (lf 13758980235) (lf 1022408384273760268) (lf 13758980235) (lf 13758980235)) (node (lf 909355) (lf 720654007852498958) (lf 909355) (lf 909355))) (node (node (lf 1171471) (lf 3359067) (lf 999917877149286488) (lf 1171471)) (node (lf 8781505959233624260750) (lf 6862999530218191224862) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513254010252525584) (lf 124808529051670) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 15638077617) (lf 1153035863346249742) (lf 15638077617) (lf 15638077617))) (node (node (lf 3825475609) (lf 86870478651422) (lf 3825475609) (lf 3825475609)) (node (lf 16711622809) (lf 9371864819434403758126) (lf 16711622809) (lf 16711622809)) (node (lf 1549304248486395928) (lf 855780692867924016) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 17114783975) (lf 891813885987192854) (lf 17114783975) (lf 17114783975))) (node (node (lf 88521357615247) (lf 1135002772535476270) (lf 88521357615247) (lf 88521357615247)) (node (lf 14161600707) (lf 119860458373196) (lf 14161600707) (lf 14161600707)) (node (lf 1144036915530088606) (lf 1022439175163199568) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304358953183) (lf 8191147090228696973344) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 204817) (lf 3375413) (lf 972880885416919088) (lf 204817)) (node (lf 15637881001) (lf 15301910628) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939109294114947140) (lf 124804099391502) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056395) (lf 140747017994254) (lf 2056395) (lf 2056395))) (node (node (lf 7600842263877932630150) (lf 3457381) (lf 1153049060707205182) (lf 7600842263877932630150)) (node (lf 3959840787) (lf 126454441230366) (lf 3959840787) (lf 3959840787)) (node (lf 1728659) (lf 140752723329050) (lf 1728659) (lf 1728659)) (node (lf 811091) (lf 103365904564244) (lf 811091) (lf 811091))) (node (node (lf 12550627475) (lf 1026907585519583262) (lf 12550627475) (lf 12550627475)) (node (lf 105015911211163) (lf 9372062977818008420398) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350227) (lf 1022425979412856888) (lf 122610379350227) (lf 122610379350227)) (node (lf 141303956299961) (lf 936856480001851414) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1318945) (lf 1035926879268028468) (lf 1318945) (lf 1318945)) (node (lf 56630687899719) (lf 119860592590926) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108474179749) (lf 8117206980551277395980) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293443) (lf 1044938478381236256) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1253521) (lf 3408193) (lf 1153042462697816112) (lf 1253521)) (node (lf 11068532859376786292772) (lf 1117018060839911524) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1695823) (lf 1044959917650018318) (lf 1695823) (lf 1695823)) (node (lf 16980484301) (lf 8191075022739054264334) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879456911) (lf 3359091) (lf 1153049061244076102) (lf 11879456911)) (node (lf 103916265447603) (lf 981886979388424236) (lf 103916265447603) (lf 103916265447603)) (node (lf 134154915823812) (lf 140752723378208) (lf 134154915823812) (lf 134154915823812)) (node (lf 1859795) (lf 936856480001851412) (lf 1859795) (lf 1859795))) (node (node (lf 14832607387) (lf 119855827861548) (lf 14832607387) (lf 14832607387)) (node (lf 8523341871) (lf 138550545711156) (lf 8523341871) (lf 8523341871)) (node (lf 16980353243) (lf 124808529936464) (lf 16980353243) (lf 16980353243)) (node (lf 9445854497302812229816) (lf 7010483408616565243930) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 29140078338083) (lf 12482723847) (lf 29140078338083) (lf 29140078338083)) (node (lf 8486430125394151096454) (lf 9150621006130030886998) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394278) (lf 846764700271378444) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293453) (lf 1153035864554209312) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138823) (lf 3244315) (lf 1153025969217847332) (lf 1138823)) (node (lf 10847144907794660253702) (lf 963883579015348302) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14564270277) (lf 139654620758136) (lf 14564270277) (lf 14564270277)) (node (lf 15638241481) (lf 140750105968652) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476885643) (lf 3211601) (lf 972881985733853246) (lf 11476885643)) (node (lf 131404458762415) (lf 810734797835304990) (lf 131404458762415) (lf 131404458762415)) (node (lf 131406606491847) (lf 17181728788) (lf 131406606491847) (lf 131406606491847)) (node (lf 16040927409) (lf 7231979438893234110478) (lf 16040927409) (lf 16040927409))) (node (node (lf 1243022085866012676) (lf 3539325) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 135252682358950) (lf 1144039658134208556) (lf 135252682358950) (lf 135252682358950)) (node (lf 135804653068487) (lf 1022424878693253158) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007221) (lf 990879885126008854) (lf 2007221) (lf 2007221))) (node (node (lf 52229017165839) (lf 927837189810274350) (lf 52229017165839) (lf 52229017165839)) (node (lf 3825606689) (lf 138550948364346) (lf 3825606689) (lf 3825606689)) (node (lf 122610245099727) (lf 1022435875822960708) (lf 122610245099727) (lf 122610245099727)) (node (lf 9445872513900345131196) (lf 1153043560733065242) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1351813) (lf 3309863) (lf 1153035864956862502) (lf 1351813)) (node (lf 3825606697) (lf 1144031962157006934) (lf 3825606697) (lf 3825606697)) (node (lf 14698504387) (lf 124807187365900) (lf 14698504387) (lf 14698504387)) (node (lf 109412288176133264657432618) (lf 999877188910219278) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81605370723237347941498886) (lf 3490139) (lf 1044957171957956702) (lf 81605370723237347941498886)) (node (lf 3288719401) (lf 9371756724247253647390) (lf 3288719401) (lf 3288719401)) (node (lf 114912858316945) (lf 17181728790) (lf 114912858316945) (lf 114912858316945)) (node (lf 1071986469257216176) (lf 1153043559927758862) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 14563942553) (lf 810734803405406238) (lf 14563942553) (lf 14563942553)) (node (lf 34638576115739) (lf 9371909855430677545006) (lf 34638576115739) (lf 34638576115739)) (node (lf 136903762043033) (lf 1022425978875985968) (lf 136903762043033) (lf 136903762043033)) (node (lf 2023655) (lf 1044936275599491094) (lf 2023655) (lf 2023655))) (node (node (lf 122606352326799) (lf 837768495663366196) (lf 122606352326799) (lf 122606352326799)) (node (lf 55530236715075) (lf 136353133035596) (lf 55530236715075) (lf 55530236715075)) (node (lf 843875) (lf 1022439175700070488) (lf 843875) (lf 843875)) (node (lf 9445881521099734106302) (lf 7231952427191074488352) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 598041) (lf 3522869) (lf 7969849220534656024624) (lf 598041)) (node (lf 3959791659) (lf 16644087928) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301381) (lf 1022408384407977998) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 7010456380421731205134) (lf 1941613) (lf 1941613))) (node (node (lf 1140973581) (lf 3424615) (lf 1153035866970128452) (lf 1140973581)) (node (lf 12148170899) (lf 9371972897029367824414) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 1022418281220735008) (lf 14698569923) (lf 14698569923)) (node (lf 2023669) (lf 882806686598234132) (lf 2023669) (lf 2023669))) (node (node (lf 14698373275) (lf 1134993976442454046) (lf 14698373275) (lf 14698373275)) (node (lf 9224218816401005428890) (lf 112162266251316) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245001371) (lf 1022439173552586808) (lf 122610245001371) (lf 122610245001371)) (node (lf 141303956283625) (lf 140750776483862) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10805829785) (lf 1135006071204577332) (lf 10805829785) (lf 10805829785)) (node (lf 98531217785703672605851654) (lf 136353267253326) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8707908163813707907236) (lf 828739301008375820) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3547567) (lf 7674701306558673305632) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646745) (lf 3547567) (lf 999902483718062136) (lf 1646745)) (node (lf 1433647) (lf 1144039658134208517) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 15233892372) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449927727) (lf 1153011674090078222) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940557) (lf 3539315) (lf 1153043564356943952) (lf 14026940557)) (node (lf 846777897163571364) (lf 13690830892) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 48934106587207) (lf 1022418281489170468) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007157) (lf 999913472794427412) (lf 2007157) (lf 2007157))) (node (node (lf 14832607373) (lf 1105964) (lf 14832607373) (lf 14832607373)) (node (lf 69823216705567) (lf 9371981916323250487348) (lf 69823216705567) (lf 69823216705567)) (node (lf 16980353243) (lf 122058407960670) (lf 16980353243) (lf 16980353243)) (node (lf 1040507) (lf 6789194537325686030362) (lf 1040507) (lf 1040507))) (node (node (lf 88253503491431971867082756) (lf 1035930177937129530) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 126458467762266) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 8191093036038052151308) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244303) (lf 6789149506826970382372) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155655) (lf 3227925) (lf 1153018272636338212) (lf 155655)) (node (lf 125906229436579) (lf 1144016568860000314) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416069) (lf 9371981937213971415130) (lf 5436416069) (lf 5436416069)) (node (lf 66527500738633) (lf 7231916387398939181068) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1812045835) (lf 3162439) (lf 8117459206319666413624) (lf 1812045835)) (node (lf 34637770711055) (lf 1117019160485757030) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644899552838074382) (lf 124806381305876) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2089199) (lf 1153018271159943182) (lf 2089199) (lf 2089199))) (node (node (lf 1543675923) (lf 3449251) (lf 1153049062720471132) (lf 1543675923)) (node (lf 1098981675520925860) (lf 14362001452) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 52232641372183) (lf 1022424878559035428) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566517) (lf 103364427989014) (lf 8389566517) (lf 8389566517))) (node (node (lf 120958896783500) (lf 136348502523948) (lf 120958896783500) (lf 120958896783500)) (node (lf 105015911243935) (lf 113262180548666) (lf 105015911243935) (lf 105015911243935)) (node (lf 1826911) (lf 17181728956) (lf 1826911) (lf 1826911)) (node (lf 2056411) (lf 1153022670011826202) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1597579) (lf 3277089) (lf 1153042461892509732) (lf 1597579)) (node (lf 15503515811) (lf 1026933973798649934) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 16845865059) (lf 1663051) (lf 1663051)) (node (lf 9150634525732254580904) (lf 1153029266142167052) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9887797105876965343236) (lf 3490135) (lf 140750643232836) (lf 9887797105876965343236)) (node (lf 131403384938639) (lf 1144001175226777630) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781587041621250719886) (lf 124806381305878) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 15906709713) (lf 8191210130727875624974) (lf 15906709713) (lf 15906709713))) (node (node (lf 1677910037) (lf 3473791) (lf 1677910037) (lf 1677910037)) (node (lf 8120639529) (lf 9371756733043346669614) (lf 8120639529) (lf 8120639529)) (node (lf 1108007568553951430) (lf 1044959919260631078) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8523800679) (lf 999889283538255894) (lf 8523800679) (lf 8523800679))) (node (node (lf 34636696870927) (lf 11678048302) (lf 34636696870927) (lf 34636696870927)) (node (lf 175925618933792) (lf 113263388508236) (lf 175925618933792) (lf 175925618933792)) (node (lf 140202699612319) (lf 1022431477910601798) (lf 140202699612319) (lf 140202699612319)) (node (lf 69826975096895) (lf 8191093047033168429088) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 319495) (lf 3359023) (lf 7010591507102250238000) (lf 319495)) (node (lf 12416524455) (lf 1026940570734198874) (lf 12416524455) (lf 12416524455)) (node (lf 42336231399437) (lf 1022435872064864268) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941675) (lf 828740400520019982) (lf 1941675) (lf 1941675))) (node (node (lf 113811198713999) (lf 3277149) (lf 8191246185913173721150) (lf 113811198713999)) (node (lf 11879702697) (lf 9371783745845017919518) (lf 11879702697) (lf 11879702697)) (node (lf 941365585509941392) (lf 103364428587034) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958563) (lf 855768595756695572) (lf 958563) (lf 958563))) (node (node (lf 50031738707979) (lf 927828393717252126) (lf 50031738707979) (lf 50031738707979)) (node (lf 11585104749883086422042) (lf 125356003328046) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52233044189211) (lf 140749300326448) (lf 52233044189211) (lf 52233044189211)) (node (lf 13872496543863466164280) (lf 17181409302) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 122608365592719) (lf 981883683739484212) (lf 122608365592719) (lf 122608365592719)) (node (lf 125907840311491) (lf 9371972922318135263308) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859779) (lf 140753059471464) (lf 1859779) (lf 1859779)) (node (lf 17249067257) (lf 1153022670414479392) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1253511) (lf 3391803) (lf 8117450194722365145136) (lf 1253511)) (node (lf 12550758563) (lf 16912539772) (lf 12550758563) (lf 12550758563)) (node (lf 130305886822541) (lf 855762001170251790) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389500973) (lf 6493974567954688507918) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288473613) (lf 3391851) (lf 8117504250012521594950) (lf 3288473613)) (node (lf 12550824083) (lf 1135002771930857516) (lf 12550824083) (lf 12550824083)) (node (lf 14832836805) (lf 1022424878290599968) (lf 14832836805) (lf 14832836805)) (node (lf 2056439) (lf 140749836845076) (lf 2056439) (lf 2056439))) (node (node (lf 120409073901723) (lf 95666571690028) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091061) (lf 8486430114392524308532) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956382669815962) (lf 124807321976894) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905641107641) (lf 1044956066809085974) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11208532131) (lf 927843786745823290) (lf 11208532131) (lf 11208532131)) (node (lf 118211393167559) (lf 9298140915524447191126) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563847118798918) (lf 828739301008392204) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260681) (lf 1153025968949411872) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286739) (lf 3162391) (lf 8560118002699601379364) (lf 286739)) (node (lf 8412526037914533249156) (lf 1026932874287022156) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047094345) (lf 136354743648356) (lf 7047094345) (lf 7047094345)) (node (lf 15638257893) (lf 7010591487311040937996) (lf 15638257893) (lf 15638257893))) (node (node (lf 9597722763) (lf 3293511) (lf 1153035866164822072) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 1135043454465704056) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609573945543) (lf 124807320944660) (lf 122609573945543) (lf 122609573945543)) (node (lf 16040911055) (lf 8560117990604973473806) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422773267) (lf 3219847) (lf 3422773267) (lf 3422773267)) (node (lf 16577405095) (lf 14630469676) (lf 16577405095) (lf 16577405095)) (node (lf 103367511432038389123694614) (lf 1022438072698765348) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2040053) (lf 140747823333398) (lf 2040053) (lf 2040053))) (node (node (lf 18144022454287) (lf 139647037456428) (lf 18144022454287) (lf 18144022454287)) (node (lf 17114325167) (lf 119859250413626) (lf 17114325167) (lf 17114325167)) (node (lf 69825364451407) (lf 1130525565012131902) (lf 69825364451407) (lf 69825364451407)) (node (lf 1711436586065756268) (lf 8117423161029972967450) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 1153018272770555942) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 1144027564110495822) (lf 2751782949) (lf 2751782949)) (node (lf 13893214411) (lf 1022401787203895308) (lf 13893214411) (lf 13893214411)) (node (lf 892971) (lf 1153042460281896972) (lf 892971) (lf 892971))) (node (node (lf 13758472331) (lf 3277145) (lf 999913479102775376) (lf 13758472331)) (node (lf 8781442908838841073806) (lf 95668115193886) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712209) (lf 138001460477974) (lf 1712209) (lf 1712209)) (node (lf 15906513073) (lf 8191246159524894654478) (lf 15906513073) (lf 15906513073))) (node (node (lf 2214797333) (lf 95666437472263) (lf 2214797333) (lf 2214797333)) (node (lf 12416622745) (lf 112161863598126) (lf 12416622745) (lf 12416622745)) (node (lf 1549287205854838808) (lf 103365904982064) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16712130791) (lf 990888681219162134) (lf 16712130791) (lf 16712130791))) (node (node (lf 52228882882575) (lf 1035923580867362862) (lf 52228882882575) (lf 52228882882575)) (node (lf 13624713411) (lf 9298086866831360507980) (lf 13624713411) (lf 13624713411)) (node (lf 140202699514015) (lf 140752723689542) (lf 140202699514015) (lf 140202699514015)) (node (lf 14093884496544902398014) (lf 846773497706709024) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1630343) (lf 3244337) (lf 1153022671488221232) (lf 1630343)) (node (lf 15637749925) (lf 1144034161046044762) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140365) (lf 140752723214348) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958059) (lf 972855590743359502) (lf 1958059) (lf 1958059))) (node (node (lf 113811198828687) (lf 3375461) (lf 8191345265104976052286) (lf 113811198828687)) (node (lf 3959857203) (lf 8486466131094915432478) (lf 3959857203) (lf 3959857203)) (node (lf 1761491) (lf 1022435873004388378) (lf 1761491) (lf 1761491)) (node (lf 974947) (lf 855771894291628052) (lf 974947) (lf 974947))) (node (node (lf 10671579275) (lf 10603446279) (lf 10671579275) (lf 10671579275)) (node (lf 105016045559963) (lf 139649654702126) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825608357357895706) (lf 124807187726392) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872496542763149099064) (lf 990896377800671254) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 8191210140627843104910) (lf 12080701492) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15369609413) (lf 8412679181188222074958) (lf 15369609413) (lf 15369609413)) (node (lf 107598678076773038304280644) (lf 6051171644292049518604) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195139) (lf 972880884343177248) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1253509) (lf 3522875) (lf 1153035865627951152) (lf 1253509)) (node (lf 26941055082509) (lf 17046757502) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 1022431474152505358) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941709) (lf 7674566188674247294990) (lf 1941709) (lf 1941709))) (node (node (lf 5436219409) (lf 3539307) (lf 8191345269503022563398) (lf 5436219409)) (node (lf 11363716797751741530132) (lf 1026919677798285356) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1098999269854691524) (lf 1022438072430329888) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2056419) (lf 936853181466918932) (lf 2056419) (lf 2056419))) (node (node (lf 14832378011) (lf 112159112134700) (lf 14832378011) (lf 14832378011)) (node (lf 4228341791) (lf 125356405981236) (lf 4228341791) (lf 4228341791)) (node (lf 191323345494106) (lf 108864268427334) (lf 191323345494106) (lf 191323345494106)) (node (lf 136904835801273) (lf 6493974574551758274586) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12013887651) (lf 981886982408585274) (lf 12013887651) (lf 12013887651)) (node (lf 127008023044291) (lf 138552827412566) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805324288199) (lf 990868890009649164) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195149) (lf 8560181050895361425440) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3293463) (lf 7969849213937586257956) (lf 1204357)) (node (lf 10846892702916925472774) (lf 1135019265344110668) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14564270279) (lf 138553901154406) (lf 14564270279) (lf 14564270279)) (node (lf 136904835915977) (lf 1153022669072302092) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403045515) (lf 3457359) (lf 882809993186279486) (lf 10403045515)) (node (lf 105015240155303) (lf 1144052852743716988) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609439695047) (lf 124809065988116) (lf 122609439695047) (lf 122609439695047)) (node (lf 16040714415) (lf 990895281644732430) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182836929063844724740) (lf 3441021) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135252682408114) (lf 16912449580) (lf 135252682408114) (lf 135252682408114)) (node (lf 135804653084887) (lf 1022413883576811558) (lf 135804653084887) (lf 135804653084887)) (node (lf 16980549813) (lf 855771894291628054) (lf 16980549813) (lf 16980549813))) (node (node (lf 34636831121431) (lf 837765197262700590) (lf 34636831121431) (lf 34636831121431)) (node (lf 4228325425) (lf 125356808634426) (lf 4228325425) (lf 4228325425)) (node (lf 52232641437727) (lf 140754334236734) (lf 52232641437727) (lf 52232641437727)) (node (lf 141304224653501) (lf 1153030366593335322) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 303109) (lf 3211559) (lf 140750106181670) (lf 303109)) (node (lf 3288670245) (lf 1026938371710943318) (lf 3288670245) (lf 3288670245)) (node (lf 13893198019) (lf 1022413881831981068) (lf 13893198019) (lf 13893198019)) (node (lf 811083) (lf 828740400520003598) (lf 811083) (lf 811083))) (node (node (lf 43433863667727) (lf 3391835) (lf 140751985410136) (lf 43433863667727)) (node (lf 1450033) (lf 98966650126366) (lf 1450033) (lf 1450033)) (node (lf 1513254010252492816) (lf 124809065988118) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 17248690353) (lf 1153040261392826382) (lf 17248690353) (lf 17248690353))) (node (node (lf 5972959257) (lf 783713205506916382) (lf 5972959257) (lf 5972959257)) (node (lf 136901614280857) (lf 113261375242286) (lf 136901614280857) (lf 136901614280857)) (node (lf 14564384969) (lf 1022421580829409328) (lf 14564384969) (lf 14564384969)) (node (lf 17114783959) (lf 936849882931986454) (lf 17114783959) (lf 17114783959))) (node (node (lf 105014166282395) (lf 1135002772669693998) (lf 105014166282395) (lf 105014166282395)) (node (lf 14161633475) (lf 9150566957436944203852) (lf 14161633475) (lf 14161633475)) (node (lf 1144036915530023070) (lf 1044959922079203408) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 141304358756543) (lf 1153018272367902752) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 335889) (lf 3391797) (lf 999902483181191216) (lf 335889)) (node (lf 8560118009301034123428) (lf 15301927012) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724082885) (lf 1022401787338113038) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056363) (lf 5903651735997144842254) (lf 2056363) (lf 2056363))) (node (node (lf 7600842271574581174406) (lf 3539301) (lf 7969930296323065118788) (lf 7600842271574581174406)) (node (lf 1482931) (lf 136350046027806) (lf 1482931) (lf 1482931)) (node (lf 14698602707) (lf 1022407286104293408) (lf 14698602707) (lf 14698602707)) (node (lf 811059) (lf 855780690384781332) (lf 811059) (lf 811059))) (node (node (lf 14698111123) (lf 1035914784640122910) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029098) (lf 9372080992216517935150) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610379350171) (lf 1022431476971077688) (lf 122610379350171) (lf 122610379350171)) (node (lf 136905775456473) (lf 990899676335603734) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2214846489) (lf 1035926879402246196) (lf 2214846489) (lf 2214846489)) (node (lf 56630687883331) (lf 9298140911126400680014) (lf 56630687883331) (lf 56630687883331)) (node (lf 130307497435301) (lf 8190993956846249820172) (lf 130307497435301) (lf 130307497435301)) (node (lf 3416479) (lf 140750106132512) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1384593) (lf 3440961) (lf 1153043562209460272) (lf 1384593)) (node (lf 11068532859376786292748) (lf 1117018060974129252) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232238784583) (lf 140752723230734) (lf 52232238784583) (lf 52232238784583)) (node (lf 1957999) (lf 1153009475066789902) (lf 1957999) (lf 1957999))) (node (node (lf 14026940559) (lf 3391859) (lf 8560262142076933308496) (lf 14026940559)) (node (lf 101716973740197) (lf 12482723884) (lf 101716973740197) (lf 101716973740197)) (node (lf 134155184259268) (lf 140754333990944) (lf 134155184259268) (lf 134155184259268)) (node (lf 1859763) (lf 990899676335603732) (lf 1859763) (lf 1859763))) (node (node (lf 12684894349) (lf 360453) (lf 12684894349) (lf 12684894349)) (node (lf 8523341855) (lf 139650057355316) (lf 8523341855) (lf 8523341855)) (node (lf 1810651) (lf 118759873077336) (lf 1810651) (lf 1810651)) (node (lf 9187586568371679461560) (lf 8117288053041151606810) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 29140078370853) (lf 12483354682) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466154191170060422) (lf 9298194958719975735382) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076843046387410583718) (lf 7010483400919983849484) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326221) (lf 8191345248612301635616) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204359) (lf 3277083) (lf 1153029267752779812) (lf 1204359)) (node (lf 11745435815) (lf 981897977524863054) (lf 11745435815) (lf 11745435815)) (node (lf 15638012101) (lf 139654889193596) (lf 15638012101) (lf 15638012101)) (node (lf 15638241449) (lf 7969849200743446724620) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624369291) (lf 3244369) (lf 990896384243367998) (lf 13624369291)) (node (lf 131403519221903) (lf 837756396002181150) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609439662223) (lf 17181925396) (lf 122609439662223) (lf 122609439662223)) (node (lf 17248936145) (lf 7305766415188206534670) (lf 17248936145) (lf 17248936145))) (node (node (lf 1243022086067363844) (lf 3359103) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1515577) (lf 1135033558256893996) (lf 1515577) (lf 1515577)) (node (lf 999917878962176198) (lf 1022425978204897318) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2023543) (lf 999887084514967574) (lf 2023543) (lf 2023543))) (node (node (lf 52231030448159) (lf 963865986695086126) (lf 52231030448159) (lf 52231030448159)) (node (lf 175926021652528) (lf 139650460008506) (lf 175926021652528) (lf 175926021652528)) (node (lf 140202699612375) (lf 1022439174357893188) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445872513900345000124) (lf 6789140497428692369440) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1613957) (lf 3375405) (lf 1153040263003439142) (lf 1613957)) (node (lf 7046832169) (lf 14630469637) (lf 7046832169) (lf 7046832169)) (node (lf 14698504331) (lf 1022421578413490188) (lf 14698504331) (lf 14698504331)) (node (lf 1958125) (lf 140747017977870) (lf 1958125) (lf 1958125))) (node (node (lf 81605370723245044590043142) (lf 3539291) (lf 140752388063326) (lf 81605370723245044590043142)) (node (lf 3288719377) (lf 8043618172535514284062) (lf 3288719377) (lf 3288719377)) (node (lf 14027448521) (lf 17181925398) (lf 14027448521) (lf 14027448521)) (node (lf 1153052362329948336) (lf 1153049057485979662) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 14564139161) (lf 837756401035460638) (lf 14564139161) (lf 14564139161)) (node (lf 32439015923739) (lf 119858445107246) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885001) (lf 1022431476434206768) (lf 16711885001) (lf 16711885001)) (node (lf 2023639) (lf 140749836845078) (lf 2023639) (lf 2023639))) (node (node (lf 122608365609119) (lf 837768495797583924) (lf 122608365609119) (lf 122608365609119)) (node (lf 55530505183301) (lf 138552156323916) (lf 55530505183301) (lf 55530505183301)) (node (lf 811075) (lf 1044959922616074328) (lf 811075) (lf 811075)) (node (lf 9445881521099733975230) (lf 7674674284960909033504) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 598057) (lf 3178809) (lf 8117423173124600873008) (lf 598057)) (node (lf 3959808043) (lf 16644104312) (lf 3959808043) (lf 3959808043)) (node (lf 114912724033677) (lf 1022413881966198798) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501029) (lf 8117261024846317568014) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214731791) (lf 3457383) (lf 8560262135479863541828) (lf 2214731791)) (node (lf 1532083) (lf 9150620975343705309214) (lf 1532083) (lf 1532083)) (node (lf 14698569875) (lf 103364831240224) (lf 14698569875) (lf 14698569875)) (node (lf 2056437) (lf 936849882931986452) (lf 2056437) (lf 2056437))) (node (node (lf 102815008776339) (lf 1134993976576671774) (lf 102815008776339) (lf 102815008776339)) (node (lf 9224227823600260169882) (lf 8412634130898297126964) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675210) (lf 1044959920468590648) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956283609) (lf 990906273405468694) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10805829777) (lf 1144013270325116980) (lf 10805829777) (lf 10805829777)) (node (lf 98531217821732469624815622) (lf 138552290541646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003056068993060733092) (lf 855760899175251980) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3383707) (lf 7969849211738563002400) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1646761) (lf 3178821) (lf 140750106329144) (lf 1646761)) (node (lf 34637904994343) (lf 1144039658604183652) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232104534031) (lf 124804904730644) (lf 52232104534031) (lf 52232104534031)) (node (lf 8523735119) (lf 1153012773601722382) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879587985) (lf 3252619) (lf 1153049061915164752) (lf 11879587985)) (node (lf 9002857885867424759972) (lf 1117004865827602476) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232775721031) (lf 103365099675684) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389599349) (lf 999920069864292372) (lf 8389599349) (lf 8389599349))) (node (node (lf 103364831690892) (lf 125353251864620) (lf 103364831690892) (lf 103364831690892)) (node (lf 69823216607263) (lf 9372062981116543303732) (lf 69823216607263) (lf 69823216607263)) (node (lf 16980353229) (lf 124809469460574) (lf 16980353229) (lf 16980353229)) (node (lf 1007707) (lf 846773497304055834) (lf 1007707) (lf 1007707))) (node (node (lf 88255274378863047984037892) (lf 1116994971095728186) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4899528773) (lf 136354072559706) (lf 4899528773) (lf 4899528773)) (node (lf 57731273498697) (lf 1153011673955860492) (lf 57731273498697) (lf 57731273498697)) (node (lf 3260687) (lf 6789194542823244169252) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 155659) (lf 3277077) (lf 7010591500505180471332) (lf 155659)) (node (lf 125906229469349) (lf 13691297868) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973286981) (lf 9298276025712291807322) (lf 5973286981) (lf 5973286981)) (node (lf 66527500738601) (lf 7674638245168773726220) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5033271307) (lf 3211591) (lf 1153030368606601272) (lf 5033271307)) (node (lf 91276186993368266130636814) (lf 1135033558861054054) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912858300615) (lf 124806918242324) (lf 114912858300615) (lf 114912858300615)) (node (lf 1958095) (lf 7010591488410552565774) (lf 1958095) (lf 1958095))) (node (node (lf 1812111379) (lf 3473785) (lf 1812111379) (lf 1812111379)) (node (lf 12819308723) (lf 1026938369496236076) (lf 12819308723) (lf 12819308723)) (node (lf 65426780905495) (lf 1022425978070679588) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852564533) (lf 855768595756695574) (lf 7852564533) (lf 7852564533))) (node (node (lf 120958896832652) (lf 138547391594540) (lf 120958896832652) (lf 120958896832652)) (node (lf 140200551866543) (lf 8412643141396086767674) (lf 140200551866543) (lf 140200551866543)) (node (lf 52232909938767) (lf 17181925564) (lf 52232909938767) (lf 52232909938767)) (node (lf 2056379) (lf 855787293628678170) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1335443) (lf 3326241) (lf 1153043561404153892) (lf 1335443)) (node (lf 15503581351) (lf 1035941173053407310) (lf 15503581351) (lf 15503581351)) (node (lf 5302231115) (lf 1022395190134030348) (lf 5302231115) (lf 5302231115)) (node (lf 909421) (lf 8191291194421656813580) (lf 909421) (lf 909421))) (node (node (lf 81000834017446539126980612) (lf 3178841) (lf 999907981544636486) (lf 81000834017446539126980612)) (node (lf 131404458745999) (lf 6641611579735509680158) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125297806) (lf 124806918242326) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906709681) (lf 1153025967741452302) (lf 15906709681) (lf 15906709681))) (node (node (lf 2214797335) (lf 3506559) (lf 2214797335) (lf 2214797335)) (node (lf 8120639513) (lf 102266258800686) (lf 8120639513) (lf 8120639513)) (node (lf 1777753) (lf 140752723427366) (lf 1777753) (lf 1777753)) (node (lf 8523800663) (lf 140748628738070) (lf 8523800663) (lf 8523800663))) (node (node (lf 52228882915343) (lf 1026916381478387758) (lf 52228882915343) (lf 52228882915343)) (node (lf 1597507) (lf 8412643151291691417676) (lf 1597507) (lf 1597507)) (node (lf 140202699579599) (lf 1022435875957178438) (lf 140202699579599) (lf 140202699579599)) (node (lf 69826438225983) (lf 1153011675298037792) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 581639) (lf 3408175) (lf 8117396151526836600880) (lf 581639)) (node (lf 15637749927) (lf 1026940570868416602) (lf 15637749927) (lf 15637749927)) (node (lf 51132458688525) (lf 1022438071088152588) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958115) (lf 103363622649870) (lf 1958115) (lf 1958115))) (node (node (lf 96217938911371) (lf 3342685) (lf 1153030369009254462) (lf 96217938911371)) (node (lf 11879702673) (lf 112160789856286) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 124807187480602) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 990876586591076372) (lf 958547) (lf 958547))) (node (node (lf 10404224882845061103626) (lf 963857190736281630) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 94905178124557991190806554) (lf 126455514972206) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232909840411) (lf 140752723509296) (lf 52232909840411) (lf 52232909840411)) (node (lf 13872496543863466033208) (lf 882809985133166614) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 855771900802187406) (lf 12080021509) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 15369543875) (lf 9298194953222417596492) (lf 15369543875) (lf 15369543875)) (node (lf 1859747) (lf 140754334580840) (lf 1859747) (lf 1859747)) (node (lf 17249050873) (lf 855787294031331360) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1384583) (lf 3440955) (lf 1153029268558086192) (lf 1384583)) (node (lf 12550758539) (lf 17046683653) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132676) (lf 1130507969604599822) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315497005) (lf 6789122473134578204686) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957261) (lf 3441003) (lf 8560226107782356140102) (lf 5435957261)) (node (lf 1482805) (lf 1144009971319816236) (lf 1482805) (lf 1482805)) (node (lf 16443482329) (lf 1022425977802244128) (lf 16443482329) (lf 16443482329)) (node (lf 2023651) (lf 104466221613076) (lf 2023651) (lf 2023651))) (node (node (lf 8043618172539877081226) (lf 98959536521223) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 138551150198964) (lf 117659824472116) (lf 138551150198964) (lf 138551150198964)) (node (lf 1810525) (lf 138001461510206) (lf 1810525) (lf 1810525)) (node (lf 141303956185305) (lf 140752253059094) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 11476967587) (lf 927843786880041018) (lf 11476967587) (lf 11476967587)) (node (lf 127007486189767) (lf 125358687682646) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563847118798886) (lf 855760899175268364) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293449) (lf 7305793446681575456800) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548899) (lf 3211543) (lf 855787294299766820) (lf 548899)) (node (lf 1026919682161262724) (lf 1035940071326973957) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7047159881) (lf 138553766936676) (lf 7047159881) (lf 7047159881)) (node (lf 136904835916005) (lf 7231952416195958210572) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10403029131) (lf 3342663) (lf 8191345261806441168952) (lf 10403029131)) (node (lf 97318524510375) (lf 1135043454599921784) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912858267791) (lf 124807723646996) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911023) (lf 1153022669206519822) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 3375485) (lf 12013756563) (lf 12013756563)) (node (lf 12819259559) (lf 15301640236) (lf 12819259559) (lf 12819259559)) (node (lf 122610110882003) (lf 1044959919126413348) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712114357) (lf 792721498568917014) (lf 16712114357) (lf 16712114357))) (node (node (lf 34636831121435) (lf 810743599364210734) (lf 34636831121435) (lf 34636831121435)) (node (lf 17114325151) (lf 8412697184591615311930) (lf 17114325151) (lf 17114325151)) (node (lf 52232909873183) (lf 1044959920871243838) (lf 52232909873183) (lf 52232909873183)) (node (lf 1711436586065756252) (lf 8191210137324945391642) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 1089541) (lf 3260709) (lf 8560118003799113007142) (lf 1089541)) (node (lf 3288670247) (lf 981902375571374166) (lf 3288670247) (lf 3288670247)) (node (lf 13758980291) (lf 1022405085738827788) (lf 13758980291) (lf 13758980291)) (node (lf 909411) (lf 1153043559793541132) (lf 909411) (lf 909411))) (node (node (lf 13758505101) (lf 3293529) (lf 140751448539216) (lf 13758505101)) (node (lf 8781505959783715651726) (lf 8486285987109820284958) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1513254010252525640) (lf 124807723646998) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 17248886993) (lf 1153030365788028942) (lf 17248886993) (lf 17248886993))) (node (node (lf 3825410069) (lf 98965106622469) (lf 3825410069) (lf 3825410069)) (node (lf 16711622837) (lf 8412634127599762243630) (lf 16711622837) (lf 16711622837)) (node (lf 12691900403601495359512) (lf 124807187660848) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712130775) (lf 140749299908630) (lf 16712130775) (lf 16712130775))) (node (node (lf 52231030431767) (lf 1116988374025961518) (lf 52231030431767) (lf 52231030431767)) (node (lf 14161584323) (lf 9371873843126332932172) (lf 14161584323) (lf 14161584323)) (node (lf 1144036915530088654) (lf 140754334302278) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 14093884496544365527102) (lf 7010555469509138186272) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 598023) (lf 3260721) (lf 855787295105073200) (lf 598023)) (node (lf 12416589993) (lf 1144034161180262490) (lf 12416589993) (lf 12416589993)) (node (lf 51132458639373) (lf 140754333827084) (lf 51132458639373) (lf 51132458639373)) (node (lf 1859787) (lf 990869989521276942) (lf 1859787) (lf 1859787))) (node (node (lf 6420178585566483398790) (lf 3391845) (lf 1153042463637340222) (lf 6420178585566483398790)) (node (lf 3557187603) (lf 119857371365406) (lf 3557187603) (lf 3557187603)) (node (lf 1794259) (lf 1022439171539320858) (lf 1794259) (lf 1794259)) (node (lf 974931) (lf 828752495148040212) (lf 974931) (lf 974931))) (node (node (lf 12550660251) (lf 10604306462) (lf 12550660251) (lf 12550660251)) (node (lf 103916399583387) (lf 9371972905825460846638) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584816600607743361050) (lf 1022421581366280248) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141303956300009) (lf 999903577189629974) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 999903581619609742) (lf 1026919680013271092) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8412634141899923931268) (lf 8486466157483194499150) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280612) (lf 7010402336126691033100) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227907) (lf 990895282852692000) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1384581) (lf 3350935) (lf 1153040263674527792) (lf 1384581)) (node (lf 59926403915789) (lf 1035953267547095140) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 999877189246369806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484325) (lf 7969714093854136991758) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731956877) (lf 3285391) (lf 1153042464174211142) (lf 9731956877)) (node (lf 11363716796102272647188) (lf 1135006070465789996) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 120960776290500) (lf 1022439171941974048) (lf 120960776290500) (lf 120960776290500)) (node (lf 2056403) (lf 990896377800671252) (lf 2056403) (lf 2056403))) (node (node (lf 12684845197) (lf 112159246352428) (lf 12684845197) (lf 12684845197)) (node (lf 8523341883) (lf 126455917625396) (lf 8523341883) (lf 8523341883)) (node (lf 191323345494092) (lf 124807858847814) (lf 191323345494092) (lf 191323345494092)) (node (lf 9445854497302812360920) (lf 6789122479731647971354) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8338730055520019054755) (lf 12482723845) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023109831) (lf 139652339056726) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608413863) (lf 6051252709085342334988) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244301) (lf 1153030366995988512) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3326231) (lf 8117423166527531106340) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 1144026464464650316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 139653412798566) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915945) (lf 855787292689154060) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476787339) (lf 3490127) (lf 891817192441036862) (lf 11476787339)) (node (lf 97318524477583) (lf 1144052852877934716) (lf 97318524477583) (lf 97318524477583)) (node (lf 113813078204559) (lf 124809468690452) (lf 113813078204559) (lf 113813078204559)) (node (lf 17248936169) (lf 999902480899489806) (lf 17248936169) (lf 17248936169))) (node (node (lf 1243006692703223812) (lf 3473789) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 135252279705766) (lf 17046683692) (lf 135252279705766) (lf 135252279705766)) (node (lf 135804250415303) (lf 1022418281623388198) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007269) (lf 936836688792256534) (lf 2007269) (lf 2007269))) (node (node (lf 52229017165847) (lf 918829990421299246) (lf 52229017165847) (lf 52229017165847)) (node (lf 4228325409) (lf 126456320278586) (lf 4228325409) (lf 4228325409)) (node (lf 69825364418591) (lf 1022425980218163268) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224522429) (lf 8191345245313766752282) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 565253) (lf 3227943) (lf 8117459196424061763622) (lf 565253)) (node (lf 3825541157) (lf 1035945571099918422) (lf 3825541157) (lf 3825541157)) (node (lf 14698537163) (lf 1022418279878557708) (lf 14698537163) (lf 14698537163)) (node (lf 811051) (lf 855761998686879758) (lf 811051) (lf 811051))) (node (node (lf 81604190059559036492267526) (lf 3440987) (lf 999920076172542044) (lf 81604190059559036492267526)) (node (lf 26941189365801) (lf 8486313008707584557086) (lf 26941189365801) (lf 26941189365801)) (node (lf 1513254010118275088) (lf 124809468690454) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1153052362330144976) (lf 8191345238716696985614) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 5973155865) (lf 783713205641134110) (lf 5973155865) (lf 5973155865)) (node (lf 1116994424494424216) (lf 117659421818926) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 16711885015) (lf 1130507971886301232) (lf 16711885015) (lf 16711885015)) (node (lf 2089207) (lf 990893079265738774) (lf 2089207) (lf 2089207))) (node (node (lf 122606352326811) (lf 1144009971790233646) (lf 122606352326811) (lf 122606352326811)) (node (lf 8338874188302428700867) (lf 125358016593996) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1144036915261587614) (lf 140752723771472) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 140203773386943) (lf 846777895753285664) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 598033) (lf 3424565) (lf 140750106263600) (lf 598033)) (node (lf 1400875) (lf 15436128358) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 1022405085873045518) (lf 114912724082829) (lf 114912724082829)) (node (lf 1663147) (lf 6493947546356924235790) (lf 1663147) (lf 1663147))) (node (node (lf 7600842271574514024582) (lf 3359079) (lf 8191291225207982391364) (lf 7600842271574514024582)) (node (lf 12550840499) (lf 138549069316126) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 1022408385615937568) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 990888681219162132) (lf 679987) (lf 679987))) (node (node (lf 12550627467) (lf 1035914784774340638) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 102266661453876) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733373595) (lf 1022435875017654328) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775456441) (lf 990900775847247894) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214846481) (lf 1116991672560844852) (lf 2214846481) (lf 2214846481)) (node (lf 56630687948871) (lf 125358150811726) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074085041039229124) (lf 1152999579327774732) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3482023) (lf 7231979448788838760480) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1646737) (lf 3473729) (lf 1153049059767681072) (lf 1646737)) (node (lf 11068532857727317475340) (lf 1135032459349426276) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535523106831) (lf 140747018821646) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735143) (lf 6789140487533087719438) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715085) (lf 3424627) (lf 8191345275000580702288) (lf 10805715085)) (node (lf 103915996995749) (lf 1135009369000722476) (lf 103915996995749) (lf 103915996995749)) (node (lf 134155184308420) (lf 1022408385884373028) (lf 134155184308420) (lf 134155184308420)) (node (lf 1728691) (lf 999907975236206612) (lf 1728691) (lf 1728691))) (node (node (lf 14832377997) (lf 1089580) (lf 14832377997) (lf 14832377997)) (node (lf 34638576082975) (lf 9371972909123995729972) (lf 34638576082975) (lf 34638576082975)) (node (lf 139103053766861) (lf 120958896332892) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056315) (lf 8191075029336124031002) (lf 2056315) (lf 2056315))) (node (node (lf 55528894308389) (lf 1026922978548154426) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489772093574) (lf 9372081014206750490710) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076870067985174806694) (lf 7674566187574735667212) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162383) (lf 1153042461624074272) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335431) (lf 3178785) (lf 8191291207615796346916) (lf 1335431)) (node (lf 15503532199) (lf 13825515598) (lf 15503532199) (lf 15503532199)) (node (lf 14564335817) (lf 9371981942711529554020) (lf 14564335817) (lf 14564335817)) (node (lf 136904835899593) (lf 8117423153333391573004) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7453250302387237781643) (lf 3260753) (lf 999903583498125374) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 10603560990) (lf 96218744414351) (lf 96218744414351)) (node (lf 131406606491791) (lf 124804904730646) (lf 131406606491791) (lf 131406606491791)) (node (lf 17248936113) (lf 7674701296663068655630) (lf 17248936113) (lf 17248936113))) (node (node (lf 10256524826167014998022) (lf 3383707) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3825639465) (lf 1135043453861691436) (lf 3825639465) (lf 3825639465)) (node (lf 1108007568621101266) (lf 1022431475763118118) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 8523817079) (lf 140748226035734) (lf 8523817079) (lf 8523817079))) (node (node (lf 17044242358287) (lf 981880385204600878) (lf 17044242358287) (lf 17044242358287)) (node (lf 175926021652512) (lf 9371972912422530613306) (lf 175926021652512) (lf 175926021652512)) (node (lf 122610245099679) (lf 1044959921273897028) (lf 122610245099679) (lf 122610245099679)) (node (lf 9335178535360133824700) (lf 846766900636844064) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1105927) (lf 3440941) (lf 8191345251910836518950) (lf 1105927)) (node (lf 7046897705) (lf 14630821978) (lf 7046897705) (lf 7046897705)) (node (lf 8043708269824413548682) (lf 1022424876948422668) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941731) (lf 693632409685639182) (lf 1941731) (lf 1941731))) (node (node (lf 81605370723245044522893318) (lf 3178845) (lf 140753059151976) (lf 81605370723245044522893318)) (node (lf 3288703017) (lf 102265185058846) (lf 3288703017) (lf 3288703017)) (node (lf 14027448465) (lf 1022405086678351898) (lf 14027448465) (lf 14027448465)) (node (lf 1153052362061512880) (lf 87963077885972) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 1269787) (lf 837756401169678366) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909034) (lf 9150566940944269787182) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16711884953) (lf 1022435874480783408) (lf 16711884953) (lf 16711884953)) (node (lf 2039929) (lf 104466221613078) (lf 2039929) (lf 2039929))) (node (node (lf 105014032031887) (lf 918833288956182580) (lf 105014032031887) (lf 105014032031887)) (node (lf 11953832472922519257092) (lf 139651667968076) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 811043) (lf 140754334449752) (lf 811043) (lf 811043)) (node (lf 9408965512754617893054) (lf 8117396142730743578656) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 79791760605869320014184452) (lf 3277113) (lf 8191210149419573297200) (lf 79791760605869320014184452)) (node (lf 11745452195) (lf 16912449541) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301325) (lf 1022418280012775438) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693645) (lf 8191048001141289992206) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473615) (lf 3506535) (lf 8191345268403510935620) (lf 3288473615)) (node (lf 1466531) (lf 9298194927933650157598) (lf 1466531) (lf 1466531)) (node (lf 14832836819) (lf 124807187529760) (lf 14832836819) (lf 14832836819)) (node (lf 2007267) (lf 990893079265738772) (lf 2007267) (lf 2007267))) (node (node (lf 120407194820755) (lf 1144001175697211422) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685107381) (lf 9298077846437966217268) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029675162) (lf 140752723574840) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283577) (lf 999913472794427414) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 88521290481808) (lf 1144013270459334708) (lf 88521290481808) (lf 88521290481808)) (node (lf 98531217821735768226848774) (lf 139651802185806) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003074083391570215076) (lf 990868890009632780) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178761) (lf 8117423164328507850784) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7379454317793767374980) (lf 3195205) (lf 8117423177522647384120) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 1144039658134208519) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232104501263) (lf 124805307432980) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735087) (lf 846773496498749454) (lf 8523735087) (lf 8523735087))) (node (node (lf 14027071633) (lf 3375481) (lf 1153042465382170712) (lf 14027071633)) (node (lf 1098981675520925874) (lf 1135019264605519916) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 52232775720983) (lf 124807187562532) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121131109) (lf 140752387293204) (lf 8121131109) (lf 8121131109))) (node (node (lf 120957017735308) (lf 126452763508780) (lf 120957017735308) (lf 120957017735308)) (node (lf 12819325103) (lf 9372080995515052818484) (lf 12819325103) (lf 12819325103)) (node (lf 1810637) (lf 127555966140515) (lf 1810637) (lf 1810637)) (node (lf 1007675) (lf 7010555466210603302938) (lf 1007675) (lf 1007675))) (node (node (lf 88255274414891845003001860) (lf 1116994971229945914) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416071) (lf 138553095848026) (lf 5436416071) (lf 5436416071)) (node (lf 57731273498665) (lf 6789194529629104635916) (lf 57731273498665) (lf 57731273498665)) (node (lf 3326223) (lf 846773497975144484) (lf 3326223) (lf 3326223)))))))
set_option maxRecDepth 524288 in
private def p37908 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30445db91d317f11f963f2811711de201a93ac5332333017c8cc88aca4df49bc3f15273881604d429984b724e322ac937c8fd113949b66dc8653007a00e42358da3189e112c505526b80920aca416c8fd105949a653e8a8100fd497e3c3925f06cd499e3c3832f06cd499607a807ea4c7446c1ce5261827a01fa5e8c58d17a1497e37686e50e1e18643b882f90bb1497612d8342a4b71a241575259825204dc28552578f02160488a524f8686493c2a8525589aa0ecc1f844f7846a07ea277c4ef0dc213da929c16b02e63f7a928c2e505c647228ecc7830d264762927c86d10f622f2926c7830e661a2c3dd51a78f0a15cc8d351358f021c4c89a524b81fa077a451c9051145441e2679106912f232c44b5249827a093c923c10100fd491643d886c91bb23c446e48498c76212443452438d0202d4920c2b9051548fe1f785f0a47b247443187ab8ef61eac368833ea477458c48751698efe0db40a19239068218e48b4523986da447a8d6c5bb235948de39286770f5148d607980d0a467193c3798562a4630f5c2f2522f878600b2916c24f066d48ae25c84a4a2531e1c3229128a4530ae41d05227885a119a912c41d00fd488e21884cf0ae2158a910c78722220d6c88982e305ca473290fc3630f0e160433591149033242c40c521da332017a888c7870cae0994133911090c32324430521b8bde18923eec7dd1079486633686b6a42f23a431d52158d0a1ee2909c6890555484639a87b8a41f1de439387aca3971e1c37b82e305ca472c2b249118f0e157c37b835c8fab1f54488520d85ba46c28ddc77d0852198c8dd520b8fba243c3c6520984c21962903d1c90cb1481606684a6a407053c8f552018dc61bdc27851ff844e17ca8fec91f116547ee3bd87aea3f30fbc88651f78cfa1eba8fac3a123e724444898872a2d71de448e89210fba1f5448788b522d547c61338161238947be0a791c587021e1c8e251ed8e2613c28d5c78705ba46aa8f5c78705ba0e041ab51e989a2134c01651e78f0e0e243df51e584a20b22291c73d0635147629186e90a39478e21c8435005947863bd878b23bf46bc8eec77b0e4a19dc3d545e98b7617a28edc5c30d1a0fbc39c85f6a3b30e1c3dd51d7871a1eea8eac5c30b8e08a2471c7dd11c618ea45dc63b121e247c47147d98fb222ea8e9c6630ad247462c6877b22c21e2c48787dd116624748a851618b1a10ac33e877b0d861b1c3d491610a91473e48988b4a39b10f48e5c43b00594726219842f005945868b088b4876b02741da81110059471e46d8922a38b0b741ae51c38b8a171c01651c189aa167c2b251bf8e4e164c3d4489191e222428dec4cd0a4146ee49087d5116a24743ee890f0ad21e2c3638548a3731dec3d551b785ba1e1c1c08261234546d62e087110cde17628d9c0b3094946c639e8314a35f467c48e484b8dee14923edc7db109521963bc825d0512211442387dd0faa243c432878d0d920cfa3ebc77b0fad236e48288da91cb239431d51ad87ae17a23ebc25906e61f5a424c8f111d11f5e3d889250fae212415c8288a3570e041aa51a989aa1cf42cf85248f531dec3d451a78e261e628d2c13d066d468e0a7835ca34322cc8cfc91f121d46764788848a33721244788924a33323bc3f2519785c20c528cac3ab07e5464e01e809308b202c2182c03b0482079410642fb85f61b8c18251919006463e4868820a31b13542af518b85ae0d528c4c2d50629443639d910c8a1f143c28a86f8a30f079410551858e360bfa8c1c04d076210b41f85181891213127f6c5c10b8a0f3a7f4cfd908063f8a7f3cfe71fda0ff47f44fe7880610247f3517f892a0ec41f8517d83d609a28bcd17922f60fdc1fa848d0756119a8bdc4110826119a8bcc495221545de025824500fd146e21886588a33146c28c86f8a2eb013420b807ea2e705d4181482b921a20aa8b8c13903bd22164858884a2df1de48b6854d068222cc36487dd121e1e4a8b6c77910c621ac3ee87d9121e22ec8b5c54b0a9a1b1c3158792a2d31b5c2a75167884201fa314c6290f26243c3ee886311e60cfc31b86d88c5318a431686d9067e23dc4828866a2cb1a542555163923e218a8b0c7d51241443e8878564a2bf425470b844b213145763bd83790cfe09743d7913d068544ce2dc87070cc244ca8adc2d7060545662e085d6a2af204447e87faa2ab1cf437c51538f0a10c42b151518ef619f421587a90d9e152243cc7db10f1453e20d876ea29b050c1a3514b8f2218b419f51498f0a13542cd84370ab9451e3c284d50b3610dc2b251458b820f342ef51438e0a19943c651418f0e0b741aa513f8ef644fa89cc77b22721f74487913110ca1f54490913f8f5a1ebc36186270f1944c61a086c9226144f6490913b9226219289cc77b10c624741a086d10f5944de166833ea26b16043cc513383f21742898c3430c5a1e32897c77b116622d43ee87d5121e24843c586270f5144b62fc8744a257050c12e854b0dae0d1a894c2dd06b5449e3bd867f04b21eac892c63b1242239648988e4a2471bf4331878ca2431c041918746a23f1df40a18342a23b0ae433f8373073a1eac88dc8712233247c48e51178cca1e4288ac7130f3d444e2b186f706b544462b1910f89b61374016510d8b861a3c11385f6a2170ec41fc51098e6e1efa883c5730ab9) (ReplayFast.packedGroup 6 0x48f2869d2ab2141430686985cb218122564788894a55b0dcc1b78992a557172c84a493585ba01bc03080170bc208a43bc87250cee477c3c6837306ea243c49a891f0a46059448e899d133e4aa62c487a8a54f00e400a8013030e05f4952c55502cd482e9058862a547246c43c839ca3bf1de48ef878ca543144437c529f8eda13ca93cc1f924f14a7616682eaa53724a48ee5299899e13d294ac03b25270b5c1af8302a51f0bac469c8d311e22162946c9d924db1c3c93652798e0e16e433082b904b2173c139883f91a2241441f4d0185723402937c64d0d7949b601d82d524d9211648f8844a4db0cbc1804e63845a34926f7c29305320d726b0c05f1ac202aa6e6cdef007200ec6e680e31cc537be01c803b1bdd3f0e34287ba9bdf037406d8dee9f3b1a0c2f94db98b5648526d1c03b007a3e747e185cb1f75344e8b188709a0309641444c4f899e15d427a48ab8b8222aa4fdc2dd062522ae38586190bad2196035806f059114c62988039007a194c455846b007200f44328a06915714c44fd86b312ee00e401d88aa940723c446948ab9a92344c1368c4e90cb36e46d1844b189d1fde020890b0fee02e2413c7830f0e0a641c947e38cee17923c5c8fd0fc6017a3bbc8a103b221bc41346dd896a49bc02f45318a621b7493689fb0c4619243c586bd10ca280c68085f90eee1bc4455876d1b5e4a326dfc05f24f207ea6d7c7030cba16e418081f10b9e1e3467ac8d1120a2452523c7f71216207c0ec48ab9b721b74372929319ea03ac39f8dbf081604d425a889d11fa22ac29945318dba1b9493689fb0c4619243c586bd1a024a4c308873f08e636e467a80eb148e1dcc6df81350a620fdc94780f3252914c66dc8dbf081611cc37786e509f214c445588fd113a12dc290844107e646540128da30896313c07c80b0948f36e4523853b00fe03cc63c928f08f2144c6e14a479b7211cc3c2878307ee36bc23a8a46a52f0a541145295866601fa949d2771a621dca6e3c8a7101b242c4064d318272371a680c6490ca6012402684a51a021db465e928f1a6123d648988f50db14a3e6dc8daf08ee31e2698c6ef009a1b942908a1b1b7e14046d7478b90ca280c4fd85f924da34c436e87030cba16e43bb86ef09e613c41dc85670b9a234448289150f151f963f2805e97ab07645ea8810a4cf499c08b928b9152200e4868802a4fb15a45df5267880e14ca6cac05f0146358694387e09a631acc3b68d9501fe35846988d489b2b1db435986231b29463e2b48a089b2b35846a48d0100fe04ec698c39b19e9340602586e50de20c5a5e8c10502412e8e5d18bdf0b0e2fba5d1c5890b1a2f2a5bccc01144b2f4c2c98be2940727ec311926d0de21b9432486dd1a021af45018773144a2de45d186e50dba1dcc3c28783097e49f25bcc6e50dba1dcc5bc84bf174714fc03f4b798dca1b743b9853717a11fb68c787ec96530fd42554a038c92340435e89fb0c4649b432a8a0306d22de4199807f01ea0abc3c187871a622e8c1b98b289a630dbc9454b7986d21bc43728b2180960c6a501c9fb0c22188c432926d16420ccc5014b218c92340435e84bf01ea27ec3b686110c4617e443285c90b721e143c187770dde1b9432a8d9524ce0cbc1848211055a2de49478dc30b5e4a445aa8b21057234c2947c6ef0dca161428f8bd094071db42dc87850f061ddc37786e50f0e01fc8ba8a4b152e280c54485210cee1c9451c858909920cbc3d889db12460b34941c70711ef241447b86d890ab244c42a4bf791fa22aa5f2c90b0fed2f864558bd591fa208a5e8c7850f062f446048be10b0e2fda5e8cbd517a22f925eac5890b262f52680d283251d2de63c38367163a34045bc52918e4a19dc290851f0b0a0f443d891c70bc94a3e37286dd0ee60cbc946c78706ce361a680c1f91a014a0e3c1928318394a2e1b58b54a513226c943c90d0fd94a0e3c28bff13f61db435986110c4649b437886e50ca6192460a853f14ca01fc07992830b0a16342538bdca507299403f82c716962c54392867724fe1f5a93bc13b1b8f03f403f4a2580960c5a4fdc86524da1bb437286490dba1ae435b8771144a093c08089fb1b8e01fc8bb804d0be634a454449fb93f6371e01d803d1b8e344c2e58da293f7040436e86e50ee2093c15a8a2500fe45dc32486ed0dca17cc02687030cba1b743b8831d0f061ddc3c38d2913f62a2c1b7839d23e61e32694cdc71a52178c6d7526d8dca192436e86210d6e497e20f876e90cb21946c34a258dca1b743b7813d0ee1219637286dd24ce1dcc4328a25027633d2512c8650dba1b9493387710c42188c92f8c0f19ea49dc32986490d7a36e493680fd00fe45d40248daf094a31e423b8a2490cb1b7437292670ee2497c3248d6110ca4a0c94386bd24da1b9436e87730ee2188c31086110f0a1e0c29b8bf914aa2f9c03f85891b8616bc37886530c921e1c36e806301e612941b383f5060200ac10552878d660e6c6a452858086203c0905277a4ee49ea941c6dd0dca499c940c53f0ee5219637286dd24ce1dcc29f86dd0dca499c3b8861124be1e0c60f8787173e35843108623181e1bc4934839b072e35241638b4f163619ec332886524ff084c18b527d8a6e291e2d78dc2948b291c522807ea4f7294c52a807ea4f320ac3f052778f0a1e0c25f84c317ae)) (q (ReplayFast.packedGroup 6 0x173a2e8c5b90ba14b2e02492ca84d71e0c1354fc38f063f0a91ac04924693e762e18f9ca41712e4905515b8cda456a92ac04d24a948563c19214a4231e0c90851158f0244528cac04d232946fe33e91bea3831e148e0518d8f0a46328c5c787231545fe026917ea30f09048c34229809608a21fac04d07e90fe602683f887e701341f943f1809a0fc21fbc04d07ed442e026910a8f7b1e0c3de47bb8f061eea3dcc7830f711efe3c187bea2131e0c884420b8076082a2b0c7850ac1157e3c2855e86bb1e1c1ae45658f0a15922aec7850ab9158e3c28562a20f1e14883479d8f021e720f7c5c703dd0ede2e283b681a7012406940d78092035a2fbc5c30bed035602480d4819f012406740d180920342058c039016117662e085d88bbb17042ee45f58b8617d22f9c5c30be517c62e185f0841300ec104421180760842106c03b0419083e01d820e879f00f41e743558f0e0d521abc78706ad0d663c3835886b71e1c1ad51438ef2450a2edc5c10bb5177e2e085de8f3f1e043cf479b8f021e6a3ccc7810f314b3602492cc98131de460452238f0a488a77bc03b1ded22ae33488aaa4671e1491951d5809647527f6c03d1fd91f2e3e58010a5bf03a40768fbc8dbb0ffc36e52dd819e025c96dc0990cb1045602f811510061f8296cc3f50b8a0ecc37c52d38df2044c96952d78ca2099c13286f925ab135c26c802ca5a719449695267826200dc93352d38c9e027c8e152d19faa41f41cd9056a59f061c0c0808f0161179e33b85e6a59b03d424592cb81320342964c26106fe0aba963c04900960ab2424c5c3044e2122962c70b0c321dba961c66103f209ca960c2dd0702148a95fcbff0b222b5a604c77d0ef6302291fc72f0d0e170c308923ea57719ec39287b0a5031c349405093a1260e6c7fc51a38666468a8a7cbdd0b262fb22ebc70b229e175a594c02508722ca295cc4cd09e54ace5ee858d17fd4a6e21c80c9013d482e343842d094d476638684cf0df1468e198807ea33f1cc431183310ee13bde033801f041938ee77d8e3b08ee3bda7bacf751e36067c738515b8d0e12e435e51378e1a14f43b7501d8e620ccc18a486d90da21ec94d49398ef2482a48ec25d11670de433f88638ef2467a3eec7dd10c51ebe2dc88cd10a6173c17585f9063a1dc23c6c7030cba14c63bc878c852b170c424426b8e563f0a030c26b007a22ac030926d139d018653087790cba1c0c3c6890f123e49b448e853100c21ebc13589bb06ce0dbc8518731052914c6030826b0a6249b434489dd0e56475a3d7d15b0e622984298806104d6407489b82610ef200f445589cf0e0619743c6890f123e2474459829505ba0d748d191d902b624e431889c506ea16443d751d986ba468c09f815b127227141ba85910f5a1b3c2a8429586d247744e985c30529407639591d89a1b15a4686426b85ce407413583671b0909ae030837f00c2407437391d90c9e194437a85c314c21c1401e88ab007214c41aa835d234605cc237826b141629f44a88a6f0cc647fe1ba91dea03b298417380610a6240741b38689007a22ac39891d723fe4acc53e89f706de428a959c03b2566404c85181f906de25a295bc859108323c442051ff8e0a00f44558369052a47fc382803b0cba4acc8ef901303f225fa959c03b2576262a8ffca7d256625f214ac6890c2217cc14a92b4a183404c77482e920f94076030826114c21c14344803d115614c439891d705ba0dfc8d1826b14fa25f44a8866506ea477c537861123fd09ae1358a6906ea252a135c65d0e0a00ec01e8a6923be406c86081f90c2225fa030d01d04d6018417383670c8e1bcc36f806b007a01bc4aa82c9253e1ae2030c26b0dce170c530853100c200f4455926d255e273c4c789d313ba197438192b69bfb01b403581de92ab00ec49acc8b19fe0ba46a6406194c21c1413586e70ca21bd42e1803d115614c495792b900c20da41b9835d134e26ac32e893480c3361438285c300d6004c0308d9307020d340678cd3197631d40cf89511bfa255295cd2b914f94af61eb8da8a57326dc035803b00de0b244c581f9057233e2135c26b2039456e1af915aa5631a1c35c515b80761c3c8ad5137807627743879292a03b49b44e44fa7a2360e7a0a3c819028d37f632e91de8f1f1de43c748e984ba44da424c6110e5a3e72135c8491f4e2984382803d115601ac03782c9256a09ac4d3897d14de0dcc33291de84d7197495c81f90b7201ac03782c90e0a1de401c803b007a1e34809901d1bfa401448b826b057223c40bc89ab11d2409433b863b089e10942378996909314c43988fa7256200f4455884914f94ac6036806b242a3f0c0de81de90930b9c530806b007601bc29885b90cba4ac41648367256a2122958c73100d600ec03792af136e0b249584fa7807a22ac7d38a52a56719948ef8a6e9f4f1cc4530870505ce01ac03785310cba0b2495a92b306ce3e9c32e85b90076212642492bb83f2404a424c017002609a43bc898b12d2258c4bf868504ba0b341b5867b0cb20cfc2128848a56701ac03782c90cba1c1495792b31f4f4ae40fc803b1f4e401415c839923be26aa95cc70512c625fc95bc37323bd4ad630886830d714ace035806f059200ec4db92b193160ae40fc9004a55f0e0c7e152ab8e1a1dc291ec4c90b12152a8cfc78d233e) (q (ReplayFast.packedGroup 6 0x45529dfc2dd277d4f4607880d4a79f04649e6c803101d4f2e33f87b0a793067c73553c790ae0bb29e2c2dd06294f0e37e878e86af0b741c18356a7831fc440353bf86fe09841ae452fa43a14ba9dec71f0f5914be456852ea7770b741bf938ca773089c18d53b78cc61e429dac37104b24dba9c6c261271a4c0a9d9c35f25eb0cbc97a53b1924e24648fd87ad0c4e1b0c3c953af84ba48e29d6c73707061eea9d5c2dd0df14ea638d86f8a74722f43ec9245124e4e8a9d3c68d0e720fbc2f853a583f21c1c2e753a386f647ec3d686330da20d1a9cfc37d273d4e8636887b0a73f19fc8fd52f585aa4bd2481c7370d26240a9cec72111ed4e6e11091c892270ddc12e8912a7331c6437c539783f20baa9bfc38305ba1cdc9bf87baa72b1a4c1c387bea7270d7c8c5539186be4dda9c7c42b0d0212129c6c17306b94e2e8f18658a7131f6c31d5387a5ae0d6a9c2c7390df14ce63469338a7071c648ac53818e0a4de29bfc64d26fb0d740b98354a6f71cac3de53798cca1e4a9bbc2d706ad4dd68b587aca1d71a0487553738e3613ca9b8c26706b14dbe05a868105154db6465890ea6d710ac05a868109054da62fc85d8a6cf07b4016536580ee077a9b1c71b09e14d8638b8411079d4d7e27884ef0e2e0f3a9aec6390aa14d6e8d0854ca6b30f0c276535785ae0bfa9aac59906ea47da910c15b24414d4e0ad934aa6a31a5432c534f91a2219a9a6c4f50276106c2a0534b886215e42b1534985ae1be29a3c7d9124e1eb29a2c71f0dfa44ba9a1c65d0e061e4a9a0c5830f3d4cfe04b80d6a67b099499dc26723d14ce61f784a0a5db10c497653378e0a44ba8d3d1070c86469a99ac7330d161ee2999c6650a6144be89785490c5618c43c991af0f514cc61ba87aca65f189c3d4532da232152431887a8a657149c3a15329899e13b2993d1af0a614c960f48208a64703d41575321859a4c6298fc3ab07e14c762b884cf26370f3427a522f85b248bc27a53198a624c5e91d8340a62b1a2c3998415084617c2989c4cd09d93fbe7f98fef08ee39d2988d1cf0a914c3e1df888300bd4c3633787110f314c2e37f85cca6134474252489f913e23fa30fc57f08cd175e30f85d6a60f025406753058faa240246fc13d0a81236637f85fb0e8922961af835a912f1c343b7450d8856132446c88df239e225c4528551090a067c286530384c20d52971d2e30a994c061668340a5ff025406b523d8ce248f2849d09320e921fe43f83bea5fb10dc26792fb8aea157297cc23f0462179a97bc7cd0ff14bd638782fea5e70414091880d0fa14bc604a9234a5df025406852ed8ae24bae267855ca5d3198c3c9524f8ce2493a95dc6730e264aea973c6fd25cb198c2b492af25c746843c952e181ea035296ec69124214aee2c18798a55f13242b4929788521522948ce75032a394a939c249042149762158548a49f1c5c91ec3cd22b148c626a855ca42f1cac8ecc6910f71224e44991d7914614228bcc0f301a943ae12c88e08947192c251503da07a178c875515187560fd23d7c7070f5d45363bd92908dbb011c36e4d61806235826d7c7791b5d452e3bf924ea2570ddc89546298ef218a2898c7792295447602492dc9653006c594510f8f0a443a88bc7792261444e3bd911c8baf17042eb4def81d649ca6dcc72924611f5e33f87d69a6301348bc4bd18f0e444a48fc58d22a1244e3bf914c8bcf16ec2f3490d8ef64aea485c78523b124163c192ae92071e0c8eb48fd8f0e37ba474c77f11d123ee0218bd08fc716ec3f148f98f0636e2479c04b252d23c61278d3091df1dec91e48ed8efe497227bc03509ed239e3bc911691af107c8c043438efe0d0a2e6c5b90b9917962dd85e483fb00d40fe41ff806a07fa0fdc03503f50efe01b83be878300dc1e040a78062029a054c0310151028e01880a2814b00c405240ab806202aa091c043024504860218120823f010c08f41198066046205bc041016d02ee02080ba8173010405c40bf808202fa05ec0410179085e02282168433011410c4215808a085208ec0330239086e022821a823700cc08d41178066045a1edc04707b50f7602383dc87b3011c1ec43e1808e0f821efc04707bd1eb63bd87ac919f244c46748cb923e239a44fc91f11ad00464778010907323bc41c482f91de20ba3f8c8ef0fe1213e477884e8ffb23bc3fe488b91de227a444c8ef11151f3e47e87ce906f23f441b481191fa2042402c8fd100921ee47e888890b721ec42d484390f6210a452c8cb11492386478921691a324144814857920a215a463c90511a121be43788c6910721bc44148b190de22c2450c86f1141223e437888e9193232447048519192214241dc8c9107520c646488308f9b24343e648c1921a230243fc90d10fd1f2e48587ca9067242c41946d991f61b62475c8f90db1239e47986d88c7723b431d47e991d618ea3f3c8e70c75017e3f4805e8fc31f9c02f47df8fc2017a3e8c7df00bd00463e880108fa71f4c00847cf8f9e00423e6c7cd002122d62c8837b02860d0436b877b068618e436886330f62248448988b50aa147de3bd91f6867f1dfc19f43478efe0d1a1a0c77f06810d163bf83448f271de43c947918ef21e42891c77922451ec63bd87b08a9b1df42a645518efa15422a4c77d0a91152e3be854a8a9f1df42a745cf8b72) (ReplayFast.packedGroup 6 0x94058404f809a013c6fa942f00720ad4a168fdd07f6338467194231fb610147eb83ab09c213a41dd9425232a145c28985eb0bde1be425980ef2836023406981cb0556043c9b344b39f563c547f082b51cd60ac40e7827f035a2ab21ddd42d1fba3b340278df5285e00e40f683fb0776094c3b691750a8203bc2888e6a8777508c7ed804f1bea50bca168fdd1f72507c239942d1fba10147eb8ecd075650bc0f6805b07f6150427c8f15020a12cc1e785d31f420ba408c8801101a0eec73593ff81de4ffa259cecd020a016c02b844109662274a1ac8110245508e0278df5284650be02d805707f63f8c7f4840d08123f6c7eb80fb08ba3b342628473091a123c7f08e6b0162023c7b98107034e4fc4912c117100a1fea1ddd42d1fba016c27c85131fc23c5408281ad0241078608786f8809f013c7d0942d1fba0fec0f08fe31fd210342048fdb1fae138427483bb04824894735848f263e465428b8f9ca44b3f8c2048fd71fd23b341fd851122a24c7c346873b0be5121e082811687773fa47f184091fae0eac2068fdb009a3b3401d942d1fba07b41fd8ce119c601fc07a8e6b07760f3c2ea851122a24c7c34684870cb215040f3872d0df20b541044511a85a3f7402d84f90a263f8478a810528690eee07a8e6b1d9a512ca1741e1809e3e8412681e10e2e1c6c10841e1809e3e84126942d1fba07b41fd8ce119c607847ec83fd1fae13842e983bb0df207a4a1c820c87771d5431287390a810786a168fdd03da0fec0f087550a2e15020f0c04f1f4207b4a168fdd07f6338467183bb244a3f5c0f0851128761be2288c04d0dee144496c860f0a8107860278fa1049a07b401d9175080a3f6c07a8e6b03c2082aa1dc04f1f4250e617b8fc6a44b0934a168fdd19c2338c27085d30df207a410543bb809e3e84126942d1fba338467183bb1fae13842e986f90fd707a410643bb809e3e8412681ed007645d42028fdb01ea39ac10481e18106013c7d0942d1fba015c02e83fb19c2338c01581e103ca07a47d586f904fe137c2888fdf07ea113c2f080a52872085a027c04f1d9907f602d805700ba07ec41888090fe6014608c80070145013e028804f04da07b41dd87eb03fa3f641fe8fd7244a012478a8e6b020a020ca2247eb80b6015c004800d288507f6027805103da013413683bb244a3f5c02d81fd100e0ef6a25811683fb015c02e87f1105e02ac1de81fc8777016c02e824704a63eac7dc81e305d204742f681fa80a3013c136805b00ae01741fd8fe31fd210247eb83ab1d9a01443f780a30156001c0048441022e0f3c40385c9105e07f2028c4091fae3b3401e81ed00b601741fd8805106e045c08e8007001a0ba4a248fb90bfa45dc10c8faa809f09b40278fe3081a3f6c07a8e6b01065132027d44f1fae10147ed80f51cd6020c1368057288e01d4a278fd7080a3f6c07a8e6b009e00341fe8fd904da50b47ee805d07f607f42e483bd00a217842f7943b1f55014603a8625097e14dc1fb404f81060ff47ec826d00ae017405187ef0fe61fac4168851009e51440fe404f87fa3f6402b8051009e01741dd87cb28a307840f18fab0bde08a413d82c2a89f09b4a278007010639ac07a8fdb285a3f7402d805709ca3b347ef8117089a201c3f880aaa89f09b4a26d4451d9a512e0828f14a893015c02e9445001a07f4a23c82d0fde028aa22c05b00ae3b34a21c0a328834f0408b543f820e045aa1ec3cf0e2e13c2a1dc05700ba09fc0418217014e50e69438834a86f50dc76641ed83da3f74a16c40b1fb6103ca16543785d24fbaa1ac1ad286723ec4078803022d50a600380a4a7df016c02e81ff0bda0472414c833105117b6418880883db3c5429c93ef1fb610147eb83ff1fb245442068fe30bde3eaca14868d0bc20fec1f584e90bda3b34082806500da01e402d805d19c2338c30683cf09c21394216866d0df211b432c81ed012200b416d820d1f42045c0f1880110660862a0ec083283950c694387f8a7df50a42398f151d9a0414039805728463f8c7f48409091a123c7eb8fe11cd606b4a1793ef0ff602e40408083016237d29f7c10500b64fbaa17cecd00b6015c220845d1bea020c08b93c1014950a629c94251fb650a47eb8409285b508c7f1542b82324f3409054298a7250947ed83fb263e508c7f4542780e61312a12c3fb07fe10147ec931f1fad508e3578fe4a843020c05d541d817250743fc541f8ece3f9240dc10b02920484408881aa83b4a1c052541b811a03bc06847aba232458c3d5541990e621c489d91190f55505e37a86e7062d50563bf941311c221a449287aaa8271b3436a9411a372503e89e833ea81b10dc2d18564a817092410642ff8e360bfc181824b041550263988312a80f06f4a02c0fd22e1500e3fd8811024150060f181ff043217242f08624a44b00f491253ff811a02c29fec58926894fee2c48bf8a7f3189c8dc53f799ea17329fac6d1067d4fce18583091f394fc604480b8a7df204408f53ed845e086a257c4af00ae12ca9f5c73b0bed4fa62058db4a7cf078c10c482781e60a64413911ca7cb15e42d953e38fc2232430553e1849e0b229efd2d50a3d4f7639291dd238e1f8a145c25d051545462089150a7b71c948ee88d927b3234449153d7853203cc1644b078cba199458353d58afe13c29e9c78705ba)))) (q (q (ReplayFast.packedGroup 6 0x55be093810b03162f5408f556d820e4a2e0988117251614b2ab5c3f707f201dc01280d2aad312741f8536582764d949b35567845a078c0ff556584a6092c2ec5563893a4bbaab0c4cd0a6e557e38684f2aabb049408281a32865556e444921d00020f62aacc4c52aaf19b42375555812e0a4c069519183b2464408b55538822127498f51678202459aaa8c037080e4872aa7c089016d35961cb8d64aa9b140465c554b873234baaa4cd2f07363532aa3c32f29d555160259416aa8703746365541824a54fe082811eaa7b29c48ee8a80aa571b9c37a831a9cc71b9c37a81b90635367ea958d9f080a36d267bccf71cc6343aa9dc135025a3252a9cc807022d54de0779535811a033aa99c0e32a630214051540b8b82171ca05552f81da037c636552d83760aca67bc239046633daa95c40d081236626dfc1e31b7d5496a9287deaa53038c0758c42aa4f1e2c3ef87ef00a3200c028552590060472a91c04118b5548604680d2aa3f547c6a1822f1a49547e11e82331a29540620a9500aa3b32442808c7aaa3723844348344aa3301d40398336aa2f01ec03e83369b8f04846e3852caa2b038c042818b01461fb63f681d8aa2717042e182530c4a01ec19b54eb8b82171ca755511a2c6214aa87c5cb19c954360938120aa17011c0218cb0aa131b9c37985c30b8a148428f848d07e5541e2118624aa0b030c253550386462d7295dc5c10b8e09341064feda5763fb2a80c5c30b8a144c1fa54ff863a0e72a7ec45b29f710641e754f98dce1bd42e185c7062a0c5c1c58228a9ef35741cd8d42a9eb33ec2e58d50a9e703ec26254f18dce1bd42e185c700f204f4a77c229062d497e37386df0842497a0b1c5931591057e0b1815f238553b62cc8bcaa57b1b9c323864f0de6170c024804d14b214942558a33257a2882a75c24b041953a638385cb05d528963d08ba31449539e66d8cd505d231faa72ccf31abe0e6c6a354e39b5236ec2808cb6a9c3090c11452bd8b264af2a6fc7c324295376388879ea9b705640aa802ca9b31a442d69108a9af16245c4521b882e486aa6ac0431ca546668cc852ca9a70ba471e521b848e486aa68c1e50411533e171826506a953362ef824d22b1386670c901104da4152a65c0f9020211aa3a9c7530ebe1be2a64c66d298f130c07b846ca98b03c498354c38d5a1a8432c54c180920742a5fc165239652fa304c60911922022a5fc165221e0d728e5c6f72395443e32b826504ce443aa5ec13f297713242a854b987064422a24c25302725122a39d47311fd52de218855ca93f092c10852b5852a4ad4a5b8243293d52de34186110d6d52d6279846309e120763fe881ca75313349d454b38e620c52360d3270f511afe360863d0d7d36e62dd8db8a96306ac73445538dee154c2ac911106b952be8d0854ea95b1e4c8d0925ca9571cdc9d554a9a60a1d1a8e5c565087a472a954c7272551529e39893aaa94b15f488a53ab8f0e4eaaa51c92311a21d0a8a2c7172289520e330832303f2520aa50c5a90a39227e44f85e4a93f0404164549da37218cc19f549b86464a72a4cc60d0d061ada908c685242123ae47088eaa7b34f648dc48f586460b3447a89010e89525e1268210a92b10741e7549386de096ca08549182864c02689cd130739523e3c18737291b0b5437c548b84b60cfaa44c3cd11554cee37b945d26760d6aa43c43108760f3aa42c3c3076d520e2e788cf0e8948f62bf83cd247a13bc27a8423290313342a048cf919e2402a3fc13b28fb03fc0ef547ba23246e2a3cc4cf0aea4d8aa3bc6e90ee951d6398832f231151ce88c87a8a8e31c14298546f82b6488aa36c5e3220951ae0ad946989aa4d2aa33c62300c201faa32c19f2839518e17481faa8c31a3c1555453a8a61f42238c105023111a6238864308d1517e075877709615176171826506b54fbe1fe83a9022e4fbc1df545b8bc6085aa2cc0230161515e0758823113a0764258818908e6506aa2ac0e3006204b408e88070fe2487400180a4a8a72034419811f042a062413d80cea8a3038c0188043020a1f92a27c6450cae11b2a26c6a50d321962a24c769066d511e3b684230c4a177ca22c76d288719a431247198e32177a254c88f102d128e25184a8a8771a2c3df48518fc22144161543980f21502880c0730a8140f681e9100a86f047c006c00d042950be2678575285b05442af5425882e0fdaa11c6db0dd213c2a0fc7370f71502622d84f0a7df220c4055367827615027f4c131287d3f8e39b87bc9f57458c671c871073d1fde04487f69097100c3c545fd85aa5022288c73d1096148a259c73b0d1e089c2f943198e2a1e7a188c3190dd60c421dec131020a140409141ed89c213a437c404f80ae016ca168fdd009e3ebc0f6810101e603e47ed8e6b1bea10140418fd709ca3b347ef844d014a1fbc40283bc83db013c7d781ed1fae10242028fe30d663f6a0f6c04f1f5e07b401e84b31fb60ffc2068fd91fc609448ba44b3809e3ebc3598fe9096611040278faf07f600f40f6804d00fe09247d082431f56078c1278fb9285e37d47f1805b00ae017476682e927de04742fe8801100e20cc3f88217014a09ec04080831cd6123c06944b3809e3ebc1fd803d03da013403f82491f42090c7d581e3049e3ee41d583cf0b9250da027c04f1fb20ffca118fda8777) (ReplayFast.packedGroup 6 0xdd42c887acad670dd42c891faa6234aa4264858926222482b58c2270e7612cc18985f9063a1d128c5c26123154e2634082b904b24e22b57c25f044207ba92ac4b3221a105c92a917f0ac55ab63c6890f22c64464381865d26320d0c368863323715aae32e87030b9d473637b82db239a15929fcc71f0dfa21cc43887d522324fe429856a9ad46536c2af856109ba5a9e21e802cad4b08940f756a389b610ec2ae535b885215a49ad9342a71310ac9c4936eaa37097433d877f2a355a860fc968d2d3f5444a4d569d857209649615673921e18ccb39569b8b22050c8fd87ad0c6618c4367914aad3344342599697882e0fc2b4ad143235e4e7a971c4290ad24b8ab49c84312355a4699391b8ad1f51c491d88e8ad1b0b34a455401845a5002a1ac1252869519e3109466a70f1e1c9c3514d8b764532892c77b22494d862669360aae308dcab84be1826a2f82b45c1272b5d4c3e1fe930eaab7011caad5191825a4642a41c707290548f638b923c8a1b163c28652d78f0e4b5a96cc04d25b144ae3bf912a97ab042c5ea56118e3e5842ac3c0892b0d5a26a6b8b8ca8cb036ca325451824e5142a23c253288d504e20c84c48c5f18bca09531d8e2e4c72b27c12f2c9d591e20c964684f304bc13c558981c256229ccc5c12731563e208958eaa2b049ca8a5687825a045aa0ec0db2839516e119945aa8c708dca3154458846511246cc72111b157ae12695ea841b0934106562b86ca58aab42c13b2b49562e20e958aaaef1cd4abb55638382558a2fec32f0bf936e633c8db8a93319a4a4c542181b65082b41c24904154be639292f88bcf1c942f348fb824a23ea3f1c7250fc523e639a88f891e7090c47949058e6e2412b32c0ef2cc955560799554a9ab0104a6a552181de5482a6cc38f29b150ee399943aa94b19cca52531f88224c7a8cac4112329461e01d9186ad031a5406682b2a24b16ec89291dcacff0e0c8a0564185b65902b3ed1c924a2054c1ad549b8e02526ab3dc40f251559e61b58d132af54dae2c7936aacef491448d878eac631cacb18567583ba076c03f5673a2c60cfab38c4310af21582b37c58d0a9959b6313862d28214986127926087770eec1e7566b8e2e1772b34c413091a0fdaaf5c41d2bd5599e44588c4accb0234a0d8695019d598e39c85f4a70708249c1820aacc31c2c2ec42a584c60a9496d565f81ea1244b2ec1c125dd596e34386bb2cb3190c25356578d2a1292106c5d30419595609b878aaca703cc98356518c9a195c255564f85d20472b26c7f11189592e22084c4ac930634aa75647807a03ec22e807f00420f3a8b3c25122cd591604e809b0cb1590e38b960683c3023c07d81e0ac830b64016563f812202c2b1ec02b041558ee08084c4ac73124407a84c4ac6f1a1c21696358cda19629b0d42309e213bc9b0852088a7198c214856908a558ce39a8fc2ac631f1490a53498f0e4d22b17c69307221eeab16c3230f1a4c1446c562b8b060c62b14c15702a6470ab13c66d085a482cb12c2932c4703cc88e56218dc21ba43b9561f88260fca880cbe5101a02e4003811e856301dc88042a98562193415446cb8d9a1b2c31d561d87024e42b0dc79d0e121c545b854dd8cde5372b0cc92923f5585e16e9302ac2b03c497756138dc60c52b08c6fd0d81583e34185f0ac1b158c0db855ca463167c918560b8b4a1ef2a9fc1052a7d58260928486ac0f19a42ec56058206045ab01c07900ea077a0f0c45d0161044608881e0ac031134affc0832bfd45163389144abff036c05255fd85c2044aafdc1e304292f5606e8bd48fdb1fb405255f9882a01faac4c0892b1157de24e81bb2835209690e882503b157d624880f501a157ce3fd80b8abe3130c1e755ed884657b2af7c0410fc912a625483dcabdb04ecabf55eb8ba61892af4c13d2b51579e20b83f4abcb108c2a0539985aa4e62af0c13b2bc1578e082812509f250caaf0c0f12bbf06ec0ef55dd88ba1312aedc105024a57664028116abaf039c22695d5810a0292ae9c12d032e56baae8c7350b4e55f25eac12703162f5409055cf84a601faae6c5752b97133c2b155c9827603c40ef55c78276077aa9fc1252a7d571632184aaab8706dc0ef55c18106036c05c55bf827603fc0c481deab7b1864addc6690d7156e622080b0ab6f04f48bb553f822e2004406953eab6b1504135c7c504d556ce23984b0ab6310541f855af820a4642ad6c30b060e1be2ad5c24d22e92586267855e92bf25844af807eab53094c19b55a7900a0472ad2c41f0a81568e023884aab43005400e807eab3f004c00d807e80a34a1c028559d889e0292acdc07300ee5202accc41f01fe1312acbc3ad079d565620f848d0a260fc2ac9c89d11362014943942902314c3e02383a9261d56461298624aa1b065ca86558f875645441f8958d8d1a17ca049c12d287d024604880930cb150d60829434ab17174c1e754d184825342ac4c4770171561e0cf827f016d1f9601987e4ab0b00cc098840b0fc9560e0df9306ab031334292557f807203dc03f448b8916124c32c557d8d221efaabdc36b11d155e637e8530aaef169c9ca52dd86de096c3d5429d8b4e4b72149c293053a1962abac10727dd55ce07d8457012602c213cc10705d20462138c2710c5a09e25f0c1d917c214b2ab8c1e3107620c40fd82b90429)) (q (ReplayFast.packedGroup 6 0x60be57a914316ad4d063399340a6db16e49b69342b05b01240e3582b807a00e423753c7a78e2452c14c6af08cd4e1626a9384b04f05442b0582584ba603ac11c77f04b65b62918c4310aee48c2b6cc4272db160862d294beadef1c442ef96f7299920fe41f92c2ae6f1cecb9b581f86fa46e2bdcc6732f7160762c281ccb0371f0c482541186f219fc12e9410b03313549e9431986ca0c62c0bd2050cae0abac0ac0b30565244e8b188cc868f050c3bf8913068e219c31a8550b0271c541b2879ab023066c748580f8d02109c471571f88565c7ac06c73730171eec3de86910b61475e8eb8922b01345240b69146a2b319a48ac580784420c4ac02c6f72df610ec2b256a7ad465a9c2ae5803a232458ca4e580182b210f42b257ff844248d2bfec67d0b321ea2b7ec5bb2df95fee2fd93a48bd319dc2f448b384b6199445957f98b122b2abfbc2cd26da51c2bfac7372fb15fce1bb968eaa3716eca8d57f181e20342bf7c59d2dd15bee16f96faafc70544bf157ed86de44e2bf5d0b5217e1d0483e57e98e221762bf3c7350df1158621b8560afcb19ac3e187988ac3168c2b057e38b3e4632bf0c3230e3e444abefc6672f955f7617b86f8afb715740b98564afb31a143df57d79f4e4772beac6570ac55f4e33f9796afa3056c8a357cf80760c0abe6d13d11d95f2e33e842728295f262d296e8af8f458cb4657c586e65ebabe1cfaf1e56064c74053b585724ed2be0c66b0f3d5efe1c581d0af7b033415453a3828616449d1854aaf77165c5f157b98aee1e7abdbc6872f6b12e435d57a38ef65e8abd9c363240523be2c4934711dd5ec6066920aaf5f19fc8dc57ada3ba2fa2bd5c38b2d615ea639d8f9caf4f165c56754ed82b64efa0b1d4ed0b2e058aa76d4ed15955e7633f979ca3130e2c8c457a585960cfa31bc8670c6d5e8e31786d911ee491431bc923293918be31b862eaf2b5e545ce97a186e62c9abcdd79b2f4216642c88bd2af4330042c78bdeaf3f0d7cb0b579d8cfa2cd2b3bd67711d15e6e56c8acf0b1a2b22904c68924115e662c68b84af2f1994b48561d829e587226bc51f0a3a135c1f9579586de0dac5a6579384860b22bc8c0dd2add5e3e2dd842b2df95e36b13915aae23147c28e86ef0de6136426b804d2e215e2e3c1869324115e262d2976eaf0f16848ec560b8e6e0e3cb05578582b64442bc1c737071e3f0abc0d0bd1d3206b47a244658b4a0e240b28464aeff0d3c32c549186da5242bbec60d0d75479e39a85ab23cd5dee0a89670aef30db41a144db886215e49a5923309b61374b88d7110cb15dde33684b92dc95dd67518f4d03263f7abb9c4b9085a11aabb8c42b02860db42c7914aaedf0e3c884576d871e5dae2d59108a6d307c43889368aed31a44a5c5715820a0494b8a5767872216b4abe5765857259e2bb1c1d302fd5d861b19616aebf1a2c2f8575d86d60c8c7d5957aa50b1f340929284aea71cd43499752aeb71c4433785deaea716acba95759807a00ec2ef575787125d02baac6932ea70e443df575180c600b2558c36d06d62ac2ba7c43108d95bbe332933305720964b778916ae9b16ec33c842b11c15d2e30684b2a73b16ec9ce57498e7a0c5aba3c6ef0de658daba2c6e705ba0e048e28161164205748e152d78e7a4b5aba1c80511395d060a79390ae7f03a4b9ec23d10495cee8b19732ae73193c37c452f881e14ba387c72f0e1e0b5c96b88a4a39b0b648e657378d1a17c2b9ad6410df14956b4c92552d455cce31b86d5067d5cc6109831aae5f1cc4387832f0ee95cb67d89046ae5700e40bf545f8816517a944d289014951de3709476914b0b5c452572982ca4712b93c38506b15c9639685f0ae471b8c3758774ae43067c75b571f8d022382b8ec5f909655c6e025804d0bed20e610a883910253ec67d8905ca5134a24258571983ca08a23f6c08501c61fb2b8bc39507363f7ab8ad3cf023d5c4e3908744917b16ec45e56af85be5abab88c26304be00b2b87c43724095c3611085fcae170e2c9dc51b1871646c27d8c3971f615c261b5970784ba0d0ab82d41d04e95c0e0088812ae0316ec33c88e0adff135437c56fd8cf2238a1e2c02b078a5332b7dc2e100595be612d8273256e526ab7bd4d105be148ab7ac73b0be930162598c04ade7153c31cc63906855bc639d8227062d58ae339962aaddf210413a4d139a265a32b76d3ff02fd18d631a88f6917b1ca447b48b78d161ccc2f943478efe22dc45e88f7248a18dc1a356eb8286452a286c3d70a1a36e2b74c693071a4422b73c19b1d015b96216846c805300a40b356e3815e11a2b70c6430d75146e336851aadbf063474556dd80f201cc16456db81f202c2b6cc66711c15b5e7348f13035a3f42b6ace711e3606b47fa51cba3963d0c0cd8e46a397065c0c98e96a21f443c8e5835a88cb0d7432686570f7e1ba42b2445988b2119432c56d38e5e147ab68c72d0be55b3e74a8fcf03263d02b0bc37f2c2d5b362128658ad9701341f6802cad930b748d892c12d8f091411456c58c96159244fc89f0e894c2632686510cae4c22a30c22728c14ee639d93b8ad8701240e749119222195c2b05235855648d415956c1804a0342b5fc46908da00f48e456bd8c56153aa66c5df299a0822b5dc22100595ae61ba8597241d481634a9204ad6f09841c2835cad6b) (q (ReplayFast.packedGroup 6 0xd7c1b1815b029e054c0ab8b7118322ff456a91c30cca1c141ba8c1b0d265ba42c292e3177658dc336923527365e2a8d6c67923596496c909923ac2e2d22c90cb1332422dc452e837115aa296c1b98c1b30422ff4a6c8bdb08561df439b970f05ba0da4c918c19029e0d7499e91432756245c38b90eb1819648e1b897b315a964861b483712e822b52897c5890e4e44bab37c42b2cdd636e2c2858f2afa2f6a908c585242263ba9a3d3470a995bfe33f83730f615bc62b3854d085215f45dd52318f0a5bfa365d2310e4e2fac3928c1323f22f6c33e868f0966170c3d0825b0da21f24306836f0f0219aca458c0d0cb2491433084250d9548c63928c130b861c9c5f5871d0da21b0c52e8a5b0caa48c45a484b3221a097c13185f907da4b54b7d86f90e365bc45b8831d0c1a4a3c60652318cae1c94609872717d61b4436686c306f219fca458869248a24a48fd858531b62f6c2cc858d304622cc56a8bfd177648c460c591f8dae1b1c319862712720cfac1fc6d70d9e1b1cb39c36f2cdb59b4c1f96730a6164764878530b2370ddc4818b48aa0b1c6c01d8300897712eca825919a47661c2737ce6f03563c62c3bc42d30ed645e1b89388ad8b5b143df59158bf636e2c89c4c902861542c88c8ed24761e32c87d33323e648a2875c5b921d560963bf9824b21b079c134563b8d6e58ec35c590ba0ce172c802590981e60a5cbc9561583665852c83c5fb0fc564161b79690b03f19fcc0f590384ee0394139532da3fa4cb2875c66121d50fa61f484a0afab056cbea88a4b2034864bbb915b01f24792c7fd0cd03323ada998c71f266163f61b793f4b1f719fcc7cc37323f563de0b88466b1eb0ddc1a158f384b223929d8c7d927614fd68fd87ad0c664fd2c78c25d2e3d63be2c58beab1db01dc03d81deb1d705449a5515d8b0a4572a00c83b10625002869d0d3201d4f3e0828125279d4e863bd867d084e2384434892527420cfac74c66111c15ab61b796acb1cf46bc3c658e5af0e2ff2286c7290a19638e2c592aeb1c31974a565789af1216940a896c4b1bf5c2491d9578b1bb10dc2b258dba74e1abc99c46a78d4e1962c6cc3e90a49051e0a38800b1af19b490458d5adba492ac5cc42b3171175e38585d6b1a7186435f45d78d0a1cac2eb58d183323ae2c67c4a1319b10541fa58cb886e16842ae58c9878e5beac63c71309e949263e393de8baf19a430c95bd258a175c35b92490ee13e9e1ba8fa7277963169e09608b18716648fb58c1879213bac5fc4771ec1573e21095ceb17b3aec0c98f68b1770c8c3808744b17319f498858b7886e61cac5ac66b0f8644d2c59c4370b46441ac58c5ad242d62be3988774b15b133cc5458ab82a2488ac54c15128195fd61c797f4b14f1c7c3d458178bf22f42a50c57f2655176638b85d88c3f19a421683cd0972187a9efc66b2269148e0f5831687cb1cf42d48695019a0e2cbdf81cf302e148c110821d314a4f7ca50851f01360f9437b82af11e20c52c52c13b00fe105420f84a28a470e2c2d485110a465a041f482632df5605e066869501fe03f4c0b58a387ca128ac50c4cd0a6e147aa1bc6bb0d7e19ac3e44dbf845a36fa408c811106e50dac4fc083016d6276022921cac4703ccb11868701a9626e3848798b133106c01e804901e64982c4bc7c90d71625621697858972119a3cfc79f0af65e12b93c261029e5c9a928c66d2d6e1bd49289208b1271c6c18158918b164b92c47c35f26af1c6c9ab521989721a1c90c535184c24d42c46c4c90b0e4972229c4070816114ac45c3cd09dd62260f885f92369621e27784d1079d621608287e4b10710a4470588186ca619ac3fc58129b961263168530916b0dec45a57fb8cc25feabc7c77d2f1d48263c39208b0430e24c1043c58ce20f1228dc7850a35561e06f9586aefb19a4bbe57738e4e61229c2c785270917a639285e8ae8b19b4bb9570f8ca25d12b52c5a32e1d4e9616f96a497a319849d2479f8af60d8c0ad835b0dc61e7c5e85453808a514a917c6e3245d173e2fd85cf11b14a3e33093a503f24a3ac3ec60d249d233e33085fb274a233c46c5369825a1f923a4c85711a20bac9b48748b0f708ac10b5879883e1312bafc7332ebd61de25c84a0aeb319bcbac45db8c1a176ac3ac7dd067d61ce06691648f3f190c3cf4ea19fba064c75058638112618aa15c105285561c612e833ea62f4c5c3c7584b8e72612ac33c71330cd61be883986d8c864452c35c57b2fc561a620791988b9f233c2e74cf599ea1e4ac33c5812f8161961d583ceaa5b06f4a965863833e206ac30c6870949617e33e96d8aefb1a0cbbe532b8e2e493c1e685f9265613b29c5c687271561762ba89609b8f04ac6e3585b8cda13041e486bb084613bac2cc3cf09e91e763bf867f04ba238238ac7150f3918de4688636b0af106c27a544584a65112c2ad3ff2db610e425345cf8dfe197c2e758538562464ab4dc5752fc522d645a913d2d356146922892910d61f6426485890f62613e3188550b09b15cc4b0584b87de1492c24c67d0b261ec2c23c6430c961ae2632c0b518c96116056843308d9610e32a82aeb08302d42cc8ea4a71f02d49c7583facda5a42c1ec4370ab960ee12e9834a70b170c9c258398d0e5e32c1ad835067d60dec118924b06b48ec3c95833ad1e2ad2c18c66d3055) (ReplayFast.packedGroup 6 0x4e661818b990d96306c1b78d9118321c4c2c097c116260d945b8968d248a24a4790521196260c0c5cc86cb18360dbc2c48d9118323c84490913b2d1a62045b846cb9b2230649088ad50d964e2638997e4a423364460c87c32f051b2e6c88c190f861b2c3ec83031732050c90896f09b23297452d93271b222eec9c4856727321bec382870316e2303433883cd228a13d410284d323d24724056846ea7334e242b3939915aa4c9c6c88bbb06062e6436587d90e6e0e3ca6c97d917b616142d5842b17d613242a898db1692240c336947b0a622454487978f18265a6425983c3085e60a2bc7c4c90efe22f419e978eb1b74c9c9cc8ad529b22f6c1818b9906d651ecb9dc77f0a62245c487973b31e122ee2dc865d11761e329c4d39915aa4c9c9c48beb2d7b16acc7a539986062e6436587d902864e648b4924512361e3c3c886c72d794e66589856706062e641b68143264e36445dd825b0cca23b4c888869248a3034420891b228a14c40f886c704ee5dc4050977717b524e649c83449b2315a433184290d961f641818b991b222b540a1854d0a9e636c36386d706d24c626c8d91f0ad2198c1818b990d961f6436487050e062dc46068b1304b64e645f5988d17b6364419f924512361e429ccc7830e6a13349cc591f8ad2198c1818b990f26243c8b1991f0dae13245f585ab0e6a5d4cbec8b4906d261c2c8fc56908521b2c3ec85490b0a4e245f598f58e6a0e3cbec53898d961f64c469388b1df0974c7a58c995aa609c5ed58218b861704312581b86062e641bd99250b32165c5ed914917d5604e267948ead770d94be05327a64e51ee3328b12a64f306c1818b9906de4c9a9cdca0317a14c9e60d947b0cfa2f6c33b8c130cfe2d241818b99323e5d2c8fc8c0d17d61c0c39393272f46165c165939aa8f7306c1818b9928f6218aa07c25b06de218e43196bb0d92503ab5dd1b90d86218aa4ecad506da5a34589547b84b62c4a9c4d4d917b54b5e166949c8fd3197c38185690f251b2e4938919162651ec9c487e916922dc4365914325ad51ee589886b06062e6448c96bb169255ec1b5947b30e15aee4358303173224644818c1b06de5a34a45947b96e21b249998c190cd6604a9cdd70b15a91fa643583031732249c48c825b0efe4e245a486cb18361e0c39b87c318324ccc332878d0d8a1b24606833f27325d2c6c884cf18262f6c5fe867908561fa2365c30317320dbc365992523ba46e4609867d221a12cc5ed86af07de2fac2c4859717fa5a9456a538986062e64493886b12320dacc3886c90da24cccbe292d79832462e3e18c1a9e430c0c5cc836f32490ec62fb85f307625a5a762c7170b821cdc3c1864504c647a4a4786f9319253326c8c30317320db4a6c8ad49a670934105454785c609941ae430386064efc76283811e42151c1b18c188a8f2d246998c1b0cfe1dec7908b1304b23b14181939b14ba296c3c486650f923e446c8835f32562dc42c29143297e245c5fe854711c134ce762975714ba3b1452d982117fa1df41c48b4916260ae412c939b16e2462c18e951929b24f845ed8d33073a21dcb8f8665303630628c5cec507122d2458982b904b24e6c16e94d90e6e2f6c189868104260a2442387d522865ecc60c4f219d8a0c0c8f54ec59e420c0c16e8ec506c60d6c32292569d8b2c4c18193bf1692096416e8ad52736297452d8c191d8a2dc438d835f114a4b5c1ab8beb18361f2433f96b91f1624940c6919d24813b16589866506064efc5a482b904b22b549cd87052286245c48d8841233a21e4139839d063a0ba47628c1b0cfe4c9c0cd92409d8b0b741c187370626084c143818d1d893c8618193bf16924e6c5898f210706606c9c88c1916e21c14c874f2198362c4c9cd8c65243e3062632c67f2452643c43886c328f50c0e181815b17f9152e1368f208607462c1b18c1906be2dc43828b130cca04fc1818c1b0a96053c56a98db25c62eec1a78a5b14ba054c0ab91c30efa4e6c3c386852c6e2f6cb5d92ff169231949c456bb94b629748e187872c6e4c0cb5d9234b1b7636c39a98eea60710bcc6b518b8a96296c52e815302ae470ca67802d3242462c9819926b2432c4c2a5939b029e2b545a482b9209e5b74b29924b29bb3a447e381931e7d4c0e33494cf24124c0c1d686e32999152e181838318350f167a281931d310c0e1818591029e2b52181c13f27362c4ca6e8c190606159c2a5992086075374c958c1902a6055c1e2835132462dc4c96871b14ba296c3818c0d0606081401691e9325164b65898c190cca4e6c993592396263064332939b324564ae5898c190cca4e6c1af8b7132471c14993d32732490f1658994dd183219940ab8153027e297452d94cf005a648c37182d716e2649c38283c525c62eeac91ca5d14b6054c0ab94cf005a648c8f4871732530f1c27a5923a9ba30640a7992315a9649e60694cf27362c4c5b8820f03f2403ac91d3031692533c589969505fe2dc2a6ed39b324e20f45898363027e64a4a6e8c0d32562dc4b4e9922b2570d8c38d97c0b2534e6cb7887d9124e6492c93d119324b47dc8fd87ad246e2f6c33f872718262d248fc8bea8a9747f488c854d0a9618c436787b0b09f44648fe84c90b12613c9545921921e239abc5c26d185d4e6ec908b49277e04fcc92826106d22c4c3c38a5d14b6))))) (q (q (q (ReplayFast.packedGroup 6 0xf3c930940894f717e431f8647329a1adc2e8824f056a30742e085c30b8e29ec53f8c1f1842180430186fd2a1236b42f18d27061208a414b8d93197631d458d81ab2666246c43c831d19360414092811f1026487406e83a4aa1317045408a7d02021b9c37a86ed0b861b7c20992612a124b62ca6c5d10f91652e54585fb1525174615a831d183a1bcc31f86df24ce174401e80610ed613ca933c6e70dea17045408b2106d2497e951878c8ba30cbcaa385f90e7e307492f876b063a64cc3c68b750e06197458b891510ae245c50181f91a16174417582f1059e499aca4d3332d265a72ca3d62906b5497e323863f0d6e497c08091a2b28b1b9c37a85c30b8e0c544799416aa1f543c66a594386ba0d9a93ed27d180164de2e385c5326d33d667a85ccb28301c403486e70de61bd437686df02da4b4ac9fc1f91a1d351e6888d4704da3132c9ecd111abe0ba464d593b848e4752c9cc6e70de61bd437686df036a4b4ac9bd4db246515763cb855cb26b53e40ef59338b8230425bec6f50dbe0c042e085c31b8a34446af8c9b05d22df2c98c6e70dea0a6414b8312b25f552466f592d8b82171cb41587584b60b341cd839730ea4b0ac95c5c10b8e34cac93c2cd0e0e096c0fc92c3256e0baac92c6f30dbe648e20d84f0b24304b4071878b243a1fbc40380a3323f001cb434d4f9a9e34d41cd8ce0b1eb1704c7a591b884260825becb7d16ee17ec5bd58e58c8a193435c56c9b1ca4834b6458f5899a1c5c9e958f381fa4f82932c41f24c917a691b91c70bd163c63329578b1cb4834b8796c4b1b700ac11283f2acb318f4b2c56c5899a5b12960c4cd0e264f4a906c06d007a4b041c0920d048a5874ab08336a3db13348f656c9a5820e0490682450e7a0b74590961d029e545ca8c96b706ba5b24b3a826701a6071ac64d3c70f254556b7d9154a7fb13249fe58a78c42188c03f58738db61b84bbd55c58c7a5712876d0f71d6e11dc87650e99d6611fc87450fba1f643c423b8ebab0a7265405a893eb0a31334c2854b789aa52dac28c73d0a4960ae39a84d52ef52f6e21b8bdab053019403496310a82606e39a84cd2ef548ae343804d009210b491558158cfa629ac09c68b0e665c6abf4c6870c86122435b57cb882a107c25057c9a40a2d24c3957c18c225c92bc7c66531e556ae01d95aaac9b0294b26856aad9316a41c091c50a8e099cb6492d530955e2612c866506e619fc3bd85690852239c48b890f11c2446436697aea4830964920577b809a149297bd2f701715ce60b2940cae6b1cf416f86f8a81b133ca0656c58e1a4f4a232c16508ca1bac37b96c4ae0f0a4c88e56f18e62242ab0dc399214557e602695f8ac17195c322982aa93b03e4080944ea8f7084cc0a5385924244ec9b8c36f2d191f76abd87dd2d3918e631c916ea64f15fc0c3428d877213ba143c28d0c660a1a986c25d2ee14a661c581cca487096c8e6c379235b19fc431518b8e4e6142892c67704b6199c8924f218ad24ba260cc70525c9304e067930726e130360c68ea497fb133c2ba98ca97b71a442554bbba3ba471c2f34b998c1a5fa25a4c41307e92c4e166870530692b562fc8db894bb1b2429846cb8e5246b2181c6cb17fa29742bc8ad518320c0c5cc8bbb22a604fc589931d181a2d24c884bbb8d96133c5fe4a5d8d962ff42678ad518320c0c5cc8bbb0cc629745b89471121e458c99386cb17fa5e24a4e4a5d97b6296c52e86cb17fa05540ac91c30e362b5460c9813264d2f6e3658bfd099e1b2c5fe8bdb08763c825edc6cb17fa2f6c56a8c19264e304c3d98a5b14ba306c790c5750ac5306e38d87850c9e10f4b9a4c1395aa3064993873714b629743658bfd239a1c6c2678beb8f0a5ce42b24ad58d962ff42bd8ad516e219ac18c4ad596922fac5dd86cb17fa15ec5ed830317322c4cb46924512521f0c60d8f2130361614bbd8ad497d72d245f5866716252d263658bfd06062e641b6836f06d62b5460d97c916912fae58986cb17fa15ec5ed83031732096cb4692451252462c3658bfd06062e64be5981b31912f6e3658bfd06062e645f58ad5270a2f6c60c857b261a2c4c606866118261c1cb4681f910d2280c2e883b90e264a62609c6cb17fa2f6c60c857b16e20d94b0d4bdb8d962ff42ba93270d962ff4b058bdb28f62d245f58ad5182604fc9c296f110d2467492156f186065c1c5cc524397d62b541818b9904ba4e149218b12ac831c943d8560bb1961ba4c72547b92064c9a609d47b16e21c6c609547b86062e643658bfd28f610c45dd866317d62b549c2932712065a3c5a4547b8d96572c5fe538586062e641bd991b1835484691987850abe158c21b843b087a16dcb7d87370df14636c29817e98272c4c33283031732096c5f58ad50d962ff460984cf2421304e3658bfd06062e6452e8a5b09aa45248c6934b0ac62f6c2c2859d177610ec21e8c1b2c820dec9c293a10b76304a908c6cb17fa48cc2af8563086e523c2db4beb8d962ff45f58b71242230649ccc57b0e2b0d9438a5211a64e1b2cb058bfc97d71b2c5fe8beb2c16306a5f5c6cb17fa05441818b990f420dbc9938c190af661ac2b08beb16262f6c6c8d68d227a5dca365c30317321b2c60d836f24222fac6c88c19273216142c68bdb0e2616042668b132f820d945b8968d248a24a4c2591dd1825) (ReplayFast.packedGroup 6 0x33066e28da10b9634420b0d50f19e105760ae816123852dee32886f5328d2d560dc91709227210c13b487f97a2244cb4645d18ba2492443f85d10b82170cc408303182e2c5c6088b5516e92dde211895496ab1c84a414b5184a6646a4aac251304121fe2e19933060617ec60b45d190fe1f244aa85d11b89255643f895504a6170c2e086250846285c5aa9512942f17042e1825316f521fe50b887f12aa1bcc2e085c50dbe0cc419783332c8e33045a88b77083a1db4686d4b5079d3306323863f0d761da435e4b5181f205bc5a88366942f285c5bb887f0de61b7c0bd84f496ef17446c04b51a77e4f8250bc95504a61bcc2e085c30dbe285c4aa86f30dbe4a7a50bd2670c4921fe2e385c112aa21fc50b8b510656082c5bb4c23987635ac2258d7296ef255450b85d116ee1f242e186df1846511c6e24c238b82170c20d95911b892dde43f8955142e2d4419585d10b82170c5bb87c91b8a2dee20e862496ef21fc50b8b5116ab1bcc9b94b5192aa1744a898b5096a70624a9f4b5186ce360250bc5d112aa21fc1978a16964b159c0c34a1786ce36043b48d8490ff25542e886510dea21fc0358063142e551c58b962906b62c946a38955065e551c2e885c10ed22ddc687826d1a852c96031806b0dce1bcc37a86ed0dbe03cc9694a4da4fa307250bc0770b82170ca8c959106be360243fca171982255418e85d10b82170c52693e1164a21fc15c8b51169d21fe2e085c30b8e350c61a8253327634cc3128417083a108c01880e31a2a33e41fd84211a7634e469f8045045a34f41d481350fbe112c43f4b518cc22d545a8930516a52c964aa93e10ba21704aa3832f06662dec4db89b9169e2c94c53993e96f7255419983310ba2170415c8b7b1a8618849344b7b92aa0cbc2e8863f24f20ae44ef91ab1a85293666089550ba2194431f898d1846229452691ab2a2529366258cb92a2a334250bc6e70dea0dfc9df8b2116f61b9c37a837f16424efc4aa864f0ca217049dd939302b658a4c1894eb13ba2a5453e8a4d142e07e46865305aaf24c1446c5267884613ca8d5c3330ed2519a6a7cc2f19b209b466a4cc18ca21bd466091ab06b6337c0a981571a9e45c44aa4d4f8b8e17140359750998325543288d4f02d647148b8806b00c633026a7c95506be174467895130ed233ca660c6e70de61bd437686df25a603c48b84c23931a2dee4c5962892ab17042e8926712aa6514c9786f50dbe0c045bd80a102de2ddc58b4b7f8e4258b25bbc367277e2ddc5bf8c2324f22d525bfd1430e0a245cb778a0317a22d3a5bbcb7716fe2c9438196ee96f7499c37a86df12aa6514180992f0b82170c1b38b172a1257c466c8cf9190a0e5c1748d4f16ee2dec5bf8381069a0dfc3c68abb19822c9448b818d0cf65e2e8ce9240abe30e6cbc58cd4a9f3327c62a8193197d330e123822899833304661826d1859505e12191d498430ffc3f24af18d6236124aad9452a8a625c2e895f11b021f244aa862329f1255637386f5062a57c4a0b92670ca21b7c37a82fd2a8a0da4578835b07260a8c610895513b9308636f86f505fa1b9c37986ed126a044c9698b7f238602b40bb8c211af12bc636f86f505fa170409f893515e22ddc4ee8b7f322258a45ac5935855a0e4aaf8d267282e194437a86df2be205ac1809942abe31bd436f830106ce57c41bf960323a9625e37386f5062e18fc32386b90d7a108437385c10b861b7cc4b824702761dcc31258978c8e170431f85c30d7a1ae421080ff048e519c31255099a5633ec1368c36a4cf499c32385c10c7e171cc968d33312d499e93386470c7e64aca78d92d0d75499ea7a94f124cd53d637386df0eea1abc3b952678ba253d437386df24ce1dc435a94f6a9eb33c4933c6b314f71abca7245d18ba2499c53d54f18076107caa286e70dea03fc09d807f04820c5a933c6e70dea17046c9d187062d29ee2e886df0dea0c0437386df0bf2174453d87711b261ad43ba94f104aa499c07f813b3269095610e8254a9e31b9c2fc85d10dbe29ec3ba94f11b263074c9987030ca253d40e980ff03be57c449a91ab164a2bc45ac836b321d53d637386df0bf2174453d87711b261ad4ca580a132661dd437a994d2a9254241b391d506260d34a7a594d99b23354a73826d15e1542637386df0bf2174453d87711b261ad403780a132661dd4aa2954906ce58a4a7ac17f09ca5424a7a594ba4ce1b9c2fc85d10dbe29ec3ba94f11b263074c99870301fe077caf88935164a5bbc57855f18ca205ac8e28366a4cf1b9c36f85f90ba229ec3b88d930d6a64cc3ba926709ca53d4a879509873633e42e58d38a4cf1b9c2fc85d10dbe29ec3b88d930d6a499cc97540988ba0f3a963c6f30dbe13d2933c6e70dbe17e42e88a7b0eea364c20f95450de60d9c27a85c10b8a00f41e7845d2c5205fa6c9c5f90ba2191c31f99450d752df6b14835c94f717e42e88a7b325a1f245be4b1b8bf60c0a53dc5f90c7e191cc4b45d18bf2191c31f85d10d721f242fc863f0c8e174460e86bb063a364c58d803d14f5364e3238651258e499c4dc82b913192c6e2fc863f0c8e174458d4c218ace64dc93e4b1b8d721dac53fc6df0de613ca53dc5c10b8a1064af891a28ba31744ca68a7b0b86652c2fc863f0c8e1adc08086f30b82171436f992d1a22172c6d0803d0832)) (q (ReplayFast.packedGroup 6 0x170c2e286df232a104425383cf2a024f52029c1fd06b62f3403c80531b6a100c1e88c93017e362c65981ab2a7d02fe649864f0c8e02cc25286f50b86171c36f80bf11e654245e78d55325a342418082e916c92f3e2e18a2701fa00f4478841b0de61b7c2788177327245c205fc041016634f4a978db5047a02f465940538de617042e286df08324c1407f83cf0882014ca0e81891a2d014e69c80411896100c0298c3501be08f469c8c2b185202f6092988480a734e462580b3017a30b40448c43017e014c5e780b8817f34e49828c47007a02fc13d94171866178c1428c3d185a310c04480b30dce1bcc37a86ed0b861b7c615881b189206f44ab92d290371514282881a817b34e498283d10dce191c32786f3017a58340db81b5095631243df8d1a817f34e46168c43011202fc5e7c7fb100a2f3c6154c43833e30aa05ed30501fe347a03cc07901b6037c6218d390d6630d203cc5c10b8a10741e7844100f21fbc3fd95ff18864c1407f8d390d6630d462680bd0312347e37986df1a2f077c68ac13b09e1313613d827f327630ca03cc5c10b8a10741e7844100f20624a0e8c431a721abc6264bcfac1230a203cc8050b821bcc2e386df00f2001c041808918864c1469c8c2d02d613c46148d9b023634cc49a4079979e17042e2841d079e110437385c301761fe494380a5188603fc357917103be01e494086249887310c0ba8d72979f17042e2841d079e09ecc9d8bcf1a3e09fc69e8251281233b6327863f08da03dc1644bcf84f664ec69c86b3179e00c4619827f18692f3e67680ff04f664ec0208d151a7e345c11d8bcf2b8e348269fc0ff22e133b607f804104fe1acc67691711a5533b61188bcf2b8e34fa5e7c4012ca92f362e085c519d2106469c83cf185e110404180db014a1fbc40285ff98fe5824650435b87a2010405981fd0dce191c32786f30b82170c25680e107fe12941ad8d7919da1394675940919e231fc650852102621404c428bcd0bfe2f3aa04c5c10b8a10746d0c57f079d35e61ad81fd016612b42e085c51af236766d08d9d251365041e74d9d8afe36826bcc17702ea35e21adc4ad07fe07f42b3835b1b3a36840b48175198d226637985c10b8a1b7c44c4da18c9e170431f85c508da64941e74d9d997e36640708c2f010611349444d9982de337a460c7b50b690d6e2b386f30b82171436f835b08822266c9183ce86b70f441ff80e1096222645f2958901c212c444d88c10c9e191c05984ad094a0d6c2b38d978de6362636f84f086b704fc2b3864f0b8218fc2e2841b079e11b42b5814306b605d4af8435b8ca21bd41ad8b849ad7197438191de8fef038405985c3232a11cc25888992be21fda512ca25189135462808dc69a7317042e284192811346e2e886e70de6170c8ca8525144934366d984771b5133d6381865d19e913f6a718d0d09fa13fc6584d0d9b4e141465a4d058de617042e286df083a3432672c47908fe3692647d431014507f60fe8c8e99931b9c379804d0a4132be2d387c898d32fec5dc856918292d26327863f2f090f4e09381d8877b170c2e28b4883fb07f41de8d51047608dc1e941fd83fa36641de8d51025e32bc0828cc9023231a407699451a7133261de8d510b82171c1738d9c98d304140218d99077a354409780330b8617144008807101a48741fd83ff1b2e0fd461fc4f902450a5e121829723a9259e3a0830283fb0ef46a8812f0dea1b7c4b38cc9020e07f41738301023264b44008d3917ca30fc63485c1195e561c8c38d1a987f0ef437a86df03fa0c04c968d391aa217042e380f507360e546728d890372077c03c820a83fb0ef46a88c3f03fa339261fc3bd328a653468289671992041c1de8d51025e368408c88070fe234e46b58c3f04da652a6b5c1751ad565362e085c7041d652e04280e5014536861de8d510b82171c6cec2e9041e34124b3c9671b3a33924b3c3bd1aa207f61cd8da080a300cc13680a300a2259c00481fd0fbd0ef665783bd100658226cec6f30dbe3672ca3c2992b05368669c86b51b4164ce0819686b12f113405553ed82ee13d296cc5c10b8e082a1dec6f30dbe203c1de8309195e3624aa08195034233946648d9d82da13d26cdc2530eda646a1e9cd05325a34e21decd1b008a20d440780330dce1bd437685c30dbe32bc18d8125020a550409184f9328e34e4117994b1b3a0ef46cd807701b264cc96c87df18d2365c13f83d327d9366e0c4989703be31a40c98ce4877b0494082812309f21b9c37a86ed0b861b7c03d813d25b2366c1de8d96b2671b9c37a86ed0b861b7c03b80d901ea4b64c9987deb12f06240ef8ce501d2062c3ef8cc92cbe3664ab19896b29713e42e185c509fe14146cd98cd1b2d651e127994727ae31a2ca3c18903265014672593f808a08cc3ef59339b32625e1ff8d96822b041408a583587f625546cf421584620852c18c14d23852c66383870516315d4606e80e918b935966b28d4cac8f064c62a55f1abe258b60c5818d18a549ae024804b056505760ae804b0c8e19441c2926b02bb1bd40ae55f19942067c62b55478afe1312a8ac25b3069543e2299198aa134a7c6d25267a4ce339aa7ec47323294fa69f4840f081a36c29f4d3e91b794c162e085c529f94a7e6da85e31a3d499e66b85e319e146ae6e28d270bc636b20aec15d2d6d) (q (ReplayFast.packedGroup 6 0x2a60759542814f170c2e387df19ee35944799548806b00cc01a8c8080f336f4aa68daa80a734f41cd8d5480a307f402880a70152014c03c835a905f398c0ef435b9b2e03c409d835b03bd174665c840319610d6e09d8049007a03c420d807f04562264c9b86e70c8e193c328863f0b86171c2e281b9036606ec5e68b650f7e11b40168d0d2536542c68d86b51b5232dc6e08c971892350420180e5017901e605381fd260a139402980a902da05dc03c8c5f00f601f420893e901e2012401e86e70c8e1bcc32885c70b8a0d6c0ef802d037206ec063929b2a1614843df84fd23aa174468d8d23144a36cc6dd8cb71b82325c119803101ce04c49794053814e014c0fe882f09ca05dcca08c5e905f20bc37986df1a2920be4178c5103be0624a9f8c5295db044c8e1482f8b82171403b8c46815307f40298051014e02a4672841d0bfe17142e083cf0b86139409d876726ce314461e862509f2091c0ef882f036a06f46298c552aba31c2417c6e70dea0c4a054c1fd083a17042e283cf014e00f4327863f01e202a441784e5027611b45e681de905f33940fe40a98d5e0142053c05100a607f437986df18ae02a435885ff014e4c1468b84f08bff1da450b40a783fa01440298c5718fe336c0978ce9006617042e280a9083a0f3c22085f90de61b7c66c80ed047617fcc1087670f8e33ac68284f1081630bc6768567105e335495d82e715da335c02287df250e200c053800702312bb666d8cd932760a8c1ca8ce0905f1bd42e086df03e20ba41808aef19ea2bb22ffccdb19b233a463f812f0b8a170420e83cf009200f4327863f0b8e091c1268cd719aa539c2ff8ceb09ca11b4046802d02060464ab888088bff011466c80ed18fe00cc293840b1a0a33b46df40a98bfe20bc05482970b86343493393050de61bd436f84f13132539c1808b6e8153106469c93050bfe335437986df1a9e02a4278482f99e233a42068c7f105e30bc0738ce7194204bc0988cdb313233aa650c5ff19aa0a5c66b81e3008a33c411c8035007a1f7c4018ca1287e32fa650c29719ae03cc02485c70b8a02540168ca10206514a673c6470c7e1aea417c0490b8a171c01e808d005a1bcc37a8d99022517fe67886470c7e53c4024803d0de6106498280f50bfe092ca75807f027a4d8a2ffc5c31a1a339c2018d39185e00c42e085c719b664b4107918719b20b9c66b80e518fe04bc08e8803327d0146029805119e502a663f85c10b8a0f3c2208c2f0bfe201c3f8882f015602a4072800919b2518cc4c8cda9a2f34e420c86b319da30bc66c80e50b8217141e784411b3631fc66d812f01561fbc402811d05ce4aeca734ced8b82171c6998d4e988f0f3c61ec64f0c7e531a5e6c5c70b8a01240468cec80a307f401e85c3188e106c0288bcd1a2e14dc8a88c3c9a2f2f3407f813b2d0a077c63a86e70de6170c0dd85251a1b123c8ca4bcd89ca226401e864f0c7e2f342364ced96ca00b25e6c6f30dea171c2e28c7500920234016816902252d9637986f50366044a1adc0490de61bd41ad811280a3139444c813b0836191c327863f0b8601444aa8b6508da14dc07b9151094a577c25040519b36139444c841b0d6634e407f813b0dce1bcc37a85c10b861b7c67696850c4a57ac25c822b060201448ca8bcc99db366c20d80ff1fda04ec31f954528cd311e0fe8c4719cb107462f4c47988e313262fc6f30b82171436f93d5079d313631f86470d6d311e0fe86f3260a3622028cc51184e317c62e8c59025e593c17480e527820142621cc532a7e314261ec13b01fe1b9c323863f0dbe1ae462192610ee25a1461e8c749887170c024804b18d631cc62d85e314b130f637386f3179b077c0dd852496cb106c4aa863f09ca2264327846d01ee04ec01e86e70c8e2f34c5387b925da012468d8c7092ab191c31f89550d7901e62ba923280a707f4029807903fa2d9405986f30b82171436f8c3d09e215fc0bb9288987b170c239919519ca343401e864f0b8218fc2e2841b09ca0f3c23681690de61bd432781130c7e11b407b85c70b8a611401695c70dce1bd40de8b20979b1bcc31f85c10b8a106c1e7864f09ca11b40b486f50ac6044c07b813b007a171cc22802d00ce012c5e681df027606f42d595b4979b191c32885c10b8616bc2da85372a5a1894676943696cb07f432786f30dbe4c1407f84f102762d94b0681de96cb1bcc98286df09e21064239813b0b8646543738b650b0a346c29296310a812d9698280ff08e634e42e19195179a019c2e085c704161bcc36f84f101fe04ec0ef804b0dce1bd4aa28d9b19ee2d940de831a96cb010465b8b651b52325c6e080db080602f25e7c12528552f3637986df09e204ec059803d0dce1bd437692d306b70d6c0ef4b65988211fc62440798b8611cc8ca8ce708ee2f32029c1fd0b82170c2e2805300f2339c8ca8411079e11045b28d39091a30bc677941d035a32825b2c5c10b8a10441e785c3232a02cc323864f0de61b7c2539501194252d42208c2f2bfe1fbcaed8c7e80f307f42e085c500f2106469c83cf08822d946208cb12bfe1fbc402960919212d9669c80ff260a02cc01e8b65009a1b9c37986f50dda1b7c9694b65809a347c1adc14b306101e60fe80b300f20d6c0ba8d6e86b702cc2e085c51b3902fe3f880a280f3191c32786f30b82) (ReplayFast.packedGroup 6 0x57fcaea8c8d18a2651c63e403f80a200d40fe8001023a30a40718031083618fc27288990c9e11b43598c990202110401e989924c2314401f804d2bfe31ec64887ef024e212a08ec1fd000218fc27288990c9e00d423686b300a21bd42e186df023a038c06e8c4b184e343414b9899188230ccc968301186e178c61882e916dd04760fe80010c7e139444c864f006a11b435985d10fde2014b048cb903fa00042e887ef100a1ffc028812d023a0b9ca0584e5113200cc31f864f006a11b435a8dad1a2208e4ad147ff83fa000431f84e51132193c01a846d0fef170c3fb45d18c7e07f400084e51132193c01a846d0b86259c3ff85d118821fde25c91948ba3259c3ff87f700a204b40fe80010c7e139444c864f006a11b4359844108c657fc0528003000e1f9450795d30b8617446868c52941f00040fe85c3148e34345078cca948f31aca808c70941f170c686965f1b51259e0fe80010c7e139444c864f006a11b4359844100a2312c23195ff19a231ccb2f88239b82574c65c47ff808e014409681fd0002139444c80350882100c3fb80bd0fca001c0528c2a8fef18fc0fe800109ca2264327803508da040420d803d047e08e411987f7186e56dc61947f783fa000431f84e51132193c01a846d0d661104aff992d19ee0a5c62c446381c6024c9e095d4806b00d40b781fd1a72014401e86f30dea118c41180a888c700d40b781fd1a7200042728899088201440e98463192631f44b38c51031a283c3ff8be51142207c0ec805b09621fdc23b8c90941f01440c681fd0b86311c9f894fd1921259e0fe803502de00f437986f5104701240468aec88c703e40fe800100a200f42318049011a62648e1810323220624c9880ce88c700d40b7805108c6314c64f8107031a4642231c051020a4644b169646806b07f469c800100a2322c01a9899015232ac02881052322064c63140a787fe487202cc403243900d60fe80511a7200d40758d72806b07f46458051025a171c2e09683126a047440188051a72170c6b288f31ae62bc40288d8103fa000401a84e511321104206993f014e515ca9140019b2e07f4a0485c10b8e000411580590416208a02cc00112ce07f46cb930527d201442e085c70b8a016411e8239148e118c1e78411141e0c2452894eb2d060be4aa58d3494a332046818ca31a0e04140ca8d50948f0004507800100b208e44b3822b047a294402a8a4694a317042e3820b19f1291e2e185c7045209ec1848051052e4b646408c311a06328c62c8195313e455caa04a0f845617042e3820b19ed0166000822b12ce17042e38c990416016243dc0f3328d016602c805500a233dc1848d8f19720654ad748239b7a08e4685400180023254028953b1942542c0fe8d97260a36c407593e919ae333441181711889208e000805103fa365c98293e9192a514465a400192ce07f46cb930527d23284a858051026a17042e2800108820f3c4118a0f10f64664a8e950b026a21ec93a873f0fbe200c08e82e72a2d283e6cb81fd260a4fa465080010882208ca85805102e205ec645813519ae02f464f482383fa4c1402880a927fe54a2000c1fd1b2e4c1465080510b86000407580e9015254a469e8463052e54245dc40019b2e07f498293e9148e3284000950b00a204d4528882310f6017c4509305096e324a411c051026a07f42e1846318aa32444118bf70f1614b41eb8a0e98ab11cc0fe930500a2324c648847718a2506c0c481d894a3365c0fe930527d23284a858051026a00cc02f88a1233212dc65848adb23e029243dc033006230a2000c051026a07f498285c1115a315465884b1113a22845fb853300023244019950b00bd000643d95a300020f6c2fd8a50996307f49828da50a0232ca62ac1fd260a0144075952902f635ca456c1350a5a229c44288ad01d603a40548da51a7a0f7c14b929e915b14b44568c552ab63692650c1fd1962365a523c051026a07f46cb93050b82170c2e28db501d6291c8ca841122a211cc1e784f908823152523cdab008e01440fe8d97260a36d4075813527d232640198cb692cf07f46cb930527d201442e085c5148e335465089671b7a36d462580eb08c632641e78033082236ac0238cb780f246624b3c1fd1b2e33546508051148e4c149f485c10b8a259c6ab8d55186e321c075846300660f3c2088cb692cf365c0fe8cd519421b9c36f877500a2291c98293e919c2259c6d88c95188a03ac0b887e5020e3332670c1fd0b82171437986df27aa0f3c20886e70eea011c4b38da699af041c3f24cd58b82171c1158cd5047e08e41058cfa99ab357411d82371a8664b46874ca180a2038c01886e70dbe1dd452381fd1b2e4c149f485c30b8e32846ae830319320e5ca7b83231b1e04744798807313a3492650c1fd1b2e4c146508d5700a2038c0188a4727d232c465bcd53008e46642808ca699431b9c36f87751942259c64a4ca180a21b9c36f8775148e07f46cb930527d232c44b38ca11b4d32c62e085c508223682650c23f00a2038c01885c10b8e011c3ef8803023a593c173820f1a15317e32386510b86171c122822922ee0c24080932298af14042964c55881612c4938852c988f0634ac44c3d873630da5e6c0e901c630d25b2c1931971011602380451a39291e09a81331aad289611591d519ed0d6e0c68a472c91)))) (q (q (ReplayFast.packedGroup 6 0x5a0415486572f92481435984b2945f4fec51a4a0f819a0e2c00c85852d4a62dc1fa84b3044e283a50ec84b09ae03341c5878b00fe1614bdf81cf0e7a00f40b5816d115a1334ab084f5066e584a26bc78b00fe291c50d85850f1601fc00c884b071629fc51784d723520fcc2e184b3143a26b4ad44a7f948e1e2c03f8a7b943e29462c98a30948f1e2c44c807e9437286c51f4a2f8e7a0c5418886f7044e0fcc2924a238f8e626a50ec4b3044e1db41884a1b8b1a287a26bc73d0a3e135c37b970a942f49a42c98a22907f20fc5e84a0f8d660aa2425c78b00fe212c4a549ad8e7a1c6c16a92309097212c3c5807f0b0a5ba497e8a690b32287a4b3c7112eb125161b288ac90db21b4b46484b8f1601fc4258a3e915b1c6c16a97ce90971e2c03f884b11331614b748a68909716444a5478b8b0a5ba43c58a6c9073012c417c6f70dd20c6a411c04b0092195c32582b28f1716143c58823105e0e2ca608839143616240a88a1c9073164c519482f905e251c2c98944905f165c2cc8a1a9047013402585850e7a149437b84d506360e2c3fbc7f70b22166450e47f7928a16344a4478b809a012c02485850d2a459421b965105660e2cc28878b0b2e1644517478b928e16244a445ff88226192254c1a52a9d04761ba836d165502a60548035023a00fc0bd8cde823b1bcc054800107721b7c9f640a98ffe047405480e701ca34f406d8c6d052e00d467480d90dce1bd42548b55063512a605480e701ca651469e411d81b200041dc864f083e047425495990afe5562254c001095202a407280db18ba07f469d83a9194a015c23984911a8214141ec88871006582464244a98152036c06c811d095207f43598c73083e0134ca2813b01b200042e0824f24c200ec62c85cb24f512a609d85ff03be06242548297188512a635984a918e631ac2f18c5a8bff1acc20f878b000217042e182970fee31cc01d85fe8f171ad42548c748bff29bc2e58c58895304ec417411d8152039401a8cd90d6a33ca054c00107721bcc36f84f5006a30bc0bc8c3a806b02a40718c2b00ae54a406e8c27006a0a5c61986b3189607f462085e30bfe30b40c5811d00020ea402480d9185212a42808c45083e1e2a2ffc00103fa31041d4965f185231240cb8505095312a447d411d800217042e1803b14de172c61840a981b217fc054808d023a00041dc864f0c7e63dc058411d8bfe047405447ff80020ee453f47f780961e2a2ffc03501ba17fc35a8c748f174984ca241fd891e07f22ffc11d0dbe05c400083b90de613d20fec5c30b8a587a08ec08d009200e48e186f30dea044a029c3a907b1014641c811e806b03a40759751179a00d469e403f80020ee4963403580020ee437986df09ea117c9ff400180a207f400084e500a634e401a8bcd007e2264220811d10061744b048c2a823b014401f812d03fa00040298d39006a2f343c5811d0bf200cc20d803d0b82170c2ff813d18be547ca8587df080636b43b583030c0a1804605478b80a607f400084e50fee22622ffc051007e04b40fe800100a634e401a8bcd023a00cc2e185ff0f1614dc8a8950b0ffe08fc1cd87df080634ea3ffc03f006a01446958d53194e08f420194508f1707f40298d390bfe00040288035023a2f3401f812d0066139444c85c3060612e48ca878b1a56354c11e804708061f7a3c5c03f006a07f400084e511321104028823f07360c8c69d840328a917fe01a8051187a30d208ec05100a600d40e9811d14f60474028803529ed047602881fd000213940298d39006a2f3401f812d1132110420d86e70de604f46cd8c4b023a118c1e88cd10ba220840ec8b651b8a31cc3b5965f0a4a15022e8d287100622b208ec03f000201446d595011045014e31f8647006a1aec00081fd00a61db450b40538ba2014401f812d006600d40fe80010836191c2e0863f0b861af43b395eb0c4a019c1158247023a46540228053100a1e2c2ff83ff1aaa593c68445ff807e341cb278d5280a71744028803503fa000427288990882227402984b707fe34ec1cd8d5280a7014401a80528ba300d402880eb01d234f208ec051006a07f400084e511321104239811d113a12bc029411d8c7e07f400084e51132193c2368051007e04b401e8647100a174408e84a48ba3201431f81fd0002139444c864f08da014401f812d007a191ca8084a7023b0234b0291c2807f00d40fe800100a2170c642803f22a214dc2e88a17023917460fe80010b8600fc2729195006a2264323863f2f6900fe0fe8051192200fc01a8c850c7e191c1cd8c87193617fc35d403f80a200d40008c85007e32646cd811d8736321a01fc1fd000200d4642841b007a191c32885c3023a321c09e8c5f007e320c07a85e3055a314413f8b46823b00d4642839b00a100fe201803503fa0004642823d1a7230a402884e5008e03a444c8441007a04f401f8c51009249941258c8104da35840938c7a807f07f4000841b027a00f48bb8c830bc630a42728035190a226422086470ca2170c05995ff04fe0ab43f789ad106e01fca2d824b03c6320201ac1fd0002139444c841b007a193c31f803508da0404359811d19321ffc648803f047e08cc64395b7190500fe028811d03fa000401f8c87026600d461480e3006218fc27288990c9e11b43598c9902021104ad187ef072e) (q (ReplayFast.packedGroup 6 0x22ce4bb892d14ae22cc4a18663007a24745289143121e44644a5871f0e4e29ccab08a34929719fc3d0806d00d601bc03886c1303e25449068a35129628ba48ec2590cfe250c3bd878d1176245c214842714065bbc2228001226627144e082dd0aea5bc45e648b39286198c4be891d12d227dc2dc867f0cc61dec12c85311166245c4dd8a03108223840fc91331437111413b497d8ef6073c4c78963134e264c52991430b720b3448a983f11ed24b64a181cf005e1c6c61e8a2312fa24b44b189a714a61c0c3c68917122a246c93682d51122234443c89af2a0a4ab418e8c2924be0e7c3a3899f05820afc22981350bce46624bec943187a288c331867f14b625f44fb82591435296e4a18a230cc61c0c52d891d12d1296e38188b304b219fc38d877b117610a461489ea94af1c0c3828a5094a7073c01e871f0e4e26bcab0899c940f1a0cbe04943928625da4f8c25d2359250e4a1871b00764a4c4f8866504b647345034a1b86f2218a503c1cf007200f44cb92ad2e8a218c33e8998928727240e789a30e0a30f44a199491415250e33f8705007200f4ba29143121e44644a1956114f663e24a1ca072286243c88c8665007200f4ba28303128646fcc0a8a310b0a286c62094b692871c7c8a1890f223219940e789990cfe22ccc0f961113ca250c53d4a51987a273a2edc6690bb528fe1bc88e88bb700ec01e85da92db19b44b64a238e364a5250bd26323f5256e3358a228f5309841bf94608afb00f4832879720a1073e2be803d0f52558450b8a3f14a2261c2be926d13b201bc036806b00e2073c52d87a100764e140fc8a01277e0dfc0a7815b12b616cc1ba901894a3285c50f857c947f01bc036806b00e2073c2be8a5b246e21245434a17947e294450b4a3f94a21e34037806d00d601c40e78a5b121e446491b8a3f12fd2946037806d00d601c40e78a5b147e294491b8a5694a300f42be926d12421f548a1878d1156273a51fc8490af91ea6528857d007a5584518857d186a16e49368a5b139228fc38387a90cee212452b47a9899215f493689c914b61c9c037806d00d601c40e7877b0f52248c47b82cd2ec227c2528c96714a5287e01e88ab14ed285e2be803d115625f205ec0430179252eb9c8a16909700e401e84310af2555a2f3c58925c915f62be85e7140d1f8e18e884a8bcf179c51f8c45060630cc50f894b14ae5c7452d8c3514c21c7c3f1494b94b630d4530871f0bf61f8e3f198152ffa2944b4d894a8fc71bfc01e8923124223443ea87432686149c2b384ee8bcf311432f83030dfe296c38f85b90afa1dec00980190a8610a462585270bce286c21f8a1f0cfa60548e9892512462984344866b11c223443c082570e8619642fd85c314ad179e0368071188a0c0c62585410a4e1bfc52d871f189e1d0c48388ff11ba44642f391f914ad179e52d923723ba1f8c2f385850b220da41e88213141e252a627c5f90bf64e9c52b4c4b8dfe296c036806b007a01bc03884ef0ace312c50f8c4f25d24ff44878a31223247e452b81cf246d313e52d803d09de159c214871f14c21c4c27984c70dee1334518858926224cb42a4867711fe1f6452b89270f5a0da4b584c4b807a13bc2b384290cfa474c9888a6114621c4c95c4943a41a250a623c2dd2771311661e8a528afb296c3448303007200f4ba2857d0076451453087a7143e19f46208c432c161b7c28d8a1b2c2131062b3857123a228fa2bec06d007a01c4389857d1881310e036803d00e23106277948109e930f601d803d0e2e30de33485de986b133c01e8713186d30ce2ba8bcd80da00f403884ef2292150252dca5b14d12cae2dc928294b72cac52d8c33179a5d9c4a54bcd80da00f403886db1799296e6198a5b18861ba45958c350b0a5d544a54c35986a298437e803d00da30cc0388c43099a15042778567187a00ec5188a3f18824b9c8a28a069887310c6198b2b00da00f403884f30a825d4c4a54c43987a30d45308c33165601b401e80710db61bec38b894b2ea65d542a0858509de159c620ca31147e287c52984c931c130f6619803d187a15d42774c3d80da01c4bf78540986b00f43898c35099e30de2b984f4986b1c4c01e8c35186e13342c084f4986f16c4b744c35986601b401e80712ea615042c084ee986730cc1c8826a98672cac4a54c29807a313a5e6c6e90e6a15042794b2b979a06245768b2b00da01ac03780711852073c2ba857f060628fc4f88a61140e050c37e8c318cc64b8a616c1a7033e3c72615ce7303463902614c581179b2f34b744c278dee13d25e6c189007a13bc6fe8aed165601b4038854103120054009859d02ce5caa595c69300da01ac009803d00e209841c38b2b09de2f349ca85410b4e133406884f5055e1b8c38d922d06292f3601e8b658db61ba427a4b2b870e0b749c64aed8f8a240a523cf7327923c5250ecddf04da3b42507c0cd2ca25a0244cc9f712ce2802425c2d52a091e9e32e866512f91e2e332951489af020c06d8c8f313d073e3c5807f11321e2c03f884b09ae2874507877b019a1a541c58019007600f42c28a47044e0fd4be484a32ca2109421682af140e0ad435986b52cd628bc32f8977039e27240fc87a714fe096c8f7968894ff16e4471883d25851e9e3d3901a839f00f493688ad0a8213bc0bc81ce948f03341c580190b0a) (ReplayFast.packedGroup 6 0x2e3fe88890172002c1ec42ef846a09f4afd422987520ff41e041fb880a00dc07581330fbd07de0cd81d8839f123c0684119b01a16ca045c73d0a4101c68618ea308ee4322037c70d09e101b612d82cd03f21c1c3308917122a243c501884110ae458c899827332064a741778345081208ec0978cd680d71c1c12d883f251e0e5443f406181be03946e9403d84c6032c04f403b90d649143ec891b0a9e18ac3c8403986fe1a2413082aa805f47f48b191688033000c080916724c21dc2002c6690c325982001c8b300060064030896880070184001800524da260a002c00500c224ac0174005800a000c01d803d0cb61c643d3402f800a1bf41b5825d00c2000c1738039005e00ecabc98df122a243c48d806b11a2458c43c82bd05760cfc16586d105a20b4ca82831d073e1d143a3840f026a48743f087df100e20c4943811903f654cc6ec406184b2001433287af00321de461e806106e20dac49e89f729b216e43c689e5122e243cc07971f13c2212c4f5406b8006243c48d916310f20cfc1ce82cb063a5412030c0030572001433280610a62246c16a887929fe5412030c003000a1bf493683028033288c00140178c7a1eea00ac7053075004e0cc81ab1e1d001600a8a6080072724036806f00c20cdc001808b1522004c53e85db0fe60012009c08b0646073c4db85e71315001601d803d2cd5000e01d803d000a59ac030806f00da0cdc2f880030026005c0e78229135e29cc32e801913fa0dacb4740198e6e0e0c4fd4013839e26bc2ed8a730f1a245c420969d1305001603081cf00de01b419b85f1000626bc2fc8c3d14e649e44c140038e0a01bc0388323188a172432e878d122e245448d8a0310ae234443c80190bf218943a28bd12d5617343a686d10e4607dc20382ed0262181c35886af00060e7c1d28369287600142d58a30800b073c036806b005e004c06781df1cce4b7c020828110a1000e098802f000600e40178dff01d224c48cc400381c66484001800501464f04b4346078f1a246c43c80391c2a49341b4839f28a23cf200cc323188a1e3448a88d111b2215c48b8a030e0a073c036806b007200bc009803b007a006406781df1b46181c8068e1321063b8c7468bd10e9a07dc02084073241181e1918039005e00f43038605108a44cc76d8e0f1d1204b4071804101063652422c6050c0e0c8c01d85cb29d23b3c73b8dcd059e04b4af740198646073c00c89ab0bce25fa3f9c06f00e230f431245f1802a17c461e8a768be3018400a8a8d0646073c4d9806f00da0cdc2f3898680331ccc342801900e217c4bb694d907e11f8e166957b2a220baa2f3c1cf00760ae40fc88651ff9018600a808b039e00f44558061152a26cc53b826b130e1f741c18a0080c300f44558015039e179c3d787c504d60184336896d1416265c3ee838313c11ebe0458a688bcf198c386803d1156022c0e787310bce26dc4d387c504d624141b4899312c60b34b4681f922c61eba2f3c01500da01ac2f387c52c625e0c482836703be4a9a2f3c03d1156022c036806b00de01c4934808b088a262a223c2950c221cc43e2826b06121dc2222c705329100563358015088a1c4c3cd44458f86111200ac581088e0d8c00a457d85ba0c6a00ac4450e561f043848015071e1eec31e85810f310056036806b03be00540098c3502ce1604b95446f8e0e4e5a223c71318851116045896714fa262c223844503f225144ee44478116262c4b38a7d039e26dc1b2836313ba1f7450244458116073c4db898b0572219401d8ffe86c319ac34286b88697198453f4289889a418a137c2cd2821022e4bb88b30bce0d2c137871f011627643f1911281170d2c4b3808b128a273a045c8b306e619fc4bb826f0e3e5f14492919d248216e43309127011619ac12c82b9051224a443c88410e7e0d2c0e78865007200f41d0827504e6074c06e836120a222b422289bf0b06061a1b0c03b007a01bc038836120ce642c2229077014a50043f94361884a00e401e879708de0d8422384450af90d861b289be84df0d2c2f3884504de25144eb426f8bce22cc1a5837312ee19fc15c83612f8a24948ce88452482073c4328039007600f43e390051db2419c7058d45222609bc06d8083025e449c22280a52b4e1fba1b0c34b0bce0d84422d28d15190d86392834b039e19ac1b087c7256a49b44e943618cd6259c3c0834b11660dcc4bb82590cfe073c009801714e62a0c4eb86610b861a0c456836113fa09a4b669414869725dc0e7886511660ae41b982590cfe179c3bd803b2fc2226439288450f02259c33588d514e62a0c33087dd03f2170c3418a7f13fa3ffc80084250696196246ac66b12ce073c432803b0f8e4ad480281f914dd21165468a87143e0a54b4e8213107a21146804899916625dcbf083730bce5f144928921108244ecb4e88e91132235450f8a8c91ab259c53988cd86c6231e33587090f8e1e6a459c1cf134518ee1bc89f08887198c2dc81f9116644cc2219381122e210450d88e08887110c22789130c7522ce33188cd11aa231c4718843122a09dc22393808bcf30f44968a571286073c01e88b3131e258c4d38a532286245c5018bd10bf2252c4cf91d30bce26644ce9561274e26bcbfd89aa9297073c4b1898f2286245446881cf007a30a42ba870d09de26bc48ec5272241))) (q (ReplayFast.packedGroup 6 0x1614345976f18a522de62885850d165dbc45b8c538e6e537c56b4c518b0a22dc39b858f29be2f7245bc5850d1652e4b7488b70b1e2e1459a814331de3114922856912361e345d2987d17ad22de2c2868b2ede22dc5658587159122de2c296e90d165dbca5c85c30e6e1e0c26688b70df21c5c55f8aad15922b4412e842b0d0222ea45bd43b0d1652e4bb796e9061e22dc55f8aad1592097421586810c1a22ec5684c4f863a44b49f94c4b8e7a6282623c2412e313116b8492450076246c363878e8c27087c30997a88e0f1cec346971b23b60fbc9d3822530961bbc50f8439267212ac04b944c850f1c1c0fc9875324e4a741cc97c710a502ce059839d050e0c7493f4c438efa620a620c6190d6d30f633b92a8986b0dbc8dc892122761f543c786c9226130ce6dc91c7237d224e266914c89031ca41eb86790b0e10ac26488930901000e0018c5e82bb000c0ae4c29800658a260dc00332712dee0018b7a97b7000c7624bcd8006629a5bec00318352d5600196749693000cafc4a9580064552548c00324212a3600192208baf000c2eb43e580060f92543c00324a12a0e00198a48f3f000c3cf4a7f80064e2a53ec003297d29ee001910e94ef000cb7d4a7380065a9a537c003300929a6001971089b7000c26d470f80061c3a530c0032e1d296e00196ca94af000cb544a53800659f2528c00324c128d600194da82bf000c0af45538006154a518c003267928be001933a9447000c9c34a1f80064b5250dc003245d282e00192ce940b000c96943b580060ed2500c003234523c600188f093fb000c88849fb8006478a4fbc003239127c600191e893d7000c8e149e5800645da4f0c00322e900b6001802c80ff000c03f49dd93ba0a24835844b20c90a26227828893bb382470384491c0927662258dec93af05ac97a443f9c3609b4809409d813a10fa47ec7832fcd1ebe1308787246a0acc155809501321aac47e86f50f5d274e36591c72ee5273e001841f248d272694881ab03323c7a053c047014d196e09c865a8ba3038c2e844438ef2110a00ac2cd00290f4e07183d2938b1de4bc748bb8ef222ea4e0c583318d264e3818992931f19544c749bf8f0e4d424ddc705253926de0788b548763192c1d849b38b8e5cd225dc42d0975143633c850c88e3049423841cf81ea073a029c3fd00a500f621c803c935f0dfc62349ab845a57ea1b0c7c306c1269e2e2930288cb0e2423249a38b422f6a4cfc0db313d267638d934893331c6ca4742fd8e360bf20d9c1b329890dde2ce982a868f0ddc1a349978cde5bda4c9c77926d9263e322930893171df4c8b49878d0e589a4c1c71b1b5d25fe38d917292fb1decc2f49778e0e4a3a1bec37d308125b6382967692d31df4b8f4967ae2e3ec24b1c037261d2546001842304a249da053c0eb014d252e4a58fe51ff206c473a494b929643440cc8eba929706740cd8ea6928b1f5489d82cd28e218b419f49438e4e59ca49ec2df071e0884303493180061c34b8791f1029e529c2a391e8925b19441ae47b1800619445be44318092013421884a30f6216cc21b986092573d9c75c81931fed24367b3819f1d7121fe0c68e4e8f6324ac218914914da01240268899094616144a78a4314121a1c25287b10ad2299488a8363116a27d23d8c92d14b2195c214894f0f6226941be890d1242473c89d84cd2256153443f89f5027e22944e68303027e253c03280630092019c0ef83371eea0c8cb6f47b1925a296439286770b7610a43bd882306d21ec44bd89250cce238412d837f13e924b639c971a925748ac2184913899a14dc03748d5809a1cbc29b91bc9167186454048998c7a190c2524431886229b2432c95b12b121162db92ec8fe706640d58f1689d3041409293ee886321144a78a210fe616dc26a8431141213a452a887f06061c7cbfe892311a22264293886514ca22b489089cc915b19bc18c48658a4e1c7cbfe892311a2249426a867d009a012c37e88650e8e17e4b318a590b760c8c4e697d513ea608c4bd489989aa0134045487f809a14dc3978520909704d4099874689d3008403485c9079e13a4293853706061bfc42588658e3e528cbfe484b809a012c2fc85fb2dea2962274c4d5009a4ca436d852088631354026808b0862488c26a894f00ca018c03380690cda5d3c23383cd09d249ec09f897b26a605bc4fa97b906f6644453247fd9bd211347a947f3929e16643f9884b10621ff2425c59900c6006c02488651d624bb4504844d01623752422c5b514da1fdc4a78a4314424af421588310ffa21148fb8921239e212c432c04d032621467ac84771ebd212e521894f003a006c0248e510316397c2a88167098e1324519987327a52116024883f83320654728483180ca018c0ef47fd809a01247f88e7308ee3faa3f9c04d009243b23f0c41d079a18923efd21922b612e4336842d0d0e17142e186e70002579c1dc84a1094a5d14a658b492a6a0a647e193e48f5f0a4cb11453b800648648ad825109721a1c216920b09425e34079841722ea1bcc37398210a76147a3d3d21922b6094425c866d085a5ddc23380f90772000490482c88e33127c24c865886031c6c180465baa32077a303c737063517c60019197240d173616a85cc8bcf4b3406a80d1098a025c34496348bb7000cae745cd8e7a4ea21adc0dd06b5) (q (ReplayFast.packedGroup 6 0x191431e926a991b041c0828f0696f32e8c5bc4c858b1a2c0a641cf0b0326397a3efc2a1259a196229dc53b0fbe60e2640c5f90e3e62ea63ec5f9317531ee18e832d06561d1c03f8527318131ce2fe91870bc931c621d843d0059082e16c820a98db1a4ca5c4c63a30e0c0262ecfab2601315ea698e7a987b09741bc834298531694a174c19859a0cfa5bec43b16f92fd60b68fb4967344843a2840f047a466256fc6f909da0ee40004a7d8b4629f251fc38304d524c659c936291c744849a793008bcb0b54197830080d70b3403544fb8e46236c468939d0bca13ec3a147a3921e1e42007c00f04311ca6126825306011b5644c86bc867716043d1833b183918a618e8300867b1c0c972433b8ace16042bf86e1098e134c26884cd09c615d460487a30e5224c456f8bf50c521bdc5368bbf173a304433184290b721c0c51f92e5122e245448785850b162e8c42088f723fa458c56c8c290a9e2dd419d833d11c61b5460b8ab7169a2c5c15c925f04e60c740f883008dab29b42f08c188c5329b45df8b9d0cc610a451f8915121e47f401792af15b216145d18b1704b622ac18186fd0c521b544718acd182e30663d2867b169918a65368629117a0dac60c4c2994da1c14166957b117a30665a68ab7182d2fd62ba87a318012b7e49887a30afe16042ba8567183a29b45df8c010cc628c48f78ad931c61f6448c8a3f8f2230724c9c40707811ca63948931899a1e8c5f747a5af920e2c32b89fb04425a02394c72306061e8c2c08c1d0e521e9436187a3099a15fc2ba856714da2efc6008c1725ca4ba42c58ba3121e2b648b18ab7169a1e8c53684df0dd21b84abd8611173a1dd49f989308f4b1e8c26f84cd16ea2fbc391872906062fd460b47a398522b7c51f85750b02138c26684c70afe0c0c60487a3115630623d1c5670b7219743819343122e243c8fe9163187a28cc5d88be316ce10a48e98b070a922f2c09f85911596264c39287a50f462fa44708ab704ae2cdc8e288e91711264e2b39343121e44644c997c5059a2cdc9dd8b88987b159c9a1890f22321c0c39389932f8a44bc59e8b6b27760b345c64c1996da2f9c5fc8bb727f63062614cadf147e137c27184cd0dee159c1818c292e5e0cbc2fc988f130622ac3088b95181619dc61a4c298e4a1c9c5f48bf58c225cba5b4d71b15092b7e2c0857f0aea13342638a3f15bd2ce61af8a2e95bf159c1818bed17fe2ef4584842915be1f644939311246e19fc60a884916952b363069158947f15d42c08a3f0afe131c37b84cd17da2c242b38acd1242473c56f4b098b122ffa56fcbff252e2ef2566c71f0ace46fc5ee8a6517fe16249548c3d0f5a19fc60a836916964e345cd93a3156e2b5a51fc575099a28fc5f1871f0dee15fc2ba856715be5f1459e8acd271a0da41c297a70f592b7e37e89210faa4ba45d94acda37e1bf438f857f0aea159c5e98b8d14862ecc331836f0f5a47842cb8bfb159e2ade1138c5c947f1bf438f85750b02302426686f7098e15fc2b3934527fa2adc2c88acb17622d9c9748b07122a243c09f911922c628fc5c496b72f8a2cda51fc8d10dfa1c7c51f82cd25ae2cdc9ce836915992ade37e85670afe4ff4266871f098e2ec4974891511a210a433193450b222b2c37b8ab7311e535c31d8b05166e0dbc892838b159b5ac45f44ab78dfa159c2bf93fd099a1c7c2638bb125d2243c88c891511a2198c9a2831d0e8a17e42c88acb0dfa1c7cb0e97c529ae2cdc1b791df09662fa2557d85709e12a861b791b9227a4c02511c537060522de17c820890231cf439d91508ef7036ca98470f8062039490e447d81e2558a0fac12b0802315a0f9c1a509ad02de26a859b309502ce085819f0291021e3938725010e5b2405997b317e902ce3928727010e5b241c0881105ba1c743618b092666245c487891b233a446443c80b7277e2ce433f990f057247ec0e980b3303902de0a780878e4a288c56f8ab7277e2abc33f8727159a255c408871f116e1b34361877b0e1e2a8405b866526660964c8782b92dde245c48788e301c6021c420919d223209cc680924123f607d40f9821908fa20dcaf94a238e4a2adc3938acd12ae1c7c45b82dd0e3a1c241b18a22956f1c9c3928acd12ae1c7c45b8c292d892046393872510225b241b991b71671204638f87270e4a22dc1b98aaf277e585c3938725159a05cc48940b7956e5b245b44051845e20443fd80b7000e00240284c5f837a492a62ec68d27d60fac066838b0566098c53b970a98b70de49e5460f8e5a183c3858770989f1b5c1a045098a4e14225f9c6772c8122de56e96c917e51a2e45b868b0b0a1cdca6f8c14916f161445b8c4e98a3159c4894c4fac620c0a45bcc4f116e1a2c2c296e90d0a52e45a38b970286637c3328b10989f1614bfa48b78d162b4a383c36b2e751a2e2c288b718a21c1c2c5868b29725dbc55f8707099250ec99a868b2ede5ba455687c506061c8c62785670ad22b1c62cd20b2a6e5dda627c6fd04ba0da44b6878f0c522ad448b8915059621044688c4f060207c454f82b90cca09ca629c0e32321311605096ee960f10a47908569295d1c1e99a868b29725dbc2e196e90e0e2b2c59b8b89028631143e2856906062ec4c6f861f160d314645b858518a2162c6294c55899a612a629c5c30e6e1c1ca6f8bec98a3) (ReplayFast.packedGroup 6 0x2e342b48b9a95372aec54d8ab9156633d45534f498416084276dcedb1ef23c7c0d18ff89e4703d49834edb9db6062c0c88f689e374ffc59480b09e33066c0cb8e5288eb11d487490fa9e2f03840768e848e1f100c3874f0f9e3e3fe40d68e749e071f7c88e4efd81ca039c8364efb837e4bfa776c45b030d3b8e09681331dc93b6e78681971f353b4620f8468878b0f147ea4ecf90de202a252c5ff2b2e12922eaccf10baa1962762cf2f032a4182761c2a325fd3afe06e80e31bad3ac65a58b3d0ad22cb274fd53f1db13a4e12e8d1c9b3336647f942f385e60d9a746c42d2cad3a2636f86f50de6281273fd5f129f139de272846a80a3037c0284e719cfe3df40cf8f289c5b50747164e6d941229942b48a428f6f1edc32c434789920d1a486c90d1f31398e14c91789c9701a403285409c1f1264b834dafa83605fa6cecd9d1b5e39840c98f0c9b5f06340c58e52997332e46d7818d0316390a6d7ce65033e3c3a65bcdaf1f0121fe7078cb710fe3dd271bc1950332391a3a6c74d09ce137c2728d250df11d3601f874c85ef0bdc9924e358bde0c5a719cf1b035639c2047c08f0161148e13482df0a4538c6219809e9c534b2c2b248e1872a3eb2105c20b23090bee4fb88e1076d082e10582fa81a71bd437980d29c4b1ed45234e158276570a709d6e929dd384616c83009c1f32dc7844e09ae5a259c1cc907e9a1f01f4a1c4cdb9fce336c6878c7e9b9b04f46e64cebaa0233aa703c4cf2d464bb4c2c4dff933254626cac9f11bfd04be6ca812e8e9b07b4234474b8e961b0c3a64e059c0a0e541cd8fe09c0b417c1cb8fb2983f16e42dd8c1e83cf079c107425586225344653825500fd37fe38b9929005937b66f6975e9bfb5684acf81669bf727ec2524df787064f126f6c51328752cae59588669b9b545c2a043b7805a27c41db4cd7a9720d9a013c12d19ad008e01180269b8319bca6647eb84121fac6e04d4f832a064c74f412f825e373475f40298b5616740b34025804a00a20b0c1611a9e2c3a6f4cebf1d9a06ac7194de19eaa3d942e58f229a372b1c6f08ace948f346c5234c278dc6309a013c02702cd37862b48ad693d73bb4a9f8f4881a7044c4f5408dadd21cdc6f080ef011a034ca0d4de1a9b254da6ecc19b1c7d375626684f48fe7392c3f98f489a2f128c21a83f49a0f03ac6834a47948e345c72a81ab1e01374e0c58195032e3e3a6e8c10723210f4e0cb83d29b2b04b46ca4dcd82523b226e0c5c70df136fe11b823f200536f6025824300fd36ee74381951c8936d67428f81033e3cba6d8cfb51d0a064c7974daf9f6a062c7974da9832654fa5eac4ff17a927264e48ea71fca064c7a84da7806654926d2c095037e059a6a1c0eb1a8504be097812d024a3c4210ac4050781078e0f182149a37345c68d8199032a38fa40dc1a31035368e6d18da71b49366e6cd8e6c9b4f039c0708dca9b4b37dc06d8e6c9b47038c07580dd1ba1080610083009b4315142b54d9d9ef239d40cf8f1e9b371fcc7ed4d999d66064c7b04d958266049c7604a0b8562282a6a1c0dd1d65200e6a188031c6135766ae91849b1f1104aff4d8b872e3dea6c4c78d0e064fda6bccec11d92064c71a4d738d1e5c6a6a2c12d1a8935be13192db0559358616a83009abb092cc494d578a024a2a6aac4c91a3932561368c949aa7041409144d78502135a1f8d31f07e20ece1d984f481a75d5406940bd881e02f26a8c0830145351609881251e31350e0c981991d85016602380589007065471b41fb900607ea69ec73705aa0c4a69dc66d3129327e64f8b749a73578c2a04d3591f64f34b044d2b8f6a1f22692c63f0c9e11aa691cd231a4a08f4117902e9a4b348c81482332095348e118823f047640aa690d031045e413268fd10d2d324c7c01594cc9a3b10a4b754d1b9e0e3dcc0c98e5a9a2f345c0d2818f0342390268bca47031a062c724405184fe0142616cc2b185a062c0c88e509857345c6168c2a9a2f395478081ad1eed34560dc93d0814763140514d0f825e1f92686c19f2a7d11e623c8d0d1c5a11247124d0d889611348704479a1b638a422790f888eb43ec23c84751d5d342e226847728c9342621f905687d31a442d383e891c30f0c01646d38cca09643bc842b0d021b4c47088b9122e497436393788da71b4c36294ac9a0f03747494a5d84b6199452e833e9a0b050c8fe916326ba447a2ebc7c50bad340e38d85c30e7652322edc13901fe176a431c25b10c533ee12d82cd2286243c8b1833f122a215c48b884108de0e549614cf98e365f7267ac665248533c60f3820899db08fc019812f2b4533ae3278647094933a604a809b055d339601995268ba7174cb1e958a99c303c40dd9569093a5b0266ac0fb08325772668c1052a19181e16e838d0c0d33363bc97f692870b343828942999749641cf8127026a142a616c18d185932e672b8f6d03263c0a08fd703023d32de7ba818b03263972651cca3161932d659b8589167932ce64c8ad917de162c6004cb1996232cc65a82e91df6113477e4cb5a11e11348454cb3a03e11348114cb19bc238441748dfa994f012c1884ca58096091c03f41e983d2083a651c58916093286321863d009201342554c9f96d616245b34c9999325eec5674c998b225fe2469c46f11a644ca64ac5cb161d324e0d78f0c991f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53c0a981571a365ae449087d50f1a450c5fc8b6b000a08146ca460b949a15a45d88cfb0c1500e60fb81e900710cd61eb90a683d32de43d388bd0f9100e60fb89271aba1f2401c8be3115e300201cc1f71aba249c0fb87870f9200e44578b050cca4ecc3869489117a2d9c5f385af17961c140fc867d20221b04a4f81e9292e1c74a3b8ade8073302458b8335291222f45ba8c110b5e2f7c8a181f90856245c80890eb24e6534401c8b4c915f1cfc2208e950c173f4485981351bde42b435a86af20aa42ec1cc823d081e483c2998921115e1f54464878d0c15249e0fb8bed17fe294c5de8429183a162439384c9162a249c0c18931145e4ffc5b98f650f920c0c85a8fd51f163a6429597e106b53d9638694a6924f04fc0a7855115ae1f6449396b492db1c344b64a5383ee30745f68bff0b12302452987c91abb1e9c2d790bc94a72fb42648589162a35745ee842b237e24944908841239e154409f818328ba028452998d716960ae4875906504e13d0638186c09abb19b45f687270d0e10b425c8d3b137e35745a54e958b5e22f638688bc9abb0dccb7f867f0fae2494109919d052a49048a891b299f716cc7a991ea92db28bca5348bd8f0e58dc51884f083ef22f497a81f6866b29349b184ef030e1bdc1e480af230a357419a807e917b33ec45e8b89173a2e6c5ab8b8d22021c9c2649336917b3f3c0fb8c091eca45544b68bef16ea132416687050f1e245448788bd22c6305cabd8849169925b61b7909d1d2a327c659896d071632d274ad09d216e44e42d981c51e825e4474a4cfb83ee33ec5c48b9d17362d5c55391010e4e1c14a448b950cba1b0433b867f172e21245934cfb99f63d965f68bff183a1c9c2c4916099f745542b48cfb22ca2de42a28e271a765ab41e68f6499f72dd45269489182233ec58b5165a2ca2d9c5d8948917ce33ec582516586de1c9c87d5157b09e243a8aad15516d507de3e490b50f92455c5bc84731faa07dc0c05157a17a16cc8ab8180a2c30dbc87d515783123f540e08f451d320374b458ee8a2ab2f8c4a18c0083ef4404659814b03ed4406b448b9c83ef32cc09a81f71d3236947a290a309fe0dbc5f741f7831203740fb881f22023d128a9d7cd2779453673981ab1e3944c607a98789ed71a747b5512fad3e4c02896c6430c961af216cc00107723444693993d1982559a100c2d9040144aebcc8b8c9c130ba41368ae892cf259c7048fbea24f11b434e86589e5b540c5e049558c8e18fc4aa86b69daf3cb4b8a8ed6a24b0e2c18846378e3e0dbc16686372241443e16e910f0629179e07a85e6a23f2ad456b8ad116fe2b4a553caa71705444609e922ca21f04f4a8c951713ca15f27cbcf632e423e5a7b5c6a90cb13c9e7ad8f6b0bc63c9a49cc665127143ee3d6892122761f5487d910f128a2974575510f96e65a3458a50fbb05e2e6a87cc423083e1aea49cc25b127143de8768e3324a543b6876819503263a8a876cf4d0332393a768ce5304fe3c9a6d9c687095536ae20f9638999f108c20f86be992f106c7684c49800210241fe8daa88c700046248cef192e333c6d9844b08c543a61918d132d1a09b4b4f4d5b8e7a46226a0cd410736356a86fc6773209435e9229618a193012402684a2a117089401650838d0a479a840d0ef28da4102835c42922490b1616282c700fd2aa61b7837315513dee7bd8faea0cb07c40028c0ea0c71a1cb7084a0a0bf456c3b390598cda5eda828d16320930dacc38491fa2c21e3c48791fd2232247a818d13d18b540be166872506f2316c89e9870a0571974587406d922e01b49cd4ffda35629c24cfd5ff2862267a7edc32315693c3609d924a85371354bed429185220a6c32c4e61adaa3f6c7b181931d6d37660d38e6a9a4707f47444c839906348c0d081a51ca5348e73081ab1e19320e7538f51033e3e42616c24d05ed30ae6168c2b1906065c6ec400b91f6002c4094305847208fc69183051ff93c6640f8821101a4a1ca14812094df60045374f0f9e1e3c64c5e5029a8fe05fa813d609100220346a9502389aa454a80fc4cd1c55406e53b8314a033291c248848f2b0107de06e81f6983706e460d4bdb84be2f6a809d1cb2dad400e0739896985b04fc6164fff8efa5d326c4c65d1b113fce2c7938e9f4308b49f34c6586e6319214fc097053d3b0e0df8ec299d733ac7d04d53824a354a6fbc7371bed36fe11d8dbe9fe31db4af443e9886a0fa25ccc66b1731174e12685d29fdb1a1cc3b48b7849622da3d8c6f50f6111962d284648be3329c2f847498cde1d2200cc41f00313fae1c581ca94371bdc50d4fe78e0a632226dc78509b5294e32b8a529c8738bc136902680275f0c0098e43032a39922a5c54b1bcd3f6e0cb819b1c9d3f06c7f8ff49f633ec482f411d86e204727d8d6e71f5d3cae64e8bcf1979342e7018f2b20b23dfc6858e809f5713a48334fa18c9e191c2534f7d8b52128a7bdcdf504da3e82059c08901653de607591909c5b38b475c4f758b6616dc21b95ca9c571c5c98d4e239c4643dc715844b21bd0a7e14f917c9c0b3814824908107323f027b2cbe727f630427afd5c902fd3d662e285c30c9e191cc674e27977e2ecc2c48bb09c473d6471184491c4d3d66226844f21ad0c4ea68932506253d4e0a7815b0b6531c663895ca95734eac51891c4954f) (ReplayFast.packedGroup 6 0x143a86cc5172541435686e90d921ea102486a50dd881643723a0d09b20f21d0485050dd880a103486e50d9880e103c86c42239be6088c7d651ad8816466213bc1f90cc209da8b0c5af22c1338e38f8323059a0dbcc018ce2a237446c8d6520780ce019419b8ca6a3e30dcc8d6911b2f5d471e05096e491b71bdc46d91c6a1af0de486b9870a3d727f4b944c418cd231027b7c049009a36ca356c6ad1edd47a6a8b89e4a3cf0dccbd7919b1a010fd62dd867b188500ae01583f4a1171cecb9b958d07d6422a8f1c66523c30ae412c8272a3ab19e4365c3d7112a2374242947b0d95472e8e58916a35b0dcc914511791ce4f0c9db8afc9ae71c344f894a6970310ac2148b808d1b0e2cb8646158946105c8b243e78d1a0f9c30a9724843f1cb430b821e8e871bf43a14ab78e7635cc55b403bb07e0dbc01d9117234246b28e8d815235e4f0a8bdc71f2f5d4126434904887ef45ec1fb51cda2c60dacb999824a39723748e348f58e0223d28e4c71722b146b662796f28ce319c48d651c7ae621b2a8abc4c709e12fae0f8914517f12a1e34696d08ee70de45f546eb8dd61dca48cd15722850e163ec8919276d05760ae838531ae208c54351c38e0a30c28d9c4d126b146b61e68717299946aeb63831aa2030e0416e8a6122021cc459051a9887a10ec411802ca34742d47a284ff217946260028b0e8f4b2adc3d251838f1a14c43328b0ea2fb1e142678d02999b1c1466651778e0a1c0c5b64ab994c22ae28bac2d5063545ce13082c8a2d34d0c60850318e4e2e22474c379206223a28b3c78d182141ee3c68b94802b0dac00a4c3da0f63f420afc6f30dce057a5f5d7af227a30f20f7c26505c607ba496d1010dea24b20afc6f502be2faa73bd4c90cda39da1dec647077a12aa10fc21f2b194596321864b0d6d45865bc90b6a2ab15ccc37504b8e3646143758770a01b27ec1db4d5d8ae635727b8d7e930c136fe832925a860b36fc182900d046a412a1d9d8cd22a20eca3b1cf7103463c4a378c6f10ec63f8283dd07b07364152780d02b1ee606bc7805139846208ec81651159d7e036c73a51018e1a529c87dc2dd21f50c1611e83049a4b00041dc8d24a1f728c41ae50ed84ce027a2a9c5530ac542ee1258310a1670eacac550b184960822792cf251e9e06847284fb7849a3d2230dc61d0c3601fa6ebcfb71ccd362e04280891bad1ab635683991b151ab67bf839b1f051a8696686ad0d425892792c1a51e9d345e68b8f252cb53e3e321864b0d75345e34384a72cb6184468b4e3184c638c2378c7630de13d3e7528f8f033e3d3a856d31f2306555a855c4b90d0e56eca7d50a78e6233ea7e7c41d194939be0f5828f04d130266048e6e981b3f3c0c78c0c9f9f3e3c0cc8e5e8ec73f3c6e98f0b033a3c1a3abc7630eae1be2832c6450c9a1aea815c1a303523c527dbcf6f034a3ee2470cfc711c23eda808d61b20ad3f3e0c7818b1e9d383e24f80f30d56383a7d2c0f92c7d3d9686881951ed13d4e7528f4f03263f82792c41709453c760828dc682c7058c5f78ad90b2a2f7a719d0ed1c665dd274acabf15b22b5c54f8cf5155939e687f8f670a0243ba378cf7703423c72372c6e50de20c52726ce791e4a064c7d24e27a9a233c4b404def8bfe5df48a84d97820a4da2276c6e909d93576c3695ca9a0f19ccba7475b8eb61d3c37c406f899e01ba67dc71b291930260ca81991c992b7e332902a94a71914156496d8e3e51cc3a249278dfe1d12464d49529f61aea01ccd970072207633591148c17133c278451b82a2158a111c26d1f3d00e601c8a8d04450fe633b83358cca503a111c223007205440c18151066a62acae587c90c86192c21e95732db61af219ac81d0c15088e01c822317122e7455f87270b2e294a111c22300720cd454f8ad915ae1994a07867d159210dc9754335844600e428d88c9162e5a8c19a813f12c10cd65f7836d11da21a48ce92fd17be16549da8b4d2d320fe419a8c16919325b497e89268a370db4111803917da307458a859704b623246bd868914ae097c28d8bbd0cce4e8497e8bdc844700e42c2822317122e7455f872714a70dd4a3c90fa8447161401c822314a62a7c56c8acb06de483c4908a5da2761f5452e4a539eea0db401c822314a62c5c09f855911da491448d98f100de0c0a529c5852fda25b609f81808447161458a88c9183a0dbc56b8b150b6e16147ba813f12da23b4922892926622fcc1818c1504460a524b6c36f027e28d4476924512524cc45f98303182a0fac50348c984b630741b78bed0e4e2b5c1c98b4b11923f1c33f8c5b031a5e2c492492782c65fb2464cbed1736307456b8b4b0e4e40c4bbc48bd979a1dba457c4c3098201fa40ed5732b951e9e03d94268eef2074059460b8e1a4ca4ae591930c86192c03b80f9290e186435d455f8d3a1e9a0fbc4cf03d33dd42af403983ee00e40f490b10c1616bc34384730b66062485c8fcf026a1e1c7a981830f4e4ffc8558d070eed182e30590b68eef102c3bb84b48f4f1aa4360c0fb2c7d07a6220803903ee07a48588fcf216e04d42d985af031211cc25c945f2155182e9018cb2807307dc4938039149a182c6598e27029e5c9c2b4866312623ac45f18b6b06e619fc39387052d21182e0fb860b19f642f2305c039124e07dc3e4873f0c162f8c5268b0d12da)) (q (ReplayFast.packedGroup 6 0x624c2e08cdf19fe322c66380c91a9a00d411b89d1004d01f6022817b0b8901160af804500fa034e0698c9480fb0114c97804502be034c31f80450c8e057c35d845f27fe03ec37a989302e2006400185c32a2e491c78d87ff0a7239fc6458d391955011608081fd02f630bc0b9863f0c8e057c35d80030b82171c8c392d9041e547c03e807505ce1ffc2bf8d0f098a13e423983bd1892011414b813304f10ef637386ed1a450a5e0008037189201143e88da7110a014c648410182021e5c00187c903fa006432386f50602335a13cccbf04f231fa0fec17302f618fc323815f00321aec00186e70de61bb474481fd0a4a1ffc20f88de82bf000c2e085c302be093431284230ffd057e0af992f0dea624c001951282bf04042e1801900020ee437a86df0f2e64ac3ff94470602000c3238cd70f9104066c2810102f6057ca7241018202000c37a8b5132361ca4126817b038b64f46a38aea8203191c31f86bc80330064ca28564803300642b281010ffd006614b817902ee15940b681c5280a64b469280fd03be006435882fc852f16043288297000615945788c4d1a560ef217ec00300020ee437a85c105fa03246118f2d1a9919462b282970b8b64b400186f5312644443ff42978b0215942e2992d02e6193c37a8301052e3132327c00316ee1ffa2e2c17302f6159437386f502c349bc0b0831a8203040420f8a508acb16043ff86e70de61bd437686df0aca05b40bb81c52b9228122b2c5650b8a193c069c6f50b82171c069820e8c9f1ffc31f86470b8a1aec87c864f0aca3254923992f000604f465785408c9f15946c245c58aca1ffc00185c10b86108cac8992e8acb15940b9817b0ffe1b9c32386f30dea1bb431f86df0d7628142bf8daa8acb000c3ff86e70c8e1bcc37a86ed0b8218fc2e186df08466084ac8824d02f605cc2bf8a051b561af437a8301052f000c32886f51a56650a0b0c24f0dce1bcc37a86ed0dbe4f5c502415f8fd631aa069d27123090066001807b12a9000e01f87ff000600643b595448033034c6c24003807e000c0af86e70dbe159409d81610d6a00620b0c16100060a5c2e386f5230a17040bb820f0aca17143b38c948b8b0a5c6c2456582c253d40af4161852e05843ff415f807e0a5c00187ff02761b9c32386f50dbe05b40bb85650b8a4614c9689352496306c0e2815f0f7e35f429b8c9e8b8b000c29e88f08acb000c0bb81610b8e170437a9185041e118e37a91851a4a00041dc8d2f191633fc61d8c231c1235320e2c6e70dda071214bc0d3007d07160dd8e8881a705e4001c1c52a8a000a064c00119fe172c6c0400381a6032435a87ff01921d9c00083b91b3e071406980032ac214f429f85c30b8a633414b992d126a0b1466f8c8b144a00d40998da6877b359466f41fb80020ee42e085c319823ff20e2c7ff000605863b58d8481a71ffc06480030ed664ba064cd85000700fc37386df0006071406486b30d6a1dc2064c1fb0f8a193c23181730ffe071429b800301a64b6403380750afe61e41de864f0de65f6c0b080c9196505866a08cee81a707ec3ff81c50c9e1bcc23197db02f605cc3b38537000600041dc85c102c235045bc8cb31ede0ef4064c0c901a5118e0fd87970ffe14dc00187c50aea16cc37386f50b82364c37a830114c20d9a0fdc00329c9071600186e70dbe07ec3b887c50006321c37386df03f61dc43ff85370f2e193c379817302f6334c0e285651eb22de423141c58aea16bc2d981c519d5334e37a992d06021944ca14c8783f6339a13cc0010772041c0138cda826704b40998c8683f71ffc3b3827902e607ea13cc6470c7e64b435e41fb80061ffc3b38cf70b86171429b98cd052e00046798db71a22326c6698d5f046e07ec13c4cf780061ffc3b394e4800705cc0014c6b80020ee42e0926a80071ffc3b687eb027a1dac2e185c518d6107c001853719ee6334a858c49015233cc64d802719a531ae3ff876d0ed6313214bcc6b052e011264acc951a5d1fae37386f30dda170436f824b05f21faa64ac0010b8230ec67f8c951b0133660348063098930be01a8cd901ca30ba939c5b1071216ba938c001077218fc2e3824b270531ae023804118d549be37386ed00960a5c744526d860629542fd8a58a4d733046a38b0ea4cb191c31f92650d7149a603480673041499e1238316a4cb2d4435e52618d0a490a69ec4cf269a182a353cad906de2afa34dc69b0d4d318e16a8c631a793846c868e1104d144e64f884f09a4344e469050238b6a408c2db47b78f0e0d4c3db525d8cd253328d5d1ab062949660d58de2a4a712247b55251aaca4692923c45f29e5490e35f94430d793e1e7488f3f033e3e1a91ac6bd0d7e1a0c3125233a6be107427750dd8e2643748f65115849a4564107505b8d0a1a1c2da504585421c623a3c71f27b21d1a80dc26124b53afe39e901a9bf3636c661484d9d7e44546fc4837906e2132290c72f2c42148280bd01720ba09b470f50158c8a49ba800c6872cb21af270ece1d20b609b480a4ed59daa41141749000a45f1dac8884cc38bde330a914cb35167a16345a652218c36493a893c66d0f0e10cc1339126a42300cc0188dda9ff708d411d822f1ff548363c3977e88d719b47c7846a9c6b38d4c5744d989b20b940894a1f805a287cc6c50f58db61b8428f50dd807e) (q (ReplayFast.packedGroup 6 0x10ac4cb901f2e962efc60b91950cce16ec33c872101161f9c293807889072f3c2cf85a9176a1c4c0c4871f3102120c5b18581152b0dbc31b4483b1021c4c26687810b0a1cf431f82cb302a248489d848306de522c57544838b0a6054490913b09064dc45864483885613e42c2836f302a248c4688925112a19f438f832319c6120c54a4bcf976a16a45e78be10e3e30ec5ee8b63059a59ca61dcbe1179e2ed42cf8585187531369958b6c98771334626867d0e3e60544928923124223443ea8c3b18d62c5460a825b0b7625f4a508bbc98d7605449087d51246234438f91d122464ccc2b3932b15f5313639c867d302a249449087d51876312638b8c3698771dfc8c18bff162a303c215825b0b7263a25f0cbcf0b562f8261bc60d1f3a5344b034be1983a2dd439f818906721f245f0953f06ce3d125f0c323059a2f8458b4bcf8e7e16ac27c81890b9a1f2465e82e7179d2ed639f85ab09f2062437e8701176a2dcc2e687c91e552f3e5e78c9c976b1bfc38086c50df616a42d585850f0213345da8b6316ea2db433e89b315d619c45ad983730292ed63c085cc952b1d1c54a8744890703740758482975713545be91c095fb5cdc026908a95570d8cc3f43d5a43e2e0cc408b5b15562ec49248afc823f0f5408f4afd8e4e1c4c2c08afd0c6f18dc2938c3695fb1c9c57e93711b2249145d589290f5a16142c492fd176930de166870122ae5e8a617ce2729a20924bde4aab86de0dcc1ba8b8306c6480cbb08aaa81af0b543e84099a67e026406b4c238e5e1c3460dc4cd0c7d3036264858b1a092f8638293c722852f163898e0696f71c9c95485890992475a5bbd71d172d2d86191874696bb050cbf64b5182560414a194b33a02a0ab2578c42322ca5f2a55ec687094d1bc68688fe5032e3d4216ccb3316c22f14b4e8b0081531bc416c80a89537311c18b48eb8cf223aa54ac40f17c1026604c864694ff2adc68f42a7a5c20a9c3ef4a6f9e463c3a530c0f525dd22a62e888a894a3050c8b74001800241123dbc0010f6d2896000925294370004a26469b80021a6a502c0012419274600090d8937f000489349ad800235ca4cec0011f491d5e00087568d43000435049998002383a4c3c001214d1d6e000875a8d830004360495580023daa49ac00119f51d4e00087528abf00042af429180020a42488c0011e05175600085d4921700046ff48fd800233e2479c0011add1f7e00087de91bf0004b1f45cd8002173222cc00108b11c66000871890c700044df45f1800217c2413c00131ad179e00085e68fff000447e47eb800226b23e8c0012de11efe0008a948f73000496047b1800248c23d7c00114fd1e8e00092088f370004c0c476380025912152c00105491d2600096368e5300044c346f980022672048c0010121122e000848a8527000414941118002044237ac0012b591bce00094c28ddb00049d446eb80024eaa373c00113311b7e00094a683db00040f646598002209a328c0012239193e000890a8a33000428c450f8002143a323c0010cb118fe00086f88c070004b6245c78e36081461b45c5800252aa2e1c6450c9a1ada2e0c34d202515de0cc8f308acb19a435d455380020c8c2e68aba89fb1c8419286030e89118eb6c891687ef0b5418b43bd8e0a1c0c5ae4329805e1e8a17ec36f15790b6e2598b9683231d8c0c881971e0902a637880a91e02374c78342d9833a3c0214bc29705b206a40ce81b11ca90b6614b8c0d1eee06947394297852e0b646ec8f7285b306440cd8e5a852f30347f042798dc61baa11bd115041107f66538ebe83f719fc86b41c58cfe479a0b0cf710945057e88583f682675ddc8564101827e3c9207cc5531221034e85586be81931bdc53740358afe00d2054c19120550066094801880fb15dc68340798e021d22022c7371c2500fe34487ae806b0b6c50d40278cca218a00cc2310651002e036878c8003000401f4003889212da000c5810002002c37986e70032000c03493672ef6009c41885ab0f91009e000800324d2013402586470c7e00d435c400b8b02000401380690006006403285410afe002c37386f5008a1ed459040458006000400c806500d215fc2a087c9001713e40019269009a31240548063009201a402284c508e633cc65d8c751b5a326c0c9800a808b000c9348c4c806b17042e3968303f5006600c8000804f000c02686e70de65dec72584fd146500660019269009a17042e18cc9146649b403c400180320004013804502f205b403e992d006a361203ed40524de306ca9540458c9e006600c802701a6006401380010dea17042e38d3331260114357944908c5011600c86f5004e171c2e08d333126000c93281c4804f05dc000401982f200060138001008a193c6c28019325a00d635a8d2505f9006602285c500030114327800107721bd42e0992d00fa0c0400c8797198264f45b6401980320114c9686f500fa0c0432780030c8e170c2e383670f6223cc01a94b90f9100d6000803719e6371469382d9006a04cc204882b327d01f602280270dce1bd40b98160804f011400c86e70c8e1bd42e0863f0b86171c36f968301f205ecc498b7b02e201f449a80270d6a117c3dc879b27fe1ffc20f98791e3614e473f81c9058a2a6a013c0450b82171cb41817b0c9e05c40018001077260d403e89350dea) (ReplayFast.packedGroup 6 0x3abc2808eb509f2019406940199ca6013475785011d6a13e4032801901a7569439f80d28033394c0268eaf0a023ad427c806500d23acc2a0804d1d5e012c18e83111ca6141475d8e7d046204a439f873100320c5c42f82d5125e086a01bceb300960c741888e53009a3abc2828ebb1cfa08c40948037037e006442f821b814e39d40f1c1bd106106fe18e804b062e3a64a698c2d1cf5034e729804d1d5e140475a831d00961cc418b82dd13ea1b8c3b882d505960c441b485051d7639f4031801b003e008463c8c7701a6235c3598a1b0d321a94ade825711923bdc7548e7b037e20cc0f1827b04d106fe281850710ba21f400c822916563062069c04d1d5e394c2808eb500ca13e4ad2873f009639f400f844101a63a3c0948231037e3aa41fe83a912c60efc440883b10c200641738671009639f477b8e7b03c60af4359808e837f0194ad2873f009639f472983cd1c7a5824404886100320b9c1748ef71cf504ae9e78d5281a713e42808eb50eda5692059c68729e5023e0478fb50166382c0ba905681673b640478fb51e5e02cc0698f81034641d46da80f107e2352482b81792b8e41cc0ef906f1fd201ec4038c8b0fe2575c83640d3811e3ed4648808f1f6a3cbc05980d320ea06b47428ed9020a06bc83089b7209a06cc151902d0252348413d81691c16585408b880110162034419886f1aa6086c27c85050b161784834856b22a2123c14440d3837e41cc652808f1f6a3cbc1f8960302d605a476c8e0b024a045c40387f102563a1404180db096e57fc051959d20da1104684906728fa34fc3d385d31e920f1c069412b811e3ed41f88ed9194a04ac8348f2f2b9241bc116c4011aad04ae0df8ca5025506fe0478bf48257023c7da845920e6023c7da847d1d0a3b640478fb51e5e049408b84b7100e41b43f880ff08261234b2595fe8167023c7da8f2f037e41bc0958ca51db208b483a8b510a0241a42f5907301663e040b4847d1c16237c18f40b3811e3ed479781bf20de04ac6528ed9022e200440c8be516a2140483484f9045a41d41f88c950b62150c0a480b301025fc47424c95893a32aa5a8ced9037e41bc5a88f2e845b3b640df822d20dd237e0478fb501fe3cbc27c850120d2104c24682a122fe55620dfc1bf20e617ae0478fb502f2415a18fd06d096e3a120dfc08f1f6a04ec1f881bf28fa41b20dfd057095a023c7da8f2f02d605d47c08e0b010a3bf422680a50fde201418f408f8bd63e0446f8ed91e5e023cb2f81bf20e9023e7978ed9011e41b463fc0eb2d15237e76c8f2f020a3a1406e8c948bd70fc463f8cbb01d6038c06e906d1c163a14a0d88df091e419c76c93ff20d21104aba449b8bd6126ca124cbb811e374476c4be1902e20344588be0996f1fec402809299573a14239848d27e23c5c836402b882e330c2f7802a87e332ac797421f8e1a0fc410f83b2995f021440d48df99aa1a1c46f4cab83123a7a652cf2f020a3b62210c4211949326e11f805893a31c6c4e84c95811e4642648c16d20e5321e22684b12e86045a25bd4412c0111660b48e0a837f0254093808f020a464424380e31002382c406816f11f614148089069037e073a18fd6091db10a86246931e845b3cbc27f8b50811f06240e98cb71b623cbc0cb90752cbe41b46488095190e010c76c810526d23cbc76c8105011e382c18f81d31b62065c83a8cb72cbe41b46488189012a321c76282a120e6325483b9687100e202c25b88b10882112c833822d2166139483481f520dd08b6802822d08b112de44584b6992b08cc22cc30920590a867978ed9011e382c0e98db1032e41d465b965f20da32440c48095190e11342e8889b096d023e797819720ea074c6d88ec5196e06246a480ef2cca54dcab182a11db241a4047844108b23eaa18fc1d3196e4b4418f816f1c150c7e797819720ea074c6d88189196e4b447628ed9020a05cc839904d2cbe41b46488095190e010c63f844d26d2348418f8ec32b2656ca648c40b07fe1014837906920ce1274289931e991712442f34c8781b203ac068849120d931fe0968ed891bf352407d845d08320eee46f86690775278612989e098eb1cf429c851e8c2b12f430a4c6b9f7637c42258fbc90a321447284c519d9e5822627c07b249511a61e4846890ff21fc1a696ce98770d740b5914086a721fc71983531bf92f8640f852d00ae07621d8c3b12b992f3e09f8d9c868f162c1a3484b891a587a193c84b064e0e7a5dac66526665a4c1394997ad3a4adc237497785725e24b8247b1ace215e4811478b8e5e1ec2383d16302860db46278d048da7458c88c858d31f91b1612e87070d8a1b244b4904882cb05948f545ab8b02244a290ca230a330f342bf9312890701e418192490b56120c5ba859f0b5201e46008bdf0606307438285190ace49f480f84cd14461c349898c110116465432e88490e0e2d3228ccc1d060630045ef8b170e0a0b3419c866504b64e043c589172f2a3ffc4248c16890716ac2c2859f0b5201e45ef8c01060651d41c58b4d0906307462886d3162d120e16a832f0e361e0428c850f0f8e148203cc5ab09062f3c3c085cd162e096c5ba83230e26133439e863f05961dfcbb28b4d12ee01e46084977919e25dcb8e8c1680f30e2c2d587810b9a2c5c2c08713099a1cf431f82cb16ea16a45ef859f1802)))) (q (q (ReplayFast.packedGroup 6 0x164c3e18a6c8b27164c34c40978b02008600f802100d20d944568097184e0bfa2c9c04d30a21a9c026858100921e8421881890da6164c428953f1c751b4ec4089c28d4f01342c0867d0f4210c436986a70e3a1c9cac08a328da71e8421897b313e91a9e025804906de0b341378aa12372600c09f892110e2072489d81d326e20e7c4b2831d22491a66024804d09462882345c2b919710fde19783f68c6f16d48ed85b28c170134025868327d517b60248a471b3a30ac3e28d2a8bd719f419a4563950226a48178a708aa7056cc2e452f8e52417a283cfed22a215fc69d4503873a47cc89144f786461bf4391894510e62404193839d073e62ec89080e9081e5cf218fc5fb063e2362222c4372b990fbe7ef81691c3d0e16c71856907090f3e434892527e90a7e476913d3185003e20185e3001e0f72134cd9b1a9e1fca0fec0f101fa12fc343807500ee490c1f786d4812f5294c3f83ce800316043dc8445099a1c4c3c093890b6a19ac82d879923da143c28980010b0a1ee49c484450b6a20744ad87810e2647b4287851306ca07f4335905b099a26cc170920713f61ebc14f82690122025c8149860853f19ac3c0829f09db024401e429f85961c4c335895b099a1e044d982e1240e44343d7820d201a095c1dc84ed053e2b845528abb0aa6234c56d44ed95662b0c5cb8a9d15820c8c467429f86de5e949228929277a477456e41fd8f021c4c8f6850f0a2619ac3cc844520b64e242da87b9099a07f4000c393000226cc170829f0972157c814429f886237ea0fec81d12b61c4c8f683650a2a19ac3cc844520b64e242da81fd0cb648bc7f890190d7507f68f68513088a4e242da829f2b9251fcc308435087207f214fc7810cd611149c485b50f72291c38c829f0621025e04b8718830b06040c2847d81ee077a22ccfaf1d0206347bf4017802e1e62222c4cd0ae6158c21d8781087a1c4c8a39223309a16743df8cd908610fc638f8a94877f3d0c0c58fd087531f049bd42898e3e18da119c4cf0dcd04a6c8c8530808b011492480450b021c4c09497e515b104a602287130b020c0c0948abf06de1c7cc3383650c6e2ad2022c129008a3a540228ad915ae04a455f8233158e198c1448ad10e061a9c6b5853115a6245442484b311a20c0c2fc871f317659b44938ab505960c7e18e898285132b5c119804515b20a24181831f10922b4a18fc67702522afc19a8a9e85132b1c3318129157e1bf438f974b21be2b4a126c5750c1508ce0228ad9129e15fc1198ad10e2e451492783cd0c3e61f412685f915922b4c6198acb262614e445796e3244108ce0228ad702522afc56c96ad06de35ac09f878d15a6488c4878acf2232458c36998fd159247e4659404595ae04a455f894d008a2b441198289071a09ac54f83030f1a245403688d1156a1b9c631882f063a089c46c8ad2851315fc0228ad10e0619740948abf155a0dac1448ab50dce133c567831f2e762b2218fcaad2eee311454f428982522afc3ee8a9e84672b5c0228ad10cba04a455f8ac704662ab41b5825d30661c0c32e87830dce17342678acb159e1fa4972891707ea1a2a119cac715ae01145688129157e2534b7485850f1a243c8fe8233153e01b455a86e7098e133c94b8ace84672b5c568878d0e6e1e0c4a68d1b099e24d455a806d153d01160948abf129e1c5c2eb83030dfa011455a8fdb051208cca384289922a243c42b88d122c6526cabd81f1155a581cba585f92e262b4a022c94f0bae0c0c37e8129157e1e0c37385cd099e2b2c54f8acf04b619949998917008a2b1c97285850d165ba41fa8aac808b1b9c26787830b9a0b542bf9145079a187cc3e923d040a081c27785b1027a0112119c665153d086e0568e30825304a454f420d8e2e00b41e3925c82530b741068ab50252056c567813f0f0e086c6118acb119a28fc56b891915b1086e181921f041a3f6c55a812902b62b3c0ab8153027e253c56b98f1122a234410d8aad27760dfc4d78ad3223e1c8438b8d9522420884293882f09e1086ec78891b10f2245c420870104b20ae4bf0969d176a0e7456c8ad103e20da43429109228a16146188ac6841b0d7c16b9893310207c456b961725ea2ab418186fd04662a7a094c787129e086c094835f26ee623c51786f4825304a456b83632252495a094c20d153e2ad4382812905122b4499989170cca086c56782b904b22ed40f89145158e0fd4bc48ad315b21ccc61b4289a77e11145564233857209645da421b8e361c3438b8713156a0c0c5688ad7153e63c448b88412d3a08369df8aac8253253c2ba84cf0f3e27f4bea856312c22b5c55a86430c962a7c38281290dc61c3438b835d060634ac568918306d23f6c92f8917056a280cc0b86b88253253c3cd8a9081a71b6c27640199c7a04a400c8e9901a636744e4834d13e9006600c8129825206fe0c4883080330064094ce3d01a754fc72940199ca639d4093833900ca018c03380690312367478789c903ae37f42ac8e3d00660064747804d1d5e012c73e8e5300ca019c63c94d506160c1c37a8935066e1cfc3ab87651d7a3ad411985010a5d00de23885ed09ed00667298019006e04ac71e4037803e019c17394d3041239ea00cc0d300320b9c729804d1d5e140475a84f9063a007c725873f0e624aac01b8ea9041a315a069ce53009a) (q (ReplayFast.packedGroup 6 0x3c8451d890f0b5247f44af8bcf0a990586038800d086201240269861086e05849158619045228645278a8111aa1c0c9728a3a845348ac024804d00e2058430c84310f12618421b86870daa43242d398b11cda08a43cc894712920cf44a9422980ca317c3c48071009217b4495937f0f3500360388359001a4f7c5328369245601240269861086e1a1c114922b06d24ef41d189210faa63c44b743a392421f5489142299492284c8dd92370f5a1c745b4400d80e24f7c006412380e24f7a006c35900e2012400c836900ce01a425491f7124a248446e800d02460e8c53c860b0c4a08a454443a38faa1bf48c1429188ee178c81d42298bf6641c23b90fc824701c41ac800d024608a4547412386d247dc49488791246234433e8123151e1ee453a87030cba012400c8369009a012c03380690bc21c9431286bf1e4e0ad4c8283a313fe064c1c0895882470da438f81230dfa25b42fc86bf056a285a091c04d009629e449388d90bf25bd4544400d86d247dc49188d1124a23741ac8071001a2a3c148804d009200642918a8f29322a2433483690616048c3a58c330a4e224c51c429180e25264544866900960c7419189db05aa5d241488ad514710036038949906d247dc49087d506b200343538a84801b19f41ac8071009200640068563136202d44ac838113fe0cd44c24563930a0dfc2f589fe84530da48fb89210faa0d6418e89850bd6450c4ff988f16e10036334836923ee248c468892511ba0d6403880490032018c03386fd0452003413d8291059217e4047827f177508a633e896d024717e4148400d80e24be41b487250cd252642e4804900320a442fc8c3327ba1d0c5dd8477026e3d84c5d8563204257ac86d800d10fa08a2006c80d106600340914563aace20a44d5429180c6013402580670d7e34a48b282910591148e8468477210d12a61b48a2914564ef449087d50ead0d66038804d00920d64242c4750d310d663d084a9009a281c1b4807100ca018c024806700d20d640b098610c3210dc9ef88d5090a148c49087d514ca39b48dd93431489148e91b87ad0e4e28da242ca15142235ac506435980e20d64218d3df14c90d663d08359107101c62c985850a461e243d987c900e20da4242835908621fa45368839009a0124c308f7d084a290c2b193b10a91158e36784c90f5a46ec5d8443186b248ac41c435986b215e4c55843086b30134503858511aa15d426784313152070c1ac4485809a281c3c485850ace158c21885a30b3e0544c558359ab9610941b4877914da29645048a33144216ec33b92370cc60f5c4e989251242239444a848505060e2c4d240718a461e243d987c90b262074038856306b229b22b1ce6d095323543e3435980ca018c0ef804d140e1de42c285a30b3e62ac52c8a09146628842dd8677246e198c21383d7124a248447285e9112a095c242856305062692038c5930a461ecc3c487c9103a019403181df036e16140388359095217f49a193b71502522450c45fd922e21043bb804b0bfa0d9a3bbc01f00ce5d044ef8209131a0014540969d137209842b144a9809a281c254890f2232458c91b98fd172e1cc4369c2dd164112a69a188e70f221e3c41886270d8630d44fa40718b26148c3d987890f922074428806500c6077c0268a070b0a168c2cf84a900e2289c91b89210faa1b4a038c04d140e0124038836f0eee243c88c9237237e28da3bbd34311ce20c44b544a98b26019403185230f6620740ef859f0b46150c3c487c910a206dc0268a07009601245458a3b145a0f5c03890371eae3aac8728f93050a03843bb84a890a3019403181df036e05e42ba8359809a281c2c28359107323542d74831803e019cba0820923110d6602680492456618432b835914b229b43928677246e30d44f691bb13c5207602687890f92281c2c28a6d14b21c9440e8045305a04fc0a797ed13e920765368585009206245238375086204fc2b3855526ea290a3d9c7c50b261ecc3da8783194e01940338337107224d2404c30314124b9c521479b803a006c95245238f36299429185928ac7012c02486890565148e3e1873f0b02619c21883630ac61f1c39981c3037a0da42668097003e19c403380650e7e0cdc38985810cd61e042c2806300364f54c6390dd02fe149c28a89f50596464c30585228e67025c90345638f861604218873f012e481c031801b016206f40e1817e8a470e2c29187330c8e158c33a870116c25a844c647f38f6a481a0fdc2cd03f51fa646a85b28f371e6c53247c78afe48ac21898ab0b5d1e6e3e3879b0f73182c542479b8f861f1c549866b0b26161491b89212276025c92b898516e20d8c9b889fe8f3348ac4a04757b1e225c2353c6fd0d4d1cce4ef89bd03f62642353d3331301164e024804d094628843538593302601340248a4314b20ddc51983d7185201142ca8ead016a5ba44d245938d4e01342c985870eae28ca2c9c5930d4e2994c0d8a330e66282497387718f8a0c0a3abc7352b011ccec098a5900920134428842b07ae3ab439994bb117223746dc85f90eae493c52a4757b02629646dc85c90f8a49b2399c13f033e01141c794c08d4f164c34c86a714ca1ccc53691d3237e282449087d50f9252243c68a548e6728cc2c988d50f911a9e3538a428da7239c4b846a78aea25840a884308b27) (ReplayFast.packedGroup 6 0x2882034c01d13e90146736815b13e9007609f806900360dbc1ac92451252014403893df00360dbc8ee801f00ce08243d0800d003a1abc4ea8a85130246d4b50953c80d300ec2b3800d00a21c54354831880a3006c1b7803b027e01340248a652fda16144bd85eb004e288433a92fd095610b4736403b80d2053c0a8813f00360144521803b13e90146028806903861ccc038c95b02e6231a034c07100a2161409f801b0f420194031804b00ce01a405c8dfd129218dc4ab9237124245ac8e7895d0a9a0d8c38984292682250205cc585027e006c2aa815b127e0dbcbf6895d0172491449493bd10c902e6476893280e30194031818903be06240288585027e006c3d0804d009201c42aa815b1c660da41c9910d003627d452c8bf3124244ec476897a80e30624028813f00ca018c03380691bfa01c405c806700c60624032804900d20d4c3c3801b0f4200342da848912aa24aa05cc1890b0a006c3d0804b0c6e290c52c872526ea4d1c53284290b062822038c3750035014609f801b0092014405c8e6102e608a41ba801b009a06d428e8a3300e2290a0dac01b036a164452141b580923c3c730800d00361e842c086b50f921dac61e40b9837e0146032806300a2074c0b68377017206d40ef40b9809a01241f78eef219a3d348618ea30106036c08281250a0a11fca0180b886ef01440b5801b06ee05440a783690f420134025837306de0fdc4f68a0f0a22279cc5c89e886ef0dcc1b789372c2e24fa114c00d00c601a42bc85571ede1312028c045029e27d4b618151027e01442c0801b00760da4525838b13421dcc36186d1262d0146b61836900a2006c5219245125221ac3ec804b231659bc5198a2123b6477452c4051ad860da400d800d00960124114803b06ee0e1c81f8f631d6e3fd409380510d6a41c21c3c01b0b1a28846509301063227321bbc71506b34c044e6403b80762992114c8ed12e501c639388ee8037006c536401d809a012c35796f4803701c4114801b2fea1f1400e87f28037018c3e2801d0f860034026804900d2006c4d184c50fe64bb200ec7c3001a0ddca3c835900370194031801d0036077c0b385ed00890dde3e2878300ca1734ad2435980961cdc1c7917482531cc4094433db1562112148c04912ba26d4345898884530034031806914da0a44aa383593026003414e806500ce01a49ef833d0a8218945198a5924da08a219ec4b9009a01244d1829d242e16145198a651486282419e8a5486b3003414e829100ca0d64ad284e511550d6602680491346003425c93df053a0ddc1ac8585146620245324359801a0a4425c866906b2604c1bb86b3011e53643488783242a1ba41c386c1074610fc4bd43a3809205e47878044870f007c03395eb26e608221acc66923921764271835886ef1cac9624359803e019c3738208852310c4024801900ca018c033806905220a741bb873514423f0c47c8045016a26941c381df06b10a46c098a590092006400684ad14660a4451083a30a4e60a42408a430b4a011405a83f487470134519981314b20a4451083d7009640e4031800d00d21314024801907461acc047827f07eb240c4d243a3b02629641149813249e49b439588968523003402680491346290c148922b231d0a46026804913461a44519981314b20194025801d00363d9c877829121021414ad28755220662c402287bb09121a9448687b702cd0d666fe8d9c8523013473c4285829e4402114c04d009643cc81e85011e4d01c639b83830da50036038800d04520a441ac804d00920a1451683731336208c64787a306de279a1acc7371f850a460068071219608a4778804d218e0ffc024801901c20a4444e84b48523576c7a84285b0c2208c44c86870d7a018c03382c884530034038804d009200641148285035662fc7ad428585220e8c0248019009a08a414283f5126e240c1ac43f5af060e8c0248019009a08a4142847508e60fd21fbc9b906de26521fac06500ce16bc0a883f513720dbc4ca8ca72e82440419b43f582a2208cae6435980ca018c033806912be24dc4118c8f0f460dbc49f4291ac660e8c0248019009a08a414289a51046323c3d18a6d05070dbc4fa4229a19611dc86341618ad22942094c04b07ed048e12c83f4801b01c4006804d00921614242400d80e20584094800d27be28aa006c00d025208a403881232f0611ec4ae422980e24f7c54b412982c20034038806500c6019c0348283025228b41ac895e82530a0c114816100e2012400c83690d0a1cac6208a2107460a4423d89530cba1c0c254925f063a240c1b4804b126e0c5c16581288953012c02482b504fe2ccc49b447b80ca018c1acc1df06b10a463428c4106d2012c0248291070e2ccc49f89f912d60ad41ac87032666074c8fa4291809200644829852850701c4bc1822902c20034516838b00e20e8c024804d08ea06f47f78d43038600644dc828305223d6cab78f94852301345038a8b0cf2012400c804b08ee11ec14888bb116643f21d1c04900320134025903908ee40ea114c00d045229b21acc049009a3fbc00c8d99032611dc7ad422980e2019c034981324c2019c0318903059105860068071009a012486486872456618436a8425086e10c40b082290b4e20245194229a4560194031804900ce01a45498a19149e1bf4973856918be))) (q (ReplayFast.packedGroup 6 0x6240c9805f18c2223ca0d82e9093a35b21eecca9020a0f740c98c6107824a2a1eecca9020a00cc02187a50b7e16f40ec881f101a1f2c47d808318c20f0610a8d69195213e428095531ad90ba62de85bb0a020f7210ac2151aea16e42de87b3132508563d985bd0b720f0410a8d71083e1ee466e813b01fe00841158c8908120ff42038d7f1ada20d42a695ab1056352c1748cfc8f7308546b887b70843108465447b7991254fc65442158f6616f42dc82148843062c0c98197198a3184b2f8d7a80bf32a402187a50316064c0ca8cc518c2358c43d8d2d01d2017c11d822f1a960c2468c44078b76101c202840907fa35d46b88d7f1ada04ec07f84212b5634647d08cfc8f67220c4058ca92c1232223d7cca9008616fc2de81b703763314630810b01121f2a3d3c7a50a590ba62df85b905d207fa3d2cca9024a32223cfd09f1e7e06b4748479b90063b323cccf4f0eef1ddc0d381a31c911dde72d81ad1e0d14966eb818f0332396228fc37506e20db45a693bf17390fce266851f0a4a14d41f946998d3263c23b9c1f123c51dc61c1806922811a3e3478227221a5c2c15983ed018e06fa05fd35523364ed2004c807001202fa3abc36f04b65f7a0aec14f02b909ce1ca82728867209c4d38261277e1a241bf843302a65ffc0164011802254e23a5c58b322517161c184db0b891d0e26982e50c7d1cce82787b520a91b5621688628b0f164402245658c321592229c45312061f0c5cd4453add2161c5c4878912061e0c22085850b4e16745c28b8d154e1dc45c486630dfa4ba4a5689150d9e234422991210b9a2d5a229c6fd25d2245c4488663295a132c36b8b8908a64a2c2e68b5706463f9a2c3caed06061b545c6873325ce161ca6c8b848e671bf4c4880448dab1b545cd87158aea4e2236ac4cf0dce2ff438a86d517091c5661480448dab1b54bf78b888dab109c57686630ef21a4c2ca830316ae1c8c1c69123122e245446898bb0bf212cc5cb86cb8cf25c0412b86ca8da71c6c2b996ba8d831bf4a5493328d4f343c37391a48d3346bc998468b86ea0dbc5614637872604747f2461b8b0a3154659460b87aa2efa2fec36d073d16362c68ba48bdb1e9ca3e4241848242ea2f5d4051a7e50da2f4c73d1269176e07a891085ff0d7c17f45d9884a52f22ebc25b1769168e80a854d31c9167e36486c32925164e38286632d21158e205840f21cd0836326864501ea1942006c00d0419059600681648aaf00345d5454d801a176a2a0c00d2271148e0068a1e8a2300344d644db801a43ea256c00d125912ae006861a81f3003407c44a9801a22f201cc00d0071121600688ae858b003416240c9801a0322240c00d18e111fe00696be88f7003455c43b7801a0eda21fc00d1b290bee00682fa8863003453e43f7801a24c21fac00d18f50fbe00687a487cb00344e743b5801a25421d1c00d17b50e1e0068bcc86ef00345be4359801a2d521a9c00d0f7d0c660068a9085ff00345464291801a0f92141c00d0bad09be0068a82845300343cf41e3801a1eba0e1c00d14f506fe0068a76836b00345394129801a136a05cc00d14ad025e006957e80ff0034af64071801a28d2034c00d146100d6006803480cf00341da4065801a2802031c00d11e1013600689fc809700344fd4049801a27da01dc00d13e100b6006802c8043003403f401f83563c2a00ec1971cd5006e3428646803315fc9b1400d80ca003400f947d0032007400d87a1009201146158581000300047ba401f8c16296400c809700361c9400c97b313ea273400f838b04de269200fc01d0092071c00c920712b605e4463401994ca007c4e6870500321cc401d802113ea0e043694021803600643988021007629643928677003a012c1ba979712f5012e00d804b127e0b749df8317126e0c74889893280770064010801f0036273438282cd14b21c94b394021809a281a00cc01f003600743d0806500ce1f2419b920706d200844e680490032006c4a288731202248401d83028043007c903800d003a006c3d087c90042018c1c089f480c7006c49d893f12b20dfc49b97e11265014638f966c80771c7c19193bd22423e1479e8bd5073d007e532800d003a006c3d081290f92008400f871f060500860328049031251f46ce401f80a200ec00d80490f4204a43e4801905aa007c0258021062e0c744fa8303008a0e2c9fc89a5073a0e7c3b98ed101be55ba010c01f0e76008400d40518076006c02487a102521f24173801d19063d44b8a8ef08077006c00f8282804327d44bd83f914b1007e00e88a50cae573400e88a504c2019c031917327220d7c0268049003e59440f1802124060a42010c01d114a09844d28a430036013400e88a5009259442c298fb124a4674420867f08e64e441b4806700c645cc12b835f12f6199415c92411ce225da00fc01d114a098400d87a10092007c2c292b30fee48a40e481d318ca32144b9401f8036018c006801d114a019c8b9835f0f420194901947d0b6a30f485e832f0f91007600d87a1001a007c01d8567003a01a40108051097227d40ad814f05ae0d7c2da979b217a0bfc357924e80d3273400e89f5243e00ec00e80512456006c3d0800d00ca007c0248067041201a40ad814f28fa16d4bcd867100e2262453c895d03f23932038c7052306243c88c804526aa) (q (ReplayFast.packedGroup 6 0x42a4aa990a4810b101409040539e8a3f540ca90a3078a062c7c5887b011e560c1519035045e065c85e95632152597423980eb1dd2049401986dc801f3ba420f82171f1603bc029800f03a605f4923845f08e64ffc74c80dd196e4fc2007c41f042e3e2c029800f1fa9014e0c48052801f3d147748105024a107c10b811710022f9407781771c363e2c2bf959908e6003c04240ef842e0604077947e80a73d146c381a3033e014c85e40ef827642e420f82171f163d147748125031234e407790a3037206f474c90bd0112151440d9863215213e410f40ef8312107c07f813b004201947a28ee920fa5c54860824901dd085e14c821709f23d1477495bf1a690a6610b84f91dd23d1469a8fd51e8a0f140cb965f2179085e10b829901fe385214cd65f05273d1477483c52a7d085e10b81711c3642f47a28ee9020a05b47ea819718a5085e85e8f45042e42a42828292842f085c10fc41f02764d9c07f821f0041085e7748f451faa065cb4580dd042d0a4e85e8ee91e8a0a4c7ea81971a690a4e85e841f1dd23d149b38d3503125e0453092fd242e32ca11fc19f133d073e73182a3039e023a10ac0eb01ba42bc74c84910429086615090a4842f3a6424782159b0e03a407180dd20ae386c74c93ff2a42115c2308292839f08bc81a412189ca4292085c16d21710346a029056819f04d4454852c80a7322c74c400fa7fe386c018848f2152124485e85050926010c6c3810b0346048440980d120fa003c350808f01de03948518c9b0bb61a9485f400f88e6123c8548491217a141408581a30242204c4448053214a205441d81b9019a428c07786b3217e08fc201800f07b20f7c81a83a70bc2311c06740ef872a023a068c54d00c642fc047823d0e1d033eb2194fa816742e40b68f8a810b570474c4081881a102c85f83b52169017e408958e8023017c64480851aea033c3db842119ba004461c816907fa3312008c0851aea322402f87b70842337407f80b3019e32a408283dd00861e942df85bd0b76582400888010102020c4428c61039e0f0406840b383121eda042c05f042e02140778c61016608546b48eed2261085e04280ef18c2085c6b680b3187208546b4805f083232a43d28c252b3258542f3845b198a06ec6bb8caf1af5021602f80ef18c203d410b8d6d016630e46548c89020a0f7410a8d690832010c2df85bd0b7611cc2488d7b0a0a0f84443888d111e1f3441d8817010a23ec6688cc5031206bc66e8f231ac604ec13d82a3004261ec68c40ef842e35b40598c391952322408283dd00be08546b480430b7e16f42dd80db01061f4c3e6883b110e0a64239840701de0f6c2108d7f00ba337410c813b01fe3f3c68c42998b7a16fc6548c89020a0f7402180b31872020c3e6880f2a82017c65483dd191204140598c39008616f42df80830f9e1fbc2108cdd1b1e566210bc0b3187232a4644810507ba017c10a8d69008616fc2de83ab2b2a35ec10b95b109f20a646308083035a4a1214cc2e9042a35a41d580b31872017caca8d7b042e56c427c8ca901ea504c22082990312068c5308cc485d302cc61c805f042a35a41d595951af6085c61280d901ca036ca098d2d18c21154aaa86f28533322465487a511f63c6440783d3250e3374aea96151989085e6548c89020a0f7402f804308e6123c63080db010606b420340b3842a35a402f8419184a117407d80b281df16f42dd840307b502ce05983ba819f13e402f82151ad232a427f85011af60a846b6405f87ba35c410b8cdd01d632a402f968b1911017e6c18ca9042e33740cb8d7b05d2033c6bb8555032a358c0c484091ae216f42dd87b5118216cc239849d09f235b41ff83e1111e017a067c0cf042e2c92067c2e9081202546b8821719ba03ac654804301de32243d38189032a065c0678d631af60a8c14c95631a3234b46b6822f07fe365a3d3cd71042e33746448c7f195110266448ca9020a085c66e8c6103263de46b842e9842e33746548cc51ae203acab742179952010c3d285bf0b7a085c662810b05d230e401880850f962004a1f8c8885d332241748d7502ee35dc07b8ca9042e331408580430f4a16fc2de8033022e0044400880b010202244378c61081235ecadc8da088131ebcae443fd9952010c3d285bf021600cc2de80110112318408b8801110a02042dd8d352aba06246bd97f12bee0f0623983e11ad9085e1fe82e91aea08546b484e51aee32a464481050276106c6b880430f4a16fc2dd80e7096e045c630880101e206cc419802104f608ac10b87e51a3210347e78d7e85d332a4174810519110ba61748cdd07ba35c42058ca9008616fc2de83c1081233143d98c610f4e229c3e5808307f91ece6b882e919ba0f042048cc519121e940b49615187211cc3d9816d1aed1ece073840b190d1026644840b2ad90f760198c8887830f741748cdd1ae232a41e08c61033e33140b68d770f4a322425b83fd82d230e21eec2e919ba35c41ee8c88878332a427f83c11af50f7610a8d691952010c019810507ba35ec1fe84f90a020f046b68c61263e038423984070106022461c81691989101e2df85bd25ed0ff6654840b11f6205c45887a687bb32a4082840b09fe371a174cd71081632a40758c8905d235ec27f819707f90ba601983dd18720ba4b458ca887fb3c7465442e99952) (ReplayFast.packedGroup 6 0x126c4f989ef124624840eb81d510ae23448e798bb224217e411e840f2332493c8da921d170607c4403842905e2024ca5d452186460114290871f116a0dd4b5a8b9527b6248c5cb88d1124e2bd42fc97e109662c9a290d8b5008a30445ce836d2d422c5a282c4171e22399c0d58fb88a0311cc2d844ab8e261e043378dc1078e0a94016436182860c961b68c5c864315ec5e2428b8516487c5c88b8f064262d45c9432186461c7c57997e1119e520c5bb8b2685172c345fc87dd00d60a2c59f85f909662c6c601428b961a2fe403585f9050e1f740fc86612df217ec67182b506c230145a14271ab22499c31241ff8b761c84475418d86de5e820a4c1d506420e7a086ca992c2e2a7206ec36f0955022638f91b9124244ec19f82d111da04349b88925233a506496e88ff0b3e0c9c41e862f05720a2c88991f101120c9406e818d03b2207c4108be5103220ac9f881490eae25a43f6866103fe09c210dc14d018e086a27fc36f10d913b6a8c83108987340c113882e89570dd455944a5842e29fa17ec37505f9126e93187ac89270f648cb85f104c600b21a3c723099218d43a541b58e461c041668346821f1bdc16f810f0369123e07896151c51122e2458f651ff1122e0d7819d1e3d121e9b98461867613ba229c453164d117e33197f288bb050c2c58c0d121e55e4316862b229504061b68c0d09925dc44879848803f04043cc801f1cbd116e6eb85251f060634743445791c241e41cc9042885f06640c78e5688433ec421081b1033a3992210ce8303323eca20bcdbb032615da209c0692725069e0d181a71c9d102609e876d2bc9101ebfa87c888071924c21420d8d2a0832200c35d02de0d52103c6970d46191a092c207012e0082019c12500650b5e16b805287fb1e1c96680f50f46035216bc2d707fa100216bc73705ae1c6c3c387710c7d1006c3387c887fb0cbc9ab43ef8b5e49cc13543e18cae099c13283b6822b0cac19680208067010c019811487bf12e47464217842e5c2c886825f04c60b8452d43dd8afe19b41e6924f1c56171c357984500750f6e26687fe800315cc0008960854b098c47982a5055d0f6616f980687a71ddc0d781b1035238fa1e2ce5d035a3c2208ec11d15622b121e0c63d14a506e686a85ff0371006e3c1801a842301d417b82b12b36145428788fd0e2e08421d3c0f31b790ba67a38e9b03263f5a156cea11e950a666e78de7032637d2149c6611e810a3e39384c9265a243c3c886270c564c4213ccfdd1e2a14047ec424986ce014a11dc5f72d2e17ca118c7bd0b5a602a06ac0d50d0e19420b0c6630852058210fc61b2f35086638b85208007101400140f7898603da04bc717012d085e1c5868e842b0b54b85420d8ec613b20e7c375155107062179484837310042b141b38caa08320cbc7870e85062e2668c7482ef1cb471a41698efe23d2090d0f7148d042e37488da81ef03dc73b40ef8baa084206cc29107dd03461058619209502ce29e853f0041025e1e584ab22b102160d781b11c8d020629b878318461f14135830704f1017624987df041a122a02bc7532a3101562ee8de1161d014e7a28ee9024a041400790b500a601547ea8215217a468ca86819717c1015600790b51e8a01748d185012152015474c81bb2bee020202ac00f216a3d1402e85012152468c27c805300ae0154774812501c2037c8579057082659a403186b30bc2121c85f97eb0c1102060298d871c36039c07290af0d42415a029c05300bb3d148138ee880a7003c85a8f451dd20414092804309f2468c28090a9022e201c02995852aa2086485740539e8a3ba40828125022e202c458800f216a140485491a309f2361c02e853300a63f54a9f808120fa5fac11d8231082e415c81a917f00560a3c34d4081831208ac04090bf047a0342040c1391e8a3ba408281250a9a105c8578ce1012e3a6470d819f096e02ca029cf451dd204148c881d3001e42d47a285012152468c0c483c50316065424e8f8b2146073c97f400f9dd23d145a9800f217a3d140298fd5032e0112029d5c9001e5e04022400f801e42bc7a28ee9020a04940298081010a06cc0b48e991c3612dc08540858102014c00790af1e8a3ba4082812500663f5406c8189078a0654b2992ff2146023c24e81172152201c053822f047640d4184907c81033d147748f8b010203bc7ea40819f16014c00790af027603647a28ee9020a04940218189033e068474c90a32a6e345462f89b71c361274047907d01ce42a411d8c2080a709ec7748f45010202147ea80531f1603be0c5953e80a709ec04080ef010a3f5400790af1e8a070406c8053032a03140e790a281df021414940d99dd254fc7a24085810a3d147748105024a578474c80d9031206dc7c592252a9d03667748f451e1a571c04780f7057e354470d4081810a003c8578f451dd20414092804301021f941fd83ff080a42a485285132aa64d9c1e291911fa9021600790af01d603647ea4081801e42bc7a28ee9020a049402180ef01b2020404287e4810303640078f451dd20414092804301021f9206cc00f215e036407095c703763a62040c53d0a6e04ec85783ff0102103420290a9217e429424d931f22a233843b686170c1e17bc1568097289e1292077c73f001e42bc7748f4500863f540758d972d160ffc20283c51446))))) (q (q (q (ReplayFast.packedGroup 6 0x282ca3c4017800207fc00b80dd0b6e06fc2d5814c802f0da408487090f821cac2bd8016821304241b2804503fe0db4104c1c716ad07fe1b181098da604220dfc0dd000204763f585b6821301141b68109118e071a084c22916ad03768aa84cf06d203740848363023904268848fe30c96157206ec1bf2dd20d8c084836501b906fe1b480010f021c241d48363023a1cc488386570c9610f421d97ff037e46a426e863e800315ec00041db96ea165c5b3400197fa256c00041cf92b6071e02c8302823b073c08e414d8212037606e8abb06da2d62084c05902110006c5986d304520c0c00092fd009204fc2c28b7516ae2bac06e9152825f0c0c0248b6316ea2d5c5ad875715d504863e487352fb104263458ae106ea0db45d040d38e6e1c6c16a832f088e034a077c5750fa20b8416f848081a72a6c18040bba2ee5a42056c1512b9901f655b82170b5d0166c5a804980b2062438080490e3e0c8c03e82cd19c60dbcc0197a310a621c4176839d021203a48c8407d80fa487c57a407d80925f8438f80592f662c9c03e80a5290501f602c807d00925eccbf08b27014e0c8c38080ad12da19dc33e8b97156e12cc3068b86815b012438f832300b25eccbf08b270bf212cc5cb807d014e48dc49188d12242215c49286010b760e2c1738701171a2e548da924f0d1207c46178b8305d60bc45c28b8112fa0b3c12b91d52515029eb448291225502962fc85fb05b5012605380a500921c44337832300fa016438082e7155630045ce8b170efa096cbb28b4d094a0e2c60b8721317617e48da924f015a30bc5df84c917be10a433381fe815b01248da81f130ce1c4419180590e021e043f180ad15ce2c2c1c5806b04820bda056c25b0e7e01242c0805905ce46d492791c903e20f2ca4d885322c65a341a28369027e5344120831104120d64a8c945902fd029e0248aab0092240442a80a5173a029c05683cd00b2029442a80a70092526c0f891b5083a159c30e835922762c5cb46825b068a04fc0bf93ff06d2071a056c049120221540528b9d293607c48da913b2af6029c02c873f05ce02ec8da866f15ce44d4b57838b0d621a5c056814b095502eeb46825b06d20d1409f80ad883a19bc3c08581226a0f3435886970c3a0d644b3817f2a320eea053c04906461c04bad81f105d50296166921f173901ae39e8c1a8093487c052921f173a2c5c0568c110b721cfc024858100fa0b9c145832300b202ec143806b03f2198423788d3014e096c2fc8859108209dc0698bb1042e0b62069cc43089e19d42f994d11f4640240ee81db23d102b639f807d05161c4c2c080491822305c2dc83230e4217ec46c88cf02d2241c58084c91406197c585930b07723752024c5830646487c02480ad162e1cfc03e828b01761cec39e8c1f014e2fc205dc71d064611bc469885b0772242448e80d2815b0b3439d8af9173e233c5cb4049a43e0124052c2cd1739012639f921f00fa0a2c191805900922be45cf85b9132e233c0538b27172e085c5c54049962e012439f807d05160c8c02c80ad07720f0c46980a517e21a240538c1f044e2adc11d40ad86465d94024873f0e26160c03e82e70516016469d85af16f202b46e684ee815b0c8c1738d59014e2fc459d81f907160f6411b900a814f1df419187010e46132436c885b08de3042024c7130f02133431f84cd0ce644d43898583064601643c089b305c201244e083b907860d4c0a69845015a255413180a515ce5d8cbae40a5aeca234c5a7407d80b21c043898581243e61acc5981513156133c28d860b309a109432b864b087a10ec2c2832300fa0294bca80a70efe0b341b78b1717de5a64333825b182e16ecb7e8679119e1f9c42984fb18226224a4d40a786d22e745c49815124a4754b4c8b96814b0c8c02c921f03121c0405289f3173a27bc57a8b890e3e19f4c0a849b0e8e24a416082bf0a5614a443c8825073d02962c087130f021dfc1448b17037e199c12d968d0c7e21a439d9701182d01f65ef83f11709016639f82fd099e15cc3899867316a000455784f102de05ac0aa81590452150c02282e70f121e04191834106420484908812f00fa3cdc7888de51d8215b40eb88c3117e23144028be50fe2045c00380a50882113479a8dab082e39141c9827b017611cc2db84c50a2626cc163821127be1abc799843f060a016479d407db16a1cfc17e82290e2615cc2679867000213c4173816b06460d041908045024204bc0b792110ab613d40ac85430f12029c6ed8edf1d9235e42b681952bea231403e8edd0fe2113480190e91705029e02287890f0258244008807101620344378d530ada13e47df85b70562343c6d481951d1641fc24f8491093a4c1c9eb82a301de422484290471ff6029a090c7130ae6133c2788aaf09ea05bc0b581590452150c3c487812a321bd46e69111234a13e41a99149048a092c1e1965d098a04841548269002615b4bca88c3118a1e6ca1a87f10a96400c6f34321899e15cc3898aaf09e2150c3c491a706421e54928908f1dc23ce4628856c868315cc26787130f02161497e80b91366058a17ed21f30ce4f7c3cb98b50e260d046008b8d05fa0a221a0d8b5008a14842928b9d059a0db40a18341225e219c0f888d1236a2e642fc8c170e4262ea292c52106460114380871f0b0e22d41ba96b51f4e) (ReplayFast.packedGroup 6 0x2b8cabb8c6d16061614a5686cf0dae132c3a291212cf63f9a15dc4a70e6a133437c8aeb12f225d427c82bb1606169cbb442bb8ad24edc48d887906460dc41cf81d50a060af415d891511a2245c44a86630e0a163ca56936b0d9e46b489044338e6a1334022859f0df22bac3828685094e52e4c7a85a723062c0c219891715c622547f983d12379167e02284a70f062bd40a1859f01020c0a2cfc36d0b2a173457545958dfa0b34897931903e2198c56f914515f5160e2e6815c894f2c3425384ec8b0304fc077454d827e159c98b44ed89da056c2ba838301f113b62a684ed15c62bd41b484cf0dce2bac0ae968f0f6a198c9768afa8a9b13b4571804515ea09ac2a684cf15f61b9c33197f315d513b6bf78aed008a153457d838d09d9153618186fd099e51bc98e934b15ea2b7c09f836d26320b343738aea89db2c140228bfd160616541818575099e1a4c3bc86632246109c48b86cb16224934a1d86e70966089c88692550d620aa42769562894f30a458640598f8a0162208c5691619101e5ad856916d50f8e19d83c0878b12f4c5143c18e1a1b7a13fc76b2b36242c1e74139878a077409c89e506b2092c90580630a9a611c9588db3078219a42ff8eb9220a023c812904121c209fc2e58b44878b077409c84a313c20f14031965a878b128c208965b2cb2489c239940503121a1c2538439078a101cb6d84791c590f16a0284a307c61054aaf84d301b263ca0d3cf97034e0f122bdd11b31f50a3e2c4828e86f319fc1bc8c35121e1b0c3c74273a286245c48a890f1082215c8b182732d1915de4a2892127ea48ec89f4573a2862dc21bcc25d06f219fc3d54459a446056401a442f9fee634486741a588b210bc7b68459085e0694732456d94de3b6a2b1d01523ca170a2aec6651315152e07e82c904a2170c61d42d786be0b5a2a2c4ab25fe0d72299c6450c861904259869b28c114ae99982b9254514a638f891512464cbcabc45258e2e0d4a290c77504761dba28dd329078e01c2288c70b0c3262ba139c25b0cca09cc4dd44fd82ae144227dc5a9189513c63978c4b2e5e0b5419791bd2e9216a431091b11bf10b4e1b486e485a358c45bc42a385a20a8c1699279049913a67ae89d91ea913761e7805287ab0c8c18141ad87aa0c82024c731009100760d6801c8957098499f449f8d1219a41524423884604f401043bf8d3e1aac4ce41c386be070a0c8c191077e3e2224dc2f9030d0486523816f29b900060008120880f00042034493800231a2240c001154d115e0008eb0888f000452642f380020bca20ec0011611105e0008b1887e3000495f43d980024aca1eac001229d0f3e00087c88797000460743bb80022d021d4c001163d0e5e0008bc8870f00045ff43678002298a1b2c00114bd0d8e0008c06868b00045b9434180023052190c00118390c460008b9a860b00045f6430180022ef217ec00117b90bde0008b4a85cb00041b342db80022bba16cc00117590b4e0008b3085a300045af42a780022f1a151c00115fd0a7e0008ae485170004551428980022c52143c00115ed09de0008b1c849b00045e142499dd6113c6ee40f9809a151c07c835d087610f4120c2e5005908ee3af876b049908de0de9170845312f455e4217a5fe02a2108d19d04263402105c87f1c65082634f86ab0ec507fe16e837f0629073e33e98e72d65071e38d803b09e904a669d814d025106fe3989281070e0122094c9031a7611040df815d0e3604a424392ed09ea2de426890e31dfe56c487884e91ed104a6344866d0b6e04a42d741bf920634ec0ae87eb037e356c2da979b1b8617320dfc15d0cda0cb4195848508ce194c2e6415d80020922094c151025105360ae8432823f36bc61540d3a01e413c1368e1680d71eb449087d5276e239c57d40599206034a000c00124920c0cc40805915d50006c40811f000262d45f785ab038e2dd2000c11f31021604000895b243e0822000c58104b60dbc0008045039e1604389878116ce256c181871f00d60b2cbd29411248a2c8c494821723ba2dba000c5810002073c45a8b6a828f096c91c4107820e051c08b411f8b02256c08f414584ba355208fc58106060164c40938915d62dd490f820904b60dbc08f8b230cfe022208fc059000262045b58aeb0b024e245ba836f0e4613e464f87ad124244ec476814504b60cfc16882d30d92248c45184c9125221e466597a5079e23744208a03116a01144e589c707164ee45b7906b0cee05342938b7b023e142a0a6d88100b216049c48b7507aa000464f87ad1246234427e86890cd62bac38991b3029a0b040df8b6d0cc2641c2fd8963261506fe2c0988a829b01141c587ad125221e449188d100b22bac3c0849b07420c743f6849304ea1ba43308c4c8297052cafe412fa0a60e647e641238cce048a02ec05d054d04768688ff90732023a084c8e108ae0e5c1cd904e81bb114c5c14049a55644dc032401782a203ba000c22900921e8400b800102a262ac6ae836501de04ba024c0171852005c0a886d316ea01640778302802f1c542bd895b021200043d8813f045203740228017060601241048b6315d60a7c5ba41098e2a15ec4ad80dd000208a409740dd81ba0d948aa40dd8002047406e87c12731037606e857b115a0d94b01820b027206142ac86e681bb16742bd83652c56)) (q (ReplayFast.packedGroup 6 0x15403083a510ee21d4439884111ba228c3ea80212a7e023c229866704b609d4226844f1de5023e5d8808f0f1a63c45e0408f849a0b641539915072d00860108bb10a161b0c3919333072d01860308de11eae13a47278f5d08ee2e9a030d53f1d8e377c77a8ef91c72112c11f405580ea0154a9f8ec71bbe07cc71c403387f65d5c38d82e703121a146df985b230e25fc047803300ea015476b953f1bbe03a471c40338312028c76b806100662874a9f8de109d22cba019c281056e393c0198e388147115c1b582b913ba2e0a047c9eb00e6405c68580818572115a039c07300eb0f0c14440739f1a01547518d0d1ddd00de01b8409076a3fc42e686410c921af2010c7fd089e11246f5400f936e01cc03a876b0eb2003c01083070c9e14dc0ee816b0b620b440cf8044804301d43b5800f0a6e05d43b6875900e626dc09d81d3046e077c0b581790042093c125808f30ba0b4475d8f691dfe390c717808301be028a010c369063a00845a4841f0836325c23a8309071e11e42fa8baf2fae2ea203ac0e300ee01d4a8c83590101038e09d81df071e0e2c1c083cf02ba02f608a832b0592333a039c07301c602f418491da81c701cc3b68309150d01ce039876b0eca1db40078537136e04ec07180fd037a501ca3e86be81fb09bc072c0ff0911038e34389b700ea093c11b86b902f20eccae24073936e04ec03987a1079e13740ba80bd03fa1a1c11b81df04de05ac129824f049609142d186b925361904ae280e309b207bc28b852281c7057417989d0817b26dc1588d0f046e09ba039c687017a01cc07183cf076a511435e40bd82765694c0480bc81c7038c039c073053a53649b240e38d0e0f3c2f5943722ca06f490298f2817b26dc09d80ff083e51f425c8237017a0f3c26e844702f204e205ec13b29b251f2040c0fd0e3626dc197830706160c249b2959b0df21bb41ed86490caa64d2039c76b04fe571c1c783ce80b700240188001021237cc7d68f131d96039402987690ed63f4c097823d0179010ea6784fd095900c60048001021200c4039832d0086533c8a090b10c8a1934b0b87871be63eb47898223240603a43288e68808700040848031065a00247898ecb00a6010c11180ab0e6e0f3a021c0812a7d00c60be8031001200040848df31f5a3c4c02182b904da3e7c125833705ce038c24d83fb00b63b2c08a81052e2a11c40c4836d035606bc4008b271cd23f4440680c50aaa30fc2d84043800200247d68df301ca042402195172a320cdc4f2822b04963ea47cf827d05de20dc16140438002002404080431e2502060c4808081d306ac26b408180d60a2c1b682868063002400081090672585c8a08df31f5a3c4c9018031010206ac0d78e691fa212ac0d98c13093a3f2ca8c8fc907fe038c035829e81c70b9c07282bf00663b2a040c10d04da3e7c1258cf100870b9cb8a8eca80630dc402240098002002400083991c02038c794812703b2207c40695411da500261cc81951e5100060298009021200c484d876b1fe204f46e6827f2a2e0f3c85089e51bda000439a851301561a14bb59033212e034c04085e304ed00c608480091f8e413c0218e170062014c074813503061cfc3b490a1047a103c11780d327c61724a4f422f8062103c09a822e8087010c79f422f851225e403581892e7d060e7e3904f1c2e00c402980e9001204241e787370156034c8078235045e0c0c1448aeb030601ac09f814f0b2a2bd2117c7372fb2161409a8567060615fc2ba8b0d12f22bec14486fd2786245c44892e52a1d02aea68824b264a0c6a004c009209d00de129827f084500261738fc7021203a470b80531e7e02ac11780d3201e3b9c01b800908e108be1fd82f509da359c84c840d080a102c850909521361da4af585d30e761d32055c1270086014c70b8d6701d21c6c173848b05ea129c773823d057e08bc23890a12066201c18687f10c7e02ac357844122be0ebcac5448b9c2e034c8078235091513b608a86af04fe4284207909a894f03a41738ee7025a369a245c2e719ca3b9a244c0fd01e24002219c6650bae478436490511079104633191cd32390eb62bf901e85db056c07c4093859a0c8c980839f01260bb204ec4890ab60eb404e43c789161bc20cfcebb1f36067c7b443c388222bea0fbc57503ed0af69df837f02ae20bc1108540857762ec89083230bf2103c1cf839d2c86075c11e81f10fca0bc205cc91b125244fa035c081008a02e403542838b0a15da05ccb1701720aec26e835f15ea1fac14142bb899a1cbc29b86f928f22bd4141c8b5161902e658b837515d602e457a815d116a15dc1e78b0d0b0a1c342ba878b021e03ba05cc70506ea180cc7a830315be2c3c38f832323fe497cb488b11056a19fc3d48ae280d7020458b8045160a5ae449087d50f1a2c3c2cb872706ea0a0c57d806b0cc6448c2b384110a620c0c38288ab000a2bac1e3820500e23dd405c4283960a493c98e987d0bf22c34588861f0a1a2c0a040c4a7008a0204582838515f615fc1418af50cda1a142768783297216c425c8749244e61140348265078600b40a995fc8507129c264836d181a117448783030f1a0a0c58740818e6a13342cf86f901020aec1c1910e85771cd426680450b3e1be4575808106060c8c38284f9094e10cc57d86630ad24edc48a88d10576) (q (ReplayFast.packedGroup 6 0x8c6e44025889a001eb26856b000e57644614023832a58246e5880b089a21bc2b54013881606240118025032a04146e5928b002604d2012c40b1c82372422680cf0ba213e444d80ea8047102c0c481990356378c22696010fde1fd45fb88a10a5a12c4009c4f90a01000e0cd8d45031200740018111002609a40908299096e0384a254013948e159c27781e1003a0444001819b002604140c9804f251613e415082788027000c14c80db0106159c00e8111148e06246568f15030e13bc04e8013088257fcb2687ef0a862014c998028802713bc20c801d0222291c900942303123c54656811700461564a3c806f004a632c7e184c50d6a015c009839b0a0900961e789c8804713bc20c94230b6616c4c058a25069e026c0118025007650f208bd42309de46f41d593608053416c25c866d0b6216d4502876300510386070840b089a020c06785d12c9a13e444d854301d7140425840038ace066c2778d451c92041408b880b116207d474e83ab2402508c52388071116319c00e8111000609a404e82a1091a212c376936119aa1a0c993866d140a0b92001ce6b1c92041420580eb045a4a2c25a80031d3a13e4239931f05d1066e60482ac830b200c6f4401d803a39240cd8f14803f0f4c00f4181808a32cc2d9811183963d4a07ac3cf1295038e36d831a81a31cf4266807b0a7213bc0f9935e80e746dc0394071a25a10ec21b8657079e30a4068813b26ca061439a859d00e24e941f940d1808a10dc0c381812836156c809407f8d7e1d84308862331a610248968ccf2b8e01fc07b816d076661840688fb701c658c42d8815b02b9038e2db81631c0e386403a90b6812b4bfc344870d25e24bbc07a80950ece1d443b58f8f0d7619040888e051d8630f41a683170dee038a08ac18902c616dc08a81cb907e453208ac1890b6e058c7a9405d80ba072c02284bf097a04541c0815c839712fc25e81150312017469f856d06fe057202ec23d0d3a1aa425e84bf079e1e0cbfa8115297234fc02e82e520260112054c0a90396011211ec4bd097e01920d8d4dd1c6e06c211bc295060502163cf80851e8606ac74b41b1a9623c4a0cec01d033a06c4720421f843e2fea116c105045908be172818683ef133ca3c985d2b9a07dc28a83768457161c61842298646215c46882eb0da24482026c15b0f0a15e43d8804d0e910146166870506de0142113d1470a9a4522104c2270a66443425993b907da1ac437188f306a500f6110803d00760824674403d844200ec131803d01961d241df82ae8447096c15c843303e2246c43c890f22c60cfc1ce82cb0c51085e342941e83fb160455041f3875646f2063c731018d07be33686d5029907662bf8c5883871e1c3a487290a7601a482c875b079d070667894d1242503a6074837c837b1bf43828b70813f0a14039408fb1e215ca039c14f05ee01cc23283892106027cbab85470b0a023a09bc25723dd023e1818b23166e2b8c0dc83230e4663c4360857f0ce2245c2938b4514060a348994073829e0f3c0de8073026e471480a8563009a527422b4073879e06f416b814f03120ce48f792030ac601cc0bd81792a320c0c5918323011d04de1e781bd05ae053c7cc82dd070247bcb6490150ac601cc2a5951905623ae47fb909121fe04dc1ad41bd969a053c17b8ae3060663c48f796c9121e195c59b91192b9a46fc65a8b35097206e20ddc70523fd06e617b8b3d166e4b9c59641b785c609020d9c06b051106be1a28b6b16b64d6c5b641a18a6e13c20b0c36d02c1067e3438af0821b043497641838e2e14620bac407068900760d7801c82cf149c0dc41658c2a08a204ec4550139043e0ad81c28193043c064409780f6025a09ec4d1038104e68b683430c5a18e209ac0e7190d04be3928592824f133427c85e9197a34d464e410d8ae213543c2871b26c611642874093aaf60db4191949b012617f41ce8235100e075c42782c2820f15d40b240ff8aea572c267871b28f213d469e918c81fb056c0fb40f3a81a0ec2074d3d1042d037e07480df1d2e066484f40e99f8e39a40d88fd081c74bec0b340df833a6042063c2dd0c9d02f6188836f0641018e03185a324b5028e1a68c3c813f1cdc1c497d8811f3e147e28ee51b163b8c08340738ac603cc80a40618e6e0e247e140558d6e1064b1d40379ea254fc77840339f3606847b4402185a63632007c02101fe107c03280330042107c0079367006e0f3c34e976a806f00cc010841f26ce03fc08a8060806751fc010c13b0066492c01080370d7d00ce010803300aa0186b64815c80ab00cc0ee8535022900ce010803700aa0ac49b38dcd0e3600cc0ba816b02f20be405e8aaf2d5e00ec13180c722ca027a019c0550066137202ac759004200dc89b81dd00c900ce007826b0042240c15880bd1b99008601b800f063a04ec29381d30ed60f3c13f868503be5dac0c48dcd26ce1a9c38d8c290836105498a82d50e6e5dbca6c8097098e134c26f8585037606dc18d80330d5663cc8c3805504f624f44bf847f00c201cc1cf887710ea21cc46e88a30faa0084047953f0491015600780370ed60f3c09d827f03be1a14bb58dcd26ce30a420d841505aa025c35384df2ede06ec0db8737063600cc35582b50b0a134c26394d9262a5d5c38d8189063a149c0e998f3230e09ec49e897f08fe) (ReplayFast.packedGroup 6 0x1cdcabe869100621aac32c8abd08725b6c11740318f06173439b8031011a08ba018c7170dc63154b2d83c504e100ae0c58c55099a1e0cb01947d2496077c1f4807701e22af4b2d84390a4a1892001c691000652e4188400386220c0c3da80e105ba169c39b86910f06000c9be938d0c8a01a437c86eb0e2e13ac018817302f205ec0718053063a546401586bb091a583c082405383ce0114075849120ca17e4151834506461ab4635818f00a63b54803826d036503ae0d2845b07360e541918f7b05b5038e02289992dba48b422d8323068900c639b82dd26fa01a437584eb04ce09949c6835702da0c6c0b8815300620f8401683eb29c1000e3da82dd0e6e000c071831b00ce090c1aa917300d203aa071c2dd0b8a4efc26d80e301d65e4a033c6ab05ba1cdc18d8243069e1e0c1af815303c60884b6e83371bed000e3da80e105ba1cdc3488783020259fc18d811105ba0d740b58a250d46081c1238719086a000c375871702a6078c11281168007091c16e80450dc2019c0f28225022e177c0f6819b0416000c0c241179192541c27741118f06040451287b501c2169c34886bb0cd2044403b82b1310e03aa088c7370f6a0b74080835d06361e0c51286910d7619a47c780e1022200f498398610bfe4e4c88784ee8223038439b86910d7619a437c815302ae2bf46fb831d020b06cc1a283cb06020d040fc85ce82031ed416e85a70e6e1a44322826504c201a4075802b0d761234b0791aa80571abc01540eb8e6e1be4a8c8df68057098439b802b131d03862d387370d221e0c21684b90e9219b4413857f2eee54dcc308d310c26038435d802b805615f2070d49d22e5035601f8691275a0c4402c803f0e6e01bc14e890304620da48ec8585008a0e1c18284c905ee097468e830101a315fcc80406f80de5e1a01fc0d501a200fc02c87830606038437e80eb0b9a16c4b748bd3008a1e0c2e685b106da2cf42088bb3042e0f740358223230503ae070805906060354022803f06da1e0c07586e70b9a131c22e8bca81d7016418180e1008a00fc2c78707121e63c403540e181aa034401f8783008a0e1c17e86e70b9a131c2d8930d2dd20bda06ac0d1008a00fc1b6877f00b20c0c06a8387068a0bf41b383650286524416683230e02163c215912f10ce21ac8b188d10fb221c41a385510d9e0c941ce88e331760c9c0eb823530d1035601f805906060344022836d037a0354166832301d604040a180e082032f4c59e968f08221f8c32e8beb176503ae0228059060600fc1b680d1037a03544a2887306460e7c0ea81d7073a2404342878301d6050c51e8a4112060e34b7485b109f213341048bfb0e422ce2075c059008a00fc06881bd01aa0b34070c93900d503561b68b6b16c6050c2c7810102721c1c5b38175121e1e341d68b6c81a300fc19c805900de08cc0ae403f809e035402c83030d0a1e0c022803f170a2e342c780e1071a2c9c05a80d10b9a16c45c48385170619b404c8c6f0aba01aa068cb2706d21bf45ab832301a1038601f873706061a143c18fc32fb216c426685cd16ae038413d820901ba2e5c1d68b7f17290386181803f0f061cdcbec85b10b9a2d5c19180450dfa2c9c1b880d18a5601aa01fc73706061a143c18045120a0e0ca5c82dd00d616c437698f109f263d448b919d007e034406d8b23276a2d8a06dd8f1122a215c48b8a030dfa0c8c0fc846f17a208a417882cf0c0a4a2a068cbd7276a2d1201fc5b1007e05349dd821d01a20cdc0ff40d5808a0164342878305fa0e1c18883030e6e24141c194b905ba16c437681b331ea13341a283cb064616e433088cf13160d0410482f6819f07e4126409d86da5a3204dc5812641016651f80590f8a0572038c4c908b901be02783ce80ab0ae4219401380260442027c737009e1e0c26787170c7e015461485750e2e133c18c82e105be056421f40558aea1e0c267804f0e2e18fc2ce80c880a738341cd8e02809f08cc0298575009e01540ad85a5008a16840378187283606c43da815c80df08cc029804f00aa056c17240558aea169402285a10b3a133c34292232b9a05fc321843d0876506c02a88c909ea13bc38690f90562343c8c08e2524690156b6d817e80a7013c2d2859d0d0a133c2ba80530f8a01bc38695c91e1a51fc27a805500af05ac03f40538aea013c2d2859d04664d9490080530cb60c5202ad2232b9a190c21d9487189e2322029c575009e16742d2868526ca13bc2d084cf0f6a014c91195cd0c8610ec919805480a705ac02787b500a5013e11984cf2c624bb45fe85751852617497596a3009e196c2f6816b00ae63b49af4057ac0615d47868f4900e1013e11985751852154c5fe82e5006701140c3941b20250086010804480530f3c8684021803e02a401983cf00ae03c401995c703be45c403d804f0d621d3c30c86110d2e1a8c01086ef01aa0a94bf8802901061182014c51d092e29a2010c0f100525b4c659802101aa0a94bf8955f010745442508fed2b2d013e07891712b8e013a02bc0f10066571c8b883cf0d5e013eb9194b2806701140198f911ea2068c8684033806606a46498f908053637424740258d520ff2011cedb008900762c28cb3307a058a009c19d0039000e29381310006004c523816f0361004e134819d0222368c0098543004a008c0cc92588047)))) (q (q (ReplayFast.packedGroup 6 0x1f14424831d04761dac048924526e221e4198876905ce1cfc3448677062209848db81ef05ba0dfc02283f108020dd450b839f056a0b0415f81d52592070470e836506ce0094002816724e902464948341246e00b48db808f89fe029c91b406f890e5cbc19785d31ac1011eb5e8000804f0c040238027177d019e382809a808f016418186fd008e4ccc57d404780b20c0c00096bd17621c8c0278bb309921bf4a6c8ba508561de448b8915121e237446891fd311a011c5db85b9322a232c5dc82cb2f56115c8758afa808f013c5d9800129b22e9421596bd17621a14bb78585121e47f4a5d813f122e1cdc1c7871708f62e0c0238b2d2e960e8c8ea8bb8808f0004a6c8ba5009e2ecc362866515f5009e023830100d601140338375004e2cb405f806f174a165c2c88bb12fa22eca033c067008e011401383012f3e2124035866516b606ec5dc4067804e011c02287a1079e4efc1bf979f277626bc0ad8067121e44641ba91dd0926433a046c1bd266601aa037c0b90fb6210c332867f273e0ae412c969523c23404920892104ea57fc3ea87ef0f1a20b4ab34047804e0e040234067860206f4033404780de009c8db809f008e5f12037c301004e053c9c891b7013e249449088410faa01bc38283bd037a2ba43b9800480df009c18080670f1e159c07c406786024ccc03a878e80a70dd4022404b86e6027a023c7272d922ec2013cb8306de011c5d8804b004e014c19785370a21017e38584d50f0a26cc29b85750a3603ba013c02717060c0405c924531fa24843ea878d176d012e025805397060c04013857716b5012e1808b83004e15dc0238bb10f4217341e78c9d025632f2013c04717622e0c2c28027177231545d2858d0b322eccb4d8044804f0c0433b8026808f011c02585850b122e9497e8bb280972e0c18087270f5a248452e8afa808f2e0c180867d004f009c57d40418cee1c940fe403f8e360814b03403d8cda11b2018c119070616ca017c6df0725000e0018044805b0fc4190402b940e184439683d10a121482006c36d2641000eb2980128003016401f8001005e1cdc037802b2afa1614022800300d6038401681bd011e245c5018303001a06e41b8852b06462dac5b3838516b50036016873700de08c4abe80e10b0a1a443c18045277e585c0658607027e054c0338221001a012c96481af093a0edc1dc913317ce2edc1c28bf8805b104c37340038e6e01bc3c1802b2afa08c403585850d22011418186fd31e2243c8b1802d00620db4b46870700062daa018c27b01ba10b425c861f0afe19b42338b95077202946c4402d80622c9c01696ef097215fc33691c68063243c8b1836d2d1a1c1c018402f80b200fc0178000805b00b45c6402f871a0e0c015873700de01ac1b48045005e03443da81d8805f00bc22b830331e2243c01e848122c64eba01ec2590572199448b884104ea0c0c5c690e9006100be0179117171a199412d8b1300632dac1118b3c805f1994194802d97060e145c4402b8b4e1cdc03795d107060a743c180450b9a00ac01882e5005a139c87a402d87060f6c1708052800300fc34880590f061cdc06a802f0f6a023400080038dce00f48ba400180060ce4022836d005e1ed404680910f06033c01684910d6a157c172800102da3e1a016c0cf0f061a4401787b5011a032c0018339008a0db404885a7005a195c1d1825f05ca083c80780410d622664b6d8e6f2cae017c8af90d3049901063da90990cae169c2c290650e6608d407680410552486cb2b4041893a4ffc84b80011dce011c9b2816d191a561484d402d819601141b68339005a0abc1558499018a534410380b105ca000406993650cb61d041d4402d81960ce413d804506da11cc15a86b10d562664b6d82e50c8e0acc70b90991d22428421a8495044253440738041284210340169097201e1fec3fc81031dce08e44028ced250e4da408d83251a261dea067c7830d2200bc3da808d0196000c19c804506da024439b806f01c6033a065c0cb041a098c35582ae81c71ed43c18a250d6a157c1d1825f05ca083c84e80d300e9033e0018339008a0db401787b5011a024439b806f0d2203ac1d1825f01c60b941079095213a4264807817500ea112406740eb808a0db419c82e5213a05d403a80eb27fe5b6c15740eb808a0db470b90e90605038e3da87830cae0e8c17281e70bfe4274c30807527fe2664069409188e61e0c22084b90e9215fc131825f00761b9c172909d213212bcb33856e811b00bc3da85a7008a000c39b806f0d221e0c04684b90e9219b407186e722ea134c0f5803b01225d14271847e811b00bc2d380030e6e01bc02280e3005e161402280030e6e01bc37384c706da0e1c17b8e93060100be022800306da1cdc03796e903b202342b3802f01c61b9c2638387060a0bdc180858b1d25038e1818387060a0bdc0da8344805f5ba41b6877f0e6e01bc3c185cd18aa0c0c1c3836705ee0c041a28341028655ec21482cd01c61c04017951b0e42219c9ce81d510a621c447f865f09960aec1e540e387aa0d841b1975d07750236001804506da0ce401896e90e6e01bc0ec8045070e0c1417b83010b160512018c7372afa01bc3c180450b9a133401580310c7e0b841728053a02636940c8403180561e0cb7481d9006217342af822e80631e0c2e696e903b2) (q (ReplayFast.packedGroup 6 0x16418140018002011c02780490dfa1cdc018801300220b5400d801f00662f4cabc803923962cf410a8bfa803f0044342976f0b0a5e0c023801300921bf439192e5004e15fc1ee918318c62454487832b065a23448fe848507ea0774057817f0bb200f200dc01105aa5d5c342976f0b0a5e0c02384f9002600c439b80490dfa1de40278b8d170a0084215802707ba460c57a8b95122e472c8758b9727720242008c6852ede161402380130e6e012437e873f0022006c972802700ae1a14bb7858500921bf439f80470022006c97280270e46460c00f8915012201cc4688b57172a0294c5d401f95be460c48b802f172a007c587402f908200c42dc802f003e5a745ab402f96062bd409b89688037013c5c68b6b00e6053c8f78b0d0b8a095c15c8717176a07e45fc401180920624023804f002228f45208b6b09ee0dac59e801b17f21e340368b0c803700c40278bd30d0a5dbc2c2804709f2004c39b80490cd21c5c01183a3005e2fec00d8027084a448c8ea891680231a14bb78585008e004c39b80490dfa4b94013801100af19c48a2820301560c4a008c0570092011c26483390e462db41728adf0022333202bc0470992004c01880490dfa1de439185b90cba1e346668917122a2d8c46e88f70d8a64541658b2327722dba024c737008e013c1c3877d0512536417e842b00920ae402b975706220dac02e83cb21d621dc00994ff18c5017627c871b00c2096417e8681009e0e1c215877d00460d0400997830dce0f7408580270cce1f9a02bc28900920ae412c94d905fa1a04027838708561df41a2832306960f2c38b967900ba0c42024c289008e013c1c384c90efa1c8c39f8073062201241a282e50e020c8c1668011119605a442985f9293611bc0f896430795012617b962f29b20a2402384f90e36018402480570796199c1ee802680c316e42dd83cb00460d0202bc71b05121cfc039831104b60bdc1c8804f070e011ca6c82fd08561df427c80490796008c1a086790fce042c37340498722536417e80470e46172437f8c63042a0c741a083d70cf217ec44f4047808e2c140248b67060a0004bab8b8929b22f2c009804f17c61e0c12d866531e21b1448b8b371ffe130c5f44049808e012402b8b89160a036c5f38717000201760a785c480af011c0278be300921c041738323000253645e58057166e2c1412d86652666036c48b8be71ffe19a438b84a517d1015e0278be30fc60dacb9d841103e21974013914517cd01260238304803f15fc02c908300e60e24030814f2dde136c2a380a1003e04cc4df813d05f606dc0894043a76e468494b4035843600d201cc36b009e14c41118b0c8067013c3328b0c80635364000402f927a19b42bf815f04360bec01d814a804b15fc8a283cd040a071a011c60d159a4c7cb07402197124b9c5c6401f898211a2009c38f0001003e009870d001e0fbc36f9631067600ca009c3c1001e000c1f796310e1a011437b833b057a151408a400f800628fc00784610781003e38686df0026000c0078a3f0b661c3426d80692e8e0cec0ab93930a82134441794d1044a00148a8949520c6642425140138006003c51f85b30e1a0114009801f005e076419d8039069a5bb4615401f818a0b1c68b40138006003c51f85b300261a1c386878706fe06fcc5786b10d46194468b4013801e28fc65985b30e1a0b741bf86df00ca070c9f0833b0c42009c0188d16801f28fc25f800f0d6a1acc024400f801e32cc2d984b9008a004c615805d0145004e65985b3008a0a5c210901b00ae010c0b98fc0801f12fc01283fd0d4a0122001c00f002609ac142853f0a7a16cc659802100fe0604001801f004a0472001c2c50005007e3c3852f27fe009c34385650046388c0b9805a80270e04007878700261f143a8875d0ece16cc297801f027601fea3f924b2b92345a00fccb30b6601143c3801f06a20d3431f833b2026009c012887b00634ffc8318def1c45007e2d9804518564ffc7af87870676007a009c0310025015e04080748027003c02b96311966004c386853f00fe01748494057801e1a1c3c38c41006258c429d819f004e32cc011805707c6388a02bc68727fe615480040238d0e17fc5038082803f05f41a4863e802700c400780e52b8d003e1428045003e1c3429f83ef05a2004c02b8023249611f40ef800f28fe572435f98d3225a623c3088755292e509407b90ed032e03840d3817909ca51741db4023850a007c1f780130046015e02b837f1df5015e1a6853f008a015c809407fa33e0f9202bd24b28fe01fa009c3ef2c620a1429f801f008a00840428013249651fc02b4085850a0fbcb188021003e0114b0a83c6803f0fbc142804501c60254ae4801f02d6021204ac7c516f202a404a818081c714f429f87c516f20fbc14287670eba1d4407186eb09c20cec019847d28fe11ac711802680670114019834d023d038e02282c531aa45e42e08c2a81c3009c2b38cb102e902ee56f80ba81bb2dd41a28b67051e2daa06ac4370b360a6a069d2fd05f9033e45a831081630d1460c8310801b04fc5ba8b9d0e0a003204dd49f292e1dd2025c04b0319024604f8b26811f08ec3af884901221c143329143121e44648b1937101362e5c04791ff0089026e42491b703de1b7c9df8045004e131c09f91ff160e2fea048c8490682) (ReplayFast.packedGroup 6 0xc4087839301d22c0c67a8b848063000402285b70022000c017839301d22e145e5894316c500be00080fc803f000400a804506e216dc0b185e100062fbc5ef80b507ae007c07e8392803f4314ab58ea4802b000400880030312041cbca8015003e29ac5338b9d17de2dd427b80170605007e08381510cf616ec39291b9124a488cae68027084a198c2c9879d16ad00560a8801701fd004600082f70642000c0088311002a0c0c2ba828905fe5f841a240158006004406383108023000417b825d06420dcc33f80030aea0a24044830301de1f4409f915d0191000e000800306060044bca801506420c4417b867f04ba0224144401580020044bca800306060f3c37e8015169a2e74000815d162e088c99940158002000c18186fd00225e5438f8015164e5f4c57a40158002000c00883cf06065e5426e815d0e3e1bf4b3682cb002a189c3318adf186a009c8a283cd30fa08142b38c47116e2d9418b40158002000c18180112f2a60fc00a871f0dfa0f3c8ef96910a6218ec318979d121e2d1c06891fd08ae15242c28c55196900565c68b3d19ea2c32008c00100060c0c00f84dd06be00440178015180245ec59e402f80021bf40178b4d162e2dd41b8825905724ccc0228bb5122a5b240f881f911a22fbc608872318fa590a017c04b00a5007e000800306060c8417b82892fc20b5c1a2401580020ce400183030dfa13741af8011002a2d3458b8b75064614aa00ad3bd22f602442c3401180021bf4491892111a21f549e19333230601d458b8aeb1902493a001c00100220ce4bca80030e7e003c00a82f7003e000419083410e4a0bdc12e83392f2a4774490913b01620cbc16a974904260714144401f80021cfc0078321247e0f640008321034207ec1a24015802a00662418c4a802b005400c8677003e5e7200cc001002a2cf439f84cd144613ec91491fb237615dc01380191645007e91f8b46802b18ec1bc85670cc6009c32e873f099a288c10c936318960a0c5b6401180061cfc007809100222e340008311173a1cfc625858531f646ec49080270faa086483d401180061cfcb64800e80071cfc007800b00960054048867f0006007c1448b05161a1c9c147801100ea522405d401fad122e245c68311005e483a00ac0010e7e003c00583392f2a005400f8b37167a32d4147920f08ae2484a4487d50f1a2d1200fc63b0cc6009ca448ade802b0c1420e82f70e4e316c12e88e912420d1489d833f05961cc4197828924fe1f5a008c00b051e159c00840038016024433f804b00060e1c5f18b8d0cca1c9cb4891130e0a00e2001c091057209640058015003e0c1420e8311068a1c9c00196ff124a210496183cb000a186438598af23de0994858401f8016024402580150cfe5e24013948901760a1481840158016024433f8015003e0b5c188401faf120a3c0138b890afe004200ac00b0ace0044b448b8906221204393948905262e52008c003029e0fda005c00118022fbc2648321162e002c2c28ba30022009c2238429002a03341c588e7121e47f42a7813f03a100560008c010022009c214844706422c5c5f784c9003e305c14a83e7002a5b741d3824306b2239c48791fd0a9e04fc0e4401f80022d34190812310d2245c79082850d922e74bca9870802b00045a68011088e009c1908b171802005460b8c470246001448b9168802b00040188011088e0f9c00f8014806312fc0618d16803f281c386861300ca0c3c0598176802b00041908b17169a0ae43328015050a2e7200ac00106420dac00a905d1a6e2dd419d898680231a1cbd8850709760a54308979320b1002e0008321162e29ac1428b9d00225224608801f18e6002c5ba401f80023044190838b169a1f745ba85e503e20152008c00118022fbc2648321004e111c021400f80020c0c0228011196616cc00f8003001e0c846008bef162e0b5c5ba870525ca009c386857f291230442dc82dd0dbe0af40e18b4d0aba2f7a007c00100220c0c00f800f03a632cc022803100662f8c58683752d7202e449088790faa0e7c8a18039863a623c5b5403380020c0c0088031003e003c0e98cb3008a00cc582837518ca199405c8b3710f20e7c1d0831d056a623c5b3870523fe1ea45f44033860600440188045006606cc14796b90ad2248401387d5291245dc99940338062007c0078003051e159c4eb83f68063000400f800f000632cc000828903a61c3436f833b057a15ec17b401f808a007c0188387060a0c441ba81432316051c0d940318002007c659804500622f8c5c696b906ea248452e81b280632d745c496b9005f0a3c49084810faa522483d401f800232cc022832118022fbc5ce836d02c23034013890f2912459a008c001008a0c0c38684cd1446180c00f8011173a0c846008b7529221c14922891b1e424f54013401f899a004e00c800100dd004602286030026004400dc0cf070d004e5b588b516ad004600080450c061c1400880132912009c24086630ad20dec2bb91ff043d004e022860300260dd445a8b95039e006a008c705008a180c00880270306004c1ba88b5123e2e5400dcb851ad648fc5cb401380022e345fc836f1ad6087c2bb4011800201143318793121e44648b18011171a47fc10f98fc802300043318793121e44648fe80450b2208ac94b813f0d9e147c3d640018002))) (q (ReplayFast.packedGroup 6 0x2e743f58b75013a024a00ed46f021a0572006c00109f200541e78dc3001a009c2c1801b800215fc004832109ba0c0c1e7800306be04a40358b75079a036c608400d80020054022800906420f3c0018441001a3004223816122064eec5ce400d8002002419086630aa661743f5800c802b000402280090642161400a81632f3615d42a994b730ba009c3f58663001900560008585008a002419084dd06060f3c97e8cb3180213e462a8011004e111c3318329173a0d7c0358b7501b663d460840118afe48648ad8d3b04a21f82004c3030e3e00440048585002a1bf400d80450b0e0dd400e92fd18aa2fec33b979700d5007600080450b321614bcd8553170a01443f58b62803700040048011079e000c0c491b72d36029c1c5836f006d0056004801100060054b4d829107b100560008585008a00b42cc80d2801300441818003001200740229331124a280c00a8289060626bcbcf98f506820d14bfd83ca802b0044004801d008a005400d401d80020c0c00191b7062202f403c838b005100260088303000600248db801f004e198c8919611121e19f433b911922c663f45cb91f91709002618180090089005600883032d360114004830300225a6c0229331125221e4490913b1246215c2ba8785000600541bf82ec802b0c0c18885cd068a02743808092802300041818011002a00740228375266224848e7913b004615d426780fd03d20c4409f88ed0511008e0008305079e0e1c2d98dc30052008c215842905fa14ec0134023808a000c3a5837f062100760008011002a0c0c00191b7062202f41c593bd0052249400e83870b5e01f40668341051241ac013866d0afe34c41ef401d80060e2c18286890aea0544c1380ad24aa0bf4212865723aa0d0200ac001060a161420e92fd0359004600083030006137400880272246243c88c8015005646dc011801d02f205cc2c28b79019a4a62015c04519324cc2011c001002a0c0c00880272246243c8b186630dfa1c7c1e78003236e00742c2968916f20dbc0289905019a327c3198165068604fc010936309a6134406c4021a6ce072200ed123121e458c88c98fd004100561818011004e448c48791632232000c2ba84cf002a00748db942d0b0a6054c7e8b84803b0004022801d2661005600098a9008a00740044011800213742bf8011067a488c0b797768023000400a80030022007c2c297b116f1007e000800304360c0c37e871f079e14a4468815d006a00948c18adf121e584488c91630cee63f4bd58b9680230044181401580020c0c00191b7009a00460228c9900131a64035400786b23faa001c003002a041c00080030022002400a8007003e5e54011815100561a04a068bde80570004001801100120054003801f2f2a008c58b873b173a0004332815114ba5a3c4238b751a02155c10980f280471de433f802319ea0964c558027005e1b0c36687272666118c015402f8cfe5e5c0e286fd042608da011c15115ea18ec1bc866315be159c01385612fc61cecc7586e10045007e0008c17003e2e5c67a8b10803f062400f8b110002305c1b9867f2f2e444c382831d311e2dba00fc001010e305a00ac0010012001c0088003008a005460b801f172e056c03580bf088a2f6200fc001182e18ec331865d004e4c7460540158e7600540178c48802b000400180110012005400f8b9d00d630443ee8b75005f45f4001401f800200540ad804d22fa01ac0138b7504b200bc6248c1108861a042228bde802b01141b8867f002a01ac05f801f005645f40178c49017645dc38f93330606245c1088294805f1ce4017402b970a02dc5c4401fad72165c39389230d325e5c45183030df61b1c015401599ea01aa004c001000e00440018b4700125e545938015008a2b8c0008b4d066a2974bce8921016e5ae459b40158002000c0088009164e2d340a88ae3066a5034bce40098002001c5a38011169a000c04f806b008a0dd48be8b232286243c88c96b931862cdc05b8b34800f00040088003000e2d3400a804506ea477449087d500122c9c0ad806b228607dc59140098002001c0088009169900560008007169a0044048800987f22b8a003c003002a5a6c00a867b0b760044001804506e2002400387eb28d601ac0138259057200c49b78427138a211a003c0010006004400a804506e2002433d87850726001ca3480272b9a07dc321864b0062026405a801e806300045ef812f16c5007e0778001079e3a9a003c0010726000c008804506e2002409f92ff0062161400f80b5000e3a4200fc00117be5fb45c24007800205ac0b78003002201141c9837100124bfc00f813f0a86244c1e78303085e3bc4753884d0c6e388409680b5000e1144c6f8b8480630004022801f006205ac48980f48063000462584dc803f05cc2aa816d01bd002600080452fa260248a4859b01aa451c1c98fc701be05c4b298008802b00040018015003e0da4bca83710862011200fc015000662b4000800301fa000400a867b0022000c00f8b9d0002011412e84370f0a133cae6813f2ef2491448d803116ea261c58b98f1060500c600091670c3e117c013401f800210dc34387850e4a35ac2ba84cf2b9a007409f815902aa5fb45ca86690c8e007c5ab861f0b26009a00fc57528f210fc01f84091c21005600080110006005402285b7003e) (q (ReplayFast.packedGroup 5 0x3c022800b0fd653b40028703001a0dd46b58b9716de0b342bb82270b322f62006c001002200160008003000e1cfc004800f00161faca76806b001a2dd45ce8c11000a07c4139400d8012001c39f800f0016017c004806b0cca001c39f800f00161fac0018849008a45dc8ff8c0a80170004003873f0012003c001800b001a53b45ba8b9d0026304400281f104e601aa009c001001600460068b750006001c39f8009001e53b45ce865d008a0db4033400d800e1cfc00480d7001d002e003873f0012003c06b800100060024003873f001e003449087d500160114a7681db16ae1604bf6400d801201141ba800700062124b5c97ac8017450c03540098002000c8db80070026188429e972f002251dc386838b0dee407439880770952025c19d86ef0016002400b868901360b94b57803b0196086c8b08027001a05d2009c00700060e2c00886f7203a1bbc16280130d1a31cc24f803a80270e2c37b87310e1a46dc00a815d0ed60c52008c003000e0e2c8db8011002614fc162801902ba0b943b3876b0212077412a40198e620e2c49a8c730bca100c060812480271c340098015871646dc0ae82e5002a62bc31186b106b2042200ac38b06621da4199806506b20b14060805b01f636fa008c0010006001c310853d2e5e1c34c5780770e6201ec25480970016002400b84f30792009c0068345080e0372006c0070006023c20b8289160a2c3465192e48017212429b84cd0522022c8ca9560801300040038017000646dc5ce80190015001e0008003079e00340c491b7000e049c0ae400780020034001830300120e2c19087790d122fbc3918011004e198c8918917000e15d42678151304e02b4a16925517be10942c286cb182d001e000830300122fbc3918011004e003400191b707160c8426e86fd079e1a2460084c925ce2c1c2c28b79027e033455b8165039a2ca40ae8021000e05e4031871b04021502008c001001a000c1818009236e0c8437e83cf0436057458b82d5004a63c4608891511a20c7cbd58c16801b000400483210606000c00a800d17de004407e8c0125ce07bc0134011800200240068bef008a0c8426e8303173a0db40388c010aea133c0f4813f02de00440139123121e458c476806a802300042ba9777067900360008015008a002419083cf0006003400e8c010b6a006c5ce816123f20044013401b8002002400e8c0109f20054022832109ba0c0c37e8a6b06be006c0358b75011a009c22380db2386245448d8043182204fc0a0885711a221e4367851f02920aea00ec045000653b4000830300120c841e7801d004e448c48d8879121e458c48a88570dfa) (ReplayFast.packedGroup 1 0xe002439f800f01ae000400283450006001c39f8009001e53b41888321109201041a04005800e000c424873f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37908 : (runProg 6 (evenMask 217) (s37908,get4 s37908 0) p37908).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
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
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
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
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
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
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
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
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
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
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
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
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h48 h64 h74 h75 h78 h86 h91 h96 h106 h112 h120
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37908 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3412,Z7503,(R u1 Z7 1)⟩,⟨Z892,Z4414,Z892,Z892⟩,⟨(R u4 Z1827 4),(R (R Z5822 u48 48) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2674,(R Z6819 u30 30),Z2674,Z2674⟩⟩,⟨⟨Z175,Z3639,Z7702,Z175⟩,⟨Z1137,Z4692,Z1137,Z1137⟩,⟨Z1998,(R Z6114 u74 74),Z1998,Z1998⟩,⟨(R u53 Z2822 53),Z6973,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3859,(R Z7848 u64 64),(R u68 Z379 68)⟩,⟨(R Z1338 u74 74),(R Z5137 u86 86),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2198,(R Z6364 u30 30),Z2198,Z2198⟩,⟨(R u57 Z2950 57),(R Z7173 u75 75),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 (R Z701 u74 74) 78),(R Z4172 u86 86),(R u78 (R Z701 u74 74) 78),(R u78 (R Z701 u74 74) 78)⟩,⟨(R u91 Z1591 91),Z5521,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z6562 u30 30),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7342 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3470,(R Z7556 u64 64),(R u65 Z27 65)⟩,⟨(R u91 Z954 91),(R (R Z4528 u48 48) u112 112),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1863 68),Z5861,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 Z2709 120),(R Z6855 u64 64),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z228,Z3696,(R Z7739 u30 30),Z228⟩,⟨Z1169,(R Z4916 u86 86),Z1169,Z1169⟩,⟨Z2024,(R Z6174 u75 75),Z2024,Z2024⟩,⟨(R u120 Z2895 120),Z7004,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z515,Z3882,Z515,Z515⟩,⟨(R u32 Z1406 32),(R Z5192 u86 86),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2239 u75 75),Z6430,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u57 Z3001 57),(R Z7206 u75 75),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z717,Z4224,Z717,Z717⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5585,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2441,(R Z6626 u64 64),Z2441,Z2441⟩,⟨Z3211,Z7402,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3531,(R Z7629 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4623 u48 48) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1924,Z6002,Z1924,Z1924⟩,⟨(R u117 Z2739 117),(R Z6902 u75 75),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z315,Z3743,(R Z7775 u64 64),Z315⟩,⟨(R u32 Z1196 32),Z4973,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u120 Z2068 120),Z6238,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2911 120),(R (R Z7042 u74 74) u75 75),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z612,Z4076,Z612,Z612⟩,⟨(R Z1470 u30 30),Z5290,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2293 u112 112),Z6482,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3072,(R (R Z7253 u30 30) u75 75),Z3072,Z3072⟩⟩,⟨⟨Z746,Z4270,Z746,Z746⟩,⟨(R Z1736 u42 42),Z5695,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6702,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3291,Z7441,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3586,(R Z7659 u64 64),(R u68 Z159 68)⟩,⟨(R u117 Z1064 117),(R (R Z4666 u48 48) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1966,(R Z6061 u30 30),Z1966,Z1966⟩,⟨(R u53 Z2760 53),(R Z6931 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3799,(R Z7814 u64 64),(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5055,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2164 106),Z6314,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2933 121),(R Z7125 u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z639,Z4120,Z639,Z639⟩,⟨Z1533,Z5362,Z1533,Z1533⟩,⟨Z2345,(R Z6532 u64 64),Z2345,Z2345⟩,⟨Z3092,(R (R Z7282 u64 64) u75 75),Z3092,Z3092⟩⟩,⟨⟨Z811,Z4374,Z811,Z811⟩,⟨Z1791,Z5752,Z1791,Z1791⟩,⟨Z2613,(R Z6745 u74 74),Z2613,Z2613⟩,⟨Z3352,Z7458,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3418,Z7518,(R u1 Z13 1)⟩,⟨(R Z911 u86 86),(R (R Z4488 u48 48) u112 112),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1834 4),Z5837,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2691 u56 56),Z6825,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u1 Z186 1),Z3645,Z7719,(R u1 Z186 1)⟩,⟨Z1151,Z4704,Z1151,Z1151⟩,⟨Z2005,(R (R Z6129 u30 30) u74 74),Z2005,Z2005⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6984,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u1 Z396 1),Z3864,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u91 Z1372 91),(R Z5160 u86 86),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2210,Z6378,Z2210,Z2210⟩,⟨(R u121 Z2973 121),(R Z7184 u75 75),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z705,(R Z4184 u86 86),Z705,Z705⟩,⟨Z1595,(R (R Z5552 u48 48) u112 112),Z1595,Z1595⟩,⟨Z2413,Z6570,Z2413,Z2413⟩,⟨Z3158,(R Z7359 u30 30),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,Z7567,(R u65 Z32 65)⟩,⟨Z966,Z4544,Z966,Z966⟩,⟨(R u53 Z1879 53),(R Z5958 u74 74),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2722 53),(R Z6873 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3726,(R (R Z7753 u30 30) u64 64),(R Z253 u14 14)⟩,⟨Z1176,Z4923,Z1176,Z1176⟩,⟨Z2028,(R (R Z6193 u30 30) u75 75),Z2028,Z2028⟩,⟨(R u120 Z2899 120),(R Z7015 u64 64),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u4 Z554 4),Z3886,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1418 u27 27),Z5233,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2250,(R Z6448 u64 64),Z2250,Z2250⟩,⟨(R u57 Z3013 57),(R (R Z7228 u30 30) u75 75),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z721,Z4232,Z721,Z721⟩,⟨(R u1 Z1663 1),Z5658,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2445,Z6642,Z2445,Z2445⟩,⟨(R Z3232 u64 64),(R Z7413 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3540,Z7640,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1008 68),Z4640,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1935,Z6018,Z1935,Z1935⟩,⟨(R u117 Z2743 117),(R Z6908 u75 75),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z322,Z3756,Z7783,Z322⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5005 u48 48) u112 112),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u57 Z2095 57),Z6262,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2918 57),(R Z7071 u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z621 u14 14),Z4092,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1474,(R (R Z5295 u48 48) u112 112),Z1474,Z1474⟩,⟨Z2316,(R Z6492 u64 64),Z2316,Z2316⟩,⟨Z3076,(R Z7259 u75 75),Z3076,Z3076⟩⟩,⟨⟨(R Z753 u75 75),(R (R Z4286 u48 48) u112 112),(R Z753 u75 75),(R Z753 u75 75)⟩,⟨(R u106 Z1749 106),Z5705,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2560,(R Z6714 u75 75),Z2560,Z2560⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7446 u30 30),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3594,(R Z7672 u64 64),(R u68 Z163 68)⟩,⟨(R Z1070 u86 86),(R (R Z4670 u48 48) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1972,Z6070,Z1972,Z1972⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6936 u30 30),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u4 Z351 4),Z3806,(R Z7822 u64 64),(R u4 Z351 4)⟩,⟨Z1302,(R Z5076 u86 86),Z1302,Z1302⟩,⟨(R u106 Z2176 106),Z6326,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2937 121),(R (R (R Z7136 u30 30) u64 64) u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4134 u86 86),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1553,Z5385,Z1553,Z1553⟩,⟨Z2356,(R Z6537 u30 30),Z2356,Z2356⟩,⟨Z3096,(R (R Z7291 u64 64) u75 75),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z845 65),Z4388,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1802,(R (R Z5797 u48 48) u112 112),Z1802,Z1802⟩,⟨Z2639,(R Z6756 u75 75),Z2639,Z2639⟩,⟨Z3359,Z7466,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3425,(R Z7528 u30 30),(R u1 Z18 1)⟩,⟨(R Z916 u86 86),Z4496,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1848 68),(R (R Z5842 u48 48) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2697 120),Z6836,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u65 Z207 65),Z3675,(R Z7729 u64 64),(R u65 Z207 65)⟩,⟨Z1157,Z4726,Z1157,Z1157⟩,⟨Z2012,(R Z6142 u74 74),Z2012,Z2012⟩,⟨(R u117 Z2846 117),(R Z6992 u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3874,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 (R Z1388 u75 75) 91),(R (R (R Z5173 u48 48) u86 86) u112 112),(R u91 (R Z1388 u75 75) 91),(R u91 (R Z1388 u75 75) 91)⟩,⟨Z2217,(R Z6398 u64 64),Z2217,Z2217⟩,⟨(R u121 Z2977 121),(R Z7191 u75 75),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z709,Z4192,Z709,Z709⟩,⟨Z1599,Z5563,Z1599,Z1599⟩,⟨Z2417,(R Z6597 u64 64),Z2417,Z2417⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7369 u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3495,(R Z7587 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4594 u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1905 117),Z5974,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2728 53),(R (R Z6884 u74 74) u75 75),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3732,(R Z7759 u30 30),(R Z277 u86 86)⟩,⟨Z1180,Z4936,Z1180,Z1180⟩,⟨(R Z2052 u48 48),(R Z6206 u75 75),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u120 Z2903 120),Z7024,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z3947 u48 48) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1429 91),Z5256,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2267 u48 48),(R Z6456 u30 30),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7239 u75 75),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z725,Z4244,Z725,Z725⟩,⟨(R u65 Z1698 65),(R (R Z5673 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2449 u112 112),Z6654,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3237,Z7430,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3550,(R Z7644 u30 30),(R u4 Z151 4)⟩,⟨(R u68 Z1015 68),(R (R Z4649 u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1944,(R Z6030 u74 74),Z1944,Z1944⟩,⟨(R u117 Z2748 117),(R Z6914 u75 75),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z329,Z3778,(R Z7795 u64 64),Z329⟩,⟨(R u57 Z1253 57),(R (R Z5036 u48 48) u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6286,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2922 57),(R Z7091 u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4098,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1485,Z5306,Z1485,Z1485⟩,⟨Z2321,Z6502,Z2321,Z2321⟩,⟨Z3084,(R (R Z7264 u64 64) u75 75),Z3084,Z3084⟩⟩,⟨⟨(R Z757 u75 75),Z4291,(R Z757 u75 75),(R Z757 u75 75)⟩,⟨Z1765,Z5723,Z1765,Z1765⟩,⟨Z2585,Z6725,Z2585,Z2585⟩,⟨Z3323,(R Z7450 u30 30),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3614,Z7682,(R u68 Z167 68)⟩,⟨(R Z1097 u30 30),Z4676,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1976,Z6090,Z1976,Z1976⟩,⟨(R u117 Z2785 117),Z6942,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3830,(R Z7831 u64 64),(R u68 Z365 68)⟩,⟨(R Z1314 u30 30),(R Z5087 u86 86),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u106 (R Z2185 u74 74) 106),Z6342,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u121 Z2941 121),(R (R Z7144 u64 64) u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4148 u86 86),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 Z1561 32),(R (R Z5400 u48 48) u112 112),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u106 Z2379 106),(R Z6545 u30 30),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3100,(R Z7297 u30 30),Z3100,Z3100⟩⟩,⟨⟨Z864,(R (R Z4394 u48 48) u112 112),Z864,Z864⟩,⟨Z1813,Z5806,Z1813,Z1813⟩,⟨Z2660,Z6782,Z2660,Z2660⟩,⟨Z3376,Z7476,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3441,Z7536,(R u65 Z23 65)⟩,⟨(R Z941 u27 27),Z4512,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1857 68),(R (R Z5850 u48 48) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2703 120),(R Z6845 u30 30),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u65 Z214 65),Z3689,(R Z7735 u30 30),(R u65 Z214 65)⟩,⟨Z1163,(R Z4904 u86 86),Z1163,Z1163⟩,⟨Z2018,(R Z6162 u74 74),Z2018,Z2018⟩,⟨(R u120 Z2891 120),(R (R Z7000 u30 30) u64 64),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R Z464 u42 42),Z3878,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 (R Z1392 u75 75) 91),(R Z5181 u86 86),(R u91 (R Z1392 u75 75) 91),(R u91 (R Z1392 u75 75) 91)⟩,⟨Z2226,(R Z6409 u30 30),Z2226,Z2226⟩,⟨(R u121 Z2981 121),(R Z7197 u75 75),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z713,Z4210,Z713,Z713⟩,⟨(R u32 Z1614 32),(R (R Z5569 u48 48) u112 112),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2421,Z6606,Z2421,Z2421⟩,⟨Z3205,(R Z7394 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3503,(R Z7617 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z986 4),Z4616,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1913 117),(R Z5989 u30 30),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2735 53),(R Z6897 u74 74),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z303,Z3738,(R (R Z7765 u30 30) u64 64),Z303⟩,⟨(R u32 Z1184 32),Z4950,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u120 Z2059 120),(R Z6226 u75 75),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u120 Z2907 120),(R Z7033 u64 64),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u68 Z589 68),Z4058,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1447,Z5280,Z1447,Z1447⟩,⟨(R u106 Z2272 106),Z6462,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z3039 121),(R Z7245 u75 75),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z739,Z4252,Z739,Z739⟩,⟨Z1712,(R (R Z5688 u48 48) u112 112),Z1712,Z1712⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6672 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3258,Z7435,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3568,Z7653,(R u4 Z155 4)⟩,⟨(R u53 Z1027 53),(R (R Z4656 u48 48) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1957,Z6046,Z1957,Z1957⟩,⟨(R u117 Z2752 117),Z6921,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z334,Z3786,Z7806,Z334⟩,⟨(R u121 Z1270 121),(R (R Z5041 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),Z6302,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2929 57),(R (R Z7117 u64 64) u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4112,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1497,Z5339,Z1497,Z1497⟩,⟨Z2334,Z6521,Z2334,Z2334⟩,⟨Z3088,(R Z7275 u75 75),Z3088,Z3088⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z4306,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1787,(R (R Z5733 u48 48) u112 112),Z1787,Z1787⟩,⟨Z2608,(R Z6734 u74 74),Z2608,Z2608⟩,⟨Z3337,Z7454,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3619,(R Z7688 u30 30),(R u68 Z171 68)⟩,⟨(R Z1102 u30 30),Z4688,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1986,(R Z6100 u64 64),Z1986,Z1986⟩,⟨(R u53 Z2818 53),Z6956,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3839,(R Z7839 u64 64),(R u68 Z372 68)⟩,⟨Z1325,(R Z5114 u86 86),Z1325,Z1325⟩,⟨Z2189,Z6354,Z2189,Z2189⟩,⟨(R u121 Z2945 121),(R Z7159 u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z694 78),(R (R (R Z4163 u48 48) u86 86) u112 112),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1568,Z5410,Z1568,Z1568⟩,⟨(R u78 Z2383 78),(R Z6554 u30 30),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7306 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z882,Z4400,Z882,Z882⟩,⟨Z1817,(R (R Z5817 u48 48) u112 112),Z1817,Z1817⟩,⟨Z2666,(R Z6792 u64 64),Z2666,Z2666⟩,⟨Z3384,(R Z7487 u64 64),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3413,Z7510,(R u1 Z8 1)⟩,⟨Z894,Z4416,Z894,Z894⟩,⟨(R u4 Z1828 4),Z5829,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2675,Z6820,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z176 1),Z3641,Z7710,(R u1 Z176 1)⟩,⟨Z1141,Z4698,Z1141,Z1141⟩,⟨Z2001,(R Z6118 u74 74),Z2001,Z2001⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6979,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z387,Z3860,(R Z7850 u64 64),Z387⟩,⟨(R Z1339 u74 74),(R (R (R Z5141 u48 48) u86 86) u112 112),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2204,Z6366,Z2204,Z2204⟩,⟨(R u57 Z2951 57),(R Z7176 u75 75),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4178 u86 86),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u91 Z1592 91),(R (R Z5525 u48 48) u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u78 Z2394 78),(R (R Z6565 u30 30) u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7344,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3471,Z7561,(R u65 Z29 65)⟩,⟨Z956,Z4530,Z956,Z956⟩,⟨(R u68 Z1864 68),Z5862,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 Z2710 120),Z6860,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R Z249 u14 14),Z3719,(R (R Z7740 u30 30) u64 64),(R Z249 u14 14)⟩,⟨Z1172,(R Z4919 u86 86),Z1172,Z1172⟩,⟨Z2025,(R Z6178 u75 75),Z2025,Z2025⟩,⟨(R u120 Z2896 120),Z7005,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R Z517 u27 27),Z3883,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u32 Z1407 32),(R (R Z5201 u48 48) u112 112),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2240 u75 75),Z6438,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u57 Z3002 57),(R Z7211 u75 75),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z718,(R (R Z4226 u48 48) u112 112),Z718,Z718⟩,⟨(R (R u32 Z1631 32) u64 64),Z5586,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2442,(R Z6628 u64 64),Z2442,Z2442⟩,⟨Z3228,Z7407,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3534,(R Z7633 u30 30),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4624 u48 48) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1929,Z6006,Z1929,Z1929⟩,⟨(R u117 Z2740 117),(R Z6905 u75 75),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z316,Z3745,Z7778,Z316⟩,⟨(R Z1205 u56 56),Z4976,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 Z2072 120),Z6246,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2914 57),(R (R Z7044 u74 74) u75 75),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z615,Z4078,Z615,Z615⟩,⟨(R Z1471 u30 30),Z5291,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2295,Z6486,Z2295,Z2295⟩,⟨(R Z3073 u64 64),(R (R Z7254 u30 30) u75 75),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z747,Z4280,Z747,Z747⟩,⟨(R u106 Z1743 106),Z5696,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6708 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R u120 Z3292 120),Z7442,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3589,Z7661,(R u68 Z160 68)⟩,⟨(R u117 Z1065 117),(R (R Z4667 u48 48) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1968,(R Z6062 u30 30),Z1968,Z1968⟩,⟨(R u53 Z2761 53),Z6932,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3801,(R Z7816 u64 64),(R u4 Z345 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z5066 u48 48) u86 86) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2167 106),Z6316,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2934 121),(R Z7126 u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z640,(R Z4122 u86 86),Z640,Z640⟩,⟨(R u78 Z1536 78),(R (R Z5366 u48 48) u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2346,(R Z6533 u30 30),Z2346,Z2346⟩,⟨Z3093,(R Z7287 u75 75),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z814 1),Z4376,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1792,(R (R Z5789 u48 48) u112 112),Z1792,Z1792⟩,⟨Z2623,(R Z6749 u75 75),Z2623,Z2623⟩,⟨Z3353,Z7459,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3420,Z7519,(R u1 Z14 1)⟩,⟨(R Z913 u86 86),Z4490,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1836 4),(R (R Z5838 u48 48) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2692 u56 56),(R Z6828 u64 64),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u1 Z188 1),Z3647,Z7720,(R u1 Z188 1)⟩,⟨Z1153,Z4708,Z1153,Z1153⟩,⟨Z2007,(R (R Z6130 u30 30) u74 74),Z2007,Z2007⟩,⟨(R u117 Z2843 117),Z6988,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3866,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1374 91),(R Z5164 u86 86),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2212,Z6382,Z2212,Z2212⟩,⟨(R u121 Z2974 121),(R Z7185 u75 75),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z706,(R Z4186 u86 86),Z706,Z706⟩,⟨(R u91 Z1596 91),Z5558,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2414,Z6578,Z2414,Z2414⟩,⟨(R Z3179 u64 64),(R (R Z7361 u30 30) u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3489,Z7576,(R u65 Z33 65)⟩,⟨Z970,Z4548,Z970,Z970⟩,⟨(R u53 Z1885 53),(R Z5962 u75 75),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2724 53),Z6878,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3727,(R Z7755 u30 30),(R Z254 u14 14)⟩,⟨Z1177,Z4925,Z1177,Z1177⟩,⟨Z2029,(R (R Z6194 u30 30) u75 75),Z2029,Z2029⟩,⟨(R u120 Z2900 120),Z7018,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u4 Z555 4),(R Z3903 u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1422 91),Z5234,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2252,Z6450,Z2252,Z2252⟩,⟨(R u121 Z3026 121),(R Z7229 u75 75),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z722,Z4234,Z722,Z722⟩,⟨(R u65 Z1689 65),Z5660,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2446,Z6646,Z2446,Z2446⟩,⟨(R Z3233 u64 64),Z7414,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3543,Z7641,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),Z4644,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1937,Z6022,Z1937,Z1937⟩,⟨(R u117 Z2744 117),(R Z6911 u75 75),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z323,Z3763,(R Z7786 u64 64),Z323⟩,⟨Z1235,(R (R Z5022 u48 48) u112 112),Z1235,Z1235⟩,⟨(R u57 Z2102 57),Z6266,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2919 57),(R (R Z7072 u30 30) u74 74),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4094 u48 48) u112 112),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1475,(R (R Z5296 u48 48) u112 112),Z1475,Z1475⟩,⟨Z2318,(R Z6493 u30 30),Z2318,Z2318⟩,⟨(R Z3077 u64 64),(R Z7260 u75 75),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z754 u75 75),(R (R Z4287 u48 48) u112 112),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u106 Z1752 106),(R (R Z5718 u48 48) u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2576,Z6716,Z2576,Z2576⟩,⟨Z3317,(R Z7447 u30 30),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3595,Z7674,(R u68 Z164 68)⟩,⟨Z1079,(R (R Z4671 u48 48) u112 112),Z1079,Z1079⟩,⟨Z1973,Z6074,Z1973,Z1973⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6937,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u4 Z352 4),Z3808,(R Z7826 u64 64),(R u4 Z352 4)⟩,⟨(R Z1310 u30 30),(R (R (R Z5081 u48 48) u86 86) u112 112),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u106 Z2179 106),Z6330,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2938 121),(R Z7137 u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4136 u86 86),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1555 32),(R (R Z5390 u48 48) u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R Z6538 u30 30),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3097,(R (R Z7292 u64 64) u75 75),Z3097,Z3097⟩⟩,⟨⟨(R u65 Z849 65),Z4390,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1803,(R (R Z5799 u48 48) u112 112),Z1803,Z1803⟩,⟨Z2645,(R Z6758 u75 75),Z2645,Z2645⟩,⟨Z3372,Z7471,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3427,(R (R Z7530 u30 30) u64 64),(R u65 Z20 65)⟩,⟨Z917,Z4504,Z917,Z917⟩,⟨(R u68 Z1851 68),(R (R Z5844 u48 48) u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 Z2699 120),Z6837,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u65 Z208 65),Z3683,(R Z7731 u64 64),(R u65 Z208 65)⟩,⟨Z1158,Z4728,Z1158,Z1158⟩,⟨Z2013,(R Z6146 u74 74),Z2013,Z2013⟩,⟨(R u117 Z2847 117),(R Z6995 u30 30),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z436 u74 74) u75 75),Z3875,(R (R Z436 u74 74) u75 75),(R (R Z436 u74 74) u75 75)⟩,⟨(R u91 Z1389 91),(R (R (R Z5175 u48 48) u86 86) u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2220,(R Z6400 u64 64),Z2220,Z2220⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7192 u30 30) u75 75),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z710,Z4198,Z710,Z710⟩,⟨(R Z1603 u96 96),Z5565,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2418,(R Z6598 u64 64),Z2418,Z2418⟩,⟨(R Z3183 u30 30),Z7379,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3498,(R Z7588 u30 30),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z4596 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1907 117),Z5978,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2729 53),(R Z6886 u74 74),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z281,Z3733,(R Z7760 u30 30),Z281⟩,⟨Z1181,Z4938,Z1181,Z1181⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z6210 u75 75),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u120 Z2904 120),(R Z7026 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4052 u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1430 91),Z5257,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6457,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u121 Z3036 121),(R Z7241 u75 75),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z733,Z4246,Z733,Z733⟩,⟨(R u65 Z1700 65),(R (R Z5680 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2450 u112 112),Z6662,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3243,Z7431,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3563,(R Z7647 u30 30),(R u4 Z152 4)⟩,⟨(R u68 Z1016 68),(R (R Z4650 u48 48) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1945,(R Z6034 u75 75),Z1945,Z1945⟩,⟨(R u117 Z2749 117),(R (R Z6916 u64 64) u75 75),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z330,Z3780,(R Z7796 u64 64),Z330⟩,⟨(R u57 Z1254 57),(R (R Z5037 u48 48) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6290 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2926 57),(R (R Z7108 u30 30) u74 74),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4100,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1487,Z5311,Z1487,Z1487⟩,⟨Z2322,Z6506,Z2322,Z2322⟩,⟨Z3085,(R Z7266 u75 75),Z3085,Z3085⟩⟩,⟨⟨Z758,Z4294,Z758,Z758⟩,⟨Z1773,(R (R Z5725 u48 48) u112 112),Z1773,Z1773⟩,⟨Z2602,Z6727,Z2602,Z2602⟩,⟨Z3325,(R Z7451 u30 30),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3615,(R Z7684 u64 64),(R u68 Z168 68)⟩,⟨(R Z1098 u30 30),Z4682,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1977,Z6094,Z1977,Z1977⟩,⟨(R u117 Z2787 117),Z6943,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3833,(R Z7832 u64 64),(R u68 Z366 68)⟩,⟨Z1315,(R Z5107 u86 86),Z1315,Z1315⟩,⟨(R u106 (R Z2186 u74 74) 106),(R Z6346 u64 64),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u121 Z2942 121),(R Z7146 u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4160 u86 86),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 Z1562 32),(R (R Z5401 u48 48) u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u106 Z2380 106),(R Z6546 u30 30),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3101,Z7298,Z3101,Z3101⟩⟩,⟨⟨Z869,(R (R Z4395 u48 48) u112 112),Z869,Z869⟩,⟨Z1814,Z5808,Z1814,Z1814⟩,⟨Z2661,(R Z6783 u30 30),Z2661,Z2661⟩,⟨Z3378,(R Z7478 u64 64),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3445,(R Z7538 u64 64),(R u65 Z24 65)⟩,⟨(R Z942 u27 27),Z4520,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1859 68),(R (R Z5851 u48 48) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2704 120),(R (R Z6847 u30 30) u64 64),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u65 Z218 65),Z3690,(R Z7736 u30 30),(R u65 Z218 65)⟩,⟨Z1164,(R Z4905 u86 86),Z1164,Z1164⟩,⟨Z2020,(R (R Z6166 u64 64) u74 74),Z2020,Z2020⟩,⟨(R u120 Z2892 120),Z7001,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z3879,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u91 (R Z1393 u75 75) 91),(R Z5182 u86 86),(R u91 (R Z1393 u75 75) 91),(R u91 (R Z1393 u75 75) 91)⟩,⟨Z2232,Z6418,Z2232,Z2232⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7198 u75 75),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z714,Z4212,Z714,Z714⟩,⟨(R u32 Z1623 32),(R (R Z5570 u48 48) u112 112),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2438,Z6610,Z2438,Z2438⟩,⟨Z3206,(R Z7396 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3505,(R Z7622 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z987 4),Z4620,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1914 117),(R Z5990 u30 30),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2736 53),(R Z6898 u74 74),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z304,Z3739,(R Z7766 u30 30),Z304⟩,⟨(R u32 Z1187 32),Z4951,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2060,(R (R Z6230 u64 64) u75 75),Z2060,Z2060⟩,⟨(R u120 Z2908 120),(R Z7035 u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u68 Z590 68),Z4060,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1459,Z5284,Z1459,Z1459⟩,⟨Z2278,Z6466,Z2278,Z2278⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7246 u75 75),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z740,Z4258,Z740,Z740⟩,⟨Z1715,(R (R Z5690 u48 48) u112 112),Z1715,Z1715⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6678,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3259,Z7436,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3570,Z7655,(R u4 Z156 4)⟩,⟨(R u53 Z1032 53),(R (R Z4662 u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1961,Z6050,Z1961,Z1961⟩,⟨Z2753,Z6923,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z335 4),Z3787,(R Z7807 u64 64),(R u4 Z335 4)⟩,⟨(R u121 Z1271 121),Z5046,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),Z6306,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2930 121),(R Z7120 u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4114,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1498,(R (R Z5356 u48 48) u112 112),Z1498,Z1498⟩,⟨Z2336,Z6522,Z2336,Z2336⟩,⟨Z3089,(R (R Z7277 u64 64) u75 75),Z3089,Z3089⟩⟩,⟨⟨(R u78 Z785 78),Z4308,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1788,(R (R Z5735 u48 48) u112 112),Z1788,Z1788⟩,⟨Z2609,(R Z6737 u74 74),Z2609,Z2609⟩,⟨Z3339,Z7455,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3620,(R Z7694 u30 30),(R u68 Z172 68)⟩,⟨Z1129,Z4689,Z1129,Z1129⟩,⟨Z1990,(R (R Z6102 u74 74) u75 75),Z1990,Z1990⟩,⟨(R u53 Z2819 53),(R Z6958 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3841,(R Z7841 u64 64),(R u68 Z373 68)⟩,⟨(R Z1335 u74 74),(R (R (R Z5131 u48 48) u86 86) u112 112),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2191,Z6358,Z2191,Z2191⟩,⟨Z2946,(R Z7160 u74 74),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z698 78),(R (R (R Z4164 u48 48) u86 86) u112 112),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1569,Z5411,Z1569,Z1569⟩,⟨(R u78 Z2384 78),(R Z6557 u30 30),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7332,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z885,Z4404,Z885,Z885⟩,⟨Z1818,(R (R Z5818 u48 48) u112 112),Z1818,Z1818⟩,⟨Z2668,Z6803,Z2668,Z2668⟩,⟨Z3385,Z7490,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3415,(R Z7511 u64 64),(R u1 Z9 1)⟩,⟨Z899,Z4418,Z899,Z899⟩,⟨(R u4 Z1831 4),Z5831,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2680,Z6821,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z180 1),Z3642,Z7714,(R u1 Z180 1)⟩,⟨Z1146,Z4700,Z1146,Z1146⟩,⟨Z2003,(R Z6122 u74 74),Z2003,Z2003⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6981 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u1 Z389 1),Z3861,(R Z7851 u64 64),(R u1 Z389 1)⟩,⟨(R Z1340 u74 74),(R (R (R Z5158 u48 48) u86 86) u112 112),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2207,Z6370,Z2207,Z2207⟩,⟨(R u57 Z2953 57),(R (R Z7178 u30 30) u75 75),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 (R Z703 u74 74) 78),(R Z4180 u86 86),(R u78 (R Z703 u74 74) 78),(R u78 (R Z703 u74 74) 78)⟩,⟨Z1593,(R (R Z5535 u48 48) u112 112),Z1593,Z1593⟩,⟨Z2401,(R (R Z6566 u30 30) u64 64),Z2401,Z2401⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7352 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3472,(R Z7563 u64 64),(R u65 Z30 65)⟩,⟨(R u91 Z958 91),Z4532,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1871,(R Z5914 u30 30),Z1871,Z1871⟩,⟨Z2716,(R Z6862 u64 64),Z2716,Z2716⟩⟩,⟨⟨(R Z250 u14 14),Z3722,(R (R Z7747 u30 30) u64 64),(R Z250 u14 14)⟩,⟨Z1174,(R Z4920 u86 86),Z1174,Z1174⟩,⟨Z2026,(R Z6186 u75 75),Z2026,Z2026⟩,⟨(R u120 Z2897 120),Z7006,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u4 Z548 4),Z3884,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1412 32),Z5207,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2241 u75 75),Z6442,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u57 Z3010 57),(R Z7212 u75 75),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z719,(R (R Z4228 u48 48) u112 112),Z719,Z719⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z5656 u48 48) u112 112),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2443,Z6630,Z2443,Z2443⟩,⟨Z3230,Z7408,Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3536,Z7634,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),Z4626,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1931,Z6010,Z1931,Z1931⟩,⟨(R u117 Z2741 117),(R Z6906 u75 75),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z317,Z3746,Z7779,Z317⟩,⟨(R u120 Z1215 120),Z4978,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2078 u112 112),(R Z6253 u30 30),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2916 57),(R Z7059 u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z619,Z4080,Z619,Z619⟩,⟨(R Z1472 u30 30),(R (R Z5292 u48 48) u112 112),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2299,(R Z6489 u64 64),Z2299,Z2299⟩,⟨(R Z3074 u64 64),(R (R (R Z7256 u30 30) u64 64) u75 75),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z751,Z4282,Z751,Z751⟩,⟨Z1744,Z5697,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6710 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R u120 Z3295 120),(R Z7443 u64 64),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3591,Z7663,(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),(R (R Z4668 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1969,Z6065,Z1969,Z1969⟩,⟨(R u53 Z2762 53),Z6934,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3803,Z7819,(R u4 Z346 4)⟩,⟨(R u121 Z1280 121),(R Z5071 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2173 106),Z6318,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2935 121),(R (R Z7127 u64 64) u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z641,(R Z4124 u86 86),Z641,Z641⟩,⟨(R u78 Z1545 78),Z5368,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2347,(R Z6534 u30 30),Z2347,Z2347⟩,⟨Z3094,(R Z7288 u75 75),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z840 65),Z4378,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1796,Z5794,Z1796,Z1796⟩,⟨Z2634,(R Z6753 u75 75),Z2634,Z2634⟩,⟨Z3355,(R Z7460 u64 64),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3422,Z7520,(R u1 Z15 1)⟩,⟨Z914,Z4492,Z914,Z914⟩,⟨(R u4 Z1837 4),(R (R Z5840 u48 48) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2693 120),Z6830,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u65 Z202 65),Z3649,(R Z7722 u64 64),(R u65 Z202 65)⟩,⟨Z1154,Z4722,Z1154,Z1154⟩,⟨Z2008,(R Z6134 u74 74),Z2008,Z2008⟩,⟨(R u117 Z2844 117),Z6990,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3868,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 Z1376 91),(R (R (R Z5165 u48 48) u86 86) u112 112),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2215,Z6386,Z2215,Z2215⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7187 u64 64) u75 75),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z707,(R Z4188 u86 86),Z707,Z707⟩,⟨(R u91 Z1597 91),(R (R Z5559 u48 48) u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2415,Z6592,Z2415,Z2415⟩,⟨(R (R Z3180 u30 30) u64 64),Z7366,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3491,(R Z7577 u64 64),(R u65 Z34 65)⟩,⟨(R u4 Z973 4),Z4552,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1900 117),Z5966,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2725 53),(R Z6880 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3729,(R Z7756 u30 30),(R u78 Z263 78)⟩,⟨Z1178,(R (R Z4930 u48 48) u112 112),Z1178,Z1178⟩,⟨Z2030,(R Z6200 u75 75),Z2030,Z2030⟩,⟨(R u120 Z2901 120),Z7019,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u4 Z557 4),Z3907,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1423 91),(R (R Z5251 u48 48) u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6453 u30 30),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u121 Z3027 121),(R Z7234 u75 75),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z723,Z4236,Z723,Z723⟩,⟨(R u65 Z1692 65),Z5661,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2447,(R Z6650 u64 64),Z2447,Z2447⟩,⟨(R Z3234 u64 64),(R Z7424 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3547,(R Z7642 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),Z4646,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1939,(R Z6026 u64 64),Z1939,Z1939⟩,⟨(R u117 Z2745 117),(R Z6912 u75 75),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z327,Z3775,Z7791,Z327⟩,⟨(R u57 Z1242 57),Z5024,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6274,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2920 57),(R Z7073 u74 74),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4095 u48 48) u112 112),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1476,(R (R Z5297 u48 48) u112 112),Z1476,Z1476⟩,⟨Z2319,(R Z6494 u30 30),Z2319,Z2319⟩,⟨(R Z3078 u64 64),(R Z7261 u75 75),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z755,(R (R Z4288 u48 48) u112 112),Z755,Z755⟩,⟨(R u106 Z1755 106),Z5719,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2581,Z6717,Z2581,Z2581⟩,⟨Z3319,(R Z7448 u30 30),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3596,(R Z7677 u64 64),(R u68 Z165 68)⟩,⟨Z1088,(R (R Z4672 u48 48) u112 112),Z1088,Z1088⟩,⟨Z1974,Z6078,Z1974,Z1974⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6940,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u4 Z353 4),Z3809,Z7827,(R u4 Z353 4)⟩,⟨(R Z1311 u30 30),(R Z5082 u86 86),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u106 Z2183 106),Z6334,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2939 121),(R Z7139 u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4142 u86 86),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u32 Z1556 32),(R (R Z5397 u48 48) u112 112),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),(R Z6541 u30 30),(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3098,Z7295,Z3098,Z3098⟩⟩,⟨⟨(R u65 Z854 65),Z4392,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1805,(R (R Z5800 u48 48) u112 112),Z1805,Z1805⟩,⟨Z2647,(R Z6760 u75 75),Z2647,Z2647⟩,⟨Z3373,Z7472,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3428,Z7534,(R u65 Z21 65)⟩,⟨(R Z938 u27 27),Z4508,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1853 68),(R (R Z5845 u48 48) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2700,(R Z6838 u64 64),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z212 65),Z3684,(R Z7733 u30 30),(R u65 Z212 65)⟩,⟨Z1160,Z4730,Z1160,Z1160⟩,⟨Z2014,(R Z6150 u74 74),Z2014,Z2014⟩,⟨(R u117 Z2848 117),(R Z6997 u30 30),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3876,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 (R Z1390 u75 75) 91),(R (R (R Z5176 u48 48) u86 86) u112 112),(R u91 (R Z1390 u75 75) 91),(R u91 (R Z1390 u75 75) 91)⟩,⟨Z2221,Z6402,Z2221,Z2221⟩,⟨(R u121 Z2979 121),(R Z7193 u75 75),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z711,Z4200,Z711,Z711⟩,⟨(R u32 Z1611 32),(R (R Z5566 u48 48) u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2419,(R Z6600 u64 64),Z2419,Z2419⟩,⟨Z3199,(R Z7382 u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3500,(R (R Z7596 u30 30) u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),Z4598,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1909 117),Z5982,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2731 53),(R Z6890 u74 74),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z301,Z3735,(R (R Z7762 u30 30) u64 64),Z301⟩,⟨Z1182,(R (R Z4945 u48 48) u112 112),Z1182,Z1182⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6214 u75 75),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u120 Z2905 120),(R Z7030 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u4 Z564 4),Z4054,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1436,(R (R Z5261 u48 48) u112 112),Z1436,Z1436⟩,⟨(R u106 Z2270 106),Z6458,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z3037 121),(R Z7242 u75 75),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z734,Z4248,Z734,Z734⟩,⟨(R u65 Z1703 65),Z5684,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2451 u112 112),Z6666,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3247,(R Z7433 u64 64),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3564,(R Z7649 u30 30),(R u4 Z153 4)⟩,⟨Z1018,(R (R Z4652 u48 48) u112 112),Z1018,Z1018⟩,⟨Z1951,Z6038,Z1951,Z1951⟩,⟨(R u117 Z2750 117),Z6917,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z332,Z3783,Z7803,Z332⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5039 u48 48) u112 112),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 Z2121 121),Z6294,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2927 57),(R Z7109 u74 74),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4102,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1495,Z5312,Z1495,Z1495⟩,⟨Z2325,Z6510,Z2325,Z2325⟩,⟨Z3086,(R Z7268 u75 75),Z3086,Z3086⟩⟩,⟨⟨(R u32 Z764 32),Z4296,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1779,Z5730,Z1779,Z1779⟩,⟨Z2605,Z6728,Z2605,Z2605⟩,⟨Z3331,(R (R Z7452 u30 30) u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3616,(R Z7686 u64 64),(R u68 Z169 68)⟩,⟨(R Z1100 u30 30),Z4684,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1982,(R Z6098 u64 64),Z1982,Z1982⟩,⟨Z2806,(R Z6945 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z367 68),Z3835,Z7835,(R u68 Z367 68)⟩,⟨Z1316,(R (R (R Z5108 u48 48) u86 86) u112 112),Z1316,Z1316⟩,⟨(R u106 (R Z2187 u74 74) 106),(R Z6348 u64 64),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u121 Z2943 121),(R Z7148 u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z692 78),(R (R (R Z4161 u48 48) u86 86) u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1563 32),(R (R Z5402 u48 48) u112 112),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6549 u30 30),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3102,Z7303,Z3102,Z3102⟩⟩,⟨⟨Z875,(R (R Z4396 u48 48) u112 112),Z875,Z875⟩,⟨Z1815,Z5809,Z1815,Z1815⟩,⟨Z2663,Z6784,Z2663,Z2663⟩,⟨Z3380,Z7483,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3446,(R Z7545 u64 64),(R u65 Z25 65)⟩,⟨(R u91 Z948 91),Z4524,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1860 68),(R (R Z5852 u48 48) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2705 120),Z6851,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u65 Z219 65),Z3691,(R Z7737 u30 30),(R u65 Z219 65)⟩,⟨Z1165,(R Z4907 u86 86),Z1165,Z1165⟩,⟨Z2021,(R (R Z6168 u64 64) u74 74),Z2021,Z2021⟩,⟨(R u120 Z2893 120),Z7002,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3880,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1394,(R Z5185 u86 86),Z1394,Z1394⟩,⟨(R Z2237 u75 75),Z6422,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z2999,(R Z7199 u75 75),Z2999,Z2999⟩⟩,⟨⟨Z715,Z4218,Z715,Z715⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5571 u48 48) u112 112),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2439,Z6618,Z2439,Z2439⟩,⟨Z3207,Z7400,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3527,(R Z7626 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z4621 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1917 117),Z5994,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2737 117),(R (R Z6900 u64 64) u74 74),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z306,Z3741,(R (R Z7767 u30 30) u64 64),Z306⟩,⟨(R u32 Z1190 32),Z4971,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u120 Z2062 120),(R (R Z6232 u64 64) u75 75),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u120 Z2909 120),(R Z7036 u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u68 Z592 68),Z4066,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1464,(R (R Z5285 u48 48) u112 112),Z1464,Z1464⟩,⟨(R u106 Z2282 106),Z6470,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7247 u64 64) u75 75),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z741,Z4260,Z741,Z741⟩,⟨Z1724,(R (R Z5691 u48 48) u112 112),Z1724,Z1724⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6682,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3260,Z7438,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3581,Z7656,(R u4 Z157 4)⟩,⟨(R u53 Z1038 53),(R (R Z4664 u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1963,Z6054,Z1963,Z1963⟩,⟨(R u53 Z2758 53),Z6928,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3789,Z7810,(R u4 Z339 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5048,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2128 121),(R Z6309 u30 30),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2931 121),(R Z7122 u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z637,Z4116,Z637,Z637⟩,⟨Z1499,Z5357,Z1499,Z1499⟩,⟨Z2342,Z6526,Z2342,Z2342⟩,⟨Z3090,(R Z7279 u75 75),Z3090,Z3090⟩⟩,⟨⟨(R u78 Z786 78),Z4310,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1789,(R (R Z5736 u48 48) u112 112),Z1789,Z1789⟩,⟨Z2610,(R Z6739 u74 74),Z2610,Z2610⟩,⟨Z3341,Z7456,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3632,(R (R Z7696 u30 30) u64 64),(R u68 Z173 68)⟩,⟨Z1134,Z4690,Z1134,Z1134⟩,⟨Z1992,(R Z6106 u74 74),Z1992,Z1992⟩,⟨(R u53 Z2820 53),(R Z6970 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3854,(R Z7842 u64 64),(R u68 Z377 68)⟩,⟨Z1336,(R Z5135 u86 86),Z1336,Z1336⟩,⟨Z2194,(R Z6361 u30 30),Z2194,Z2194⟩,⟨(R u57 Z2947 57),(R Z7167 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),(R Z4166 u86 86),(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨Z1573,Z5416,Z1573,Z1573⟩,⟨(R u106 Z2391 106),(R Z6558 u30 30),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7333 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z887,Z4410,Z887,Z887⟩,⟨(R u4 Z1822 4),(R (R Z5820 u48 48) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2669,(R Z6805 u64 64),Z2669,Z2669⟩,⟨Z3386,Z7501,Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3417,Z7513,(R u1 Z12 1)⟩,⟨Z905,(R (R Z4486 u48 48) u112 112),Z905,Z905⟩,⟨(R u4 Z1833 4),Z5835,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2681,Z6823,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z182 1),Z3644,(R Z7717 u64 64),(R u1 Z182 1)⟩,⟨Z1150,Z4702,Z1150,Z1150⟩,⟨Z2004,(R Z6126 u74 74),Z2004,Z2004⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6983,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u1 Z392 1),Z3862,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1368 91),(R Z5159 u86 86),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2209,Z6374,Z2209,Z2209⟩,⟨(R u57 Z2955 57),(R Z7179 u75 75),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 (R Z704 u74 74) 78),(R Z4182 u86 86),(R u78 (R Z704 u74 74) 78),(R u78 (R Z704 u74 74) 78)⟩,⟨Z1594,Z5536,Z1594,Z1594⟩,⟨Z2412,(R (R Z6568 u30 30) u64 64),Z2412,Z2412⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7353 u30 30),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3475,(R Z7565 u64 64),(R u65 Z31 65)⟩,⟨(R u91 Z961 91),Z4536,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u53 Z1874 53),Z5954,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2721 53),Z6871,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z251,Z3725,(R Z7751 u30 30),Z251⟩,⟨Z1175,Z4921,Z1175,Z1175⟩,⟨Z2027,(R Z6190 u75 75),Z2027,Z2027⟩,⟨(R u120 Z2898 120),(R Z7008 u64 64),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u4 Z551 4),Z3885,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1413 32),(R (R Z5228 u48 48) u112 112),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2242,(R Z6446 u64 64),Z2242,Z2242⟩,⟨(R u57 Z3011 57),(R (R Z7226 u64 64) u75 75),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z720,Z4230,Z720,Z720⟩,⟨Z1659,Z5657,Z1659,Z1659⟩,⟨Z2444,Z6634,Z2444,Z2444⟩,⟨Z3231,(R Z7410 u64 64),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3538,Z7639,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1006 68),Z4628,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1933,Z6014,Z1933,Z1933⟩,⟨(R u117 Z2742 117),(R (R Z6907 u30 30) u75 75),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z321,Z3749,(R Z7781 u64 64),Z321⟩,⟨(R u120 Z1218 120),(R (R Z4995 u48 48) u112 112),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2083,(R Z6254 u30 30),Z2083,Z2083⟩,⟨(R u57 Z2917 57),(R Z7064 u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z620 u14 14),Z4088,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1473,(R (R Z5293 u48 48) u112 112),Z1473,Z1473⟩,⟨Z2310,(R Z6490 u64 64),Z2310,Z2310⟩,⟨(R Z3075 u64 64),(R Z7257 u75 75),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z752 u75 75),(R (R Z4285 u48 48) u112 112),(R Z752 u75 75),(R Z752 u75 75)⟩,⟨(R u106 Z1746 106),Z5700,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6712 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R u120 Z3301 120),(R Z7444 u30 30),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3593,(R Z7666 u64 64),(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),(R (R Z4669 u48 48) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1971,Z6068,Z1971,Z1971⟩,⟨(R u53 Z2763 53),Z6935,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3805,Z7821,(R u4 Z347 4)⟩,⟨Z1288,(R Z5072 u86 86),Z1288,Z1288⟩,⟨(R u106 Z2174 106),Z6322,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2936 121),(R (R Z7128 u30 30) u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z651,(R Z4127 u86 86),Z651,Z651⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5383 u48 48) u112 112),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2348,(R Z6536 u30 30),Z2348,Z2348⟩,⟨Z3095,(R (R Z7289 u64 64) u75 75),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z843 65),Z4380,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1797,(R (R Z5796 u48 48) u112 112),Z1797,Z1797⟩,⟨Z2635,(R Z6755 u75 75),Z2635,Z2635⟩,⟨Z3357,Z7461,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3424,(R Z7522 u30 30),(R u1 Z17 1)⟩,⟨(R Z915 u86 86),Z4493,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1838 4),(R (R Z5841 u48 48) u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2694,Z6831,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z206 65),Z3651,Z7727,(R u65 Z206 65)⟩,⟨Z1156,Z4724,Z1156,Z1156⟩,⟨Z2010,(R Z6138 u74 74),Z2010,Z2010⟩,⟨(R u117 Z2845 117),(R Z6991 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3873,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1378 91),(R (R (R Z5172 u48 48) u86 86) u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2216,Z6394,Z2216,Z2216⟩,⟨(R u121 Z2976 121),(R Z7190 u75 75),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z708,Z4190,Z708,Z708⟩,⟨(R u91 Z1598 91),Z5560,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2416,Z6594,Z2416,Z2416⟩,⟨(R (R Z3181 u30 30) u64 64),Z7367,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3493,Z7586,Z35⟩,⟨(R u4 Z976 4),Z4592,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1903 117),Z5970,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2726 53),(R Z6882 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3730,(R (R Z7758 u30 30) u64 64),(R u78 Z269 78)⟩,⟨Z1179,Z4932,Z1179,Z1179⟩,⟨(R (R Z2051 u48 48) u56 56),(R Z6202 u75 75),(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u120 Z2902 120),(R Z7021 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u4 Z560 4),Z3910,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1424 91),Z5252,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2266 u42 42),(R Z6454 u30 30),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3028 121),(R (R Z7237 u64 64) u75 75),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z724,Z4242,Z724,Z724⟩,⟨(R u65 Z1694 65),Z5662,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2448 u112 112),(R Z6652 u64 64),(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨(R Z3235 u64 64),Z7425,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3548,(R Z7643 u30 30),(R u4 Z147 4)⟩,⟨(R u68 Z1013 68),Z4648,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1942,(R Z6028 u64 64),Z1942,Z1942⟩,⟨(R u117 Z2747 117),(R Z6913 u75 75),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z328,Z3776,(R Z7793 u64 64),Z328⟩,⟨(R u57 Z1245 57),(R (R Z5029 u48 48) u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6282,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2921 57),(R Z7084 u74 74),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4096 u48 48) u112 112),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1481,Z5302,Z1481,Z1481⟩,⟨Z2320,Z6498,Z2320,Z2320⟩,⟨Z3083,(R Z7262 u75 75),Z3083,Z3083⟩⟩,⟨⟨(R Z756 u75 75),Z4290,(R Z756 u75 75),(R Z756 u75 75)⟩,⟨Z1761,Z5720,Z1761,Z1761⟩,⟨Z2582,Z6722,Z2582,Z2582⟩,⟨Z3321,(R Z7449 u30 30),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3613,(R Z7681 u64 64),(R u68 Z166 68)⟩,⟨Z1095,Z4674,Z1095,Z1095⟩,⟨Z1975,Z6089,Z1975,Z1975⟩,⟨(R u117 Z2784 117),Z6941,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3823,(R Z7829 u64 64),(R u68 Z361 68)⟩,⟨(R Z1313 u30 30),(R Z5086 u86 86),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u106 (R Z2184 u74 74) 106),Z6338,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u121 Z2940 121),(R Z7141 u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4144 u86 86),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1557 32),(R (R Z5398 u48 48) u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z6542 u30 30),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3099,Z7296,Z3099,Z3099⟩⟩,⟨⟨Z859,(R (R Z4393 u48 48) u112 112),Z859,Z859⟩,⟨Z1808,(R (R Z5801 u48 48) u112 112),Z1808,Z1808⟩,⟨Z2649,Z6779,Z2649,Z2649⟩,⟨Z3375,(R Z7473 u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3430,Z7535,(R u65 Z22 65)⟩,⟨Z940,Z4510,Z940,Z940⟩,⟨(R u68 Z1854 68),(R (R Z5846 u48 48) u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2701,(R Z6839 u30 30),Z2701,Z2701⟩⟩,⟨⟨(R u65 Z213 65),Z3686,(R Z7734 u30 30),(R u65 Z213 65)⟩,⟨Z1161,Z4732,Z1161,Z1161⟩,⟨Z2016,(R Z6158 u74 74),Z2016,Z2016⟩,⟨(R u120 Z2890 120),(R Z6998 u30 30),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3877,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u91 (R Z1391 u75 75) 91),(R (R (R Z5177 u48 48) u86 86) u112 112),(R u91 (R Z1391 u75 75) 91),(R u91 (R Z1391 u75 75) 91)⟩,⟨Z2223,Z6406,Z2223,Z2223⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7196 u75 75),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z712,Z4206,Z712,Z712⟩,⟨(R u32 Z1612 32),(R (R Z5567 u48 48) u112 112),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2420,Z6602,Z2420,Z2420⟩,⟨Z3200,Z7392,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3501,Z7614,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),Z4604,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1911 117),Z5986,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2732 53),(R Z6892 u74 74),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z302,Z3737,(R Z7763 u30 30),Z302⟩,⟨Z1183,Z4947,Z1183,Z1183⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z6222 u75 75),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u120 Z2906 120),Z7031,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u4 Z566 4),Z4056,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1446 u96 96),(R (R Z5278 u48 48) u112 112),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u106 Z2271 106),Z6460,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7244 u75 75),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z735,Z4250,Z735,Z735⟩,⟨Z1706,(R (R Z5687 u48 48) u112 112),Z1706,Z1706⟩,⟨(R Z2452 u112 112),(R Z6670 u64 64),(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3257,(R Z7434 u30 30),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3566,(R (R Z7651 u30 30) u64 64),(R u4 Z154 4)⟩,⟨Z1023,(R (R Z4654 u48 48) u112 112),Z1023,Z1023⟩,⟨Z1954,Z6042,Z1954,Z1954⟩,⟨(R u117 Z2751 117),Z6920,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z333,Z3784,Z7805,Z333⟩,⟨(R u121 Z1268 121),(R (R Z5040 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),Z6298,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2928 57),(R Z7114 u74 74),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4104,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1496,(R (R Z5333 u48 48) u112 112),Z1496,Z1496⟩,⟨Z2330,Z6514,Z2330,Z2330⟩,⟨Z3087,(R Z7274 u75 75),Z3087,Z3087⟩⟩,⟨⟨(R u32 Z766 32),Z4302,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1782,(R (R Z5732 u48 48) u112 112),Z1782,Z1782⟩,⟨Z2607,(R Z6730 u64 64),Z2607,Z2607⟩,⟨Z3335,Z7453,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3617,(R Z7687 u64 64),(R u68 Z170 68)⟩,⟨(R Z1101 u30 30),Z4686,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1984,(R Z6099 u64 64),Z1984,Z1984⟩,⟨(R u53 Z2817 53),Z6948,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3837,Z7837,(R u68 Z371 68)⟩,⟨Z1319,(R Z5113 u86 86),Z1319,Z1319⟩,⟨(R u106 (R Z2188 u74 74) 106),Z6350,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u121 Z2944 121),(R Z7155 u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z693 78),(R (R (R Z4162 u48 48) u86 86) u112 112),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1567,Z5407,Z1567,Z1567⟩,⟨Z2382,(R Z6553 u30 30),Z2382,Z2382⟩,⟨Z3105,Z7304,Z3105,Z3105⟩⟩,⟨⟨Z879,Z4398,Z879,Z879⟩,⟨Z1816,Z5816,Z1816,Z1816⟩,⟨Z2665,Z6787,Z2665,Z2665⟩,⟨Z3382,(R Z7485 u64 64),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3469,Z7554,(R u65 Z26 65)⟩,⟨(R u91 Z952 91),(R (R Z4526 u48 48) u112 112),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1862 68),Z5856,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2706,Z6852,Z2706,Z2706⟩⟩,⟨⟨Z225,Z3692,(R Z7738 u30 30),Z225⟩,⟨Z1167,(R (R (R Z4914 u48 48) u86 86) u112 112),Z1167,Z1167⟩,⟨Z2023,(R Z6170 u75 75),Z2023,Z2023⟩,⟨(R u120 Z2894 120),Z7003,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R Z514 u27 27),Z3881,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u32 Z1405 32),(R Z5190 u86 86),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2238 u75 75),Z6426,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u57 Z3000 57),(R (R Z7201 u64 64) u75 75),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z716,Z4222,Z716,Z716⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5576,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2440,Z6622,Z2440,Z2440⟩,⟨Z3209,(R Z7401 u30 30),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z88,Z3530,Z7627,Z88⟩,⟨(R u4 Z990 4),(R (R Z4622 u48 48) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1919,Z5998,Z1919,Z1919⟩,⟨(R u117 Z2738 117),(R Z6901 u75 75),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z307,Z3742,(R (R Z7768 u30 30) u64 64),Z307⟩,⟨(R u32 Z1193 32),(R (R Z4972 u48 48) u112 112),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u120 Z2066 120),Z6234,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u120 Z2910 120),(R (R Z7038 u74 74) u75 75),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z599,Z4068,Z599,Z599⟩,⟨(R Z1469 u30 30),Z5289,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u106 Z2284 106),Z6474,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3052,(R (R Z7248 u30 30) u75 75),Z3052,Z3052⟩⟩,⟨⟨Z745,Z4266,Z745,Z745⟩,⟨(R Z1734 u42 42),(R (R Z5692 u48 48) u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6688 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3263,Z7440,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3585,Z7657,(R u4 Z158 4)⟩,⟨(R u117 Z1062 117),(R (R Z4665 u48 48) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1965,Z6058,Z1965,Z1965⟩,⟨(R u53 Z2759 53),Z6929,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3791,Z7812,(R u4 Z340 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5049,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2163 106),(R Z6310 u30 30),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2932 121),(R Z7124 u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z638,Z4118,Z638,Z638⟩,⟨(R u78 Z1532 78),Z5361,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2344,(R Z6530 u64 64),Z2344,Z2344⟩,⟨Z3091,(R Z7280 u75 75),Z3091,Z3091⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z4312,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1790,(R (R Z5737 u48 48) u112 112),Z1790,Z1790⟩,⟨Z2611,(R Z6744 u74 74),Z2611,Z2611⟩,⟨Z3351,Z7457,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3633,Z7701,(R u68 Z174 68)⟩,⟨Z1135,Z4691,Z1135,Z1135⟩,⟨Z1995,(R Z6110 u74 74),Z1995,Z1995⟩,⟨(R u53 Z2821 53),(R Z6972 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3858,(R Z7845 u64 64),(R u68 Z378 68)⟩,⟨(R Z1337 u74 74),(R Z5136 u86 86),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2196,(R Z6362 u30 30),Z2196,Z2196⟩,⟨(R u57 Z2948 57),(R (R Z7171 u64 64) u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 (R Z700 u74 74) 78),(R Z4170 u86 86),(R u78 (R Z700 u74 74) 78),(R u78 (R Z700 u74 74) 78)⟩,⟨(R u91 Z1590 91),Z5417,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z6561 u30 30),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7334,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z888,Z4412,Z888,Z888⟩,⟨(R u4 Z1825 4),(R (R Z5821 u48 48) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2670,Z6818,Z2670,Z2670⟩,⟨Z3390,(R Z7502 u30 30),Z3390,Z3390⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37908 ok37908)
