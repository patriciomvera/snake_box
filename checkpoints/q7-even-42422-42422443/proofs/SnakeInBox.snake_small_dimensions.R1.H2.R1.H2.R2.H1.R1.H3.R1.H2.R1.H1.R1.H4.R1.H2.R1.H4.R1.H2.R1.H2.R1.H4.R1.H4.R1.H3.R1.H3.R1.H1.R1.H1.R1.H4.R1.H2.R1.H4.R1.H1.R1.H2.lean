import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s26215 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11677319175) (lf 90117) (lf 90117)) (node (lf 12416524455) (lf 7822257255745224917044) (lf 12416524455) (lf 12416524455)) (node (lf 62127843434513) (lf 1153042460281896972) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443547861) (lf 972891875030270032) (lf 16443547861) (lf 16443547861))) (node (node (lf 9597722763) (lf 1135024762902249558) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221903) (lf 8412724221582542372950) (lf 131403519221903) (lf 131403519221903)) (node (lf 12691792317210438467608) (lf 1153011674492731412) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 140204243271870)) (node (node (lf 83418980840616371656237060) (lf 15033171996) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1414197357364863026) (lf 1022431474689376278) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 140752589619408) (lf 140747555454998) (lf 140752589619408) (lf 140752589619408)) (lf 3277113)) (node (node (lf 104464276177038) (lf 138549069316126) (lf 104464276177038) (lf 104464276177038)) (node (lf 127007486189767) (lf 124807858077766) (lf 127007486189767) (lf 127007486189767)) (node (lf 8389500973) (lf 1153049059767681072) (lf 8389500973) (lf 8389500973)) (lf 3187075))) (node (node (node (lf 1204359) (lf 954862082686615557) (lf 1204359) (lf 1204359)) (node (lf 11611234443) (lf 139651802185806) (lf 11611234443) (lf 11611234443)) (node (lf 14430134419) (lf 8559964868217642598414) (lf 14430134419) (lf 14430134419)) (lf 16577798361)) (node (node (lf 43433863667727) (lf 1144039658604183652) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583703087) (lf 1022399588180606988) (lf 7583703087) (lf 7583703087)) (node (lf 1810525) (lf 882808890990297108) (lf 1810525) (lf 1810525)) (lf 3293449)) (node (node (lf 711652314142883974) (lf 1008922871206674460) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 138551150198964) (lf 1022418281623388198) (lf 138551150198964) (lf 138551150198964)) (node (lf 9003056068993060733092) (lf 6789194543922755797030) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3342661)) (node (node (lf 11476983971) (lf 9298167906335885885470) (lf 11476983971) (lf 11476983971)) (node (lf 5973286981) (lf 17181728862) (lf 5973286981) (lf 5973286981)) (node (lf 8523735087) (lf 972881985733853246) (lf 8523735087) (lf 8523735087)) (lf 86870344319004))) (node (node (node (lf 1613957) (lf 16912523388) (lf 1613957) (lf 1613957)) (node (lf 103915460059277) (lf 139653412798566) (lf 103915460059277) (lf 103915460059277)) (node (lf 134704738771093) (lf 891816089842401294) (lf 134704738771093) (lf 134704738771093)) (lf 1153055660596461752)) (node (node (lf 139279) (lf 954849988058529820) (lf 139279) (lf 139279)) (node (lf 12148170915) (lf 1022407284896333838) (lf 12148170915) (lf 12148170915)) (node (lf 53332690001999) (lf 1153042460818767892) (lf 53332690001999) (lf 53332690001999)) (lf 3293461)) (node (node (lf 10268893333) (lf 125351842578460) (lf 10268893333) (lf 10268893333)) (node (lf 105015844126878) (lf 1044959919931719728) (lf 105015844126878) (lf 105015844126878)) (node (lf 57731273498665) (lf 8117396151526836600880) (lf 57731273498665) (lf 57731273498665)) (lf 3227993)) (node (node (lf 125906229502117) (lf 7822257251347178405932) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027366541) (lf 1153002877862707212) (lf 14027366541) (lf 14027366541)) (node (lf 958547) (lf 140751448539216) (lf 958547) (lf 958547)) (lf 125351036682245))) (node (node (node (lf 1253511) (lf 1008919575289135182) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488437388) (lf 954876378217087054) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311441748119) (lf 972855591146553358) (lf 119311441748119) (lf 119311441748119)) (lf 1153060609204256956)) (node (node (lf 1204243) (lf 1144008871808172060) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 124807187431444) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332690018385) (lf 972880883672088598) (lf 53332690018385) (lf 53332690018385)) (lf 3227941)) (node (node (lf 6241361933) (lf 7895990176750040891422) (lf 6241361933) (lf 6241361933)) (node (lf 55531042021443) (lf 124809335242844) (lf 55531042021443) (lf 55531042021443)) (node (lf 811051) (lf 7305793455477668479024) (lf 811051) (lf 811051)) (lf 3424615)) (node (node (lf 1035920284480454790) (lf 138550143057966) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 52232104534087) (lf 1153022669072302092) (lf 52232104534087) (lf 52232104534087)) (node (lf 1728691) (lf 1153049060707205182) (lf 1728691) (lf 1728691)) (lf 86870479208478)))) (node (node (node (node (lf 155655) (lf 954858787574546478) (lf 155655) (lf 155655)) (node (lf 15637749925) (lf 8486511179185817124916) (lf 15637749925) (lf 15637749925)) (node (lf 12396716473473078722576) (lf 6493920524759159963662) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8523800679) (lf 140751447769168) (lf 8523800679) (lf 8523800679))) (node (node (lf 11476787339) (lf 1035951066443415559) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 8486529217773582450784) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709622509769) (lf 7010555462912068419604) (lf 123709622509769) (lf 123709622509769)) (lf 17249050849)) (node (node (lf 7822230218758660702340) (lf 17046683676) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819341499) (lf 1044959918186889238) (lf 12819341499) (lf 12819341499)) (node (lf 1876195) (lf 7231916400593078714404) (lf 1876195) (lf 1876195)) (lf 3440955)) (node (node (lf 253969) (lf 7896134291938117009438) (lf 253969) (lf 253969)) (node (lf 127008023109831) (lf 1022438075651555408) (lf 127008023109831) (lf 127008023109831)) (node (lf 2072813) (lf 1044938479991849016) (lf 2072813) (lf 2072813)) (lf 3416479))) (node (node (node (lf 1597579) (lf 13825531982) (lf 1597579) (lf 1597579)) (node (lf 6862972516324592599178) (lf 123159664394326) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51133264076869) (lf 1153012773601722382) (lf 51133264076869) (lf 51133264076869)) (lf 17248985273)) (node (node (lf 81605370723245044590043142) (lf 138547391594608) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 7583703057) (lf 1022418279878557708) (lf 7583703057) (lf 7583703057)) (node (lf 68725718556701) (lf 103364025892884) (lf 68725718556701) (lf 68725718556701)) (lf 3244301)) (node (node (lf 963857191810515078) (lf 1144030862041055260) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564735) (lf 1022431475763118118) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798886) (lf 1153018272770555942) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342663)) (node (node (lf 1351717) (lf 95669054717996) (lf 1351717) (lf 1351717)) (node (lf 7047159881) (lf 6789041407241773760524) (lf 7047159881) (lf 7047159881)) (node (lf 16040911023) (lf 972885284268736580) (lf 16040911023) (lf 16040911023)) (lf 95666571690012))) (node (node (node (lf 319495) (lf 954865384644313146) (lf 319495) (lf 319495)) (node (lf 103915728511117) (lf 927843785336537146) (lf 103915728511117) (lf 103915728511117)) (node (lf 9003002018649834406036) (lf 103363623239694) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2072701)) (node (node (lf 3288473613) (lf 1035914782559158300) (lf 3288473613) (lf 3288473613)) (node (lf 1482805) (lf 1022425976594284558) (lf 1482805) (lf 1482805)) (node (lf 53332689936415) (lf 7305658333195195957270) (lf 53332689936415) (lf 53332689936415)) (lf 3277079)) (node (node (lf 14563877013) (lf 1135033558256893980) (lf 14563877013) (lf 14563877013)) (node (lf 139650795946142) (lf 1022425979412856888) (lf 139650795946142) (lf 139650795946142)) (node (lf 13282128667113555558440) (lf 855787295105073200) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3162463)) (node (node (lf 8412526040113757855876) (lf 9371972904725949218860) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14832672909) (lf 8117243009348296425484) (lf 14832672909) (lf 14832672909)) (node (lf 811059) (lf 120958896291932) (lf 811059) (lf 811059)) (lf 7516422149))) (node (node (node (lf 1253509) (lf 963886877550231636) (lf 1253509) (lf 1253509)) (node (lf 34637904994319) (lf 9371981930616901648462) (lf 34637904994319) (lf 34637904994319)) (node (lf 118211661586583) (lf 1044913185855619086) (lf 118211661586583) (lf 118211661586583)) (lf 14093884496544902529118)) (node (node (lf 12013707411) (lf 1008901980485435420) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 1022431474555158548) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510321753) (lf 7674701301061115166742) (lf 6510321753) (lf 6510321753)) (lf 3211559)) (node (node (lf 2080563215) (lf 7822230222052832739358) (lf 2080563215) (lf 2080563215)) (node (lf 15369543875) (lf 1022424880303865918) (lf 15369543875) (lf 15369543875)) (node (lf 1941731) (lf 8560181059691454447664) (lf 1941731) (lf 1941731)) (lf 3457387)) (node (node (lf 2751782949) (lf 9297996778346138517550) (lf 2751782949) (lf 2751782949)) (node (lf 100949364644900102929432590) (lf 990895281510514700) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389566549) (lf 1153035866970128452) (lf 8389566549) (lf 8389566549)) (lf 783720902088310828)))) (node (node (node (node (lf 548875) (lf 1035923578652311559) (lf 548875) (lf 548875)) (node (lf 8560118009301034123428) (lf 117660227125306) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15101206729) (lf 6493929531958414721038) (lf 15101206729) (lf 15101206729)) (node (lf 2023655) (lf 140751984640088) (lf 2023655) (lf 2023655))) (node (node (lf 9887580933094851559428) (lf 1144037459110920197) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8781442908838841073806) (lf 1035951067114553440) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101272277) (lf 792714904586289172) (lf 15101272277) (lf 15101272277)) (lf 3482023)) (node (node (lf 47830836387863) (lf 102262098051100) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819325099) (lf 124807187562532) (lf 12819325099) (lf 12819325099)) (node (lf 57731139018789) (lf 1153018272636338212) (lf 57731139018789) (lf 57731139018789)) (lf 3375425)) (node (node (lf 794653) (lf 8265096195010743402526) (lf 794653) (lf 794653)) (node (lf 8486466157489772093574) (lf 1022438076188426328) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7584211047) (lf 1153025970560024632) (lf 7584211047) (lf 7584211047)) (lf 3539325))) (node (node (node (lf 7158066364012550996100) (lf 15435874309) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532859376786292772) (lf 139652339056726) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102762974726246480931749908) (lf 8117360104038119899150) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 17248886969)) (node (node (lf 113811198828687) (lf 1144052852743716988) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318457409704) (lf 1022431474018287628) (lf 97318457409704) (lf 97318457409704)) (node (lf 16980386013) (lf 7674701299961603538964) (lf 16980386013) (lf 16980386013)) (lf 3162383)) (node (node (lf 3825410071) (lf 1135024762163740700) (lf 3825410071) (lf 3825410071)) (node (lf 4228243487) (lf 140752723427366) (lf 4228243487) (lf 4228243487)) (node (lf 128108608413863) (lf 140750106181670) (lf 128108608413863) (lf 128108608413863)) (lf 3244369)) (node (node (lf 88255274414891845003001860) (lf 116559775957036) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012103) (lf 639588119208902668) (lf 15638012103) (lf 15638012103)) (node (lf 1144045712428351662) (lf 972886383780364358) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 102258473926661))) (node (node (node (lf 1368199) (lf 1035930177802911802) (lf 1368199) (lf 1368199)) (node (lf 130304812884133) (lf 954865383100809274) (lf 130304812884133) (lf 130304812884133)) (node (lf 1761367) (lf 855762000834707470) (lf 1761367) (lf 1761367)) (lf 1711436586065690716)) (node (node (lf 5436219409) (lf 783720896249823260) (lf 5436219409) (lf 5436219409)) (node (lf 101716973740197) (lf 124804099981326) (lf 101716973740197) (lf 101716973740197)) (node (lf 69825364418591) (lf 7674638250666331865110) (lf 69825364418591) (lf 69825364418591)) (lf 3522845)) (node (node (lf 12550660235) (lf 1144052852273938460) (lf 12550660235) (lf 12550660235)) (node (lf 466993) (lf 124806918553656) (lf 466993) (lf 466993)) (node (lf 15638241449) (lf 990895283926433840) (lf 15638241449) (lf 15638241449)) (lf 3375457)) (node (node (lf 88859811084653856798556166) (lf 8264952088618760306734) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129756332327052) (lf 846773496364531724) (lf 129756332327052) (lf 129756332327052)) (node (lf 2007267) (lf 891817186132803646) (lf 2007267) (lf 2007267)) (lf 783713205641134110))) (node (node (node (lf 1384593) (lf 116555749425157) (lf 1384593) (lf 1384593)) (node (lf 91277957943850287122137102) (lf 8412724220483030745172) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1108004270019068054) (lf 846759203250028564) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 115457101795695841518534718)) (node (node (lf 14161207443) (lf 1008905279020367900) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 1044959918052671508) (lf 1515577) (lf 1515577)) (node (lf 123709890961617) (lf 1153029266813255702) (lf 123709890961617) (lf 123709890961617)) (lf 3375405)) (node (node (lf 6375596047) (lf 102265185058846) (lf 6375596047) (lf 6375596047)) (node (lf 8412670170696942895236) (lf 1022435875822960708) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1859755) (lf 8560226095687728234544) (lf 1859755) (lf 1859755)) (lf 3457393)) (node (node (lf 3288670245) (lf 8486511175887282241582) (lf 3288670245) (lf 3288670245)) (node (lf 131405532684431) (lf 8117423153333391573004) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852433461) (lf 936857580453101638) (lf 7852433461) (lf 7852433461)) (lf 954857684640038917)))) (node (node (node (node (lf 1138821) (lf 1144009971790233646) (lf 1138821) (lf 1138821)) (node (lf 3959808043) (lf 139650460008506) (lf 3959808043) (lf 3959808043)) (node (lf 14430150867) (lf 7674521152677973508110) (lf 14430150867) (lf 14430150867)) (lf 16577781975)) (node (node (lf 11610988683) (lf 1035953267681312868) (lf 11610988683) (lf 11610988683)) (node (lf 1450033) (lf 1144040757645934694) (lf 1450033) (lf 1450033)) (node (lf 15101272217) (lf 7674674278363839266836) (lf 15101272217) (lf 15101272217)) (lf 3178761)) (node (node (lf 10256777031044749778950) (lf 113257214492700) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 139100906021045) (lf 1022438072698765348) (lf 139100906021045) (lf 139100906021045)) (node (lf 128108474179749) (lf 140750106165284) (lf 128108474179749) (lf 128108474179749)) (lf 3178821)) (node (node (lf 2617548835) (lf 8265105202209998159902) (lf 2617548835) (lf 2617548835)) (node (lf 5436416071) (lf 124809334472796) (lf 5436416071) (lf 5436416071)) (node (lf 8523735143) (lf 1044936275599802424) (lf 8523735143) (lf 8523735143)) (lf 3441023))) (node (node (node (lf 565253) (lf 1089648) (lf 565253) (lf 565253)) (node (lf 103915728511147) (lf 15301738596) (lf 103915728511147) (lf 103915728511147)) (node (lf 121510599237829) (lf 7674674275065304383502) (lf 121510599237829) (lf 121510599237829)) (lf 1153056760913526968)) (node (node (lf 7600842271574581174406) (lf 810734797835190300) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 97318323159184) (lf 1044959917515800588) (lf 97318323159184) (lf 97318323159184)) (node (lf 15101305045) (lf 1153030366190682132) (lf 15101305045) (lf 15101305045)) (lf 3178773)) (node (node (lf 5972893717) (lf 123152819290140) (lf 5972893717) (lf 5972893717)) (node (lf 69823216607263) (lf 1022425978875985968) (lf 69823216607263) (lf 69823216607263)) (node (lf 9076843046387410583718) (lf 140748629196838) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490133)) (node (node (lf 125905692565667) (lf 126455380754476) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564335817) (lf 846758103201513484) (lf 14564335817) (lf 14564335817)) (node (lf 13577312605488510795824) (lf 972891881338503248) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 117653515763717))) (node (node (node (lf 598041) (lf 1144016568860000314) (lf 598041) (lf 598041)) (node (lf 8707709976289488486564) (lf 9371954898024021098554) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232641372183) (lf 891790797853736974) (lf 52232641372183) (lf 52232641372183)) (lf 141304224653501)) (node (node (lf 11879456909) (lf 927836086473162780) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447589) (lf 1022407285298987028) (lf 103916265447589) (lf 103916265447589)) (node (lf 105785658228184424395685918) (lf 1153022669743390742) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3277089)) (node (node (lf 1532043) (lf 774706004842872862) (lf 1532043) (lf 1532043)) (node (lf 14161584323) (lf 124807724630084) (lf 14161584323) (lf 14161584323)) (node (lf 892971) (lf 7674701315354766327856) (lf 892971) (lf 892971)) (lf 3375461)) (node (node (lf 127005338443943) (lf 123156980039726) (lf 127005338443943) (lf 127005338443943)) (node (lf 52232238784587) (lf 792710506539778060) (lf 52232238784587) (lf 52232238784587)) (node (lf 2023635) (lf 8117540274411494113342) (lf 2023635) (lf 2023635)) (lf 963857190736281630))) (node (node (node (lf 1646761) (lf 1144030862041055237) (lf 1646761) (lf 1646761)) (node (lf 97318524477583) (lf 9371972926716181774420) (lf 97318524477583) (lf 97318524477583)) (node (lf 1777753) (lf 1153003977911222292) (lf 1777753) (lf 1777753)) (lf 140754603131118)) (node (node (lf 46732801187861) (lf 12482723868) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716906541208) (lf 1022418280549646358) (lf 101716906541208) (lf 101716906541208)) (node (lf 1153045214430691536) (lf 972859989193064470) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3359023)) (node (node (lf 10671546511) (lf 123155906297886) (lf 10671546511) (lf 10671546511)) (node (lf 98530627489893313900199942) (lf 140752723673156) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389533805) (lf 1153040263674527792) (lf 8389533805) (lf 8389533805)) (lf 3424627)) (node (node (lf 7046832169) (lf 9298194936729743179822) (lf 7046832169) (lf 7046832169)) (node (lf 130855844044942) (lf 1153035863212032012) (lf 130855844044942) (lf 130855844044942)) (node (lf 2007221) (lf 1153042464174211142) (lf 2007221) (lf 2007221)) (lf 1135001673023848492))))) (node (node (node (node (node (lf 155653) (lf 927837189676056622) (lf 155653) (lf 155653)) (node (lf 15637749927) (lf 9297996781644673400884) (lf 15637749927) (lf 15637749927)) (node (lf 62128917192777) (lf 140746884366348) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443547829) (lf 1153040265822011472) (lf 16443547829) (lf 16443547829))) (node (node (lf 1155211) (lf 1144031962157006934) (lf 1155211) (lf 1155211)) (node (lf 105015105904807) (lf 1008923971792142422) (lf 105015105904807) (lf 105015105904807)) (node (lf 12691792317210304249880) (lf 1153012774004375572) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 17249067261)) (node (node (lf 117110136283283) (lf 15435874332) (lf 117110136283283) (lf 117110136283283)) (node (lf 1414197357364863018) (lf 1022435872735952918) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 1153045214430691536) (lf 1153049058022850582) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3309881)) (node (node (lf 253981) (lf 139648580960286) (lf 253981) (lf 253981)) (node (lf 118211393151171) (lf 1044959921408114758) (lf 118211393151171) (lf 118211393151171)) (node (lf 16980484325) (lf 936852088934760504) (lf 16980484325) (lf 16980484325)) (lf 3219847))) (node (node (node (lf 1335431) (lf 12483338298) (lf 1335431) (lf 1335431)) (node (lf 11745452195) (lf 123159530176596) (lf 11745452195) (lf 11745452195)) (node (lf 1728707) (lf 1153003977508569102) (lf 1728707) (lf 1728707)) (lf 16577667257)) (node (node (lf 81604190059559036492267526) (lf 1144039658738401380) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 62125695672361) (lf 1022407284762116108) (lf 62125695672361) (lf 62125695672361)) (node (lf 68725987057749) (lf 936852086518841364) (lf 68725987057749) (lf 68725987057749)) (lf 3326217)) (node (node (lf 7895918115861830975622) (lf 1026937269984591900) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 138551150198956) (lf 124807187578918) (lf 138551150198956) (lf 138551150198956)) (node (lf 9003074083391570215076) (lf 846773498109362214) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162439)) (node (node (lf 12013854883) (lf 9371954882630858309662) (lf 12013854883) (lf 12013854883)) (node (lf 7047028805) (lf 140753059471464) (lf 7047028805) (lf 7047028805)) (node (lf 7449731119) (lf 104466221875262) (lf 7449731119) (lf 7449731119)) (lf 86870478536732))) (node (node (node (lf 1105927) (lf 17046741118) (lf 1105927) (lf 1105927)) (node (lf 103915728511141) (lf 16912449648) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510330671253) (lf 936852086116188174) (lf 121510330671253) (lf 121510330671253)) (lf 1024123)) (node (node (lf 3288473615) (lf 963857187447488540) (lf 3288473615) (lf 3288473615)) (node (lf 12148170899) (lf 1022408384407977998) (lf 12148170899) (lf 12148170899)) (node (lf 69825498701911) (lf 140747421237268) (lf 69825498701911) (lf 69825498701911)) (lf 3162391)) (node (node (lf 12416393367) (lf 1135032458745249820) (lf 12416393367) (lf 12416393367)) (node (lf 139650796044462) (lf 140752723509296) (lf 139650796044462) (lf 139650796044462)) (node (lf 62129454243913) (lf 828759094768107568) (lf 62129454243913) (lf 62129454243913)) (lf 3277145)) (node (node (lf 6641602578041397330052) (lf 8265096202707324796972) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15906611409) (lf 6493929530858903093260) (lf 15906611409) (lf 15906611409)) (node (lf 958515) (lf 990910677894529112) (lf 958515) (lf 958515)) (lf 125351036682247))) (node (node (node (lf 1384583) (lf 1026933973664432206) (lf 1384583) (lf 1384583)) (node (lf 1433647) (lf 8265105228598277226574) (lf 1433647) (lf 1433647)) (node (lf 135804250415303) (lf 1153040261392826382) (lf 135804250415303) (lf 135804250415303)) (lf 1153060609204125884)) (node (node (lf 1543675923) (lf 11677319196) (lf 1543675923) (lf 1543675923)) (node (lf 103915996881045) (lf 1022421578950361108) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510338137) (lf 990895282181603350) (lf 6510338137) (lf 6510338137)) (lf 3260709)) (node (node (lf 51129237020685) (lf 8412499010814847860766) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953868501719538221060) (lf 15235252318) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 614443) (lf 8560172052492199690288) (lf 614443) (lf 614443)) (lf 3457383)) (node (node (lf 1035923583082487942) (lf 139649654702126) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 52232104534031) (lf 855787292689154060) (lf 52232104534031) (lf 52232104534031)) (node (lf 1108019663920054450) (lf 8560181070686570725444) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1134993976576671774)))) (node (node (node (node (lf 548871) (lf 963865986829303854) (lf 548871) (lf 548871)) (node (lf 12416589993) (lf 9371954894725486215220) (lf 12416589993) (lf 12416589993)) (node (lf 15101206735) (lf 7010429358823966933006) (lf 15101206735) (lf 15101206735)) (node (lf 8523800663) (lf 1153049061915164752) (lf 8523800663) (lf 8523800663))) (node (node (lf 1400971) (lf 1035951068658057312) (lf 1400971) (lf 1400971)) (node (lf 131404458745999) (lf 1026943867859796064) (lf 131404458745999) (lf 131404458745999)) (node (lf 15101272279) (lf 7305703368091958116372) (lf 15101272279) (lf 15101272279)) (lf 141304291885280)) (node (node (lf 954862087049461892) (lf 927843783054671900) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685107379) (lf 140752723296278) (lf 12685107379) (lf 12685107379)) (node (lf 1892579) (lf 7674638258362913259556) (lf 1892579) (lf 1892579)) (lf 3473723)) (node (node (lf 794655) (lf 8265069173412979130398) (lf 794655) (lf 794655)) (node (lf 7896134315035445444742) (lf 124808529166416) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16980484269) (lf 140750106329144) (lf 16980484269) (lf 16980484269)) (lf 3441021))) (node (node (node (lf 1335443) (lf 14228168788) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 126458199326806) (lf 1417261) (lf 1417261)) (node (lf 51133264076821) (lf 846773496498749454) (lf 51133264076821) (lf 51133264076821)) (lf 16443580633)) (node (node (lf 113809185431691) (lf 138547525812336) (lf 113809185431691) (lf 113809185431691)) (node (lf 91882494582086001678942224) (lf 124807187365900) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1567305453124878364) (lf 1044938477575929876) (lf 1567305453124878364) (lf 1567305453124878364)) (lf 3260685)) (node (node (lf 1253401) (lf 1008923970718318620) (lf 1253401) (lf 1253401)) (node (lf 4228341807) (lf 1022435873809694758) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563297027211302) (lf 8560118003799113007142) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440975)) (node (node (lf 55528894341157) (lf 8264925065921484406828) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512069) (lf 7305550241306580729868) (lf 13490512069) (lf 13490512069)) (node (lf 17114718415) (lf 990899682778251332) (lf 17114718415) (lf 17114718415)) (lf 229381))) (node (node (node (lf 581639) (lf 963872583899070522) (lf 581639) (lf 581639)) (node (lf 130304812916909) (lf 9298086856935755857978) (lf 130304812916909) (lf 130304812916909)) (node (lf 9002984002601856041108) (lf 140750105985038) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 14020088513050675347548)) (node (node (lf 5435957261) (lf 86868935032860) (lf 5435957261) (lf 5435957261)) (node (lf 31339638464533) (lf 1022431474152505358) (lf 31339638464533) (lf 31339638464533)) (node (lf 69825498701855) (lf 1153012774138593302) (lf 69825498701855) (lf 69825498701855)) (lf 3293463)) (node (node (lf 14564139161) (lf 1144040757645852700) (lf 14564139161) (lf 14564139161)) (node (lf 4228325425) (lf 1022431476971077688) (lf 4228325425) (lf 4228325425)) (node (lf 15638257893) (lf 891816092124102704) (lf 15638257893) (lf 15638257893)) (lf 3244383)) (node (node (lf 1368103) (lf 9371981911925203976236) (lf 1368103) (lf 1368103)) (node (lf 15906611341) (lf 1153003977374351372) (lf 15906611341) (lf 15906611341)) (node (lf 679987) (lf 140752253845596) (lf 679987) (lf 679987)) (lf 9060614172))) (node (node (node (lf 1384581) (lf 1008922871206674439) (lf 1384581) (lf 1384581)) (node (lf 34637770711055) (lf 9372081009808703979598) (lf 34637770711055) (lf 34637770711055)) (node (lf 135804116066455) (lf 140747018584078) (lf 135804116066455) (lf 135804116066455)) (lf 14093884496544902529086)) (node (node (lf 14161191059) (lf 1035923578652311580) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 1022435872601735188) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510321745) (lf 8117423158830949711894) (lf 6510321745) (lf 6510321745)) (lf 3227943)) (node (node (lf 4228112407) (lf 8264952079822667284510) (lf 4228112407) (lf 4228112407)) (node (lf 14295834821) (lf 140752723623998) (lf 14295834821) (lf 14295834821)) (node (lf 1941675) (lf 1153030368069730352) (lf 1941675) (lf 1941675)) (lf 3285391)) (node (node (lf 3288670247) (lf 8412670156396781273134) (lf 3288670247) (lf 3288670247)) (node (lf 131405666967751) (lf 103363489021964) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389566517) (lf 140750642462788) (lf 8389566517) (lf 8389566517)) (lf 783720902222528556)))) (node (node (node (node (lf 286739) (lf 95666438012974) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 123157785346106) (lf 1400875) (lf 1400875)) (node (lf 15101206673) (lf 6789077437138304417806) (lf 15101206673) (lf 15101206673)) (node (lf 2023639) (lf 140752253075548) (lf 2023639) (lf 2023639))) (node (node (lf 9887652990688889487364) (lf 1144037459110920199) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959783715651726) (lf 9371981940512506298464) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564368585) (lf 1153018271562596372) (lf 14564368585) (lf 14564368585)) (lf 3514795)) (node (node (lf 10256524826167014998022) (lf 1144016568389681180) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12550824107) (lf 1022424878559035428) (lf 12550824107) (lf 12550824107)) (node (lf 107598678076773038304280644) (lf 936852087592583204) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408193)) (node (node (lf 794649) (lf 8412670147600688250910) (lf 794649) (lf 794649)) (node (lf 8486466157489704943750) (lf 124809066037336) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8523751535) (lf 1153030368606601272) (lf 8523751535) (lf 8523751535)) (lf 3359103))) (node (node (node (lf 106501) (lf 15436128358) (lf 106501) (lf 106501)) (node (lf 11068532859376786292748) (lf 15033303136) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 121510599237843) (lf 792711606051405838) (lf 121510599237843) (lf 121510599237843)) (lf 17248755897)) (node (node (lf 6420178585566483398790) (lf 1144052852877934716) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 797232803100295312) (lf 1022435872064864268) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1810645) (lf 8117423157731438084116) (lf 1810645) (lf 1810645)) (lf 3211535)) (node (node (lf 5972893719) (lf 1144031961552699420) (lf 5972893719) (lf 5972893719)) (node (lf 8523341871) (lf 1022418282294476848) (lf 8523341871) (lf 8523341871)) (node (lf 9076870068535266394310) (lf 8117423167627042734118) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3260753)) (node (node (lf 88255274414894044026257412) (lf 117659287601196) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14027399365) (lf 1152999579327774732) (lf 14027399365) (lf 14027399365)) (node (lf 62129454063665) (lf 990900782289879110) (lf 62129454063665) (lf 62129454063665)) (lf 102263507337244))) (node (node (node (lf 1630343) (lf 102263507779642) (lf 1630343) (lf 1630343)) (node (lf 130303739076749) (lf 9298113878533520130106) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232775721031) (lf 1153025967741452302) (lf 52232775721031) (lf 52232775721031)) (lf 14020088513050675347548)) (node (node (lf 9731956877) (lf 810742494416699420) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740181) (lf 1044959917650018318) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825364353055) (lf 792716004097916950) (lf 69825364353055) (lf 69825364353055)) (lf 3178785)) (node (node (lf 1302667) (lf 6420241643651337650206) (lf 1302667) (lf 1302667)) (node (lf 175926021652528) (lf 1044959920468590648) (lf 175926021652528) (lf 175926021652528)) (node (lf 1049465172316979368) (lf 103365904941104) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3408225)) (node (node (lf 10847144904496058220550) (lf 102266258800686) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 129757137731724) (lf 7305703363693911605260) (lf 129757137731724) (lf 129757137731724)) (node (lf 2007251) (lf 1153030369009254462) (lf 2007251) (lf 2007251)) (lf 10604290078))) (node (node (node (lf 1646737) (lf 116557158940756) (lf 1646737) (lf 1646737)) (node (lf 105015240155307) (lf 1008922872280514644) (lf 105015240155307) (lf 105015240155307)) (node (lf 9076770979996205891734) (lf 7969669061156398088212) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 141304358953199)) (node (node (lf 1466515) (lf 1026919677798285340) (lf 1466515) (lf 1466515)) (node (lf 1405154423310975000) (lf 140752723279892) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 141302345474265) (lf 891795195900248086) (lf 141302345474265) (lf 141302345474265)) (lf 3440941)) (node (node (lf 6375858207) (lf 113260301500446) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 1022438074846249028) (lf 1630279) (lf 1630279)) (node (lf 130857723248810) (lf 1153035865627951152) (lf 130857723248810) (lf 130857723248810)) (lf 3482023)) (node (node (lf 3825541157) (lf 1008901981559586862) (lf 3825541157) (lf 3825541157)) (node (lf 130855844044998) (lf 1153025967607234572) (lf 130855844044998) (lf 130855844044998)) (node (lf 2072821) (lf 1153035867104346182) (lf 2072821) (lf 2072821)) (lf 1008900883457245228)))) (node (node (node (node (lf 1204357) (lf 1144009971924451374) (lf 1204357) (lf 1204357)) (node (lf 11745468587) (lf 123159127523406) (lf 11745468587) (lf 11745468587)) (node (lf 1745107) (lf 7969669057857863204878) (lf 1745107) (lf 1745107)) (lf 17249001705)) (node (node (lf 11611021453) (lf 125353251962980) (lf 11611021453) (lf 11611021453)) (node (lf 3288719405) (lf 9372081023002843512934) (lf 3288719405) (lf 3288719405)) (node (lf 8265118743802991411352) (lf 7969822183543728963604) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3211529)) (node (node (lf 118207768879251) (lf 1135020364117164060) (lf 118207768879251) (lf 118207768879251)) (node (lf 139100906021037) (lf 1044959919126413348) (lf 139100906021037) (lf 139100906021037)) (node (lf 9003074085041039229124) (lf 1153030367264423972) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195205)) (node (node (lf 11208532131) (lf 8412724190796216795166) (lf 11208532131) (lf 11208532131)) (node (lf 5973286983) (lf 1044959922884509788) (lf 5973286983) (lf 5973286983)) (node (lf 7449927759) (lf 140749837156408) (lf 7449927759) (lf 7449927759)) (lf 3473791))) (node (node (node (lf 1155205) (lf 917511) (lf 1155205) (lf 1155205)) (node (lf 97318390292621) (lf 139653278580836) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510599237781) (lf 828740403070435342) (lf 121510599237781) (lf 121510599237781)) (lf 1153056760913395896)) (node (node (lf 7600842271574514024582) (lf 10603446300) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1466419) (lf 140752723214348) (lf 1466419) (lf 1466419)) (node (lf 139103322218709) (lf 1153035863748902932) (lf 139103322218709) (lf 139103322218709)) (lf 3195157)) (node (node (lf 466969) (lf 1135030259721961500) (lf 466969) (lf 466969)) (node (lf 140200551866543) (lf 1022431476434206768) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076870067985174806694) (lf 1153049059096592422) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424599)) (node (node (lf 125906229436579) (lf 11543642156) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638077641) (lf 7010429357724455305228) (lf 15638077641) (lf 15638077641)) (node (lf 13577312605488242360368) (lf 990906279848018000) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 123154228576284))) (node (node (node (lf 598057) (lf 1144016568994218042) (lf 598057) (lf 598057)) (node (lf 8707655931444491223180) (lf 9298185936127558189114) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103367511432038939215151174) (lf 1153030365788028942) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141304224522429)) (node (node (lf 14026940557) (lf 954857684640038940) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447573) (lf 1022408384810631188) (lf 103916265447573) (lf 103916265447573)) (node (lf 1843297) (lf 855787293360242710) (lf 1843297) (lf 1843297)) (lf 3326241)) (node (node (lf 102265185779850) (lf 95668115193886) (lf 102265185779850) (lf 102265185779850)) (node (lf 14161600707) (lf 124807858847814) (lf 14161600707) (lf 14161600707)) (node (lf 909411) (lf 8117423173124600873008) (lf 909411) (lf 909411)) (lf 3391845)) (node (node (lf 127005338427555) (lf 125356003328046) (lf 127005338427555) (lf 127005338427555)) (node (lf 52232238784583) (lf 1153018271025725452) (lf 52232238784583) (lf 52232238784583)) (node (lf 2023603) (lf 990896377935134782) (lf 2023603) (lf 2023603)) (lf 1008893186875850782))) (node (node (node (lf 7379454317793767374980) (lf 1144030862645379156) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 131403519221927) (lf 9371981933915436531796) (lf 131403519221927) (lf 131403519221927)) (node (lf 53332287348821) (lf 6493992585651732906004) (lf 53332287348821) (lf 53332287348821)) (lf 1153061708850118846)) (node (node (lf 83417800140907063963435012) (lf 13825064988) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1531963) (lf 124807187447830) (lf 1531963) (lf 1531963)) (node (lf 123709823844560) (lf 990874387702579222) (lf 123709823844560) (lf 123709823844560)) (lf 3457327)) (node (node (lf 12819095703) (lf 125354929586206) (lf 12819095703) (lf 12819095703)) (node (lf 98531217785703672605851654) (lf 1022431477910601798) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194605) (lf 990888681353740336) (lf 7584194605) (lf 7584194605)) (lf 3539315)) (node (node (lf 7046897705) (lf 123157382692916) (lf 7046897705) (lf 7046897705)) (node (lf 130855776862350) (lf 8117540246923703418892) (lf 130855776862350) (lf 130855776862350)) (node (lf 16980549861) (lf 140750776680518) (lf 16980549861) (lf 16980549861)) (lf 1144008872278605868))))) (node (node (node (node (node (lf 548869) (lf 954858784151683077) (lf 548869) (lf 548869)) (node (lf 11879653541) (lf 8265096207105371308084) (lf 11879653541) (lf 11879653541)) (node (lf 12396644407632502259728) (lf 1153049057351761932) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16443416757) (lf 990906273539784784) (lf 16443416757) (lf 16443416757))) (node (node (lf 11476770955) (lf 1026943869269082208) (lf 11476770955) (lf 11476770955)) (node (lf 105015105904783) (lf 9298167937122211463254) (lf 105015105904783) (lf 105015105904783)) (node (lf 123709622509781) (lf 6789194534027151147028) (lf 123709622509781) (lf 123709622509781)) (lf 141304359002337)) (node (node (lf 810731505810817156) (lf 917532) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1414197357163462698) (lf 1022438071759241238) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 827491) (lf 1153012775078117412) (lf 827491) (lf 827491)) (lf 3359035)) (node (node (lf 6509813789) (lf 7600896314765679738910) (lf 6509813789) (lf 6509813789)) (node (lf 127007486173379) (lf 140752723689542) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941733) (lf 972880885953790008) (lf 1941733) (lf 1941733)) (lf 3375485))) (node (node (node (lf 1204363) (lf 12483354682) (lf 1204363) (lf 1204363)) (node (lf 12550791339) (lf 14227996756) (lf 12550791339) (lf 12550791339)) (node (lf 1728659) (lf 846767998940528654) (lf 1728659) (lf 1728659)) (lf 17248985321)) (node (node (lf 81605370651179753903570950) (lf 1135033558861054054) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 7583703085) (lf 1022408384273760268) (lf 7583703085) (lf 7583703085)) (node (lf 53332555767837) (lf 972880883537870868) (lf 53332555767837) (lf 53332555767837)) (lf 3178765)) (node (node (lf 963853893275631750) (lf 1035944469373550620) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1135011022429913260) (lf 1022424878693253158) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 57731273252903) (lf 8117360117232259432486) (lf 57731273252903) (lf 57731273252903)) (lf 3227975)) (node (node (lf 12013887651) (lf 9371972897029367824414) (lf 12013887651) (lf 12013887651)) (node (lf 5973352521) (lf 5534662810227242549260) (lf 5973352521) (lf 5973352521)) (node (lf 17114718439) (lf 140750240579646) (lf 17114718439) (lf 17114718439)) (lf 95660598853637))) (node (node (node (lf 122887) (lf 17046757502) (lf 122887) (lf 122887)) (node (lf 97318390243469) (lf 17046683760) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406084) (lf 972880883135217678) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1040507)) (node (node (lf 5435957263) (lf 1008893184392282140) (lf 5435957263) (lf 5435957263)) (node (lf 12550824099) (lf 124807187382286) (lf 12550824099) (lf 12550824099)) (node (lf 53332690001951) (lf 1153049057888632852) (lf 53332690001951) (lf 53332690001951)) (lf 3211543)) (node (node (lf 14563877015) (lf 1144039658134208540) (lf 14563877015) (lf 14563877015)) (node (lf 139650796044446) (lf 124807187726392) (lf 139650796044446) (lf 139650796044446)) (node (lf 62129454243881) (lf 8560118009296671146032) (lf 62129454243881) (lf 62129454243881)) (lf 3342681)) (node (node (lf 8412490009117514285188) (lf 1008900882047959084) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14832771213) (lf 6789077436038792790028) (lf 14832771213) (lf 14832771213)) (node (lf 974947) (lf 118759873036376) (lf 974947) (lf 974947)) (lf 125353386082332))) (node (node (node (lf 1646727) (lf 1144027564110495822) (lf 1646727) (lf 1646727)) (node (lf 34637904994343) (lf 9371909873022863589454) (lf 34637904994343) (lf 34637904994343)) (node (lf 119311441649815) (lf 990869989656068110) (lf 119311441649815) (lf 119311441649815)) (lf 1139544861982818492)) (node (node (lf 10134659219) (lf 927837185984806940) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 1022424877485293588) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510338129) (lf 103364160110614) (lf 6510338129) (lf 6510338129)) (lf 3309861)) (node (node (lf 1279072873654419468) (lf 783713204097630238) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 11953940559313576148996) (lf 127558584074344) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 109412288176133264657432618) (lf 1153029268558086192) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3260777)) (node (node (lf 1035923583015338118) (lf 7822257252446690033710) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 52232104501263) (lf 936852085981970444) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007157) (lf 1153030369411907652) (lf 2007157) (lf 2007157)) (lf 1144001175697211422)))) (node (node (node (node (lf 155659) (lf 1008901982968873006) (lf 155659) (lf 155659)) (node (lf 15637815465) (lf 113262180548666) (lf 15637815465) (lf 15637815465)) (node (lf 14027448465) (lf 666610816484802574) (lf 14027448465) (lf 14027448465)) (node (lf 7986798679) (lf 990910671586295896) (lf 7986798679) (lf 7986798679))) (node (node (lf 1155085) (lf 123152819290119) (lf 1155085) (lf 1155085)) (node (lf 7010555477762724118670) (lf 9298185957018279116896) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14564384969) (lf 7674638249566820237332) (lf 14564384969) (lf 14564384969)) (lf 3416479)) (node (node (lf 954862087250813060) (lf 954865381221548060) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12685107371) (lf 1022408385884373028) (lf 12685107371) (lf 12685107371)) (node (lf 1859779) (lf 7969786163542802956324) (lf 1859779) (lf 1859779)) (lf 3522875)) (node (node (lf 237593) (lf 9298086841542593069086) (lf 237593) (lf 237593)) (node (lf 8486430125394151096454) (lf 1044959922079203408) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941677) (lf 7674701319752812838968) (lf 1941677) (lf 1941677)) (lf 3473789))) (node (node (node (lf 1597587) (lf 14362386518) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 14362214486) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 7010555459613533536270) (lf 48933972254741) (lf 48933972254741)) (lf 16443449529)) (node (node (lf 113810124972175) (lf 139646903238768) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318524526761) (lf 1022424876948422668) (lf 97318524526761) (lf 97318524526761)) (node (lf 15101305045) (lf 140750106034196) (lf 15101305045) (lf 15101305045)) (lf 3293453)) (node (node (lf 1677910037) (lf 1035945568885194780) (lf 1677910037) (lf 1677910037)) (node (lf 4228341791) (lf 1022438072832983078) (lf 4228341791) (lf 4228341791)) (node (lf 131407277777095) (lf 1153022670817132582) (lf 131407277777095) (lf 131407277777095)) (lf 3457359)) (node (node (lf 88253503491431971867082756) (lf 102266124582956) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027399367) (lf 7674485122781442850828) (lf 14027399367) (lf 14027399367)) (node (lf 17114718383) (lf 140750643232836) (lf 17114718383) (lf 17114718383)) (lf 1089564))) (node (node (node (lf 1171591) (lf 1008908580038639674) (lf 1171591) (lf 1171591)) (node (lf 130304007577741) (lf 8265096210403906191418) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002017000365523092) (lf 7674701296663068655630) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1711436586065756268)) (node (node (lf 401425) (lf 1134993975837704220) (lf 401425) (lf 401425)) (node (lf 11363716797751741530132) (lf 1022435872199081998) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 69825364418639) (lf 846773497035620374) (lf 69825364418639) (lf 69825364418639)) (lf 3326231)) (node (node (lf 12550660243) (lf 138546787516444) (lf 12550660243) (lf 12550660243)) (node (lf 516153) (lf 1022435875017654328) (lf 516153) (lf 516153)) (node (lf 15638257833) (lf 936852088397889584) (lf 15638257833) (lf 15638257833)) (lf 3277151)) (node (node (lf 56628003282983) (lf 98967723868206) (lf 56628003282983) (lf 56628003282983)) (node (lf 129757137731780) (lf 6493992581253686394892) (lf 129757137731780) (lf 129757137731780)) (node (lf 111830139851395718072385586) (lf 17181409374) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 138547525812252))) (node (node (node (lf 1646725) (lf 1026937269984591877) (lf 1646725) (lf 1646725)) (node (lf 91277957943850287122169894) (lf 8265105231896812109908) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1108004270019068102) (lf 1153049057485979662) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 14093884496544902398014)) (node (node (lf 1237139) (lf 12080021532) (lf 1237139) (lf 1237139)) (node (lf 9002857884217955877012) (lf 1022438071625023508) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288977) (lf 855766398881218582) (lf 6510288977) (lf 6510288977)) (lf 3260711)) (node (node (lf 6375596055) (lf 8412526032412612132894) (lf 6375596055) (lf 6375596055)) (node (lf 15369576645) (lf 1022425980218163268) (lf 15369576645) (lf 15369576645)) (node (lf 1958115) (lf 7969930285327948841008) (lf 1958115) (lf 1958115)) (lf 3375473)) (node (node (lf 3825541159) (lf 9371900848231422787630) (lf 3825541159) (lf 3825541159)) (node (lf 114912858267791) (lf 1044938477039058956) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852564565) (lf 1153049061109858372) (lf 7852564565) (lf 7852564565)) (lf 11543814188)))) (node (node (node (node (lf 548883) (lf 95666572230702) (lf 548883) (lf 548883)) (node (lf 3154485291) (lf 126456320278586) (lf 3154485291) (lf 3154485291)) (node (lf 1008921229322158224) (lf 846759202847375374) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17114783975) (lf 1153049062720471132) (lf 17114783975) (lf 17114783975))) (node (node (lf 9887652997286160605188) (lf 1144037459715145824) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 8781505959783715618958) (lf 1144037459111051360) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564368537) (lf 846777894947979284) (lf 14564368537) (lf 14564368537)) (lf 3547567)) (node (node (lf 84023517438318590189256710) (lf 954876376337989660) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 855787295844221098) (lf 1022425978070679588) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 107598678076773038304280612) (lf 972880884611612708) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522881)) (node (node (lf 794641) (lf 8486457123895660675102) (lf 794641) (lf 794641)) (node (lf 1646665) (lf 1044959922616074328) (lf 1646665) (lf 1646665)) (node (lf 7584211023) (lf 936849883871707192) (lf 7584211023) (lf 7584211023)) (lf 3383707))) (node (node (node (lf 172037) (lf 15436144742) (lf 172037) (lf 172037)) (node (lf 11068532859376786243596) (lf 138553498501216) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 119311307530437) (lf 1153018271159943182) (lf 119311307530437) (lf 119311307530437)) (lf 15638143161)) (node (node (lf 7600770206283894702214) (lf 774706000279355420) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318457409680) (lf 1022438071088152588) (lf 97318457409680) (lf 97318457409680)) (node (lf 16980353237) (lf 1153025968144105492) (lf 16980353237) (lf 16980353237)) (lf 3244303)) (node (node (lf 204821) (lf 1026943867054456860) (lf 204821) (lf 204821)) (node (lf 8523341855) (lf 124807187660848) (lf 8523341855) (lf 8523341855)) (node (lf 9076870068535266394278) (lf 1153025969352065062) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342673)) (node (node (lf 88255274414894044227608580) (lf 123156845821996) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14564270277) (lf 6051198665889813790732) (lf 14564270277) (lf 14564270277)) (node (lf 13577312605488510992464) (lf 108864268386374) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 113254932381701))) (node (node (node (lf 335889) (lf 102263641997370) (lf 335889) (lf 335889)) (node (lf 130304812884109) (lf 963872582355566650) (lf 130304812884109) (lf 130304812884109)) (node (lf 52232775720983) (lf 1153029266276384782) (lf 52232775720983) (lf 52232775720983)) (lf 1711436585663037532)) (node (node (lf 11879456911) (lf 11543085084) (lf 11879456911) (lf 11879456911)) (node (lf 103915996995749) (lf 140752723230734) (lf 103915996995749) (lf 103915996995749)) (node (lf 12913153249393488019486) (lf 1153018271696814102) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3211553)) (node (node (lf 1532063) (lf 94568603549726) (lf 1532063) (lf 1532063)) (node (lf 4765294659) (lf 140752723574840) (lf 4765294659) (lf 4765294659)) (node (lf 909421) (lf 1044938479454978096) (lf 909421) (lf 909421)) (lf 3490145)) (node (node (lf 10847144907794660253702) (lf 116559910174766) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 129757137633420) (lf 7674638245168773726220) (lf 129757137633420) (lf 129757137633420)) (node (lf 2007219) (lf 936853182406590526) (lf 2007219) (lf 2007219)) (lf 927828393717252126))) (node (node (node (lf 1384601) (lf 116557293158484) (lf 1384601) (lf 1384601)) (node (lf 97318524510351) (lf 9298167936022699835476) (lf 97318524510351) (lf 97318524510351)) (node (lf 1108004270018969750) (lf 8117243013746342936596) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 141304358953151)) (node (node (lf 1728659) (lf 1035926877187244060) (lf 1728659) (lf 1728659)) (node (lf 12416622761) (lf 1022408384944848918) (lf 12416622761) (lf 12416622761)) (node (lf 141302345474257) (lf 936831192174034966) (lf 141302345474257) (lf 141302345474257)) (lf 3457325)) (node (node (lf 52228882882575) (lf 116558836432926) (lf 52228882882575) (lf 52228882882575)) (node (lf 56630687899719) (lf 124807723860036) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941613) (lf 8117540266714912718896) (lf 1941613) (lf 1941613)) (lf 3359091)) (node (node (lf 7046766629) (lf 9298167915131978907694) (lf 7046766629) (lf 7046766629)) (node (lf 114363102445710) (lf 1153029266142167052) (lf 114363102445710) (lf 114363102445710)) (node (lf 2007269) (lf 972886377472131142) (lf 2007269) (lf 2007269)) (lf 1026915281966759980)))) (node (node (node (node (lf 1335429) (lf 12080685108) (lf 1335429) (lf 1335429)) (node (lf 11611234467) (lf 13825343566) (lf 11611234467) (lf 11611234467)) (node (lf 1761491) (lf 8117243010447808053262) (lf 1761491) (lf 1761491)) (lf 17249001689)) (node (node (lf 774698310208405636) (lf 1135032459349426276) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62125695688749) (lf 1022395190134030348) (lf 62125695688749) (lf 62125695688749)) (node (lf 1810643) (lf 1153022669609173012) (lf 1810643) (lf 1810643)) (lf 3227913)) (node (node (lf 118208171548823) (lf 1144027563506122780) (lf 118208171548823) (lf 118208171548823)) (node (lf 139100905971885) (lf 140752723410980) (lf 139100905971885) (lf 139100905971885)) (node (lf 9003074085041039229092) (lf 1153035864822644772) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227973)) (node (node (lf 11476967587) (lf 8486511167091189219358) (lf 11476967587) (lf 11476967587)) (node (lf 7047028807) (lf 140752723869788) (lf 7047028807) (lf 7047028807)) (node (lf 7449927727) (lf 1153049060304551992) (lf 7449927727) (lf 7449927727)) (lf 3506559))) (node (node (node (lf 1220741) (lf 1106032) (lf 1220741) (lf 1220741)) (node (lf 103915460059301) (lf 15435956326) (lf 103915460059301) (lf 103915460059301)) (node (lf 134704738771141) (lf 1153022669206519822) (lf 134704738771141) (lf 134704738771141)) (lf 1108019664322756792)) (node (node (lf 1187857) (lf 837756396002066460) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 1022398488803180558) (lf 3959857203) (lf 3959857203)) (node (lf 16980386013) (lf 8117540251321749930004) (lf 16980386013) (lf 16980386013)) (lf 3227925)) (node (node (lf 729113) (lf 1144037459110920220) (lf 729113) (lf 729113)) (node (lf 140200551866527) (lf 1022435874480783408) (lf 140200551866527) (lf 140200551866527)) (node (lf 1908841) (lf 846777896827027504) (lf 1908841) (lf 1908841)) (lf 3178841)) (node (node (lf 99517413531813) (lf 138550008840236) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638143177) (lf 7231790286609372577804) (lf 15638143177) (lf 15638143177)) (node (lf 13577312604388730732592) (lf 114361826525264) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 123151744991239))) (node (node (node (lf 79791760605869320014184452) (lf 954876376337989637) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709976289488486540) (lf 1135009369001164858) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103367511432038389123694614) (lf 8117504219226196017166) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 139104664395965)) (node (node (lf 14027202705) (lf 963864884028997660) (lf 14027202705) (lf 14027202705)) (node (lf 101716973625493) (lf 1022413882368851988) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332690051161) (lf 891816090379272214) (lf 53332690051161) (lf 53332690051161)) (lf 3178789)) (node (node (lf 1946329101) (lf 7600842271570151194654) (lf 1946329101) (lf 1946329101)) (node (lf 1017928977795809475) (lf 124808529936464) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 909387) (lf 855780692532379696) (lf 909387) (lf 909387)) (lf 3424613)) (node (node (lf 783718705347707014) (lf 126455514972206) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535523106831) (lf 846777894411108364) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859795) (lf 8560280146579838173246) (lf 1859795) (lf 1859795)) (lf 1008893187010068510))) (node (node (node (lf 1138699) (lf 1008923973335646294) (lf 1138699) (lf 1138699)) (node (lf 105015240155279) (lf 1144030862041284692) (lf 105015240155279) (lf 105015240155279)) (node (lf 103971162662587912732344344) (lf 7231862348601457147924) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 140754603131070)) (node (node (lf 83418980732527781374738436) (lf 14227767324) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638576115755) (lf 1022424877619511318) (lf 34638576115755) (lf 34638576115755)) (node (lf 140752589652184) (lf 1153042460952985622) (lf 140752589652184) (lf 140752589652184)) (lf 3309873)) (node (node (lf 12819095695) (lf 126454441230366) (lf 12819095695) (lf 12819095695)) (node (lf 98531217821732469624815622) (lf 1022435875957178438) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389501029) (lf 1153042462697816112) (lf 8389501029) (lf 8389501029)) (lf 3252619)) (node (node (lf 11342766245) (lf 12080513076) (lf 11342766245) (lf 11342766245)) (node (lf 1712209) (lf 1153040261258608652) (lf 1712209) (lf 1712209)) (node (lf 16980549845) (lf 1153049061244076102) (lf 16980549845) (lf 16980549845)) (lf 11677319173))))) (node (node (node (node (node (lf 90119) (lf 954858787440328750) (lf 90119) (lf 90119)) (node (lf 12416524453) (lf 9371900851529957670964) (lf 12416524453) (lf 12416524453)) (node (lf 101553901350691461298454544) (lf 5534689832924518449166) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023543) (lf 1153042464845299792) (lf 2023543) (lf 2023543))) (node (node (lf 1171595) (lf 1026943867054456839) (lf 1171595) (lf 1171595)) (node (lf 105015105872015) (lf 9298194958719975735382) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564384981) (lf 846773496901402644) (lf 14564384981) (lf 14564384981)) (lf 17249067233)) (node (node (lf 954846693886673028) (lf 16912449564) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104751532957909034) (lf 124804636852246) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 843875) (lf 846773497975144484) (lf 843875) (lf 843875)) (lf 3391803)) (node (node (lf 253977) (lf 8264979101420431556638) (lf 253977) (lf 253977)) (node (lf 127008023044291) (lf 1022435876628267088) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906676909) (lf 103366441812024) (lf 15906676909) (lf 15906676909)) (lf 3391869))) (node (node (node (lf 1335435) (lf 13825515598) (lf 1335435) (lf 1335435)) (node (lf 12550758563) (lf 139652204838996) (lf 12550758563) (lf 12550758563)) (node (lf 1744981) (lf 8117315068041846112270) (lf 1744981) (lf 1744981)) (lf 17248985305)) (node (node (lf 81605370723237347941498886) (lf 1144040758250029158) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7583703081) (lf 1022413881831981068) (lf 7583703081) (lf 7583703081)) (node (lf 68725987057693) (lf 990895282047385620) (lf 68725987057693) (lf 68725987057693)) (lf 3195149)) (node (node (lf 963857191877664902) (lf 116555749425180) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 138551150149804) (lf 1022425978204897318) (lf 138551150149804) (lf 138551150149804)) (node (lf 108203214782563847118798918) (lf 8560081975002093977638) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260743)) (node (node (lf 8338730055520019054755) (lf 9371981904228622581790) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047094345) (lf 6493893502061884063756) (lf 7047094345) (lf 7047094345)) (node (lf 16040911055) (lf 936856487249707076) (lf 16040911055) (lf 16040911055)) (lf 95666437472284))) (node (node (node (lf 188423) (lf 954865381221548037) (lf 188423) (lf 188423)) (node (lf 130304007577765) (lf 139654889193596) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117540287063797563540) (lf 990895281644732430) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1007675)) (node (node (lf 139277) (lf 1026907583170199580) (lf 139277) (lf 139277)) (node (lf 837768498751226002) (lf 1022424877082640398) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 69825498701903) (lf 1153011674626949142) (lf 69825498701903) (lf 69825498701903)) (lf 3227927)) (node (node (lf 12416393365) (lf 126451354222620) (lf 12416393365) (lf 12416393365)) (node (lf 1144019321196232862) (lf 1022424879901212728) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 62129454227529) (lf 1153022671488221232) (lf 62129454227529) (lf 62129454227529)) (lf 3195229)) (node (node (lf 8412526037914533249156) (lf 9371954890327439704108) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15906513037) (lf 846759202713157644) (lf 15906513037) (lf 15906513037)) (node (lf 974899) (lf 140751985410136) (lf 974899) (lf 974899)) (lf 126452897726492))) (node (node (node (lf 1187973) (lf 963886874261880837) (lf 1187973) (lf 1187973)) (node (lf 26941189316623) (lf 1035941171509903438) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804250415255) (lf 1153042460416114702) (lf 135804250415255) (lf 135804250415255)) (lf 2089087)) (node (node (lf 1220755) (lf 954858784151683100) (lf 1220755) (lf 1220755)) (node (lf 9002857885867424759972) (lf 1022425976996937748) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332555800657) (lf 140750106050582) (lf 53332555800657) (lf 53332555800657)) (lf 3162407)) (node (node (lf 1302559) (lf 98966650126366) (lf 1302559) (lf 1302559)) (node (lf 11953940565910847266820) (lf 17181728956) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1958125) (lf 7674737344151785357360) (lf 1958125) (lf 1958125)) (lf 3359083)) (node (node (lf 1384489) (lf 8264979110216524578862) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465414) (lf 972880883000999948) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389566565) (lf 8560226106682844512324) (lf 8389566565) (lf 8389566565)) (lf 1144001175831429150)))) (node (node (node (node (lf 286731) (lf 1026916381478387758) (lf 286731) (lf 286731)) (node (lf 15637881001) (lf 116560715481146) (lf 15637881001) (lf 15637881001)) (node (lf 123709085573321) (lf 6124994650483552600078) (lf 123709085573321) (lf 123709085573321)) (node (lf 2089207) (lf 1153042465382170712) (lf 2089207) (lf 2089207))) (node (node (lf 80999653353768227677749252) (lf 123154362925152) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959783715651750) (lf 9371972933313251541088) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564384921) (lf 8117360107336654782484) (lf 14564384921) (lf 14564384921)) (lf 3449251)) (node (node (lf 1237015) (lf 1008908577555300380) (lf 1237015) (lf 1237015)) (node (lf 12819325107) (lf 1022413883442593828) (lf 12819325107) (lf 12819325107)) (node (lf 1859747) (lf 8117360116132747804708) (lf 1859747) (lf 1859747)) (lf 3350935)) (node (node (lf 6509797401) (lf 7896161313535881281566) (lf 6509797401) (lf 6509797401)) (node (lf 8486466154191170060422) (lf 140752723771472) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 8117423177522647384120) (lf 1957999) (lf 1957999)) (lf 3506557))) (node (node (node (lf 1597603) (lf 15301910628) (lf 1597603) (lf 1597603)) (node (lf 11068262641749675245580) (lf 138552827412566) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 51132995510293) (lf 7674638246268285353998) (lf 51132995510293) (lf 51132995510293)) (lf 17248887001)) (node (node (lf 113810124955787) (lf 139647037456496) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318524526737) (lf 1022425976460066828) (lf 97318524526737) (lf 97318524526737)) (node (lf 1843421) (lf 7305766418486741418004) (lf 1843421) (lf 1843421)) (lf 3326221)) (node (node (lf 204823) (lf 117655261069340) (lf 204823) (lf 204823)) (node (lf 8523341883) (lf 1044959919260631078) (lf 8523341883) (lf 8523341883)) (node (lf 131407277777063) (lf 855787294433984550) (lf 131407277777063) (lf 131407277777063)) (lf 3211601)) (node (node (lf 88255274378863047984037892) (lf 113261241024556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564270279) (lf 7969633027961332547596) (lf 14564270279) (lf 14564270279)) (node (lf 16040714415) (lf 936857586761334854) (lf 16040714415) (lf 16040714415)) (lf 1105948))) (node (node (node (lf 1237127) (lf 1026922978548154426) (lf 1237127) (lf 1237127)) (node (lf 103915460010125) (lf 8412670162993851039802) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002018649834291348) (lf 8117423154432903200782) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1711436586065756252)) (node (node (lf 663569) (lf 1144001175226662940) (lf 663569) (lf 663569)) (node (lf 103916265447603) (lf 1022438071222370318) (lf 103916265447603) (lf 103916265447603)) (node (lf 52232641437727) (lf 7010555464011580047382) (lf 52232641437727) (lf 52232641437727)) (lf 3490077)) (node (node (lf 1302675) (lf 139646433361948) (lf 1302675) (lf 1302675)) (node (lf 516145) (lf 1022438074040942648) (lf 516145) (lf 516145)) (node (lf 15638241481) (lf 972880885416919088) (lf 15638241481) (lf 15638241481)) (lf 3318163)) (node (node (lf 10846892702916925472774) (lf 7822230230848925761582) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 120960239304844) (lf 6789194529629104635916) (lf 120960239304844) (lf 120960239304844)) (node (lf 2023669) (lf 140753059151976) (lf 2023669) (lf 2023669)) (lf 139646432673797))) (node (node (node (lf 1253521) (lf 1026937272199315540) (lf 1253521) (lf 1253521)) (node (lf 91277957943850287122169870) (lf 963886876006727764) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 972895731106496662) (lf 6789077440436839301140) (lf 972895731106496662) (lf 972895731106496662)) (lf 14093884496544365527102)) (node (node (lf 12013723795) (lf 954862082686615580) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 124804502634516) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12986944728738600517712) (lf 1153025968278323222) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309863)) (node (node (lf 4228112399) (lf 9371756724247253647390) (lf 4228112399) (lf 4228112399)) (node (lf 15369674949) (lf 1022431477776384068) (lf 15369674949) (lf 15369674949)) (node (lf 1958059) (lf 936845485825196080) (lf 1958059) (lf 1958059)) (lf 3408241)) (node (node (lf 7046766631) (lf 8412724199592309817390) (lf 7046766631) (lf 7046766631)) (node (lf 131405666967695) (lf 140750105968652) (lf 131405666967695) (lf 131405666967695)) (node (lf 7852564533) (lf 8117504250012521594950) (lf 7852564533) (lf 7852564533)) (lf 927836090164428844)))) (node (node (node (node (lf 548899) (lf 1135002772535476270) (lf 548899) (lf 548899)) (node (lf 3959791659) (lf 12483166266) (lf 3959791659) (lf 3959791659)) (node (lf 5839167571) (lf 7010438366023221690382) (lf 5839167571) (lf 5839167571)) (node (lf 17114783959) (lf 140753058463838) (lf 17114783959) (lf 17114783959))) (node (node (lf 9731940491) (lf 1035953267547095140) (lf 9731940491) (lf 9731940491)) (node (lf 8781505959233624260750) (lf 9372081019704308629600) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101272265) (lf 7010591491709087449108) (lf 15101272265) (lf 15101272265)) (lf 3383707)) (node (node (lf 10256777027746147745798) (lf 1035941170838618140) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916399665325) (lf 1022435873675477028) (lf 103916399665325) (lf 103916399665325)) (node (lf 107598678076771388835266596) (lf 103365099634724) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3547567)) (node (node (lf 10625756948515482959888) (lf 9371900839435329765406) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 4899528773) (lf 140752723837016) (lf 4899528773) (lf 4899528773)) (node (lf 7584210991) (lf 1153035866164822072) (lf 7584210991) (lf 7584210991)) (lf 3408255))) (node (node (node (lf 303109) (lf 917509) (lf 303109) (lf 303109)) (node (lf 97318390292645) (lf 139653010145376) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530389) (lf 846777894545326094) (lf 119311307530389) (lf 119311307530389)) (lf 1153056760913527000)) (node (node (lf 7600842263877932630150) (lf 783713199668314140) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318457376912) (lf 124803965763596) (lf 97318457376912) (lf 97318457376912)) (node (lf 2072797) (lf 1153029266679037972) (lf 2072797) (lf 2072797)) (lf 3260687)) (node (node (lf 3825410069) (lf 1035951066443415580) (lf 3825410069) (lf 3825410069)) (node (lf 69823216705583) (lf 1022424879364341808) (lf 69823216705583) (lf 69823216705583)) (node (lf 8781695141208057757862) (lf 1153035864956862502) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424597)) (node (node (lf 99517413499043) (lf 125355869110316) (lf 99517413499043) (lf 99517413499043)) (node (lf 15638012101) (lf 6493920523659648335884) (lf 15638012101) (lf 15638012101)) (node (lf 13577312605488510992432) (lf 140750777450566) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 116553869918213))) (node (node (node (lf 598033) (lf 1135009369739460666) (lf 598033) (lf 598033)) (node (lf 6936768500368374268044) (lf 9298167921729048674362) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48934106488855) (lf 8117459183229922230286) (lf 48934106488855) (lf 48934106488855)) (lf 141304224653533)) (node (node (lf 14026940559) (lf 837764092583575580) (lf 14026940559) (lf 14026940559)) (node (lf 99517816152213) (lf 1022399588717477908) (lf 99517816152213) (lf 99517816152213)) (node (lf 12913288357932668993566) (lf 828744801116946454) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 3244321)) (node (node (lf 1532051) (lf 8264916051025648255006) (lf 1532051) (lf 1532051)) (node (lf 13356277955) (lf 124807321976894) (lf 13356277955) (lf 13356277955)) (node (lf 893027) (lf 140750106263600) (lf 893027) (lf 893027)) (lf 3514795)) (node (node (lf 127004935774371) (lf 117659421818926) (lf 127004935774371) (lf 127004935774371)) (node (lf 1695823) (lf 8117360102938608271372) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 1153035866567475262) (lf 2023651) (lf 2023651)) (lf 954849991481524254))) (node (node (node (lf 1646745) (lf 1135023663390621780) (lf 1646745) (lf 1646745)) (node (lf 105015240155303) (lf 9371954912317672259668) (lf 105015240155303) (lf 105015240155303)) (node (lf 1108003719927611542) (lf 675621314274443284) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141304358887615)) (node (node (lf 1220629) (lf 98963563118620) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 1022413882503069718) (lf 12416622745) (lf 12416622745)) (node (lf 141302345441489) (lf 1153035863883120662) (lf 141302345441489) (lf 141302345441489)) (lf 3522861)) (node (node (lf 52231030431767) (lf 117658348077086) (lf 52231030431767) (lf 52231030431767)) (node (lf 56630687948871) (lf 1044959921273897028) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584194661) (lf 972874282844225584) (lf 7584194661) (lf 7584194661)) (lf 3391859)) (node (node (lf 3825606697) (lf 9371954891426951331886) (lf 3825606697) (lf 3825606697)) (node (lf 1071971074416623758) (lf 1153030365653811212) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2007253) (lf 990900775981645894) (lf 2007253) (lf 2007253)) (lf 94566926385196)))) (node (node (node (node (lf 1138823) (lf 12080701492) (lf 1138823) (lf 1138823)) (node (lf 12550774955) (lf 138552290541646) (lf 12550774955) (lf 12550774955)) (node (lf 14430134467) (lf 675618015739559950) (lf 14430134467) (lf 14430134467)) (lf 17249001657)) (node (node (lf 1171471) (lf 1135032459483644004) (lf 1171471) (lf 1171471)) (node (lf 62125695688745) (lf 1022398488668962828) (lf 62125695688745) (lf 62125695688745)) (node (lf 1802450) (lf 855787293226024980) (lf 1802450) (lf 1802450)) (lf 3260681)) (node (node (lf 118208171532435) (lf 963886874261880860) (lf 118208171532435) (lf 118208171532435)) (node (lf 103916332548268) (lf 1022413883576811558) (lf 103916332548268) (lf 103916332548268)) (node (lf 8707908163813707907236) (lf 1153049058962374692) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3293509)) (node (node (lf 12013838499) (lf 1008893185466564638) (lf 12013838499) (lf 12013838499)) (node (lf 5436416069) (lf 127558583386206) (lf 5436416069) (lf 5436416069)) (node (lf 8523735119) (lf 936853188714823742) (lf 8523735119) (lf 8523735119)) (lf 3539327))) (node (node (node (lf 1351813) (lf 16912449541) (lf 1351813) (lf 1351813)) (node (lf 95119232770189) (lf 138553901154406) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307415701) (lf 855787292823371790) (lf 119311307415701) (lf 119311307415701)) (lf 1153056760108089528)) (node (node (lf 1140973581) (lf 927828389891653660) (lf 1140973581) (lf 1140973581)) (node (lf 12550840499) (lf 1022399588314824718) (lf 12550840499) (lf 12550840499)) (node (lf 16980353237) (lf 990873288190951444) (lf 16980353237) (lf 16980353237)) (lf 3277077)) (node (node (lf 5973155865) (lf 1035953265466703900) (lf 5973155865) (lf 5973155865)) (node (lf 140200551768223) (lf 1022438073504071728) (lf 140200551768223) (lf 140200551768223)) (node (lf 62129454243941) (lf 7674674293757002055728) (lf 62129454243941) (lf 62129454243941)) (lf 3211609)) (node (node (lf 125905692598437) (lf 139649520484396) (lf 125905692598437) (lf 125905692598437)) (node (lf 14832771269) (lf 666609716973174796) (lf 14832771269) (lf 14832771269)) (node (lf 974965) (lf 1044949475376562256) (lf 974965) (lf 974965)) (lf 123154362794012))) (node (node (node (lf 1187975) (lf 963883579015348302) (lf 1187975) (lf 1187975)) (node (lf 8707709974640019669132) (lf 9372080998813587701818) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311441748167) (lf 1153035863346249742) (lf 119311441748167) (lf 119311441748167)) (lf 1153060609204256988)) (node (node (lf 936845489248256140) (lf 94565516541980) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 134702591025317) (lf 1022418280415428628) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510338141) (lf 936852086653059094) (lf 6510338141) (lf 6510338141)) (lf 3195173)) (node (node (lf 6241361941) (lf 7822203200455068467230) (lf 6241361941) (lf 6241361941)) (node (lf 1613893) (lf 124809066807384) (lf 1613893) (lf 1613893)) (node (lf 909355) (lf 1153025970023153712) (lf 909355) (lf 909355)) (lf 3457381)) (node (node (lf 8486285992611741450374) (lf 11677859886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 52232238784527) (lf 7674674273965792755724) (lf 52232238784527) (lf 52232238784527)) (node (lf 1859763) (lf 140750239809598) (lf 1859763) (lf 1859763)) (lf 1026907585385365534))) (node (node (node (lf 1006739467) (lf 117656804786262) (lf 1006739467) (lf 1006739467)) (node (lf 131404458762415) (lf 9372081013107238862932) (lf 131404458762415) (lf 131404458762415)) (node (lf 12691760790363645214744) (lf 8117306064141126238228) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 140754603065534)) (node (node (lf 83418980840614172431630340) (lf 14362001436) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11585104751532957909034) (lf 1022425977131155478) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140752589652176) (lf 1044917583902130198) (lf 140752589652176) (lf 140752589652176)) (lf 3424565)) (node (node (lf 105014031999119) (lf 10604118046) (lf 105014031999119) (lf 105014031999119)) (node (lf 98531217821735768226848774) (lf 1022438074980466758) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315693613) (lf 140749300285488) (lf 7315693613) (lf 7315693613)) (lf 3449251)) (node (node (lf 11879653543) (lf 139650057355316) (lf 11879653543) (lf 11879653543)) (node (lf 62128917192783) (lf 990868890144440332) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980549813) (lf 8117540284307098763344) (lf 16980549813) (lf 16980549813)) (lf 11678031918))))))
set_option maxRecDepth 524288 in
private def p26215 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d561cc8f2a811302cc04485729a7734ec2d98d369ea70e3c286835b0bc53d4620f842100613c6e09c80391e353d3e6c583511aad14a62cc85289e9b17442eb86368aff17d4284851d0c72081c65742318afe06ac1184f2f8b3a18243384d9b86a2366a543c6090c162a1a78ecc5304ce34d2789c61308e2174c31d4eed8c2617dc243863a93f316842cc89f89bab00a478946418bee3cba31fc63f0b9e19025f8cbf102ba32ca65fc3af076a0d72658c4971e3932be31b863902960be25ffc5f70836178a5dfcbff02be05845df4bff997e05745ff4c0b981632c41ee8cae9ba331446ea83dd1ba126864d08183031624ea4d0c9a10322233234bc6430d2d1e1e77687868e5b190c3964f4b8bce15f4326c6430c993d2619788229e8f175c2b94ec58c1e3b127a2c3351d991bd63b986f49e87346465682cb1b153d061bb8b809e7f00f401f85f91c7d3cf63e981830f59193e321864e9c5308647144e97847215ca396c64d0cd73a5c33547058ee61cb234bc6970e093cee3c8869506a53b363218ecd0c993c6e2168f1a8de706ac379475d858e178a379c5ef0a0a15fc14d82150a2a08c43ae877f0de53ce674a870a8df31e5437c4f378a222e8a79ac1e9165d3c6602e8f1901293cce72387109e63121c236475f8ee61d7a797c49108953cb62cc85268d3b1df434e805c8db71cd40cb870f0db53cae20388a391460172783c05d1e0e06b2794c5e70afa141417581a90a2a1934793c75d0efe1e2a792cf1f09013c8e13b81de9e4311940c04f1f8e7a1b0e3c086c29e3b126403d47778f121ddc2e64f1b9e3603f439f86bb8f061aea78dc3a109053c66353869a9e2f038c08a4f15828a0482789c38f07f53c367868a468ef31dfc3bc85cc9e231ad43a0c77d0e811ac63c086b09e1f065c3a0877d0dad1a9e3c186a69e1b0cdc4f04f0b877218da784c05d035e3c1e36f869a9e0b120c34fc05d0d3e1d0a451c8a30d393c0e3a088a38efa1cc2370c77d0dc1228645088a300f53c0606b807a9dff052c03d4efd883a0d6c1c5444f83e206b2223c4470ba6113a77dc5ab0d023be62ec849e9def16043284ec58b5a3b1274cc4b51d313bd63bf873a9de7037403d470d8e2e1c32778c7730ec519ae3c9870505ff191433585c705fd3bbe72387849d4b15ec7524eed8f121d4a347c5070d1d3bae30485990cd13ba606a80b49dcf0ddc2934ee58a7e16da771c3b700f53b8634f805c8e071d3c38147698b2619a22b2c7690ac93b7e2e9849e9dbb185c33c4edb86ee37ea76cc6430c1619b276bc42300613b5620d849e8d1b1a343c346978d2e1e143264ed381620fe2768c225067616b418a85db0d0119be322866e8eab167c33746938f0e1e2438944758d261d52094c0ed02510ad619e868085630ad403882b088df11d42ec846e9d9f19143258ecd8ec23b2e32286090b3219aa764c5070a553b1e28585a70712186429d46558bd21952762c33b0cf53b0e10181fd0a393b06285850f03bd1d9e34b87670ac93afe13b82b69d7b0a942db4ebb8a7e14a275cc6fb0f313ade286850f00613ad630584cd0cd13ace2db8eb18f0e1e243b74eaf9c421db2348c57b0d2216dc37c87950ed93ab62c68e829d570ff41fc4ea98b263a9e322866a9d4b0a942dc4ea38b0a15ca750c5090bf6160c28e4e9f8a12161c74147619d2e1e4a37dc77f0ec11a4610a829d04d91a3e1bb852a84e3141c2c7866b0f261e643cd86970d1e1a443b687610df614ac136827106e6156404f83f507fa16e274ec0d9056d386e20d8e1a8cd319143344e9b8942127a74cc5fd0cbd3a5e3ca87849d2b1dcc37d4e9383ba16a40f04e9180ba1c0434fc76b0d3d14be1ab838c84f70144297827b03bd0bbe01f81fd0336071a172c2e50baa0bba04ec03b04920272075c6bb0f061b52074c0eb01d2178a747c2bf06293a3601e85f70bf20432745c5db0bc211b2744c19b03893a1e2fc82e89d0b16142a9428385060c440d082289d07087c2b94e818b4e15ca73fc051040201ea73ec0e7020939ee1a085ad068939e60738147020939de10d858d0ae539d602983b100f539ce12482b89ce3142c30a85e29cdf093c7304e6d85f239ae2fc82ec9cd30b6417c4e6781ce0b740824e659cc2163412c4e638612056a730c03b01391b7e3c186de9cbb014472e4e5f83fa01440cd81e09cb709dc72d4e5d83c2007403d4e5b80a207fc0f14e598022001c000805d06f21a64391c7810e45395e208807a9cab160c2fd86608eeb0eec03d45578aae194c3c286970e0a1dd417f85610b99155e2ab85590b9a0bfc3bc877f0e11394e072810a9ca3106c256849e9c9f01bc24d4e4d8b5e0fea725c613091a11b2724c14f02a600c2723c7950e0938e671c84ee9c8b06444a34e43870600c2720c4b70cbd38fe15f82ec9c7b11ec277451b8a12146a71dc6c70efa1ad238ac21706051a5634a87149c7338843a84e378be616243324e358ca2156417f4e3386d200c2718c1c10a120dbc2914e2b8bd6160432647078c8a38ac34b87851c4e1c1c34687970cda19bc2df85550c99389e18085c31c4d38be3cb8e2d8f121c1a715c6450e0a1e4c18085c70cd938a615e82fe9c4f0c0c2ac864c9c4b0b140f04e2386ae0eac2fa85f706e138863ca87929c3f17f43324e1d883a127a70dc4b5093d386603780750571) (q (ReplayFast.packedGroup 6 0x399e2d68f568ee718343cd87991de23bd43b9845b0a7a11e431f4e5389663b52720c5ad1db938f650e8a3d145a0e4476d48378b5a19fa2ceca43099317cc1f4c5891c8104464bf811107d213245198837143a316452284d1145a184c2ce472b84321caa41bc97f099228cc26784d3145a291430b859c8993132c26284c9148a28b42948a1c8e57194c77783028b3b107424f84f11cf914a62d58edc897f162425f865e87d3277c4bf8f5d07d220da210c4a31c790fa608889df147a25fc30784211ca628b430683fd0b3a02841bb83e90e561bec293853d0a5104464bf81111cce185c76186790b562874264842114653b9e25f83709d870444733861713be25fc33c85ab143a028463580bb810e02ea760c16b18453aee2f986389d6b08342a94e93883a178c23b80f31c45108630b848b0cf2108478985ab071a00b40904e67822225fc5228e6709963a265198e85883a073273ec4711cf303b4090442188de11b421081209ce717d42a94111945a25fc0888e6989a2133c5228a1d18b3183c71a41118222399c3078a2d13be28f44bf86790b560e4450e83770142316405cc0d50171399e4ef897f106f20dc5224e6386ae0e3a729ca1d1c6b16ac33c4111907a04442f98e2b8b1225fc32f84b11eb228ca138c64504e138a60258f629c4f00cc78c4dd58c863ca22abc6430aad1e263218e34811301340444783803e3752348c29d0d211e063218e268eff1834773477d8c8e38a23bdc0471e2d1dce2838f2c8ee3014479147158c8e1c52227c037089d1dae3218ef68ecb050c17c475b828e399a3abc2071cd11d3e0418e628a27036473943038c8e0c0a282c5050a2503ee01a80fa8a4f141c29341b3806e06ca0d7c037035d06c601b81b0835b00dc0d6436580720d921b1c03906c5024e0198092811f00cc04740918066024204ac0330129045e0238116822b011c08a4119808e0462089c047022503fe01a80fe8147011405140a7808a029a052c045014902a602280a883a301240e841d38092074a0e7c049039d040601a810086cf00e41b341b5806e06d20eac04903a903f601a80fc86f7012c1bd437d80960df21bcc04b06f10dfe025837e8cdb191433647498f121d6a376c76b0dd91b8e3b586e28d571dac35547338ed61d9235bc76b0d6d1c9e3b587328e4b1dac393471d8efa1c72375c77d0dd51b1e3be86c68d7b1df435e47178efa1c9237bc7170ded1b4638b86d08e731d5c39c46cf8eae1b3a2b2c7730ac91cde3b987708dff1dfc37f47218efe1cda387c70f0e411d1638787448e6b1c3c39a47298e1e1ca237ec74f0df91bbe3a786ee8dcb1d3c37247478f061d1a38dc7830e351b9e3c087488d471e0437345cd8ef6173202ec6a300b91a86350805c8d371a6c02e46998d320172712c5910a0e3aea3aac6450ea90c1e32383068603191c18043058c8e0c12329c6430ca5194632186508ce3191433845158a0a145228bc5050a2d32fe2868cbe9c47013c78a4dd7809a3ba251cc0531df909ee0ff827a90770144749409d81b202723cac5091d8514be029852e8253013c09447938b3e3ad23b1c1fd1d110a0e04582828eb300f473c473b807a39f2325c0831cdd077602881dc83bf01440ef41e180a207820f2c05103c90e3e029838e8727014c1c9438d80a60e321c5c05307150e46029839083c701440f141c5807e071229dc0511c49069e28781a686bb14341ae410b807a042a083c03d020d041601e8104816f013405b40bb809a02ea29cc50b0a7514de01e8e528247013c0914125809e0492093c04f024d02e602680b88167013405940b5809a02d2084c03d021104860278120821b00f4086451d8a121472290c5090a4114d628585388a67142c29b452b8a1614d2291c50b0a65070e01f81c2839300fc0e441c7807e071a1b8c04106e1147e3218e2a87ef142428f434b8a12148a19cc0511d8106860208e228223290c08881a10ace3d5a0d0c567147a28b432189df12fe29141a581a107ee25fc4ef8a4506721cec7af43f78f361dcc3b185670c1a1674283852b06e60ddc1f98a1c834325fc51e860d13be16743218a4506961e6c3b987630a0e0ce41fb85671dce28741fc87930f2a1e143ac8575034201c474241a18c8620e403d80b30aa2020451c85e70a26192c1af84a1079d04460888a2d034225fc52284d113be20de19c83491bbd14a6307863f0c72174c2fb849b039b12bc24f41a1945a28f44bf85ab072228742678eda822328f452181a11eae049c4bf8a2d13be291419c85070c1a3b2c3cd87730ec614a40e6859d0a4e0fdc77388391e5e28e42a8807b031602f44ef897f148a0ce441d8837069233bc6eb81111ea93cbe76587930f2a1d64283857d0bce144c767835f1a6b12841e643f7869237821a5c33909a23cba0d0ca431ec20d2c6948b4303ca06842b9434b87ee01c40f18d2d06963d5c69a43f7947a28b430689df0b3a141c321897f1eca3d5c522833909a23cbc3cd87730ec614ac1b98d3503ca009c05983f69a6b0d2469a4f6593be28b451e897f0722287405c80a106ee316a7b1c0d11ea93d864ef897f14861cec7ab8a4506723d7e1a48d5e8e7714f431f8479147a1494516860d13be190c4bf82651eae29142688f2f0f321dfc39d845b082e28942488f5d94663d6e4bf8f59830a24127abc60f0cf1) (ReplayFast.packedGroup 6 0x1a9415282a11dba15b472085291eea062c0c9819118aa1b7469c8e088dbb185c22884e509c63704701814b0eae34740f182f91a6e18b416482db059e06642f1844f1976118436e8cf70d861dea69cc3ff11c931561a88d9709ca366a5d9c41d08d9234603c80710829204635283510322064c0c584db0a520a9415482a705420a6476e856f0ace185c720800b082a0eec1d683b908da174c31b400b9eea01bc06d800b1a7201fc5f08bef11a21d5c12d400b81b6035c6358bb3187a138c26f809518c6319c35483bf0e3a315431a8c6d0746389c0058811202b14fc1b24d3981b6011405186b50d661a9c04a8c0317c2138c26f8bfd18020efc5fa80390d3a0e8c31a8c048d4b3904294845109b634e48058d7f09c635e41dc8415017a035c06d8c3517b6062c0c9819100fe024435486a50d8e1ac405283e51ad6119408c8cd49a7339042948f751a71404e0768e22a02306bc29f81d2a01f10ec7f5cfb5020e17e40744eb38af23aca69ccd391c0f35fc2728d729a7306540c8819303160ac41158feb056e01e403a81e7041a08140ff8d3909ca382c68e8d37006e01246e082491c0e2fe405b802900fa0e340478df30d5240361ce869c9a7308ac0ca81910326382469c84030092389c6e6824918053fae039806f01b203547038e09180631ac1ff807f1fd60292703c45109ca137c2718bf918be381c701807f011e1aa435286c70d6202941f28df3071a11940168cf70ef63f7c65d500b81ba1054804c079056d401e2bc90058bd61932801c58b0bfe199221ec3c70ae510d621a843d0bc5400621d8437093d3ffe28c83709ffb03cc2f14ffb81c603f27fcc19f038d1b96278849a8d8307f40ee46ad887e041a0d6c05900ae016c0d686e50d821ab47fbc0fb001a023a7fac46502493fce2fa851c8c4318842f14ff188a2126a7f7c0e7020d3fb624581249fd73f940494fe98d6e1d327f3c07f014a02447f2c6a70d653f8e07d8faf02293f861ab8476814f01fc0534fdf8876041a7eec4b309353f6e04080d301690bfe7108e4705fd3f662e285c91faf3a9c7eace2f060d390e7a88fbf08da047c7214fd3840a071a759ceb30ca53f4610381c49dc701047714f2b874a13b40678f2a9b7337142728db89f9f171c1834fcd8d8e044a7e5c035007200dc63e4fc9874a2e32595cb7d165614945ca4fc781aa09f40444fc5960211545c54fc3883a11c27e0c5810bd219327dfcf5108e13ef610c826e9cc70eac7314fbb843a15ca7dcc24503893ede28d8f611cc53ed60a4810c9f671d843284fb181f63ebe35d86c49f5b07d47704fab857a0c027d4c06f056d11fe770847e9f4f16844f9447f8e8611fa7d2c5f30c6d3e8e30285e29f43169c30c83890a453e7e2d0866e8cc317fc3304f9d8be618ea7cdc21b0ae53e662d6833b0d013e5e0e082ec9f2b0c2c2f14e738c0639ca7c9c6030a353db62fa8f6c9f23183c33e4f8f828204827c6c1c10a393e2e29e852a9c63180471845a383820d2a050c0a10b4609ba7c4c145024d25fe10081e2822304444bf86891eb93e1e2fb844892ff25fc76a84b312fd3e1615f82e89cd3185c340475589a61d524bfca25148625fc7c38f5d1f0a291473484d11f1139a6734897f1f0a29147428a2d0bd20cd432787611db133e667c816918c1094612885729f1338745164f87895e3d727c2c68702213e0e04f8eaa9f0307042c3834a9eff16bc2b94f7d86120d127bdc21f06293d6615f85e29d2715f42f386529c57087c74741118222174c0e68f5c822304447ba8a4512fe3a4c7ae8e2b1ca22892715cf5d1c563d645214e9389a6134450e8e9314593de62058f77895e13fa7b6c6111ed93a4e30c8e928eab0cd43aa4e938a1610741c48e9308d93dd630a85a50cf13dce2c0864c8ea71c5c39847518ea61d443468e210ca615543344f6d8a96148c29a85670b521e547b681dc9ee31d843264f6f833e070a39cc6530e721e3a7b6c19b0a393dae1ab838a9cfb1934725ceef060112f625e8efc89f3169430a83af077a148a267c419088912b610181dc82233d742568111081e125c28044ad9eba044403b897f143a12b426784d3145a291420e84890c2e39f2256ca1d1eba044403b8a3d1c9628b41bb8dfb075e0eb41c983ab1c2213e40168deb095a041c512842d19853da607c8ca89c973d740888489083a392c1d685009ecf0d8c387805c9ecb160c2fd865e9ec70ebc1d886369ec316141b6851a9ebf021c059459d8be63aec1de863a82233d74088859d1ca228947acc4af1c2639a62548904822325fc0888e69145904467ae81110c26122c20e84711eab03b4797c14302413cb610785529e53082c17c4f238d421bbc0e74f1985260a5411181e09db7051c0824e3d844a0c521b9c0f3058e009c0ad411192fe044471e8edb06e628b42688c5914893c5e6cd8d7e9db728f40888f5d06e628b43068e3d0932316431f8e11148a14f42cc8eeb0f363bc4293845702523402739c1c105cd38f67ae811112fe39cc1b98e3c9ce728742678e8514591dce20d84b306de11121b9c61300ea123c31f8e730c75044651e897f02223d747338a451db628b42688e3d1dd616bc7288a25082e1dcc1b98ec29db73b6c7ae4f158962197a77ec5890cbd375e0438dd69def021c05a4ee981da056a76dc48b1cf23c4a761c40b07e5))) (q (q (ReplayFast.packedGroup 6 0x175c2b685dd0a16013c0268053111611dc1fd887d1e82218283bc66706360d1418e85090a1e41dc83c907f840e071a83cd0790b1615c412d803b010641f60a78eb6a0f341dc2e8831d0bae082c83c8caea0f704d40f78bfca0f314242858f2ca0ef175c284850b1d76154c2eb8ebb041a2d565aa8351168541d6284850b0aa541ae5c08b9308ae2c1a799c31b142517be18d85d70ada17bc7998a588bdf17bc835893c8bdf175c2b68f330bde282a839cb9b02be05845788ab920e3039c0418eb6a0db1424285807700ea154a505c5dd093d17be32d831d14160af42c585ef1f560d3c1a68b4316aa09243ac8abb02ba2bca2f7c509151e282c2f785d70ba21c2437f906d059a0bc431d8af320df10ec7da506d81f23a6453b506b8bae15b47994f41899a3d02834c3bb20cf037420a50658bf619927c6c6031f191a7e34f847ca0c7159c2b582928347068c16350618b0e146a7fac1451fe9417e07281048c0b181482d82d31dd941761ab8370a0b711a423585e2987b30d41a88c3ca0b308040f0505781ca050409250558336070a25fc5fd097d348e1358d22862b0b141138314895b14e42568522a0a716141b4834aa0a3163412f504f82921cea826c61f0c52178a825c20703913e8e20c8fa28eff141c3bf50499ee63ac43825047854a2d0a822c5f30d060fa2821c143024d410630786870cf940fe3438678a07b1e3439b85b49ee33dc4753503b836e40c281cc3890c3211b281bcf710cd140d62c48e1f896e199225ac4b51c3d3a062858e80897b17cc25e503385620a946ab4ebd9d4e157c18347058af63af225ec68909790f9e1bb8793099a1e6c38283e69e671a0c33c4e318d0631624e8cf3306a5273e152835291cf102c1e648078b1a38c22d1cf4b0af2164c2d188070ca212a44f2864d0b7e0cbc7538797101338b43c04807884e168c47385790c9a17942f589cf1012201c11589d09013192419182b1100e27443248667054a355c34584910ee5201e72889ee8b47239c2bc85a30ca2193425084a90bca17ac4e78807101205540c189629013106c1b7858506960b8c2264807830605544af45a391ce15e481784a1095219342f285eb139e40cc2d18809100e055c0ac8585206207040dd8e33206940c615f90308b470dbc2c285a3206b05641ea83cd01b63982819c9ef1ca227aa818ce3f05ce051c08349d18b0a180c1b78e510b4626aa4e7c9d11ca2273a817c5790ca11d263a4876ea05b3884753502b8b0a0f341ea851b01b615442a7807aa0533abc33448e791ce3b542bc902789421942473c5790ca219544734fbf883a178a7c6c5871f19239e25388e68cab128c32a4e459c8a2a42711ce2301de03c4310c62b0c41046e015802502363efa812c26b039d408e1c78e8107154086092901f81e203bc2f1501d8102034c7308fdb0166405e2d78e7681ff10b407180fea023159c1e846db819e1b6c2024deb85820be2144c2891ced366e29281d09a3b161c28e4c63819e1b5c3988197080a059c1eb8fda98ab3a8c1b84bfd818e00cc02380e30d361aec35748eb8ad60f4a37ec4b706491b860ae80948d5f057407e46a585ba042231fc60306950aae39486cc854f1694340424d8d421bf4155400b849a002c1538d7f1b36183c3708e090c7e0d8e2768e10854f002c03c807318c5002e12681950322064c0c586a51eea136c3078c591cce19e41c885670ade37ec1b18415201635fc15082a7054a0d440054363832a064426d8e0909da100c2758e111c2618fc6bf82b11f5208ac24d84270bee10e48088deb18060d5404a83630e1e1aba31fd0170c6a366a126c24d06a206440c9818b0c7e0a9415482a705420a647ba84db0c1e316473386790ace15bc475800b082923ae27184e50322064c15282a9054e0a8462a8dc11c06052c31a897f11d518fe12682a505520a9c1508f7500ee01e431f8193032213942718c551b82380c1de8e6703c623ae3ab88eb1a6d1b861dd83b900f201dc370463f87760ee403c80770c1e18fc370c2f90bf218da126cbfd07fe0934733901c849b2ff41eb86a51eea136c1c8824d082a037406b867f9ad60f9461a424d97fa0ffc1eb86a509b635cc6f98191032a138c26f83e518be035433f80b7056e0ac4126807d03ce083410281ff04562fe40478e0b1a3a34dc37086a8a03b01cc03c82b71ae6138c1dc8d7897fb1a9426d8bfd09ca138c26f8e67049b093480e807300f20ee415b8d72a03b407403a806f056e35f41e28d72849b35e47018b970499407624d85f70c1e31648088d732037036c20a501181b20adc106820b0c710936158900b049a08ec8084bfd832a2ff480d4fa980ea3ea280cc1130026073a5fed01d09b6062c0c884e509c62ff2631ce67056d2ff65fe8fe718be40646314bfd97f22ff480cc0dd07724062808c5ab0ae51b8637086eb0332404280ec0d50cfe0adc105820d00ea01e435284db09ca138c62c900b1c06126c2fb860f0c7119fe2d6827d0cfd406e26d8bdb0316064427284e31ae635e41dc8fe7186a035c80ccc590829390615b820b041a18fa69dc5ab07f120462d6833f0cfd1b762b383d28d4b1a9415282a9054e0a847208f7510221b740c9819118aa080410782071a7623ac80bce091e1316cc70b48eb809213947058d1d033223ac69cc0370a8614fc78446dd9022) (ReplayFast.packedGroup 6 0xc2360c19b0d8145860ab8030a2bf0a947b98eb19d6216e28aec2a10b6d456e286850b0bba175c2369159875a0e327a3c5ad1e8e19e28abc0c10d6a0ccc05442958d621b0c052800d02250a3614a856f051945562cb826ea2a7127c2e98664a0cb160c832514ba2960f328a8c1b9034d453e1e783d30b0a41728a6c50d0a120dc26fac0831cc131866308e0107ba37d28a5c58d1cc20f3a8a4c1ab1a0d42ce07190b2a2230e7c1aa83db22213fee0968ffa8e5f44141ed872ea28f0fd473185a707f11b2e17986cb022545161c590f9071d3ff607a8ffca28701fc05f8090a283161428e423f847e15ca89fc017035d1c0e1aa8702a27b0e8c770513b80720e7c7705139875e01ea89bc6230c5a03a289ac3ad07da0e2a899cee10e861202898c6110a4544be03f8090a25b1384240512b9dc21b640cb41d58a4a0752894c6270c3a407a130c4271fe1095e12b856b04c1449e155837c8a6314c40f043b7876e0dc2892c3b1071d41860e19061038d448e1da849aa22b04d40b69114a21f185c875472f8e621cbc38b86a7221e1c0e1cc83788d971c0c36550b3825a4384859512184020be288fc07f223b02fc052511ba03e048a88cc14b1cfd445e1d7838aa22b038c86f511381da0492888c45906f11f9e0728ff48fcb1f9c3f2807aa21f0044048510d810639927efc0e71fbd442e025900ca213006c010807aa20f067c16340198032007c03d4e8d9d1a041a16fc0e9020d0b4616f82d10bc544161cc83db08093fde3538ff6a20700340484e8d9d1a03a27b3c04b06aa3d9a880ce1904363ea287fc2d1038d43f608482d305c2178a87dc16d213943e62d3852aa1ef0b6c3ac4085810a15ca87ac69d001203f2879c3df02e202927ffc3b71ffd415613580a283fb07f482a50c9806a4322878c3550a4a0dea356c17d1ebd198e12582b08bfb039c35644bb897617f433150ef81a63982876c3ef0ae543ae2d58680a1d30cac3be50e7867e077217fc32f042e0bfa801c31d20050fc61f8857284eb09d41408572846b08b404941df805e0e140ef422f845e156411a50e580e601c41b8802f038d438e01b8133008e0ea47d64fdf82923f7a727c0731c9d06c60f481990361112e20c84870bee112a870cfaf01f900163928ee1000a0de286fc15f01d7065c07580fc8eeb03743ba50dd80720e8477050db97ba0d345f14b57869a2d5a70fc45716111b8606386e08b3b162c2e8859d1c3d43667ad818b210d435e085810705ba052431e50d5810e3ada444c8891269433e2b890cea1a7013402f8297056d42ee85d8b44a1a3030456550cf84be3f4c12e50898bba17441af842d08964222866c43b217d42de09690b381c6044a79ad0b316ee0e7c5c64b1ba16e3cd458d50cb827a04d457550c99dc21afc07e50c781a6020405950c5807e00ec12f50c18ae2177c284850f0ba2097412c90712181430e5a2835116693f4e284850f1fa5430617481c6a17f05040728106a17b0cfc34050bb95c20b2c58850b996ba13b45af50b783ea07bc58650b5807200dc58950b3874e0e8c5b74f0783323c1a858c0c7019e2ac27fbc6bb1fed42be01a803915c942b606a90ab84fa0ada854caab02ba2b8284bc2dd213d218602985710a1614341d6838f078a097c12e803f040e0374430909700f5429e0248ac3808a2b0a852c081016d2c7e58f8b4103d62cba58fc1f903de2c7a5c9cb93170e138c5c54b9389da13945c950778d92045278ac5b3167d16762ce85d10b1641dc78a50a3822a3c7c23e50a181ce042a82fc14120bd427e284850f20fd42760978114a137012c0238afea1330d4459b5097828642562eb85dd08e1424e05683f8a123142c28781e09f970d4459d4d399a7213b42758b909a732e242748b868f8714242878209038d1ea65bc842d172d1c3e284850d097e0dc22ceca0b0cb6167418e85d70a12143c2e8822b0f5201cc03880bd15aa071c31b906f03223d8c7e58193163a2e8c5bc85090a160e8c28881f5128224fc3e1805d1a721c3c00b83649ec71424286843906e11ea62c5831d0b3a282c32d87a915aa3c2c1de908e95ab14242858f2d1d6a2d523d4c5d70a12143c2e8863720de06440ca81930f5201e41ca8f63076a071c7e58ba3170a2de458e804b06aa07d4288869b0e360d923d4c18b032a142c28687a9170a0e341eb8ba109ca2e3c1e283ed15763f9c56a47a98bae174431c8637195e15c4285806300d608041058861078a2e8c5988b8f168614942d989468f4f1e9c3d4807aa11f2e5c2768b8ea0e300f4838508d96362bc41658b52a117051c08650898a12142c844892686cf01743878366a113249429f8922a10f142428588c90a7e231a53dc5090a1629e453e853f14f542167168300a1071424285806500c6154a840cb9b02be41cc57885ef80c21cea2cec5ef0b3a41de32d8a0a9e833d0455a815d15d93d060af8161153d3cce1978a1296d72d4c1a88b40911b2d3c1a88b3e911324dc29f8938910f14242858887111214fc446459d9e6616745b54861829601ec105886096d70cbc5b54861840e096a2cec31d0bae15b4430907700da01e42ce876521023d8c78583f31e813c2e2eb85d107763c2a7b1c5d70ba23d8a840c5d70bba12342384f41974221847a09079133241f6266898aa0f3054c83e4f4189a2222e2698a6290c3)) (q (ReplayFast.packedGroup 6 0x6048e0c087016d46760b88c4aa17b371c6d6842d195940262c08f709f630ec423749f7865627da7cdc15902ae3ada7c5d1652375389630b867c9bb301cc8044dbb8b5a39da600ccc102ba300260ac18312551dde6e68c4b02ea339a2e4c5c90eed27fe30b82b493570d3c6474845854a0a844d547219bb20d3c6ba46ff81c604b47d84643867e43aa291c5a50a4518fe2c5859d1f35172e150919c8acb185c1f0455d8542165c2dc4411808200fc1a543e18b5a42f21ecc05f006104260a38108859b0b343438a4485fb0ea489942cd9f161a1c2f48579238a19343c587850dfe391c17e82cd23910bf67c585e90af2471432687851c8e0bf48e5878d1de219243438565065647042ae856305f6210c42289e3095e3a144e58ed7230a28c451083050b8e0f64191917d0396076c3478a4087b337241ec83e11b7636cc208838a8acb3e2c2f48579238a19343c28e4705fa158c18142fd9f1617a42bc91c50c9a1e2c37f868705fa1594166c5e9121227fc15e82cc8acb47147c582fd0af217a432687851c8e1a1c8e442fda38a472c34385cb1f16190c2bc85e90c9a1e343c28e470aca1e2c4f18e85039a272c51885dd1442165417e8c1506090bf610b82fd137e141c73b85a91481172e8e28f8b0bd215e4326878d0f0a391c34391cb0e2a47348e0878b0e423bc473e8843108a26fc2e582bb0b8e18fc51d84af236a45f40e581db1c4a290231fc5f90b0e3e340e086310c7d47367c58687238a17a42bc864d0f0a391c321878d0aca278a166c0f90599159619582190b2e17242b251cb8d0e260c34381831211141e2f48643082e141a2e4c5610b920c1a8e4cfab13fd35065d98d40a38f14441b24fed89323fb28e2c68714321a1c48481550306260a4e5c40b1da527264e4853f1395470e2ea85db0c794706254890892cb3a44179495980a2014c29c46ed839e1bb4364460392b20a6c4b243318c063d62050c33101412ece1a68d5a939f185c5d946939ee61a4c4e74fb19f62044a8dfc58507ed3e2e3438f8aa37b142c2d48e769f171a2452345078a0e3e2a166c34d05991d76016802f0eb946ee7fe815aa3730cac10c8302a36f1cc4882463f8c7e0bac1af80f7086146d68c28e488e931d242da51b3842e1c54152870b0dea05848c751b1865635227c5c60d0ef109b674a873704da16dc0e58f8a93a3086415089d1060d3b5e0e68153029e3b5a8bec2c122f946be2d286150a5545f610e917ca35b142473b51ab807e00ec12b51a9805200b40ad4c2d82e230b27cbc40b07a5335e3018f96982b17242b24be9994e05745f44c13982633940b88c14982705b40b48c4894eb29d466b81711825469e0a38fee9c570c5c71551a588160fe2719c6031c65468e2b383cca3430ed41b8519f876a46141b8519d8b2e16da671c6110a55311e623816919c538ce2c2851b1c6614728cdc05d0e6a10125f8c5f50a9645025ddcbf102be05845dd438780a60e1c018519981b637d2818c763051e0a5c1029030a32f0a3c14685af1ded4656027804d0301464e06e82b8a323178c7fe81591dad463e2bd8232a063035415c4e33837638ca76cc33509a23b62769c5af1da51d9e38287670ed938fe15f903101ce38fc7e882e8a0630afc81881c500ea081c08382e8941f283c1978a26a31b14f42db518b844a3a3a8c4c0ad07e9048e0728122a30f15f42f38514a22b165c88a51858846127a8c1c58d07a945f60db81a69caf104c72b5179843e0962118c29b042a08c233dc6870c1e19ea772c2a11dc91bde10a829d0a3e08c437b8790a00b4014777877c90c315a4430508988f24222815c5f5205545be09a916ea2e70ee48b8515782de455a075c13501d51cbe065872e9ecf0e5c7b346cb82621b2a87ec14721f9434e03190d2a18315a486040058096001286fc13521bd457e1d684149e5704f47954f5380a63d4a896c39b225945762bc915ea22b15e48ae4fd989be445208dc06902352ff60978bfc9f1f03947c743e78b3e0f9a7dbc5851f6d156e2ad8fd88d23165c34844ad8b4a12b28b1c39b22f138de09b9172846b12dc71b40c9819208d2879c0c521e543c61d190f08d5f04d43574fe7817e3f9a07fc13301fd366e0f78d9a85c3036417050ff840e43fa2fec1490bf914c61018530a19f15a486746a5828e1a923bfc59b0efd029e05f80a69f7308147dc47738c021dca3bdc12d0ef51dc60ff87708eb700f43ad45138416144a877c0d322f9429604090eea0bb0eac82e506581a642927b1c3b51ec50a9e30a82a69f03180c7c04f6b8b1212d27b2c3ab1ed514be1d5852e8ec700fc3b14c3b8b5e02c414b44ad8c2a12b253ac16902da30ea539c2c322c528160ae8c94938729cc2bc8a75096e29cc2bc8a750aee29c47b289c30d0629da4e1ca730af229d42bd89c3200628142bb8a7120ca0c6c52682bd065e15643058e1d14d9198618e86608ab315542ac8fd69dff082c77f42e1840a091415c42df828e043417082dea30345041b8517f8c0214828bec0811fb616bc059517b82f23bda8bcc45307b60de27c9c1c31f2607120d7c1ef0a2206640d7512d88a644b28bbc0d91be945d606a8f5ea2e70b2c080517180de10528b7c42f21bd45b61428572a2d7159c2b782588453069411451698c2611da8b3c0d7016d1dd61068774a2cb022c2b951638582) (ReplayFast.packedGroup 6 0x2d942138ee315e210b43198b949dc70b6c8454d35885a2bc253eca7d152a06444a74a7d912a0b3453e85dd0ba22e5e31984b9088928ee5d18b790a222c7244ac7570a122e8c5bc8b1d0a2228ea0a6c14d02a23ada3abc63116ce083c83685090a163cb41dd908324de3b8c3ab851325191d5e841926f041e41b477182f905b60b6416486310a12142c79683bb072a18d428781e1163a1d5c5c78b43215e03445cb8b3115e604e4152923a91274a1459e4757a10649bc107906d1dc618d431885dd0eae19043d48a7c912312e40864757a11e49bc1078a950c621d5c4e382b9208d1d5e107906d05f20b24847850b15262a542c885091e5a0eec1ca889524de3b8c5478893112218c431a850f03c214f4115859d152e2e5c5988b8f1a6a034409e8f0716ce1d5c58e4d358bce34d4759528f82864424797508f8c6218d484785090a160eec7964e618032398293cc5090a1e49e2946c56907a11ea63d48af287b3143c286806707b14a2e0e282d904b94a261668a7ea46748cc549528796fe13ac5bd51eb8a161434232838e961b2c342888b249a6b15a469a4f3b887e4a024a5cf3b1e9502be05783f8928b1424285894b0a7e2512282d1eb0a0929a62c8859514d14a1656e842d166d3c5678a8b9aa5072c745a1822d157549be284850b00e649ba91cc50b0a1a48e24e4c5090a162722940c3b5229949fe2d98b42a4fb18e431e848b0d1549ee284850f048649e610281c4a4ef003435752758c760ef475a50d581da4352939c3bd0aa549c61668a7aa4df01c42a9526d87721052935c18b0322233a7d2c48b1f4949a60af816117813c061dc8f008d0b3bac75c8684a4cf161c2a58ff2a4cb0a6c1528812a4c70b6c17c503f8c1e40fa6fbce0518ca0f746fb526188160fd292fcc5f07ca37ca92ec053009a492a92dce091bf60f74635525980a6013c8b4c41d22d141f630b841d24ad18562d2861512b12ebe1d783b907e52eae1d78ff508ca00b41c54ba597562ebc7fa8ba484671604199907d053608543cd87970dea1a3411981610ca1495e027805308ed49562fc86131eb1494e0888155142d49462c688e6a28317d42a59140a417183c3438e34a0773adc2fc85e30846106c81d80308cfb482c33e524f8b56480a680c45308ae34028f1c34f1b4944e602991388ccb162c332503982f6404a6d5c41d23c640e2653cdab194e10b46e1524d8b421cb25f1c15d17c5492e2d583faa49316fc7535247875a0e3a338c60b09a219c2922c5c30c99166e306859a8ab7105c305855a8ecf15ec3b346978d2e0c12921c70d0f2219427eac32f0e5b1cb492185c31fa9490e75385bf0e5939ce2bc864c8cdb0cbc3364cdb84120712042c08501391a3e61f816919b5166e2cd868e99af0c5c15f8cd71ce6201c8d35241810600c291fc5f9007e00f41755093881a424a176c5f905ce0b7c1764953854a254a8a0c6150b4a4504295523d994a10bc6d4523b80923c1a91cc3b1071948de25783cca46b35942888d10a46706444a55231898224728f1c5a70712478c0bc83faa30f07cc8c3522f87060fca7cfc3331f3d3f3e3b0866e8cdb19bc336855f1f9d39f62e985cf08ed171e2e38e7c8ea71c0c3a99104a45b164c33746558a7e1dfa210c3ff0caa1e1c210522b88f635e2914cf4b244f1e1472391b8a44b0ffc2ae4ed39da613d424f52238af219524f9c9f31f8119ae2d08219066e19ac384522180960124342521f8f1a1cdc88a521d892217dc31d521b8b560fca90cc0871dd1485e2c984d10c1619a290ac3f324270ebc1c75211810e056a907cc6b02d23402906c4c30c161da2329c3ff0af213bc3c38652a41717640e6440f81623b4c726840f071d48261118f7ea40f10642438470a40b02c472483831c99480e307868092270cd44894f0783d23c1a80cc6c70dd64062900c07f014547fe1249176a3fb12742f151fb824e0484309901ea3f30ed4020804d01aa3bfa8fbc62d08c2178a8facd79192610b46b24d91869e36428f9c0d90571428e8c38f271d251a7e85180030d3d478607190c88e1317a438451c78746471a08dc06102353b2630591e08663142419846858c123b22258c685096143fe0cf90fe9ceb39d403d804d07e909c63048270896312c48ed85671df219e2291c6150a453bf61fe83d28bff17fc77e51f18cf239ec33e51418d8245022c1c583082147be0588e4c9fc7038c7f151ed84320c1a725ce4b0c9d478e30c91e2a3d73c9c32951e987fe16e28f3c5930b69428e09990a2a3cb0d7c22646618b1619828f1c38908ed47862cf84cd0ce1477e8d4838c846f08dc1238572a3bb16140188369079918fe2d7863ea3b73b7c32f51d98af2194a8ebc38306b900ae015815aa073107481c51d58286049281cc619071240e48098476a3a712dc70e4fd7866e168410c8fd6a3a305c461f51cf8ade0972764c5991d91473649e81831345472e19787069ddf185c2f146f185fe1bc24f9ceef0e29050616a85e28247050409149c5866641f2422c0b10519191e42289c5053627ca2adc6450ab517263238e2d0b9141f62d08ea6982b30544cc488b9116134483e488b91162662816c5930af23dc275ed017068d1de681687848e1312a432745cd92763a4c49a45618e1215822adc55b0b9a1de438685618f323af22adc5610ab5472619989e6a38b)))) (q (q (q (ReplayFast.packedGroup 6 0x7e4885429781b6035c5568ac703c201fc04740d181a20936065815d02be2ab41e28b7281a303440ea8aac81a3031c05386a701a20252090c27d0d590346065822b1121032e0688b37127a2c9401a8049019607ac09a8b6f069e2da40908267158e098c14b817d01760f5c7958b710c662de2090cb6f052e04842b4824d04562de45ac8309079a0dd632d8322852f2a5c5bc41e18a12143c115822d1fa22c4a068c0d1158e075455680a70d4e05748a141d5a3fe2d62068c1d52519032e5b780d1018a032c0f08b3683ab02745ac40a7927a029a00bcd9b0a4a005c1be4127872a175c2ef850b0ba22dc41cd9095052d048658b8b6e814f029c57e812d01c61b14090816d16e9048608a8a9516e9029e359814303aa2da45478375166e029c3748aad024e2b1c0bf827d0166009409046e986ea2cdc105814301ee177c284850f1f72144c73641278d6607545b48a8f06ea2cdc53b839502862c940248035017e48040b38127091a2dc409c86e894ef029c1058143009e4a3c03d816702fe00ec5638aad15264802053c50b0a1a01cc06a80dd01b22b1c5b78aad014e0f5c1ee8a7c86eb0334592803506ea2ddc53b813512c92a3e0ea8b6902862c94024803504c62a3c59b81eb04ce2b1c0bf8121004a02cc05e80d716de04d434d8b17874a3cd431a8b70951f098c0ea8b69162e082c59280350bae15b433c8631151e18cc15b8b7716e202f409c8964962f098c520c17b0691075659281d5148209945638b3701aa082c13182b6952f16cc3188b7683ab2de459281d5166e07ac02480350c622ddc53b8135019a1a6a0eac1d516f11ba654b869a83ab082c1948143164a012437480350c622a3c5bb863303de2dc409c869b017a033c5b782b7162e07545b64b178ae2142c28683ad22120e3461d81209533033c0cb4a9783de0dd45bb4a9588a2142c286845508b22dc49098b6c92cb01240f7869a86eb18c45bc405982760dd402c81ed009214242878a951f723f4c55682c90066259254ac049162642d40cc8f2280b307b4284850b072a2de475a8a8f15fa016402b839516ee3cd458b839d01ba13dc5b6841507ae0fb45ba8ac702ea02a480c86b4952703040638ac7155a05fc13e8081017a02ca547c5090a160e5453b8eb516ed29de1ca8b17073a47ac5b642e98bbe174493d82e91fa50dd60668375166d299612482b086eb030406381e196b22b1c556809d810202720e9d097213e2b94164815d026a03ea0e7cac7017e01140b38013039e05ec57e8b7501c604bc57281e50d6a1bac0e981e11649079603f850b0a1a43cc88e8b6f07ae0f948ac8b6c83a700cc0e981e5168d074e36385d70bbe142c2e881ed03a61a7408c839508a20dd414bcf5316d9079687b8b5883c324f40f09099168d073e2b68571039e0a5c0f08292839f2b1c5b48a4100fe02fc0b38a650d6a1bac009850b0a1e07945928a7715fa038c57281cf03da07a45a3875b162529de5638b691482013c5b485d70ada1a0408187ff029a0cbc4e94a418a16143c131826b14812996285850f014641541318a4183ca2c924e3cb571689254602688a68207040c4e38b5512a2271e4848191146e0b347288a2692a3040c2eb85090a16174493a863883c3142c28781ff03c1251693591cc851f15c42b6850b1cbe0a3a453c03d0a1e143404380e700611d5e1848320851f0a3c148817d06891c3e57a8b090a4a2bfa1d9c17b1f1d0b76838805f1be9040e3ab82dd0e1e040c4a284911e99040e387875705ba175c2ee850902064a048a6905d076649c45ca8b83171a229c2368b9f08a60f6c53248a78ada0fca081c70f0bba1744081863309721d6422443d980ee01e417c410385ea0bdc319810286d72bbc55b8bfd160d040e38782dd00821d5c2ee85690ba20dac25c844914ee040c453841307b2025c1e948a78a12142c03d88a1114e22bc29f8b64928b4a047a6470f85ba25141d5870e928b25142ce82dd127a1d5c284850b0e1e01cc03c83b3076a0ae49198951165613b454789c7152a14fc1528b408e1f251416e80410eae14242868ee714821c3c484850921020644547853f15291c3e16e914d0e1e2512520c50b14811c3e284850d1ed63b9c38785dd0ba20b6c319844892a32ca45bd4945928a2a5c0c88950928b0b745cb83b525023d8c49e87570bae177c28585d10d162e8c5ce84871ea619045498a99094e25125cbc7570d163d32598cb3107520e9c5c34b319f922e52594cb8d0a4a2ca2320c64117452c5e1d183a916e129de0a39262927b142c2879058925329dc4948951094624f253bcb1714ee12a454b4b17894e129453f4a7d871a2db253dcb6d0a222c524e4c511162e10b456c4895955a2acc2168a9e8c832cc42928b84896b196c19342dd8a1e142425a8207038a167484f82d905ba1a2c5b342dd896a427c16e85dd0c82225425a909f05b249c45b34895896a427c16c875716c922461059192896b22542ee85d10c6612d4222889109721a2a448c895096a22447b544b5912a29f425a8633128a142453d82cd0d1616744e482a5172e2c445ac8b350a22082c15c80dd21722a3a5cbcee30cb6224c2898f40896b22543ab8b771e0e289c44a8569112212d444a85dd0ba22e5a448c5dd208e196c3458641028e0b6c44850478bba17443198444972f2e5c3454f078eae) (ReplayFast.packedGroup 6 0x34486a8b2d20f62c121b5c059000a0ed42b48f631e7603ac1e986e92502109c020850b09be1cd40268a9301a247e41748b1b21aa2e7c5c0839d06d51cd626f81e909b615a402c80051ec603ac1e980dd076e4a0421383b50ada2b4455b9143082a1aa41fd86bd23d63fec58341e980b200147b18f3b15da137c57740eba3fe036428785091f7201641e083b7000a0ed40208735138e47e477f8aff009e07a457d8059000a4a0421380e301d605a456241e980a60144021804f15fe01640028f63250e2d7402c80052502109c7b184eb07322c645828b2d03d2229a4e3c059000a3d8c4e38ab309d613945cc4ab380b200144e383c11ec62e2426f8b8a95630e7477049c780b20f044e380cf16b9271e02c80052502109c39a83b7026a143c2848fb91e7642ec08086bb0d7a0f041da850b138e1dc45ae8eb516ca01640028f3b15b20e9c4b28afd18c62b0a39ac059000a3cec57043b780b200147b18f3b1e8247fc5708059000a3d8c0af8b60800b016450585090a1a001425983b688fb14242878b1f1f722c6a002c00508fa07bc39a8a768f7b15c428485690a1e2c3c945909e8e6b24f458f86af927a2c6c93d8b2288fb001453b847d213e0b645b244b981aa048225ac93d163d11f649e8b1a800b29dc02c8a0b1562001423e8b7d14ee2c4c5ab805914160efc5c380cf172a2cc48658aeb006a442c34d86d70d521cc435d83c9080a2acc1eb84b488fb2d5c02c8a0b077e00145c380cf14ee0bc459885090a1614bc82e83d7088612e41e490cb15d610145598b2902ba1cc43de869c800b2d5c02c8a0b077e11f45058059077e2cc453b8b69000a1abc39a8ab115cd1cd61df87351563110c8d3473595d20f6c57746af941601641df8b3114ee2da400283d7162604f401a869b00ba1a7435386bb0e6a1b5c25a83c900b20efc5588aaf220a2ada25aca0b00b2175c2e8815d0dc2065c04891430456059c03e800d0d5e03ec21382c9229a01cc31b80b5096a2b12002cb13027a0bc402c83bf00820014213914d00ca01dc1e490b116521a6c02e86a70e6a10145bd8ab116b2057404891431cb22b2c22b90d516012ca601a803700662d1c54f4b13927a2c4a002c13d00b20efc0028b29168a1014398874109052d1602c83bf168a2dea594c059077e11f61e490b0800b04f423e873d0e46001406780cd15fe2dec59d837f01a22ca2002c47d0e862cdc0028b7a96d3016450583bf0a12142c2978e6320ba0f5c228842708860f2425c8b57216204f423e8b370e8a2ac4574803302ba1ef402e4b599fde2ba25abc05914160efc5c94b4d86a22aa25a5c5090ad2142c7cb8888968f2a8c84b8aa8968b114c5c54b3d9712057c5744b37874a1014781847c964f3f2c5a54b25967a0d445a64b17819a031c5534b13809601245934b0382762d3257fc0cf21a12bf6285850f0d362c6c4e3877121852b6601a803715b12b965ca8e1f17052b1e584839d15fd2ab62ee85d10966112254bc2e30f852a5693f8ba295270fb42974a8f825a3f8a53ec56d07f129de2eb85d10c79229e09691e08dd314242858eb48863105c218464b974649fc5c745059c761dea227c5dd00b20f2424f41ad835a2e2c1ee8b808673179c2be850483cb41ac0f2845308aa2bfa0f2cb7d08b22c0a0eac04f01da04da0e7c5dd1d3506b61ef83e516f501662ee8059093d049e7f2808e815f0ebc8f54059839e016457285d70a12142c7ef8b71015e0e541d283a916de2ddc27a8127217e3cb490e40af839e02bc19c8b6e815f01645728fdf16e2254456380e703aa073c26d83fd16ea02bc0d6844f15fa013c85f9071084e2ab423e8f1103c9113e02c8ae512a22dd40d6856d07fa0fe45b880e7015e175c2ee850b0a1a043c238839316da44b439e86c302310ce627a8b7883ab01640ea8ae4852f175c2ee804f00a611ca13cc25b064d093632d868a839f17740e7849e83a7137c0b0812f032d073e5ba805915ca073c7ef84e316e1073e5ba81cf03a62dc413c805915ca0f145568951049a2b1a13cc45108a607845b6424d96ea142c286824d22b6298c1c983e516d909365ba83d702e207947f484d483c3142c286924683a701647ef8ae4839f07845b78b7500b22b9401e80e71fbe2dc409e80af03a61cf435886c3039e013c86a8eb7158e01f487941cf96ea06b402c8ae501ce175c2ee8afd08e2073c84e41e196de2dd402c8ae509c23f7c5b841cf90fa266409b88a7039e2ab20eac12f027a2bf48668b7083a72dbc5ba805915ca0e942408a95015e039457e40af96ea0164572803d0ada142c2868451152a114c57e8b6d009e048c1c980af1d6d06b602c8ae5007a05b40b88afd158e029e02790d480b3029c5a3909900b207540ae8aac826f143c286803b248103460ff8279067101660538b47026e03dc02c80cd018e030459b8aad158e0ba401d91ff009a435485d8b7515fa2a540b68fe280b3029c5a38137006a142c287834d06a22d645b48b3724f647fc3b88b13155a2c94165819900b2098c158822b035a48ea065c3bb0aa5029e05386a70196034459b824d019a0a5c09a86df0d760d3c5b48b590612074c6fa864b0456167458983210592113c00980fa83a7034459b8b59069e2da418480cd049a04d405386bb0d4e15c42b48aad03c2023c7fb800d0592074c12d831e8d67)) (q (ReplayFast.packedGroup 6 0x15e002835f2519001e02b80c70182001c04e90b1153a03ac0688ab9154a07a45578525014e2a8400281e9155e0d544a88a9f156e05b422c91270ef5029e063809d000e42c40758ab901822a740688aa503d22abc29280a7000a1424285803f112e1444551409d800e033c0e78aff013a2d720f4c3ed0225073e1e28a0a824300141af8a7b0a4a2c32089c50b0a1a4562075c3bb0dd101661aa837880131bb40894007819a033c58b8b3b039e0f1459f400580b2001c0028b1707820482002c00700b200147b18009111a18cc5ce400980b2001479d8f63089e3d0400480eb026a001c94084270a12143c26f81e9076e079c204836b0d521af408082c91742071c3178b1b127a4232204c1e703f207ec0fa87bd166507a602c80051e763d8c2278f4103d21b142b483d301d64a04213850b156610240718ffb02d21afc84e86ab08a2450c7318aae8813016400283b5170247ac58343b78012137c02c80051e763d8c2278f4103d203ac09a803500961a6c1ce8ba10c5e2e7a1b5c00501d600241b584df000e142428786e104562e7c3178cdb25050dae55d862f157107a602c80052502109c07586bb00123d8c0f48ffb06d60f040ea8b0109d62c121b5c00900b200147b18ab509be2ada004c0eb026a00d40038059000a3d8c79d9281084e00241e08b171e820edc1b584090daa1b5c0f48aa70d662aba204c059000a3cec7b1800907823d040038b1701d604d49408427032e059c39a86bb03d203f47fd840901c23cbc550473581d604d402c800500120f040038b1706d60edc29e80350e6a24f458f8b130d360e743198b848e6b03ac09a8059000a3cec7b1800907823d040038b17032e059c1db80352502142c20484871cc63e2484d873503f60d4434d839d16711cd6075800700b20014940842716662d2457c81f9073a2ff2204c007169a2a9a1dbc005000e0edc20486af8c5e2d52204c3b7000e2daa1dbc0050c6a18cc5d141e98d4e1aec93b80908013001c02c80051ec615a41e98121076e1abc0048b8d168225940fb8b5280131abc00381e9001207ec0fc8b3283d31abc1d381e880131abc2b68569000e048402c80051ec60f4c0759281084e142c446840900960114004888721be12140b38e6307e63f6c5644409881203ac02c80052502109c09085691ec60f4c09a80070e6a229c44789c688130edc090856900b200147b18f3b07a603ac09a8035000e2cf40af81d5074e2cfc78a8b0503f2102402388a292cb03ac02c80051ec62e6c4b2815f00960e640758059000a4a0421388a703aa2c224e3c1d515ed25960758059000a4a042138f63076a2e6c5c191eb12c9223e01a83a70b66102439886bd21e91cd602c80051ec63cec59e81210ad20f4c0759281084e229c0ea8b008d5f00143198b8f0a1601640029281090e398c3198491000e0edc54a8a831522223c49c80eb026a00d40038059000a3d8c020815f20e62cfc5bf81f906ee38a21dbc059000a0ed43178ad483d3001c5934121800e033c0668b3a81d701640028f3b000e2b741a88adf0c662bca003c059000a3d8c79d83b5008215a407583d301ba1ba40038af106d62b9c09081fb03de2b7c88c8ada8243001c02c80051e7607a456f813b01d62a7c0638033076a15a47b183d30dd22bc406e83b722161aa41a6914315c6048455e41e981d601640028f3b000e2a7c0638033076a15a47b183d30dd22bc406e83b7008247e477f8abd009e010c029914315ae2b9c354812f2019001e0f48059000a0ed42b48f631e7603ac1e986e92502177c28585d1000e031c0608ab9153a2a4c06891f9155e2a9417482eb1552149455182cb09222822003c13500b200141da85691ec63cec07583d30dd203741db9281084e010400386a90d7a04047fd82c91fa61abc8468b09009e3bfa357c6af0ad201640028f6301d60f4c06e9281076a124420a46af876e016400281e91ec603ac5a5436b80b20014940850b090e398a003c1e900b200147b180eb076e142c4e38735000e2abc5a5852e800f271c39a86af026a0dac02c8005076a15a47b180eb07a61ba41db9281084e01048a1809100fa001c00690c915663f64560804f01da3ada560c50b158e2a4c55f4ab380b22b442858a931701271e1b58059000a0ed407586e9076e4a0421380411572450c569804d21aa25965cf8fd916111cd60258135006a15a402c80051ec603ac1e980dd076e4a0421383b500820e7435788a70d36432435d800d020202441648aa11fa6013c5518eff1c6e2aa2357c56900b200147b180eb07a603741da804103f607d40f786af1552446455246af80b200141da86e9076e450c370822b24f22c6c0688ac086d7016400283b51ec63cec07586e9076e4a042138aed156a2e6c39a8135018e2dfc025839d06d6450c04886e1159e003411580d1219249e458d436b80b200147b183b51e7603ac3748b9b0e6a2dfc1ce8ab5018e2bb409a80350d521a9c885896503f61abc5a741e980b200147b1836b0e6a07a45bf473580b200147b180eb156a15a41e983b7076a142c2978a9323d60f5c5678b99160a05d47f341e980b200147b180eb06d62ad406383b50dd22e6c0f48135006a0edc1ce8735159e450c35486a7221625940fd8b2d127a2d3a39ac059000a3d8c1da80eb0dd20dac5cd8ab503d24a042138041009a) (ReplayFast.packedGroup 6 0x4b407184590de641da01dc4e100751fd63fa8ddf02de31aa3fac17302e2314a3f9c6131f451fbe00d8f9a883310642438f868fdb0c3c0ad47e980a6013c2374473883a014c02784870c2611ca3efc45718c11f6e67983dd19e91f4e0b7816b183d1eee0e68a39075a0ebc27d47b388163b0c1fa90ef0db91d86911876124191eb60a4843b0f06184c24d47838292403a175c5f905d51d9678784808def0e74033409d829202747f546f38d6e1c94052801106f11ba60b881968d4b0fb405a4693887e05241da849b0c5a188c31a913721fa1a9420f91808cf703b40bd874e8cf310643098f308aeb006c70c87748a4f0e248f744d3873e0e9c6f14437829210dc7f5444f80363e6c7df444d810e1e0a208c26904ce34ca15acc31184e09946274277995a05745f7426d86a2364209cc58d0442026412d40a18036176c2f0925723ae00c2036c1430eca01ae2fc91fa80d305ec7aa4067806e3eb2020c133022900fe00d807b1dfe083431c403d803603743ba8eff0c7100ee09c845502ea120478f877a803b159c2b7825e8037006c3ff801d007a00fc01d82a1107100ee1958527043200ec2fc87db008219447a5864d0942170c2f491ed0e16391c39b871106a60bc4226887310de165c208403f889e21340c887b2807b00f43078687056a1fb200ec44f003a0cac411401d89a6006c293803d089e0074035803f109e179c0ee88530b2e412429e91af0cf100fe26982150536149c01f80411e96226a020c03b0f0a1e447238695060e0d4c15d82f1247d00fe10a85270b0200ec01f86930c9a0bc43c2923f1c8e0aec183403f89a6149c2c0803b0b8617a42f391ed13a221bc38682f10f22409c226403d807a210a01dc83b00360074035806904da14f401d88a9104e227429f882b114900ee136853d0036019c03582b700d201b440e803f0082209c3d686e900761fdc3f487f50fde0a8480392350f1a1a1c39b92250fe500ee136853d104e20742f5801b00ce01ac15b806900da00fc020803b1026200c407859524ca457491a83ff0d0e203201dc26d0a7a209c40e8277053a165c10a85eb00d201b401d8041200e45743c687850dee0ff474a8e4710c6404405090e907fe1f7c4278885067a19ea13bc7ad04da14f4413801b00ce01ac15b881d107600fc44d9265064e4522136c81d04da15d43d687f70de609da2bac26d103a20ec3d087ad0ff21bcc2ba47ad8036019c03582b710761eb441647a1a43e401a136c01b00da207441d88171026200c2f5859520921fa43d6832104d919e6428853f109d0ad633c85670f4108c62c683d080db0ad4034c03d103a006c40c883b116222b480387851c8e43a442c878d0e6e445429e86f500d2019c035806d104e1eb445082310ff50ad641d8841103a183c90588390af220bc15a87bb0fa50ad62d5801b056a1ffc8028822905f183c19490ea905b0c848d5482b83ba46ba3d0c01b00ce00ec01f806b0ade1e8232fc65f0b160c7a01ec83b007916862bb83330b423b947578eca8aeb134c44e4411807e010420885210aea463201ec03d1081209e01f8041237d09b62c68579007600fc020825705320f541e884a107fa3ac48ec403d80361ffc01e88390af21524411403d9ca600f43d6826d0fd900f62f285e90bce00f4437426d9072209c14e82150af2164c01d804106663dcc8ae90091d9a1e341fe860710664044136482780361ffa3d6c01b00ce00ec01f806b0b1a087c3d0c2b704b5152619b85488ddb1a3473946b38c16130c81b4549843249321dbc3e51fcd09de269889a83d348842a4401b83d2210441c827700361e843598f4910560c743c28e211d9646f4419431d8bd239ca0f4c27700360c740f44277905609dc2f685e9076d09de3f682770a4f20ec42042779ee61e1413b8823089f055479e42779c8e1e840d5c32f0e2900f601f80411119006e0d5844f003620ec3fc401b889e229c415882f0bda1e84034806b05f220e400d87971c5a210440e86ed10460cbc7d5401b843620ac3d0803d0076006c00e803f0b26210440e85f30b3a162c37681e90f5a096c16388230cb603e419782bd196a3b2c753855b04fe09dc4198607105a14e42f1845f0c75113e45384a1105620bc2f687a100d2019c035806d0afa3a4c3c687851de21cdc7108897043620e42c991bd10663974304844f1e8a3bac29f83290fa6479c2938c3b07b6209a453c1ab0fda00ec02091829147164c2db48978fda06ae40e882f035620e4115882b0f42199c033803d007e010403582a5057234446848d0718f610bc2168d0f1a1a196c447c4f30d1520be01f8041105e17d4446c58506951c162c98704910f011c453482b9ca620aa41dc5890076010425b83d485270a4c41d828c8fb715d42be85790822226a226c03d008217e491f85e108991eee0c581830f751e863d08842884315e421047a18b5a40fc3ed860f0f760f840c587a08fb716b481f860f07c206440c187da8f7b04ec64d47358c2e3f0a210c4c108410ede41783b710811bb618d81e88dd315f42c087f48d670c5c79f45fb80fe02fc09392008b070e3423b44d38b0a17d4208444f8af23b3a1dbc5fb0b050dae3448fa483d3086c2c590c4839f073c3ec84cd0fa9073e26884d310bd03461aa805d1ece1ca42138ff106f1029e288913f238d027621b84410bc5))) (q (q (ReplayFast.packedGroup 6 0x1240228c0e96d305b40b48bb096c301440ff807a96bb30d40b48cd4965b2cb45accb3d182127de27284ed1aed20be4178c5302d233ba1b1c9f706c51ef609e87bc895b0e142564ab3809a2aca5abd24f0d152d3e5a78e0b073a37ca5a7c3a7073237f25a6cbb70dfe2f0a5a5cc351fce2f6a5a4c20504160b925a3cbc317b22f4c22c8ac0968b031c0678bd49683031c06780c117592cfe69f834d1ab12cf60b4816d18652cee62f816919ed2ce609d812f18dd2cce02680d300f52cc606080cf185d1bde102820b05d51afe6488c0907ca322a080c1010dee1afa596c16f02d2333a2dec0c701822e9a1dbcc91176e30241db8c8a8b7732141a68c888aab16f42aa85ba870f13ac6b942c385820b0c442838706b92ca61a88d96964f049433a901e952b08b454a4127824e447a08bc0e3022d02de1f080b69647050c8894b179a0605a46364b0f82e205a467f4b0d82e205a463b4b09825e04f463947eb854a0a843f54b01a252049257fcbdd0bf630da558c04b15612bf62c38af78bea146a575c047006a221c34c84270d86126c228877a95d31dec7d78ffa85af17e416b85e295cf2b9c57481f903d634aa574cae71a4207bc6a24ae783da07ec0fb8d2695c734b40f58d4695bf350c6ca85b31b310026133800882eb0f940ba4add863239ea4b5cadd12d6064445c4add8316060c4784adb87320f6c0ba41b587ca06d256ccc3507ba35aa56bd25b07be0f6c62d4851834e2142569c1f303ee3442420c8411aad2b3e175831e958f16ac9174ac384c60d0238bc2bf11f21c5c2ed8ac307c20cac4714ac58182310a561c32f12111c7630588fe8e2f1b8c19688ba8dc70afc47c46ab86ba00c2351c2d30eb1085e10b8581248a0c1a21ac5090b0e15ca1bdc2170e5905062fc81408037013400d41b5817e05d20d9c3b50c4618b487f85e3086a0dc2047c3550e2e1c7480a837a80ab081412182b8801f03ec35f86ab0dc606d40d98055001e023a0cec19d03850fc611c824b07e100060238295014a000434c40178d461c8c00b42ab88ae458c15590fa84f7066c13d8519046e1d8a560c0e321f50f9e1f385b313912af623d920d098638e2554c02715512ad6304860b14552ace06a807a955300941634aa780a2080c03d4aa19b5639124c4cf130c2611bc4c4863707123cb21b1c3631c112a765f5815d19512a5628889b69527184c9034a598162418a4c4c613131127de27284e31c0526267d88636866f0cdc4fb8a58866f472419b89d89117222c26584c709862622548c02d005e0b1a541c07900ea126a384c7970d1a1c2253dcbe3193d29ce16081c4947306942b94879883a3bba438c219066e0c0a436c2bd060d11162f1844506be0012433c60f07c11de63bc870890bb01bc17c48479bea0f4241fcca90596345a2adc5f1057a156a418c2171fa92086104820f05d508be2cc822e900b0cbc7538e2f1f551fc616c81c28f9f08748a8437186b20dc23e4c13309023c7c02047c18a1217d42f147b983f6461a3dbc5871fe5028e01a8135019a1a62004c1eb20321ad4051800d001e002221fc149087e448a3dac3df01511ec62fa86388de3085c2c982a50de2463a3d5d05d0f651e962e18e728f1315e491386508e7300cc01b8039006a31fc5da83c918f91b4630e882a8d9f15e47d9920c8c9f347c68d85251a0915f6307863a82cb39440b245178106056a218c20705f108be1978ea70f2e38b4346864f0b861e220b2c83f02ca1eac21884a1095220c4742886706ee0f5c01b80350a2e21b42fa822f10f21a1c30781cd0f76109468d857d21ae32e2117c51710da20c4742886713921e4c29e879b0f2e1bd4346822f0fe23e34410900710e108be0198037045e0a944384431894210c4254885d2416387420588790a2e21b42c292371cc61ecc8f7887102aa20142bc8549108d10c625087b5241638743e7840b0a2e1f042c292371cc61ecc8f787c902aa1e942bc85490f61059641f81650f6e17a401c80351d0a1ee43e484310af21ce20b2c83f0da221c401980350af219443c786cf02c9274619589d08da300cc01a81650da21e44384483f897a20fa504c2a5006600dc11749c98efe3ae43c9457d806e00e46f285191a35145e2be8f4b1e4e145a4e3c58d095e3eec44d4517806e00e42f385168037006c780414d803605324b2c01b207522c600d9138915b006c90248a9803639d2453c01b23b9229600d8e48870f006c1c348a1803638ca44ec01b1dad226e00d91b4912f006c72b488d80364642442c01b14e521ce00d916090df006c77f477580361dd2431c01b20f1216600d902a90a7006c721485180363d42427c01b1961213600d8e7e8063006c018407b803601ea421c25d0442087c0ad484197de08b468c483b8bba47940024839884610741c9483380360ee4779482f82de3b02416c61323ed00ee1d2803a814f07d4053482b82923faa0e9c0c703a5209e4e48004904700dc91d40f781ee001237bc04b0ded1a4e79d8692903b0eec83a40fb825a03ea352c0d70d4901661cb80589033107c8eb4817817e4802409c5f91f09203e2fc8f5885cf17e417344418ba2174c2e7844121f920362fc8e3e9007064486c40f781ee42223ffd14d18a91fee2fc8dd48ff30d445d947f7893245ca379c0391ecd138602890d281f7038c07d417582ea) (ReplayFast.packedGroup 6 0x3c11e85ab047e02641e2840321820784855924a880716347568ffd0ae6145c10e889a813316ac541809b1a7642ac04c423f8c3a43aa11ec0171ca6026c3438a830c4e1874319862f001e49b4201867701320b8474e82e5067e36ec85d896a81330c0c541858d013243047fe823f05ca0964741823d043a178c54880308807187400b80b7087e394c04d868724da2a0c313862f0b1a026400792030ade15b42d68e9d22d619cc29183c9080612740ad8e8f16e9148e8cf897c887f005c72986870606189c30e862f0132142457e87b706d206e47fe803088072e340c0430380ca018424d40178d0e005a118d185222d005e7298017029210fc24d83b90461005e72986331506393c0078303077249b424d8017056e440480b82e920a1005e0078e531c9e0c0c2c6825d043a088412b8a83002e49b460c8ead1cee0ee424d8145025601841eb83fd24060ca434186270c3a18cc317822b1ffa1ab40ad80312496059c873889b070a0d5c5bd8ae716da12848fe8fb7177a0b2415d81b50dc623a45b88195118e389c5a68b6916f10c0e729800f1c9e2a0c00b92030c4e1874319862f045616341e89281076a2c9c73b857309362ce415b8221043a01845a28ffd0d5a00c4421836906ae059c873852315ce2dbc1818b7317922dc401a840311110c0e5a28b39116e2dcc5e485b3006a1a7200bc5ad056e2fa2007ce5314ea003c319862f002e093c2ef82eb0b3a17742e88c3a802f1a1c007859d0ada175c34086331ca62a0c7278329000a00e4285850d24264a042ee85090ad21744115847907aa0f4425083fd077249b44ce849b249604ac0a284b902fa4244356800721362c7c13189a10af219443c687850f1e1cdc723847506062dac1d18889210e389c34c84ef098a2abc00b8aa486072fb4181855f0b6a266c0c2897a801f1a1c0074a7582923fba4f3d12b14ea0d4459e43b782da31a212ac15511360954190835b85820baa12ac155113606dc190400f9ca6393c317861d0c4e3ff4007824f048209542b986770b5649b411e85e316020c2c28b85ad238908f60ef849d12f9077e1da83592301003e6dd8e530da2393c313861d1ffa2a0c34186330c5e08ac15b858d001e16ac8758ead22ca0ca459386ad047a15cc59c924b07f21edc10e805307fa417401883d506b60e140ef84a123fa30ec5738b6d02b60aec0b381b50dc60c04474870b032a1cdc1db87318542238a1dbcbcd0aaa231c71341b58322314c2bc85771519003e2c68e531506393c15b86d10c4e187434186330c5e49b45e78681164e0f4472786810d5a49b454182b7076a3d9424d80610a462ce43408309065216348b28b451ffa08ac3ab815b059222841e98167047a12848fe81e3175a0aec5738b6f0e621b8c4748403001e0d441508c390bf62f7a007cbd51a1633441db81b5001d100e2018adf17b11cc65d68b39168a1cc44f38351193205745ef49e797aa057464647318d3a064415089e68d3b2dbc57381910d3a1afe1cc83a71ad11a76770869d0d921cc420286bf02ba2d1a5e7c6dd093a310461d44f989f2309c29148c3869e363a210c8bf1182230c462842111992f365a68bb7179a0b2c5e74adf9dc21b641a8819709ca2b7a5eccee10db2065c2728e2717b131be1258e96960305145804c6b82822dd2339cffd0ce615ca631d0db069a281262acbed24860c025f6c1910306261a45bcbed02ba32aa3d0c7a1116d314e0c88c42989b480c87588d12021310e4f3855d0ede38b434683010ca2295a4f3c9f513de279c2f38e4a9883159c2b7856d0282096a61dc3210c3a26767ca856d0612480a4cdc183133a14fc4cd4c378a1a0e3a5e4cc8706a23252474c935127648a447448c99792057463a48c78a8e150c49f47a1919a232445c88c70a7e1e82208c411056930be3ee87a28ca717ac329497d8132026c8a541b59ae2151c6b78c8d185e2f546b381b519a125ee4be853f12f51f760c181910fb9097e2b4857104bd30c633b8572984f46bc1c5802f03b92dc65b88d88983315a42b8825c97d3159c8e74bb997d2057c0b08bb88723101488283df188109461d78390847b08f41284b27828a2c9a608c2cb1045303e1a8834f1b1930262c683d28033037c00c4bfd92e20cbc4c14a698b2629a2129cd071a7a0b2c643423f84a608fa5f5cca31b5e36fc66f8dbd18862f941ce81b497872f0c6c14be39b06328c1658d12971b051488945bb971a16ea5e9c579207a401a5e2c24305612ef601a803900662ef25bad0611ff22dd25e1c34d1b3d2ed60b5816918992ece46891929763079c0f18ae6871f0e3c90d4aff85422bfa5a2c0cd16892eb601a803700662ed25d4c30f0bc5068e8d781a31ce1134e1cc84d29077174441d4ba7871a1d76286875c973b0ee480d40b781a6020405b8fda96db011c5b64b7396e6360a4a9c2a112a52e6660c816f19d12dbe0238b6e966303345984ac5819e2b125cbc2a70b5a3c625c7c27505612e361a8834f192d2d668878617054e2d6259cc13516712d662978476967b2d6459e817119a5074e0b681d297130a947134b7ba0c200bc0cd914496f30d445e24b69825e011c34e86b516d20d4415080a917512dde5bb8d63072e35a25bbc3a3073a35825bac50f0bc52dce1a88d4c96e30d446aa4367806e14441d1836696df012c0248cc896db)) (q (ReplayFast.packedGroup 6 0x5d22bfcc93196e32046628c83161e03341d1882281e318e40788caf040e39920d9c02d001e31647ab856d0ace3dd4128860f0afe0ef431581b30792394c8fe85e1246e0d741818a831c9e22942a98df503720d2a0d9c00f1eae00b42bf86350ade159c8d191db09fe394c8c2851906063ffc0d9910c8aff003c264865f095e183c0078f91067a3d5c2b6802d0106197c7298a83093a279c2bf862d1e9d197e0078f570c1e468c27f83b51ca6126c0a58edf0c7115fe4f983208a33393c06d84fe8823031c0484359a4d23002044d16d01110b961848f4e84ab3be471a41b384aa055419140f18cbe0c82061cb3d0f4500b601682e50296003c7ab857f1ca615b42b78e6718b203c41da849b03660d641df80c286b312bc36e41b3a0a207040d940c39772030a172c00f18b2394c2bf8f57005a17e4172860f0c723dd41de82090aa6146407841df8bf218d417a82d903be1042098c14106b204c22bfc7b1001e15fc7ab8f91005a2b7404c47b1801e15fc7c8833d09920c8a2bfc00f18b23d5c729860f1f2200b42fc80f1076a15bc2b38f751cce0c5c2bf8fa90936396c1a087ff22fa017c44e45bd9796057463c457f8bf2096c16c81bd0382154c31c402d805a003c7298c591eae03c42b785671cce183c158857f20a2081415b87c121c915fe0078c59005a3e447298f5701e20ed47338fa9093612f43ab4131a3423ffc3d840ef82fa02ea016c00f0c1e03bc8f8800f005a05f47c840ef805a003c62c8e671f220cf405d402d801e3d5c2b7856701de09747298c5901e200b42de8131077e2ee40078f570ace3dd462c82510c1e23547a782a50c6a321c6668d4b1aaa30ac6a9857f118e05d2098c00f1eae1b74257800f1eae03bc7298c5901e20ed424d814b1e9d03c62b3813107a213c407845bd819a16f23e0c5190afd03c6727926c81df003c58b402d8c1e0514092802d01e203bc3e04b179f220c24264832091932efc58b816d11912c5e0b8816d02be301a587c135025e31e2580c3a3073a379257fc1350276327257ec3e518b91ffe24c84970ffd2b9e79c8fbc95bf1ab40ae843c954b2c5c5ae85b316751f063e091a093e333548598c9293df27c429f89ee952305745ed42c5858a00c2546c517151a17d47fe4a8d8106452c8d491a093cf2a0c18186391ffa279c0a58031197e126a539c0830616056a4f9c5f90821279e31c85e3029637aa4cdcbf902ba32ea4bec5b31bd123064608d8092f70d346a349178b1a0972474cd0319aa16cc67b48c19a5214946b548b58b1a087412d41318ace0f52061d03311a900266b98d371b2e33dc62f80c30262002201fc0d91d3a018c01f47ff807e018c15b40b984fa02e23f6c0d9007d1ab65ed8c050b662fe221ecc93198a16cc65d42db8bf20b6c31c44339afa324c2178d64884348d46c044118bc618e41678cae8663142c28492730c950a0e19383230662203c15f850b05050ad61a88c9c8507192c4108552802f104415a80171ab508a616a8f6e801f08a453a800e84534004007c229084216ac0078433077213dc141843d11d2126c31983c31c32187431392030d5a0dd48618f8a8d5b16ac7cc830f06223d7c7408f5307f510f6259828384521ab43f684210b5610cc11486ad1daa480c1dc861d001e1a0c31791851f120fec0f09145050610f419483231772304c45e88c1119a27cc45a46ad886613dc1dc82291f1210842d5800f1daa23a424d8e190c3a480c7cc830906223d7c1fd81e1087a2ee447188bb05422cf2219c229084216ac21988e90d5a1ffc31780770c3a189c901891707f2021c7af8287235e30dc8dd49179f323d7c69d47ed810e056c07a849e8d5b10cc47484210b5618bc901918507f21ab414391af242910ce11484210b5618742fb849324063b542198d3b010e245c07987ec922f178c7388c36845308a4129c1491ca63fba114ce530d0610842d5800f04a613cc1818b570c3a189c0be833d067e0fe424e815310c60f0c11448e98d0e393a129c6830842059c00788e9122e19d404c817d067e2ee4158897b077218bc319924b093e46142f091451d0e1b04476825306a20a9457f497b922e10840be8d3a922f3bec21048eb9aa205845e848439086321a474d199108f429469d47ff89e62ebc24d478f879e23ac1da87ff06ae0fca114c5e3045215ca1dbcb0f076e308227cc58507a510863438e5314ea394c727800f0f1e15ac6fa8e531c9e1e3c31386830c3a003c04c84f91dee108404c83291772128424e89a1215215e42f182bb061e315227cc00f0f1e394c34180990c66393c59c926d15060ae45a2861d0c5e059c1f0817d09f2078c1288ae716de211c5b98b71179216cc1d3803517a2279c27283ff1fce30ca423c8b7108e16cc5f548479792210e0ae8bd08f1f394c30e8e4f24da2a0c181800f0d02159c3c7814500f60ed4423478f801e394c7278df51ca6187434085671c9e49b41e985ad001e471477b86330c4e1a0c24e86730d3a108660984208d3b318c53d46738d062674191456b82f63e22291c56b07a110fe6078b3e880716442ca891684d709ac0b0815f176d09ae5eb815d191d08fe2b483cc847b3a1c53982e481330c24191401784d63492007c0171ca6003c31980991f6a1b442ef82e7048a430a04cc0171ca6026c34383031506189c30e86330c5e) (ReplayFast.packedGroup 6 0xf5c3d887230e360204599837d238e081c100864e802b2d3c21e81350d5a2d1456f8067002a35cc3d184e50d7d019e7058dfd09ca1cba00ac1f90b6637cc0258b88802705043098e1d03fa004c0b380b7078620dc1f7808721da1a9418684770ba63e2a009c1fd1c3a05041e183bf15ee12341e28613034a123c22881b5002604bc0238c9317b636046b2877b018e05741d186c9118e019c57582c91a2207bc1778d2880270f0c1df8af7091a184c0d2848f08a203341e28013180a33143bd815d0d8a1a9c1834013819a04bc02383c5077e2ef40fc85230b7a2f0465b83a30d421a6c34c86ef0d4e1c6c3618115001a004c00a809301920d94115829d190214fc3b181d1190516f609780470ef60574364913d17e9148e0fc80cd025e011c1e283bf0a462f0465b83a31711148e0fc80cd025e1dec57586c507461a9c5fa8307854a02520dacbcb19aa06942de835105420a941a78cd90bf633bc3168c23061205f40da41fd828223a40fe816d0e9107f670e86130282069421e803511d204bc02384510ef61b2436183070a4635cc6c080cf074e1a6403381ef03f634446948d4705b2093c0fe4523860e050447484511c3a184c0d2843d0ef61b0c369812f168a2b7c0cb8d7309ca1d22183c14111d2114470e8613034a10f43bd86c50d4e1b2401a812f019a0c1c47480470a46382c1e483cb15ee37b489d81f703e2367468f82d9049e412a291c1f91dc20e8c1e487b6860f10f435682db854a1b82120c6d30daa1b0c35391030229069616d906e828306943138e1d0cb6184c20e8fbf060e41f43398f951ffa36ec1908f8d02820b0409c815b110a2b1c1208e6918820f248328f210d55090624386130ffe05ec120841f0a45194679083f4836b3ff490841a59c3a0f14313861307860efc20e851b1f2a3ff40d28f8b02b615bc0da8307189a0dd46358138860f093470e430185761b8c38b8300836b196c3ff824c834b184c70e841d24ae189c7fe8f951f7e0efc1e183c502a606d440c80a1110a06940cf825b0df906d670e848702a6184c20e92570c4e3ff47ca83c3077e146c7df83c507fa234441b8c6b036a3c8435582c1042722d437e41b58cb60aec2508329049a1ffc3ab833f042606d418389c318850c1e15d81b50f7a15e432887851c8e0c1c0c8890c836b0aec3de85790bd21a5c0da86e28f7b0aec0da8906816f02dc90746e981821ba20ffc1ff1d7d1ed609a87bc818b03143da47bb895e1eea08bc12d022d22fe09a8b088fe3081c3f844378bb210da1b5c61306d506fe2a881be8d3f04cc34f403d877200f2329c8cf117e231426388bf119a231432988b8931b05b40b88c1c930b18b4428497d883a178c7fe8a7292f730241914913985a3572428c48f23f50a26196891284230c241a140818102034c5999065214a39bc14482108c4304b4575441fa342417420f84768263184c09882eb0bc23f84442415182a20c34185814d10a2188233fcd7f0cfe2d2a4aec26d12f6357a463ccd5151e324a41bc0d724d920961d7838c8fff30c42c680988f9b057c2dd47c18c723aec2fc83208f6f37b44be8d648f1f1b743c747a789d62a6235fc6bf0db51e8e6b983db1ad51d267048f091afd14563a485148f43093c737807103891e0e7ed90c70c7e429232fcea91d5e228a2b5c50d0a1615b490a4519a4a24292157c2af055a01ea258c5171771030e10280c2837f06fc3db43cd8b262ad411ed0290b7103c62bb857b136d030e11e81c8807f035c7af402d95fa37ba007c02d001e3d5c2b6860f0f0600b40a48ed51fdd00b6016800f0ad63e42016c00f005a00fc1e580c3079a3e445328f570ada183c7ba83c501e2431c69d8251079212c43d343cd906e09cc7a340b782e205b4611403f805a030c0078c59007e47fc30780b7182500fe01680c323fe0f341dc800f18b2419c24c8f570ace476c733860f01b203c47ba82b7007e2d242fa81b30f410f36007802d1cce030c06c84ff1ca62a0c15b40c3801e3164016860f016e3d5c2b68f9101e2030c1e284b1154a0f32258c62b1ffa145c187849d0c410f3601680f1001e3e440618c59078a128473383cd096214644c6895d0f120a844c283091aad1466016800f18b2030c1e28f7504a2183c05b87b0879b003c7ba8c5904a2183c05b87b10016262a061c02d001e0f3424885191bea13fc62c83c109323d5c2b38f7504a2183c05b8e671f2203c424f84250ba6145c3a79179018618d47a740c389fe197c31c87a3040e238c44b82a101850f360078c59005a2e740078f570ace15b4016860f1f2203c41e68e53230a14648d08df5151a335c18487c122f11ec656b925f24b51e9e6e78c4b195a339c6e68db7160203040ba45f786460c8412782ea81e3003c408802d0c1e3d5c2b780f101b20b8415b8dd91f522d84031803f0baa17dc0d3889d150506ce3d18dca81e3003c0168c5903660ee480d80db097a03c40078635005a3e446fa81cd0bc23d3c2bfc24f05d61d5a078c02d03660f040078f570ace2bdc7ba8c590772406c25e849901b60f144089065010615bc1288f91067a183c6fa81cd230a174c31c897f01e20b248be82f5114a20943d3857f0f46197a3d3c7a70f8a48a43e6465f8cbe33023d1c15f195915fe115824f0afe197c0af87ae8cbf38546be8c6719fa384c6fc8b01019a))))) (q (q (q (ReplayFast.packedGroup 6 0x189c3178bc51a3a1b4430b8015053211e4250841d029e05547df87ff18de0f4419082bb054e2d64790858f06be043c05b81911436037c042813102263acc19c85e914e104c64f7832b1425044e4fa8a57069a274206fc0a1146902de180870d0f2240bc48340ab9cee0c8a04dc0150012054c0aa91ff14ea0c84191824b07a20ed404d8e251e4246540c087b1028a0abc0558a1b012f025c4cd40ab9236239448e890b0af2152204dca75001240e405783430c2e41f40ef8130812f1394661815d180502166e88c0b07be0f6c0ae8ba4802b00241dc9067002a162404283ef18de2e3a042c0090772419c04b80150b1202ac06e80b70eea20cc1028ea101be196c3098487083e0f54124808507d6026a06fc5f3019102de03180531c9a0ada057c27304fe15ca055ce190c7e3ea200ac0af00120ee483380ab221e1a2c04b8015009a0fb473e80c8802b0ee4833910f0d1620bc05b801507fa0a6470e84a101422682064c613091e00f205bc3890b4e0fea057c0090772419c055809703020fbc05880ae815700241dc906701561a2c33a809505623e6419140ab80120ee483380ab0a520c2475e8098815f31bc15840ab80120ee4833830901321d5c05590171f5102ae2fc85290c2600f41a1805323dd02a64c68cfb02d23192050c5791d6240ba04bd1d3012d026e1588b8f1c99025e80980090772419c04b910f0d1600241dc8145009e119c3ba80dd10de05543e0409788ca00241dc906700520ac452080958a5219dc637402984fa393200ac5930b22269a004ce1d001217442ef85dd0ada175c7b180150cb61a2c31980291cd219cc7ef857f251900a670e8015091e123432d868b001217442b485d70ada17742b8850f0a1a0f1434092570ce61d5c452825b037a01ec20681131cf2019a00cc5d70ba224f431c40159c3a00242eb80190c9606941e28005007214242858451002a001c5d18abb16162bcc20483a3008e04bc0ae869911121b0c0c5877a802b002400c864b1c3a0f1400280391ec6114405790cd16862e8c5798b85019a102458081350029006600483bd15a9004e78e826504d230a2004c0131c3a184c31580190012013c230846500523e541e491d306ba0202014c0130c6a18bc00c800902f609b4014408186423efc16088a48053387400c8009002618bc0bc8465219a059c044867e8013387401483c9078a004c31a8fdf0032059c315862f091e184c1de8451012a060420e83e91f7e0a0c3ab80810456026c1648aa716622ce4004809701520a8405040a99aca3444694839f1045028678b8c3d056a0f7c28280a8812f31e466c8cf1198e332c1cf8c10812b387401480130c6a3f7c00c81670c5e123c1de804d166605f40f38209040605448e98321059209b466a8c931a8e038c36540299c3a00a41df8013003218ac3178613077a025441b88d1082a060402f841d07d2054c7df80990eae3e041618552812b0efc1e1862b0c2610740a781531f7e11dc049c3eb14720282014c0130c6a38747ef862f0052022415a8351011f05745f040899522324a014c019002618d470e8fdf0c5e2d1459c816708a200a466a8d7317b635fc120808880532d1459c816708a209b40be80291e2e2ca4044c4e5032d0206104824f045100a636986d50d861a9c01491430482308a014cbc10ef62f2a00cc0130c56184c1de8e1d010200641e1808f0aa602248b2852d0051023e70e8613002618ac00c83c311a202248b283eb0053404c8b44019802618ac2478613077a0064009862b10a2004c309862b12fa184c24380130c56153404083bd0126022420f802920220fe404740938c26004c31580870111006604480830031020630980130c5602042a883bd091e161470e83c90696093c730809701110206009862b10a2004c31583bd0a96020430980890052023e1c6806680330224043801881133ff40ad830b1f7d020600985510c5e123c1de80810036103403d80b7185d020600985510c56123c30983bd11523ff402f80df0156056c185844e80cf107423b401580961a6c02e871b0e52024a009ce1d002a0f1400984650c2605040d2845107860efc033816701120254064808f1afe05c40b98c350102357a064c1671c2e05c40b98c6d01023782047cb01011d02564c28afe811f07e4066804b177a442c34c869b0d521c8c38d809317ea0b6c65b408982ce37ec0b8817318b6374c040c83701ae0fbc0444067891a387400a83c50c2605040d283bf177a004c232848f00ce324c5ed8d6b1aca2ddc09a815d018e012c33f883700360f5c0f380d080cf184c0d283bf08ca123c0338c05198a37f46f6813502ba012c1cb808103ce0a7c151801b0bf631b2040c0cd1711019e06683c3077e2bdc30981a5177a11942288b0103f20204033808f00961a6434d87230e36024c5fa815d196d024e1aa901506f9023e65c815d17ed020607684610c26020457f406783f20334033910b0d520d44152834f012a2f840348bf280cf03b423284610c26019c040c62d105a3e5416790ff04260b1a033c3511b250056009848f002a059c73c40158282004c2328e1d0c260694247848d08a22d3c21e8135006a1d2400a83c90f6e019c6b987a31b0235ac06784e5011e46da033c749019a019c7058dfd09ca0f6c3a94067969e07e42d98df3009603441aa86990d36) (q (ReplayFast.packedGroup 6 0xc8c3dd8db482cb0dbc1ae81651ca2090a0b2c35d004e0dbc50a859902ca2834266837713921a142a285430f261e6477a8049099a15e430590370b8217a422d845d02663c1420082a907990dbe013836f1ca6182c1978383099a472a1c1ca6114ce16643bc436f8c1601ae19783f0804f009c5188a2f145a28442bc832f07e216fc2e3402786ba009c0358a4684db29ac0edc4af0f76076a035ca191ca2288452284af0f7601ac25482cd03b737e4709845907ca33f40bc8c6680d7054c0e684250af2184443d889d03b627b41959229200a29e41368a06804f0d741b7860b0c2239441c18857149629742cf84cd0cd21e6c39b81cd095e22743dd84250846009c0ed89e910ae1024136806a83b716a40ed853880d7296c2bb855d0b960ff429e84fb00d644c2204ca530642280c8508f688707290c197860b1d521e5c7168715237227848de89bc86df0d741c18e5106de090e524824314a10dbe1b785930af2182c50684cd206e17a4507436f8c163aa43cb868d06de3aa43cb868d205a40bc2f4836709422124204436fa00e28042f4836e87070cbc1c14409913606ec5f843838c160fc41c18a1c87e315e42c98ea91ee21e5c2e1908487d307049334383899a1c1a1bec5791d5215243cb868d0b450dbe80391d90952394c50043678bd2179c527435d920207460e8904502aa07447298a351466284c43389d9144612a43c4434b8bb618ea16dcdc719ce11546e641d182aa284c51b8a2905b6394c0e8834b14663ccc3058ea90f2e38b438a89b486970cbc2ce8e770b1e12dc801860b1d4e1e5c511816b13f50cde2b183e682d7105c0b542db9452182c1a583371d4e1e5c716835c856b16a489842298bae0ad20e8ca371e6628d40e88a330b2615e416d8f710f2e17a4716868d0f0208a21aed1b913b105ae2f8816a869f0aec015434b8b263e9a18dc31b0cc90d1e1b7885886732fbc0b08dca860f1c343c8902e86032bbc0ae8ab685df20fc6c341b786420c8c16081b705d50bb62c591da85b7074475442c78ada07841fd42438e121e4a120c24109ba090a161c1ed03ee34a215ac5d10bbe177422242af83ee07e46c442a3840e070a14fcbb31b76402a03bc07722e10a768c98891041a18f2121c2431af50a4630f86290286446a141d1e31aad0a066d0834d1b09049e03f812684ff2c34606427398a205a4676426d8a962282122c245194d092645085850eea0f4a122d23d085210ac65040c3848a030a000c29500021a6435a80031f99090e2748d76848335ec2718d748473189430d85e2845f071c12b421388363e1a0fec1db05210506505814083a3182c51441b5836a07420a0c235028105ae15e85c882831a2c0b5814102aa26844a28c151b9605540fe88c509a237320fec1830952394c4c8414182d61a2c0fe8a351b96084c6e58dc70282243c25482299ca629320a0cdcb065e394c0a0892b095229b20a0cda51b9a05ec0a041fd82d61a2c4d08dcb128a08a44c3899f118a0cbc6d281fd068e405c8d989568453251419a83451b4906f62bc8593106105ae345816b0379085e2c088308427394c49442039c5a1a3410b41fd9116472a00cc2f7003107460e884e309ca37fa0dac4df036905460a88dc309c637220efc21d0061074670284ed1c1906f670784e31c25054626f815082d7137c0b541b589d213ac70041a5836e0bb20d0cfa91e5105ae2748e1082a313a46e2414188aa339a098c00506ce1bcc58a411381ae105206fc7f91186350206ac0d502d605a462740d599d605bc60e40c9800a0e8c1cb8b82815700240558a32816f182411740ab8012025e0c88904812b0c240c0402b865647b200cc2f500f50056013802a801300540048019011f00141af91ff251900668e98009077200542eb85dd20ce006492b910f0bbe121c24788330eae29d437b401980120054075800506be49ec2eb8569003216744488ebb0cb647fc1ea401981d600141af868b147603ac284850b0ba2006406480530c822262040c08f1939005600a8e1c80d746848d14015802a196c32e83e880cf450c7f28816802b121c04a80670012020400a91750b5e0fcc637845f00d502560338095221e1a2c0048081002a1fd41fa845f08c601ac12582490f1e0f442508fdf03423efc7ca8321016e025c4bc40958102019c00a800901561a2c33b809501bd02ae04080aa812b3f1c13e86628103019c00a8009010219445ab80d501620adc158820b041a05e4089408180120204856820d0416019c05882b102fe044c04a868a8227184c31c83f11cf902063ab83090bf2019c00a83f50706118c029808081bf1a2c33b83f881570c2473d8edd0689019e24380668137055419040858a56160a033c0150012021420e806b0496090c12480670c4e1a2c317851d0c2e26748d491a107a1019e04280670c2e389418491f080cf02140048dd7083a01ac04d8c6f0fea019a035c32724aa0c8a033ce1d094202140048dd723fe005480883b5015616a429787b10faa184c24782af00ce01ac19340ab94ea02140048dd723fe005423c8fa9178a0ac42d8861924ce107c82e806b0f62194c04b898a81370c241a3809904fe39da042c009010a026c14081550155026e06a91c0810b0054004809b0d1615941588249010a1b744ff897a810b002404d868b0aca0ac412482390496) (ReplayFast.packedGroup 6 0x2b32053c6df0e36029a209c5dd039908ce2098007000a0d7c79a803923362e1c7e28232882701240238af4849f093c3f844018ae249bc73243cb8bae174453a91a70c750d8e0768516820f0084030810686b728ec94189b6858706440e8429f84523fba134c12f02762be20eec6c106b607720e4c9530c05071e21686f2833b0b0c571415397d2095c74f81c6829f1bcc0988b82823f0e5c1d08b7c823b039c28b410d8012003a061c19d1d460722040c10d082500be08e802f0802122c06180ab03660474040814b1e521004061811d091602ac01782770802047424580ab24b2218c040862d0c263efc31a802f078a0f2c1e4851b21fe37046ab8d191b9e36b422b85b30a222a2a08ec4010c260204017811d0be618dc107829f1f8504760aa802f0802030c24c8401023a184c0bc8fc2823b10040178081088a38748e983c507920d8c250840d08a2112408e829f02aa3ca4218826903ce0c845988739029e054c08f8dc689330c8413b449786120c7a040c081005e132222ec61309163e72040c09b092e417c22e802f02f602041a68da4892f1004017844f005e1004225844516721174017840108a2059c040827705c206cc13b8ce7195a34641e283c9008e1dec0f98dc11b5a1b2422fc0cf2275020604091ff1b15058e6e58bef02c632b222ec02f08ba1d5c4ae445d805e3d3a22dc3c504ed0576651815d17c9115e6e684e51b81114e649815f1af9113e2458f12889702ac78944498c26127423844458802030e309905f1526030a132c863241222b2086c2650219099e6978d4904ce30fa1c0cdb909c60e02017c401087a00bc8e9868a887b3a14200441f879e468c28c91a48723173c2e9847085fb011c34f42ef81c61f2214fc11d05f100b614f802c85971f3406f429f87b60f7c62b428181ae0fb48af426987b22132119d13305fa0e846f341c3874a1014781829e823f047c89983a11b4d068e247848d00f506361668a26823f054c0c6814f023d06361d2839f1b51054e02480451849053e09e81351949047e899919b1b8a0f7c622411b98e205745e3410d84d23092085cca502ba2f9a017c401005e024e70e910f02fa16ac1fc817b0e6a0fec0a9814f20fa218c31383c3077e024c43c402f805e1a1c0c889fa805f1a0c343802e818704340858fb5023500be2008e1d0802185c20f81a302f61a042b68179023a047c850866708a2059c24e8155064200bc5d58633091a189c317875d10f2441c17791810d3a0f145f18ac509ca134c26b874d0e4e0e42017c155093a100430b86810ace0a9c85085650cce11440b3846d0a5e00bc1e2823315ee070c0c6862901860bbc5f187b509ca135c3a5874105020a7e1d28480846718941d88ba6831b2cc485081c30c522ec45e18281032206342dd83a5006a03e44358f0483871d7431e83d9071900be297856d153a404414f88d1075a210c5f482f9071a191c119802f0386138c16541a38802387430b849d02aa053c39a8477075e189c317875d03460e3220fc4011526417c20f817b054d107e225852f0cf10b2e65282cb1a29106e20d8448882f371422b8ce48827348c615440d80e22172204c14b093510060c881d687e30c7c11a43cd87fe2af21c1ccbd02ba2fea1c0c4ed1b790df630a85ab0ae6087425688a486cf17d42a78f6084e3114c22c8ce0846728145ee41db86122eea0ebc155004f009c25e835c82d7182c1978ec902d61e5a056c32f0ab502362dc808d1df9009e1ae80272416009c1ae89cb046602b452f89e914ba02b41ae8027046639440eb8a150666215c15085a114b6161420581cd095e227491b85e106ce398c761926104e2076c85241d78816215c28585a721263b0c1c081d6815b0d74056920b004d02b6013835d139602b20fec22303f90dbe7d4877486cf1b741e78e631d85075e25789c71bea453a056c02706ba08cc0568e511ef23c3494489f9150e3a9c717887113c102b620585a707f202b41f9861112b20e1445281d7109e0c9625784fa83af18442a681d721f107660ec854d19c508ce1ae8027241608ca154c5d91da508ce1198a4504662864119802706ba394451384a90f12272c4f1426d82864082119c02706ba08cc50b8e511396277c3358a248467009c1ae8e5104da284430589cb05523aa43cd87970e6e1a3473985e90bd60d9c50089e5222a08cc29e8f8d13810aa619989d284db09b44e585790a92275a136c60b13960cbc1be41b784b60c92013c35d004e06dc0b28a42836f0d7401381b704da059452a426d8d0e219c516800f09fa12843c489d6836f0d7401381b702ca285a0dbc35d036e009a0edc1cb0f9d06de3438f570ada3e441948f750c1e394c0b28a1d144a17a42548417147a20f430683770aae0af4257889d0f7627f427e8db301323ddc24c8497105606dc8be841310990596343800f00d712bc27e402782ca28c40b28a2f02ca009c5088a2b0b3218240358e5303b629ba035c60900d5076e197877882cb05940ed802706ba394453f8a6b15360ddc166826d094246141c982a884db29fc166826c855312840af84fd14ea32e20edc35d02ca288472881db144d090e6da8db108aa33720edc4a9059a076a0b2c16514860594013835d143e13343c9879b1de228fc1bb89c90caa166c29e81cb04861eec6da83211f1a45f444f889c8487))) (q (q (ReplayFast.packedGroup 6 0x4041038b751f720b2482c8b1f0d361aec07b80e109d22d7a070c0010a16038449b4101a12a078408f814c814f18c4002835f0ad20f548cc859d014d03fe002835f0bae177428485d1040e0b645ba40f7800a2e4457680ff1609029e0038aad00021424285850f03aa47fc1279199212a08ac0f08b13023e03dc08080a7026224942a08922814f000400280390a1212d434d8827014e250c2518b1882032e6c2748b9481ef2ab42848921126a24ac4138ae4805300040c786310052196c07b4085800a14245558b11152a2d92014c18f000e036c1e283fd21962ab408e80010bae1744042810101ba082c345829d056e433c43082f7053212842eb856d10ce273c3408e79005207940e2892a8203047486580db000e063c04283c50ae215a412e8631035a00040808b5f09c62d8a080caad0a12248449a882716c9021631883c50002175c2b6850b0a1e174409b80dd041649ec345829d056e0214340822b04fa0b240348771214e425458d81e1023e389c0804137878a175c2ee85710ad2174409b82d904b619cc345418f831e036a080c00506be2a8c44a8a9f155e040455c41c58a12142c4d08f5b0af2100c2dc876f0d1a3a4c9118922826f15c42b4909f04f1038600280391626047c59584291e09036e5c981c5023a00043df8057026e038406d41c5955a0474000800506be14242878921126a015c12788270f5218c469a8b94835b00141af85690a1e081c7c9411d835a04742e885d70c7613d450541ad8bba047424f84f5031f175c284850b0ba20aac31b411f823e00120a7c00506be08fa07bcb5f16ca03dc570414d800e00141af8b6515c22c4457d824503ea221a08ec00506be15a491b40db800200145af8f1b15c1032e09e8b02810b15b42b883210eae13843f74001819600141af8569010a00047ef83d4800302140659071000211cc53a4001819602140a480010772104c24d84270a161434909800720e20144021800501b60b84075847d0fba07440c7814e81b7021408e80010106036c2b88e65212e430a08ec0050196104c0558085029200041dc849b087604741af856907a904760658085082602ac82782dd062e0b0c08e40858002177404290a9078a127a042c001010a3d040a6859d23310536065841300020ee40558085107610242ef8f4106061fbc2fb40858196104c0558001077215b40428301029a196c7ab81ad0ad23a641818862835b040c2ce856d0bbe14242b4850b0a1e14344458e99089a0c0c541840910e60714567414d8196104c055814d10c612cc181414d8196053420980ab035a003c7ae41ad88261a2a0b4c7ef064105360428301000215b47ab81030196104c055814d03a2218c26184c7009a0b1c42f414d8ada3d5c081850b0a1a032c20980ab24260ee42eb85df0ba2222c1fd804d007e035c3f78321003218e417580eb051d02161e280018002032c002835f1fbe08fa000c14d0196104c2eb856d0bba177c285850f0a1a000401781690156495c24690a91d0e00640ea905901a60fe40424169800a0d7c2b483d1000200bc06585df0a12143c041816908260004285850d0196484c017814d0bae177c28785d10c720bd482c86411c8a0cc428982e11cd505a63198e870f420baa000c0cb0826175c2ee85710a16143400080ab091a123c85481d508ee0e3453e90c701a6429459982ad221a081c86140018196104c2b580010602222c0b44001819615ac285850d242605342098fdb035a18cc0ea800102d3040c00781108003426c1348007000a0d7c79a888b17162d445c08b9f15a22c1c1ee81fb02d200020d6c0cb082615b47ab81ad0205053606584130c6a0ef4317814d02920824800849a84133bb41e5414d8196177c284850b029a032c317856d1eae040c209820921520c04055856b11150826065862f0ada3d5c08183bd0c6a104c2eb85dd0bbe17440d680ab24ae123c74387ed01061f0c20041ad8ad6222c5d0414d805e208493940cb835a104c002835f0bae15b42b885df0ad2142c287850d0ba20d8407380cb0c7629dc02b881d077603ac031807511a208241ea825b00621cec22682e7212a3e3c0a68374819706b44a8850b0a1e425c8d390f7084e2d7c82c90a7085a032c58d8233009e218c7c74233800a0e842eb85dd08e2001c11981e103c9032e216850b035a1d6417a8509019510b60d689510a16143c82c90a7000a0d8487b8b5f0742425c8d3842700722e4c5a08a7d085a2c6c09e8f04885b104c2eb856d0bba18c491c8f5708da040c0e8888b16c50d860d684130bae177483881d500a6495c08381e5045221f41e28b92852f0824173873a8467001401c813d08fd06b62ee849f0bae17440d690a904660d8432d81b70c7a10b414b909510c63d52216c1ad21520d842eb85d10466196c20981b70c7a0bc42b685dd0ae214242b481e10d161a04339832900d21d5c0f282d904b60a640c88a8112962a121f9c4c3098e217a0dbc5710bbe15a4075881d2106208410487ef036d0d8628485d70ba218dc285863b04660aae7858f2c8467015c0d6c4130bae1774285850d078a07545c98471117e07440d6912507263d341eb8a7d0f06431c34590eb050e11f411941ad8bba175c0ea847117262ab4002856d0a120fcc0f28fdb150221f45368a6306c204dc0d680e115962b445648abf0556) (ReplayFast.packedGroup 6 0x35f46ab90f7021e25741848d7f09be02fc01342e585ca33540b68d7e85cb059c6bf817102e630d46af80ed1e5e021c172815a86633e3c0c98088860304bc09a8cd51f1e324a174c4df0dd10b7e26f8d7e85bb1f6c60f42d78612311a106c0850c1e395475d820d1eea49ca168c4e51b990b36245800e83cb184c54981e51e250b1e3078169061e0d041ae817b15250ab61958ae700550aae19d85ad24050a460428290853f179c739429d9c5a1a343d2802a83bf08840ef41338266038c3bd842b21c10a5e1fc83f50b4e484a100c201232d09c672a880c8487090c13884168523184c2fc863b059e08ca147d21711fd046e53d811b1539030e06b8ef680030004061426d800209b213ec00106f909ee000829084f3000416b42758002482211cc0010471069600081a484d3000482640af800202ba12fc0011f2909760008f8a84b700048b64259800221e2127c00104f501b6000806c846f000411b424d800210da04ec0010139092e00087ac848300043f9423f800220aa119c0011f7d08b600091fa845300048fe420b800236ea104c00111190816000901683fb00047bf41e580020b7a0f0c001101d076600090ec83ab00047fe41c780020b420e2c00121f906de0008e8c835b000482d41a9800218120c9c0012039063e000902282ef0004711416980022ffa074c00101d105760008572829f00042f1414d800219d45d4411b82ee046a090c12114f505262c98fcf205d04de26d81d68263000413a412799f205c40b68c1a824305cc54e410382ba040c45b411f865e23e208ec67111fd040e2d988428203000412580ae81ff0a9c88791de81ef0a2419788bc81e317a481640eb9d96240a070c001093a3e5206dc5930b3e2462068c5d50695032e16689968193102c20f40bf889e112a055c4790481029e05f812681331a2422e408f8b5207f202bc5a903b1010e01c80d0807b0afc4b2402987222622012c13d0ec9001e2c0837a800b03741dc886e8003000400280390bbe14242878029007a0264055808f0c5e0094032804f00860144029805f00c2001c13480e10192029c1738fb924f208ac02b84f724da389c1eb80d1155d015e04c80ab0bbe00f405382e70a12143c7dc8056814f00f404c80ab004a17bc2ef82e905d642ec40f4025813202ac2ef803d004a0b9c01480cb02920814419856901b6454c209808f0002142c28689511fde29f42438493071a1a2c007892f128e24641bb8b5a804b00a406581490132009441981e701323f4c014808f0c5e02ac7da905f04d2029a012c09901b600a40658149000a0d7c0828057004a03648a540db8052032c0558099007a036a070c0e103f607bc59040e196a607b459740db8292177c284850f20de0b9c7dc82051066015a065c0ab013200f420982e92176177c175886312d502ae01e80290c662d9a053c007000a142c2868427090e1bcc9098b83213604c204cc03d0052023c31990c2811f2d9c01eca0b00523f7c01e4085891602aa01ec4a10052175c2e8803d010a0ff427880ab011e03ac31c865b0d16032c04c408f811e196c014808509e202ac1fe84a10132029c065c001001e1f2c49c892f098a218c46540a789e2093204cc4790002142404c8103001e24e44a0894d09de1e1c7a540998a1202642858eeb127e24dc496894909de182c2f3875081331e5c3ce868d08ea13bc2e6408f807a2d52042c08f0052175c2e8803d0c7213cc055865b0942000428480850352026400787cb127225044a690a310c6200a042c03d0bbe0bac2b6808f0052175c2e8863909e602ac32d80010132003c3408939010a0c8204cc5d70ba200f404786390cb6223c014408f811e00f43578028807b00a400085d70a12142c28685d10c66052c31a80ff013213c41dc893d01562c6c90980c9014e00f402787c70f8a1efc003870f0242062c0c98aeb15e1029e1e2863501fe18cc2b8856904b600141af850906b50266014863501fe18cc000800506be14242b480991282192c8ff83d08133001479b8b1c810b0cf47ad4029805229dc04280990196207405340cb8bbe01d414b4099810a00a453b800506be15a404c82291fde041c03a9071103a0f4204cc56d005229dc05380eb010a15c42e885d70c760f142b48a9704b6196c08e868b0132480a053c0a7010b00a453b800506be15c42ef856901b6021474387c3019634e440e80eb00e244341ea40cb8052021453b85df1d0e1f0c85d853d000215c42b480cb07fa03ac1e28259155a00141af85090a1623cc47a88ef11ee234c2f68893112a03c42c8822d0a29032e5c980da810b036c01480cb14ee17442eb863b000a0d7c2b480e11a7220740f383d503aa001c84a81e1010a2dfc5c881c715d9038632d8b93078a06da06dc02914ee047400085df01b63a1c3e190bb11e1036e0148a770a7a17442eb863b023a000406d8a770a7a0004002835f0bbe15a4285814f07fa207441083d5233224dc49c88f10b3a16445e9893a81b7177c284865b126a1efc49d87fb02d1021653b80eb09d22c92014c029028e0a7c01490f701b6425c1e2825f010a18c45b340859122021459a40db8052029e08e800100ae41c45c987be805300a4002835f0ad20f54014811d2196036c0c781d5212a078408f8b13014e001c3188001000a00e41af85d70bba1424285850f0ba2)) (q (ReplayFast.packedGroup 6 0x66c830849d038d029e1ca83af02ea35aa04ac049010a012404a8b8d19a902566bf810f04c20d7402480bd1fbe324c022809f02ce139404a8d73078a2f6c05383d707ca13042638d6b12663dd412840a7a23e029c35a822b0d7a0c7c16480fa809335fc6bc813d008a098427186e90dae1d0408c83a5009104660228d79027a138c37486d50d4e02f40608d73078a44bc5ed4049890211441ae404582ce098405f804519aa05ec6af8d7f009235e427181d108a203146b983c5035e2572062c4e3027a0f7c1d284810e7a1d04373915709b101260228cd51afe05ec05f809f04c2433404483c51ae613941ef81d10ca2286a022c02f0bf202fc0608261008a351c0d783c51ae601246bc8fdf1926355c1678d7f15b613941148d6b08c60742024c0bf008a351c0d783c51ae604bc017816704c213b41d281d108a2120439e86c30ef6324c8d386a304810116097802f017e0304022816704c201247ef8d7900fe35cc6ab82e315a603143648119032211440e840c5a1ba0efc6b2407f825e059c27683a503a2114403acf2502310126178812f017e059c6498089216e1b2435b80750092067203ac04500f1012605f8089078a35cc017803302ce077413180c51afd010e01788e28073066c29840338072010c6498049006635e409f816702f605f466a8d7f017a30d422a84e3018200ec5608d730d860f143698089032d010e0198d7903ce01d40b3803902f605f466a8d7f017a30d422a84e31fde110c06084271aca0e8417e403380920bc40218d7f0066335402482f102c23f7c649816704c20d74541842709ca35cc1e28089216500ce01980ed1fe901e61e283c91ae6117c6b2403980920bc44ae4033817a00e45ed8d6b00920bc40f3807504c204ec06380331ae60efc6b286f3084e3fbc8fa8a83008702147a74033818e00cc6b5804b073201e41af919a807335ac02483c5079235cc6b2813b019e010c01c40799ad6010e1ed8d7e8073012c1cf803903ce1a6439186f300ea01e413087032336010c915404983ce01d4038807902ce351c4268207041e34a46888d81033201fc17483571ae606c46b5804907923594210835506ca1c7c38c86ef0e46366c878826307ae419456c4049918235cc0678d11006e34a402482611afa02fc1c3912b025e04f409a8cd51af2324c0728693088210848d185210a662a220d8c1671a8e0d5c6b9835b040e344401b81e7041e01fc174807100f201d44268d290092033c77086d906c236040d883c924690d866be80bf0f4d06c66a3820f00fe0ba41038d11006e01c403c8075109a34a402483571ae6033c0f3835b0d361b7c0b381b1059200bc895835f89ca35fa1adc12f027a04d466a8d790fce324a1abcd47041e01fc1e0820704c20f1c1fb83c5017e35f42108d7f09be24d2174cd81074e0e8c1748d7280ff351c0d7807f1afd06be04490f71aad01fe6a38bdb018e081c688803700e201e403a884d1a5201241078d8103ce059c1ad8d7900fe0e8c1ce8d651ad60d5c107820700f202f43168439230101fe0b381e71a8e083c6c0807100f201d44268d290092081c688803717b6031c1ad8d7900fe06bc130912b09be35f40bd8fdf19aa188464941af825e01a466a407f97b6081c688807100f201d44268d290332079c0b38d5f00fe30d40d7817919a90d6e09e83a909c644aa0d7c167041e081c6888bdb018e360409781af1af2438c364834b82320c0622a8d7e835f04bc0878bdb018e083c6c0807100f201d44268d29040e079c13081af011227c42138283010a10220d7cd11006e012413086931aca0e8c34d86df035e43dc420407f818e34a403f90550d6a1bac81242ed88ce11840e242e98782359216fc2e5032d0a5e0fd8ab0852b22c46b54261895e02f2118c02723520a5c88b41ad86ae44d2099c6d30daa1b0c35d877b04c23fea05ecd7d05be058409980bf05ca06b446282ed02c202fc1748133035a08c40348cd505ca0c0445c8d7d01f61aec36a87a71ae602f46bf423185ca22e414190f719260a5459186ff19a906b617280bf02c20ba409981ad04620bb66498491234d08c617280bf02c20ba409981ad09fe35fc05e823119aa03b47f640bd826a04cc1dc816105d202fc17282951646335454780fb08b21aec6b586d500a6065c05e8018852b17e42288294835b23c41ae85f908a206b46498295951e3354034846108ce357c38b814e835b469c3ad85fd0c6a45fc21089348267058405f8d7d05ca35e40d68cd51afe11540998c931daa469a0d6cd7d1af213a41748161017e0b9403482951abe114417685f90e2e06b46b5839b069613f4462434b9afa35e427480bf05ca05e461a80c100490bb627e88f085d30b240b0823119aa03b417491d5010a355a174c161046233543ac8c931afa35e4274842b052a106427e8a22852b410c27e835c846305843ac8c9305ca42dc6498135017e35f417286c50d861aec3698ffb0f4e10cc6b98d7f03a60f045ed416182c225741648f4f092e0bb43ab416192ba02fc1728f4f02c222e47be85f9061239ec81f857d021a232a0b0c95d1a8e04ec05f8d7d05ca05f40bd8c3519aa35fc06082e90da61b0c6bf829502320f5c1f2845108aa35ac1188d78817f35f422981611aae2f6c87b80e7017e1d3c4ae40bf9aae114c87b80bf19aa0ecc4ae40bf88a6) (ReplayFast.packedGroup 6 0x5c3e88e850209005e00f813f0fc6017c0198013020e014402684af1d0a005c14c802080bf04fc3d784a91ca61f5a010c13f00c2018c02f8065003e1f943ec860b00421f8c2bc801307fa04e420581ce820b04fc030806300be019400f80330fca1f6430580210fc615e408383fd00a60144026828d1c9a0a640e781388067004c3438013020e19f2010c13f0fc2007e0d780138026041c8ca40138026008400f815a8027017c032841500a60134925805f020e014402680630d1600cc71582b9051a004a019c05f00ca1054082868b0f5e04fc01783270fc208140194105820e1ebc030805f00a2008402680630d1606740828e2b23160acc009c01b00261fac40a410787fa017c0328107082a0664099419d88b606ca0ccd25d0f5e00bc2fc805323de0ca40aa8e5324b20664108903483331ebc0cc88af10aa2054455866b10e906663d7813f02c20664459885b103621ec49485790bd21caa0ccc7af033221a443b84a70d9d06663d784a5157a212c405866b110104ce083805f00ca10541fe813f00c2014c010801f009a013c03187e102b625e4184924b0fca394c0cc823502661f5c2378abd0fb1041e010801f035e056c18487af095e394c08381b309ee06720d7c4db0f5e05547428026833b04fc029804f08de090c3ec403380661f420ccc06100ca496424d409d813a3a1a0cac19102c105d63d783f302c307444bc414b83221eba09fc1830f5d04e62c9823c82671f8c25187d6824b014c0278e111a0237ea08cc2ff0eda1c12087c7df1be1043643f847b10e900ce02f806304c60a8401940bf8b02152447140b38b2a47a2058c68301620b34007810d041a3d3a058c60f0d063e72055c0f3058a056a016c02d1bed027e8ce8dcc812f0a6c46f4095815635d426f8d76812738c400c4043805e241200cd20b0032025c51940198032027c09285ab013e025408780430125027e00c8811067e39445ab40198032204419f864305522d5a00cc5ab012a043c00c80438542027a00cc019021e010c058878d0e6e0ac414c80bf0af216dc4ed853f016502fe2c880b381662772058c31d053e27aa021c5ab24060ca49058019021e025402180b1063a1e343c287910ebe1cdc723869506a604ec4ed87fd100227643dc84a3032a02fc05085550abe151c7488118817f27dc272810d1aa502c651180938322238a021c9d5054a010c05989a88087043c18e878d0e6e16ac90180190af2276c4ee85910a7e16d41fe817d07f1006608780950b56024c15080430162183c8a0925d13aa0a941508299135227740df81e3017e0aec15e87cf139a070409c8018817f0c743c58507017e275a058c5ab067e480a021c09305321804021833f016229645cb87951089010e04982a5054226a44038042824b16ac901920b058d046643682f2813f15e42cb832b013d024e08780950af216ac90183290126165c04fc1190c9a170c156802b013e1c2c39b8eab0ab9046610c878d1d2a1cdc8aa8f830ab9044e4e883530b861bb43894093a416183c1f08c5901260b0c4714019a1260062087d20b146a064448340fb8bf222140a740d39aa6138c6a740c58b1a08740ae40bfa12610d40df8221043a068c42940bd87123db200cc3670bea3e0400c81c106d200c444280e905d5025604a8191014d02ce2c6827c814f055447c409582aa482c4878c590126075a046c227034d02262c9857b054a0bfc378876d011902165da8b9880f30cd450c4067810e304a024d1d306b901160c1897880770394176812480670adc00d4025810a393a00dc0251ae600cc00d82e504c200ea012cd57004a35e405e83b904c201140428fdc808b02f4019801b05ca0f0c0128d79077201145ed826100de052c4ae8309009230d4043811307de096c05940499586019a022c0bd00660b9400d8261078a35cc01dc35f118900ce0128d7900360b9413080bf1fbe324c04483c50326355c6bf8d73186a0f7c272898b07ea267c004810d1f1208c44d18cd50612357c8ab86c7216d009600d8d7f004a114422a8cd5024600cc04490431aae19ec4ae4033803635fc27182e504c22312012cd7f09c60984172801b118a09841728d7f09c6006c4cc8479004a33540f280bf0036324c0448193078a30d401d8d72804b02fc172801b06623e3c61a808901da0f1428b8d571ae60c240628d5e803709840228c3500f235cc140801b1af2012466a8d7f08aa138c0198bdb018e059c1308d6b08de0e6c0e8802480f3006c6bc83a509da00cc5ed80c7009233540b382611afe115403f80248067025401986cd0e8a1b2400d8d79009233540978047017a35fc03c84e300b6120204ac04919aa006c1808d788067006c6bc804919aa04bc0b3834a803702547038045186a00cc00d4095808a30d401980951ae6006e00d814b008a30d40be895c812b012466a812f008a30d40198167019e02546498d7f02fa357c1a68d470296029c3bd86c90d861c9c36981970112034c8828294814f012466a80951926033c0228c3502fa357c1a68d47029635fc097816704c2114422c81d11ad60b7c1d78132812b3f7c05e4049808a05e461a4045812a011466a817b050501166bf8095009202f47ef8c93026a0114060803302ce09847a7814b014e04cc31686350c46065c6c084e51ae60efc6b283a30c4207d40f78d111a52)))) (q (q (q (ReplayFast.packedGroup 6 0x2e426d81891b82140406784651b6e012c1cc81a9195a00d409a919b03121404244814503ce00b40d78189202614020d7c1a9195a04d40c4850108ca36dc6e084db02ce06bc13b817b01b20a0a0d7c39901721b6a0d4c1890a021214233823e831301ac06684db090a404c0c3c1450312114409d818683133fbc0ce413b828a04ec09a8d8b007632b2066c40b0199061e0b380b91b9a065c36986e709a902e605c81c1030d02e603580b8830f061c0c483d71b9a11946db83e50186312a0c4c0b900d63e2405c83d71b9a05e462583df07ca37046db83ad071601ac2789184830f02e41eb8dcd1b8214041ed8186817302e40c4835d035e062609480b987ae37340d481891b8e138c4bc919d02e6369405c80691e9d06261eb8dcd08ca06246db8c4b07b620dc6e041a9835206be6e684e30382371a0d4cdcd035237041ef81ae835306a40ce8900838306240d741a98352417a066c0cd018e03046ab8bef189641941e381308353415c85f81c1035236da0e0cf8f1b9a0f940d7c179189506ae82f85f9099d06266e683d707ca061e5d58db682eb05d46e5410d9b1607cc0868d1882eb12bc480413983e6362a08ec0cf019a03046e08d57189642942c6823b03b204c4832411989be13946e583c51b8104366c581ed03ee07ec6988d57049e373a032c10d00ca081483440f78da61b0c85b40f187721b92075c97903062402022c901008a02c6058856513b102c651980b102aa284a058c90101d603c4723871106560a841a982f1016103c601785f901e103ae0758a3481e30d3c12c40eb8432240401785f904b20aec70e830509420c1a074c979032222ea05ec213014f03a476d40999cce238a036d0070f0a388402bc06d0b26026402b88f9065e19bc47d84c71d0a240202bc0570133164c33388ff0c163a9c19780a701ed015e08f805680db164c0aa88bb066a1d5433888ff11f622ec19a80579b5603aa014c05711fe01b401481c080db02643cb8e2d00d9026630580291176164c753832f014d00a602b8593066a00a43888e21023900a619a8057013200a44988167035e24ac2c9871d051e03c43cd891f0e6e124475283fd064900a604c8029120e0cd42c986710f2e1a343cd8ef10dea15ec152860b09a204e41d390071e960d4c5048187031207ec17987010e6607a47704099831612f44804057805214f402b88bb066a026476585930f361cdc75283fd017a04640ba89a0817b015c45d833501323b2c3cf8695005214f42bd82a50cce19247a283530bca0bc405e409980ae22ec19a8099005214f415285930cce072c7d081cf0356062c49b81dd06a60bc40ba80bd07fa17948ae41dd8b261c4c388868d1c4249247b941cf805214f402b81191175072e04c88fa8233062c08c41ab92363e844a4409980ae22ec3aa879b0e6e1e5c716806d054a15ec059868d005214f404c411986d6240205ec61324f90266480836b120e147c7e088ed11fa0afc120406d835623e202bc59302aa23e410b91d3120d00a62bd82a5114604643b68e2100521d5402b4029823200a419a8057814e22ea014c1cb0af60a94451876d1c421dbc346865f245a3b2c2df860b1ee6073c48088ff0916241c48188fb017a1a2404c80570a4e01b401441cf899623fc45d88fb0a4e240a0e5c57b054a228c0ee876d1c42238c19989c50d22072c37c8593042a09bc7cf86450b8a1d9c1f181cf01d507763b68e2111c61c744e241cf9d8e23ea0e0c155117506fe2128030836312bc06e8502807b056401e41af831622ea027c159009d068e0c18016832b0654477419983aa145a0cac77d121905d624583248233164c08c414b8af21e2414e876f09d6157209fc4f509e60c92064c7ab01910426150801a815703a4084400f801e02aa07dc00f01f504ce00781de800b003c0024125801e0992087c00f03450436007836e820f003c1a34105801e092203dc00f0fd901960078574807b003c01e4063801e226a030c00f114d017e00788a480a7003c44b4051801e0822027c00f10e50136007886e8067003c3ba4031801e00c2016c00f00f5008e4fb8d6c804327dc6b7401f8bf2096200bc19112f1004e341801903221a1c50d400f8042005c341804d00a6004c1fa8829002e4964009813f0f5e007c0b080230fc2003c280401f802e496401684c1107a003c00f4017802e00b602787af027e4964019401780420134029801307ea04fc00b87d510ca00b4344804f8f5e496409f8194805b0084026805300260fd492c813f004605d409284bf0605005e0098053009a005c3d840238f5e00bc010866124b2008c26d8027063212ec138401780421a2401688af0f5e496409f8161002e013a016c02124b2004c09f87af00a601342668051005a058402f8c611c360c0a02fd2591ca60432028c4cd00421a24027d259002604fc3d7805300a205841ff801f1be218bc30e83770a6a20d2016c689004300840164033826e1f62016c7af24b204fc0a58161009a014c00983f5026e1f52010d2590f5e04fc0a581610026014c02680210fc6017c257802c80431ebc92c814b03ad007e0098053009a013c1ff810f05b9005e26d804d00a6004c1fa9259027e05d444184c110c9004e009801f002e041c09f91950fd21f840048234802f005c00fc4bd0025005e09f81950f5d004e00f8013027e) (ReplayFast.packedGroup 6 0x2b6049894e80f70b2431f8155012600bc70d80ef01b201ec47f894f122202b449340ef8592038c078815501dd03c671882c901c600bc47181551212015c3cb8e2d21d223e2077c63f07e103963418254806b12cc01a40e3897a003206cc31f0001035e01488dc819f3a1447f40cd85620422063c319005e00a2060c33512a900360d1800d01d102ee0778b3c81730a4400040b18b2a3a92040c08104cd029616c897f034d010e02181108147244c0b9816f1865027e0198b2c813b2ee445d8097856200cc59e40918bf20b3c0a740838c3a01fe319809c80fb394c46d407b9c3a195c0924075898648c2035c687059a01aa034cc1312f10196191800080c3047c484405d844a465a02dce85095e16140e688e70f66102c1e99185010603d41b6818f00c2451c11190c680b300bc476404d89ce10ac511404b80e20802023c13f0d1500fe7af80bb007e01cc1c74041961a301c0b6827e8077087c48b4039862a461401840378c921a2c1908000806b041c24a87728067238c3988096805b0a84089402783b62ee2008c0b106b900160bc9218800726042548974800300046e3800309c63732001c001000a0b6c00880270002371c0028ce7000632b407187c9000a059c0198776804f00046e38003074a0e846e08dad07820efc0b140118022000c00080271b8e32b42158174804f00146738003195a038c09680fd0d721b0c08b40118002001416d4001800a339c0018cad025a000426d802d002200ec01380351b6d009e00080031b9a06746e0802700b6004401684db000a339c65680e3025a0f6c22c81150d921c9c2024035800609dc01383af006a0b8406c804d0272346201ac027003607ac0fc81f11a62373c01c8d18804f000401684db000a339c0018cad025a00d40238027189601040ce8dc1006e37341ef919a80830044000802d09b600146738003195a038c0968035008e065c89586d3006e1b0c6e0877b09e211446e68dcb08b245bc6db8dad08163d92013c011000200b426d800519ce000c65680e3025a009c01b8dc109e206746e68dcb032e45bc3698dad0d861dec2288459035a36da01bc011000200b426d800519ce000c656812d073e36b401b803b81ee065a01bc00304ee0f240d940278022000401684db000a339c0018cad025a00d4023912b0d3209dc01986c3214a00bc0be877b1c5611440134033800600ca006c18b120100060028ce7001a00040028ce7000632b401b83b5075e36dc01d877b08b2373201dcdad1b82001467386c90e4a44446e6403780023704067800519ce000c65680e3025a00dc13b8dcd023205844bc8451005e04542fc848f0c261b2403d872700363d3c141863502fa373c62583a70b660f7c20340378002370416889008003000c0ce800108a2000c656800519ce0044574803717de0f141e08dcb085e36b201bc00519ce000c65680e3025a045436186d30d921c9436286a7018e450c0488c4b00fa035c6e681d31b960efc1e18dad006e3bdc8b3817d02620a0a01bc3d707da01646db4011800a339c006c16d1b990006001819d001a0f145f78dcd000a339c008816d1b6e12cc1dc8003195a001467380f1150610246c587f706a21bfc1f5801b05923d0c11b80008023031c0028ce702da0ee40018cad01c604b401a845921f62ba436484270812362c7a7829700ca373a006cdcd1b96137c48040039b9a000c26d84e509be138c6e08dcb1b8e0ee4125400384a601ac00282db1b8e339c6e6816d025e25e41ae846f0722000c0068dc1077e36b41d08074801b00146738dcd02da25e46e3807f1201000e6e38901000a339c0b6812f008e0ce400883c10756370406783a509021cf43a186b10d860104001800d1dc243cc0f3810d1896051c59940119b96371c6d684cf0852288a002c0050076004401b812300962404008806a809701ac0e84037802200ec002804b033a140401b809f02c1012e008806b120200ee6e684e30022371a016c0cf019a3702008cb8d000b00140088db708d611a401d802d084e42f429b80e50bf2071431d402d800a371c09e84511b9a138c05c802d1b82033c59b402d809637340028dc709c600b4511803b078a06ac223404b9b9a00146e384e3027a114401d8dad0742120439e86b1002236dc05c8bef018e2cdc6e0804b07da035c8bd404b8172312c04f911e807737340028dc709c600b422880b9007637041e083bf0672240201dc13d019e070a008c0051b8e04f46e684e308a202e41cd84810e7a1cfc39186a700b20de46d68011007637041e083bf17de0ce4208403b88a202e40028dc7073604f46e684e309021d0c39380cf080900de0bc8f8f0067064c13b4005890e11946db846108ce11446e68037027601a427284df1b82372c809810f000a0e5c0604005828a00146e7863500663d3a002c1670772012c0a280b900ba362c01d8005195a006c0fc80a31cb21ac414180a502fe312a087c0c7023a2fba02ec1fb009602e402e83510e52355c1bf80dd16c2149469840c1877e36b2034d01300d237040bc8c4b0182061a034c02d091a119c230803708ca36dc0a280b91b9a033c09a81e7021e25e48ce81731566369400d817700d20aba087c02d017211946db846708c200dc067813503ce043c1fe9189143500de01a8037195a346413c8536826b0e64025919a805b)) (q (ReplayFast.packedGroup 6 0xf842d6825c80d32a74271810a80bb003c012861f009e019c02e4027804e013e24e81e0804f019c1c04021808e003c17a82f70c3e18a4319803b00d208b40db807705ee01a411680210652013c1558027056224040198094809f019c01fc15100322402010d1850e6a0bd490190eb054e15bc2d6803f0726078c24f82b10bc2013c0338020809f013c0528e8e80ef00ec8f990a503aa466428b81b5108e0aac4bc86470176028a034c2f505ee05540318deb04660d74033815080a706fc07d4047801e0bd417b80530c660c92021c16905a6106a011c867056d003e007804300450096012804680cf0094191405f804a2602028c025120d01360128a428087009404d402380be003c1848025001e0c9c206802300833d7c1028ef680470094007805f081a0c2c186861f0c52014402183d904be107413d80e121ee18cc20d80230c6202b40938041076e013434584db015a0104215812b0752120c39f874702be12aa02fc0250642003a026c68721d610540268084809700941904023804a003c0118320808710c489081a6804718a40118025001e187c31486330c6243dc07083091176106c01c803b09b6032c27d83fd009602c402f80431302259c4ba8593014203e414c89aa80bf32cc6ee8ceb1bb60ea422a82ee809722ec001c025000500ee012868a80731a1c00640218486304c0408960801f003c8c286290c3e012c055803b0d0e00e4319863102a2288c12283d9230100660cc8bb8801f00ec34386290c3e0084319805d001e00941c08077078600642d5825c801f12740128021007618a430f805d0d0e18cc134875d15520be4007801911a20e02025c6290c66012c259841a80bb1a1c30f8629008a2404008827b02c20754033815a8097187c31480a68077009430f86290c66011c05e80250c3e18a40ea8047004246140558039007600bc258403b804a011c31486330c620f648c0824511f900e60128039008e1a2c30f862903aa00843198759230a441c134823304da0c9401d804b02b6145c03c808717761a3c45d404b805e060447f9135048500ee1a2817d00960d0c017805f011e103c47f8839048500e630f862903aa008401c849d220e09a201cc687004218cc01c803b054500e6010861f0c5207543198687007241fc01dc01502a2004201cd185026606e421a80630b5a145c0d08be8806304cc48b4021804a18a401880470042081c318849d04d20aac0cf8f6f034241841e48152806318a430f81d502b200e40aa8f5500420f6420686290c661d6c20d861f03aa0564318830f04d208cc211803103364514025803b02aa3d7c1a48687249610540da80688077009419d868b064a00ec8cc8bb9048601ea01dc0250d160c9401d81930782304c1218245131d012e206820703420ae412380ae8043187c314840d00420754025805d061e07fc046826880bb056401c404b80421d640aa840d1eaa187c31481d502b218c404b8225221a2ee445d809d062a38f402e804b006214ec14982b5070a3bda04ec30f04d202341438c12812f05547aa8f5f012e0c44886803b0139025e0aa8f5f1eaa187c31481d502b20c54018842304d20c4c88682571772027c45d4021804a103409f804702aa0f640ac861f0c5218cc24e814d1eaa1d6413490eb24063b441898415016a159c0d09179221a00840908096804300844bc408d8bc210942118159011a00c2058c38323fe1c82056c2d701a9022601289bd0112235425480cc811302b44da80891d0a26ca044c025011226fc22889bb137a02c44aa80c109a20522058c0ad03ae2352044c0ad136a1a1c0588ec5011102c605689b50d0e0162056c0ad004a26f40588025137e034405b89ad137a02cc3c28e211c8e19b205bc02501a226b406389b3083a26fc4de84c7135e127c6d584a1016e26e2068c18b02aa2552063c451018d02b605689ba818f26fc4d980c7019b394c4d840c7804a26f43b089ba81671dac81789ba815b02b40598867135102ce01289bd02aa052c4d640b1894e2352056c955030a2352044c9bb019a26a2032d1ad045d01660128064804307240104023828608b2010c02109c6008a024c2c103490096024802523a623fa012c025120a01260c88048804b01240128059011202b40c8890a815b02242f99035096e02b4071802506320c6c063802f11b10226071815500920ffc05684c30c161da43cd873701620164729808911ae03444e04089896e01640719003005e23e202cc0b30112016425b8049004a400c0c888d880b3394c02c40b3815a164c30580e3005e201447640598be640d417d80ad0092130c30587690f2e38b43cd873701c60cbc02c80d7005e23b418f8195057a21b447185590ac646f405983e71249035e02c84b701120124801819100f9016605680890092038c1e6816b094a016425b900311a9034625283cc811312dc2c480890159012607184bd009102b625e80ad0092038a056c191208a2422041c2cf01a101ee49780d71265009625b802501c501e65fe832d00f10096072807b00b217fc25e849f0bc2400c8c28e1d06ba018c70d80830cb209d405682b100660254319824d004a0bac6fa81bb23420f52041c5ff097a020a056c4bd1c3a0b0a041c083028101ee07180ef059212f470d802f00f6238c49380ad02aa0ccc48882bd1fae156c3048aa1125d) (ReplayFast.packedGroup 5 0xd417d805f00f2260c01b89770c1640b4010403580be17a42f585e7008600d44b4404380be001c044805700aa170c2df82fb00f215642b086fb0a92394c02f85e90bce264c01b895f0b0e3e341f4898f043607f429e80431329015e02f85e912ea017c2f585e700ae00d601a896c80af017c2f380070112201c72889790416017c029896280ab017c2f485eb0bce265c4d2880712dd014e0a58020800f014c4bc822b05f6017c0c8800680a7394c02f8021037a013c11582fb00b100b6820802d0681002e15581550016238c0d1806b004100e601082a50111002e00581550071002e131802100160b34150801b03623902005cf91067a008400580ea809f1a1c065404d8d0e063201ec317007900be06e805480570a440174021a4a60bec0158020809312bc02d80c8804304440268e8903ae05540104047808e31240b78da2808f05cc8e840438efe25ca01fc79312ed00de74280e880670554011402d8d0e41041848000805706440114027805e008e02880218042240401180270056008c484402b8042240482083290c1e00ac2fc88f9120a0b3431d82f1005a0262015c04b004224040118001004f1a1c4844023920a23e402b87970d1a0cbc4044021920a23e4010814b11c50086010820b000d008647c814b11c6136c01b803b017223e400384db0076081447f802100ea01846ef4021a37a29a426d803b000215e41948e530202006c48487610e5a249419b8914800f001c02c86871202008c03388f90042238c01982b12361001e0308059007600ac01388f91212001c05f89cb01b500ae013805900ce238401d802511be015c036879711da018c023868d05820b9c7a581bb136d009e45d800d004e238474288ff1db21e5c34688df063a01f2013c8f911760a24101879700b200ec4848ed9019d008e26d80590076016426d832900ce23e433a8023067e0032011c8e300660ac46a980230efa00ac47682bb00fe034a011c70d0f22137c817876b11bd0086433800c803b18f431b800f8c3e18a40078633008e0084013803f03aa010c01e801d078a145c1c08010803b009c010800f0c3e0bd402386330c5200fc0ea8043093a16340e3803d003a095c12e8023002203741c040438c3e18a40078633008e0084013803f093a024201fc2f7008606dc01f8091062e10741368425083a01248be801510ce25fc2d280c48093461403180530a2e021c024890111920582024c0e9015213a4093403f836e4614024806300a6056401f4027808e00ea010c00f0c3e18a431980210966010a010c00f0c3e008417b86290c6606dc012805d004e22441e283c3009e019c06980690066))) (q (q (ReplayFast.packedGroup 4 0x5c00a8007056200e442140078042009c011804b002e003c0018019000e304c25c9211051603cc0ae8277177208e40124007804e012c01180170032008400a8bb9001e006c2d680071cf205747ab82391c3200961e181028037009400040198006022c1428ee91825005600a80ed0032009c2c680af0681006601391a9009600c200ac04b004e000c60984b917d2005400c8065068100660388040802f009c073921120be012c6098002801f174c2ec849d0031001e013837280070084003800b1306017c001800f0bd6259a007c05f001e25e42c985790d6600b2007c05f0006394401b800f1ce61e14710803f009225ca007c05f0bd617a44b440038006001e0038970800722ec00b88bb057e017c01085791ca6006c02785930006022466b83171ef6055c194803d0c0e3dc43bc85e71325000e01a80211ca6006c00788bb04560a9400188131fde01bc70c8df511d5000e15f80350042394c00d800f00060bac152822b117605640ab8309061a00bc17082ca805f09ac1588e19005e041436e90308007008411580351ca6006c00788bb1fde3864184800301bd006e45d803500020c5c04482a5003638648bb8fef06b100d6257800c805b00dc4bb4007805a25e402f8007011200d4105805312b500b672980350cce0134733802c806b) (ReplayFast.packedGroup 3 0xec400880fe801b001c00a803b0056003200ac19103a203aa007c825071a0ec431e4007801e001c00b401184160d02003c1910021000601080510046002c4848001000e000c01d400180320002007c03b0001000e7428003001e006c7ed8ef7018601cc72981cd095e13e41b883ce800700840b2801b0006009400a81671efa304a012c129003710f4019400f9ca23a140248155001d0066011802900da23b418b8088802f060c0014015802a05cc0b68171182d00563e98272801f04dc01140078016008a002c0070096009c0118003008e4844002819301ce046a003c04b004e000c00383630326304a003c04b0046)) (q (ReplayFast.packedGroup 1 0x24309801f08920b3c16a808323863a2c0bd801307620a9c1ff800f20a63ad42a988d1087d0046006800b000a17e40038067002a0024309801d139e) (ReplayFast.packedGroup 0 0x10042000c00a8e1d002a00340088093000e002c00285f9008a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26215 : (runProg 6 (evenMask 217) (s26215,get4 s26215 0) p26215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h64 h77 h78 h91 h96 h102 h109 h111 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u80 := (R u16 Z758 16)
  have u38 := (R u102 Z1924 102)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u101 := (R u117 (R u109 (R u102 Z1905 102) 109) 117)
  have good : Claims4 f s26215 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4195 u27 27) u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1004 68),Z5330,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2040,(R Z6880 u64 64),Z2040,Z2040⟩,⟨(R u121 Z2980 121),(R Z7834 u111 111),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z202 65),Z4616,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1165,Z5796,Z1165,Z1165⟩,⟨(R Z2267 u60 60),(R Z7094 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨Z466,(R (R (R Z4806 u27 27) u78 78) u91 91),Z466,Z466⟩,⟨(R (R Z1470 u13 13) u30 30),Z6210,(R (R Z1470 u13 13) u30 30),(R (R Z1470 u13 13) u30 30)⟩,⟨(R (R Z2505 u80 80) u111 111),(R (R Z7291 u64 64) u111 111),(R (R Z2505 u80 80) u111 111),(R (R Z2505 u80 80) u111 111)⟩,Z3585⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R (R Z4964 u27 27) u91 91),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨Z1797,(R Z6642 u111 111),Z1797,Z1797⟩,⟨(R u53 Z2762 53),(R Z7687 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4273,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1059 117),(R (R Z5463 u27 27) u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u121 Z2125 121),Z6915,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u124 Z3086 124)⟩,⟨⟨Z301,Z4690,Z301,Z301⟩,⟨(R u32 Z1191 32),Z5962,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2348,(R Z7129 u30 30),Z2348,Z2348⟩,Z3357⟩,⟨⟨(R Z540 u91 91),(R Z4861 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6406,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2610,Z7567,Z2610,Z2610⟩,Z3641⟩,⟨⟨(R u65 Z849 65),Z5040,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1833 4),(R (R Z6706 u64 64) u111 111),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2821 53),(R Z7736 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z3974 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4362 u27 27) u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1110,(R (R Z5502 u27 27) u91 91),Z1110,Z1110⟩,⟨Z2178,(R Z6994 u30 30),Z2178,Z2178⟩,(R u124 Z3104 124)⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R Z4741 u78 78),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R u121 Z1270 121),Z6046,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2406,(R Z7169 u64 64),Z2406,Z2406⟩,Z3418⟩,⟨⟨(R u68 Z574 68),(R (R Z4890 u78 78) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1600 u91 91) u96 96),Z6486,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2670,Z7639,Z2670,Z2670⟩,Z3727⟩,⟨⟨Z908,Z5105,Z908,Z908⟩,⟨(R u102 Z1963 102),(R Z6747 u64 64),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z2917 57),(R (R Z7758 u30 30) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4025 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4528,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1128,(R Z5713 u120 120),Z1128,Z1128⟩,⟨Z2219,(R Z7028 u111 111),Z2219,Z2219⟩,(R Z3206 u125 125)⟩,⟨⟨Z387,(R Z4767 u78 78),Z387,Z387⟩,⟨Z1330,(R Z6130 u30 30),Z1330,Z1330⟩,⟨Z2459,(R Z7252 u30 30),Z2459,Z2459⟩,Z3491⟩,⟨⟨(R u16 Z667 16),Z4928,(R u16 Z667 16),(R u16 Z667 16)⟩,⟨Z1720,(R Z6554 u30 30),Z1720,Z1720⟩,⟨(R u53 Z2732 53),Z7660,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3787⟩,⟨⟨(R Z967 u91 91),(R (R Z5220 u27 27) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1988,(R Z6838 u64 64),Z1988,Z1988⟩,⟨(R u121 Z2944 121),(R Z7796 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4108 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4216,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1012 68),Z5398,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2056 u38 38),Z6889,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u57 Z3010 57),(R (R Z7841 u64 64) u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4655,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1174,Z5838,Z1174,Z1174⟩,⟨Z2273,Z7109,Z2273,Z2273⟩,(R u124 Z3302 124)⟩,⟨⟨Z490,(R (R (R Z4812 u27 27) u78 78) u91 91),Z490,Z490⟩,⟨(R u77 Z1476 77),Z6226,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7504,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3593⟩,⟨⟨(R u32 (R u16 Z766 16) 32),Z5003,(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨Z1808,Z6658,Z1808,Z1808⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z7695 u30 30),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4328 u27 27) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1070,(R (R Z5474 u27 27) u91 91),Z1070,Z1070⟩,⟨Z2147,(R Z6970 u64 64),Z2147,Z2147⟩,(R u124 Z3091 124)⟩,⟨⟨Z306,(R Z4714 u120 120),Z306,Z306⟩,⟨(R u32 Z1202 32),Z5986,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2367,(R (R Z7134 u30 30) u111 111),Z2367,Z2367⟩,Z3375⟩,⟨⟨(R Z545 u91 91),(R Z4867 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1553,Z6426,Z1553,Z1553⟩,⟨Z2635,(R Z7577 u64 64),Z2635,Z2635⟩,Z3651⟩,⟨⟨Z864,(R (R Z5058 u27 27) u91 91),Z864,Z864⟩,⟨(R u4 Z1838 4),Z6720,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2845 117),(R Z7743 u30 30),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4384,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1116,(R Z5538 u120 120),Z1116,Z1116⟩,⟨Z2185,(R (R Z6998 u30 30) u111 111),Z2185,Z2185⟩,Z3158⟩,⟨⟨(R u4 Z346 4),(R Z4746 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1288,Z6074,Z1288,Z1288⟩,⟨Z2410,Z7220,Z2410,Z2410⟩,Z3427⟩,⟨⟨(R u68 Z587 68),(R Z4896 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6506,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R Z2690 u60 60),(R Z7643 u30 30),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3750⟩,⟨⟨Z916,Z5182,Z916,Z916⟩,⟨(R u102 Z1968 102),Z6760,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u57 Z2927 57),(R (R Z7763 u30 30) u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z4033 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4556,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1137,Z5746,Z1137,Z1137⟩,⟨Z2230,(R Z7034 u111 111),Z2230,Z2230⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z421 65),(R Z4777 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1337,Z6146,Z1337,Z1337⟩,⟨(R u16 Z2467 16),Z7259,(R u16 Z2467 16),(R u16 Z2467 16)⟩,Z3500⟩,⟨⟨(R u16 Z710 16),Z4942,(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R u102 Z1744 102),Z6570,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u117 Z2738 117),Z7671,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3806⟩,⟨⟨(R u4 Z973 4),Z5233,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2002,(R Z6844 u30 30),Z2002,Z2002⟩,⟨(R u57 Z2952 57),(R Z7807 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4235,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1018,(R (R Z5422 u27 27) u91 91),Z1018,Z1018⟩,⟨(R u102 Z2067 102),Z6905,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7847 u64 64) u111 111),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R Z250 u38 38),Z4669,(R Z250 u38 38),(R Z250 u38 38)⟩,⟨Z1178,(R Z5843 u120 120),Z1178,Z1178⟩,⟨(R u124 Z2280 124),(R Z7115 u111 111),(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3335⟩,⟨⟨Z500,(R (R Z4822 u78 78) u120 120),Z500,Z500⟩,⟨(R u77 Z1487 77),(R Z6362 u30 30),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2576,(R Z7511 u64 64),Z2576,Z2576⟩,Z3614⟩,⟨⟨(R u32 (R u16 Z774 16) 32),Z5014,(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨Z1816,Z6674,Z1816,Z1816⟩,⟨(R u53 Z2807 53),(R Z7704 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4349 u27 27) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1098 u30 30),(R (R Z5480 u27 27) u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2161,Z6978,Z2161,Z2161⟩,(R u124 Z3096 124)⟩,⟨⟨Z327,Z4730,Z327,Z327⟩,⟨(R (R Z1230 u96 96) u120 120),Z6006,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u109 Z2377 109),Z7139,(R u109 Z2377 109),(R u109 Z2377 109)⟩,Z3382⟩,⟨⟨(R u4 Z554 4),(R Z4874 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1561 32),(R Z6446 u64 64),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2649,(R (R Z7596 u30 30) u64 64),Z2649,Z2649⟩,Z3691⟩,⟨⟨Z888,(R (R Z5092 u27 27) u91 91),Z888,Z888⟩,⟨(R u68 Z1854 68),(R Z6728 u111 111),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2857 u120 120),(R Z7749 u30 30),(R Z2857 u120 120),(R Z2857 u120 120)⟩,(R Z3993 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4402,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1120,(R Z5547 u120 120),Z1120,Z1120⟩,⟨Z2189,(R Z7006 u111 111),Z2189,Z2189⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u4 Z353 4),(R Z4751 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1316,(R Z6090 u111 111),Z1316,Z1316⟩,⟨Z2420,Z7232,Z2420,Z2420⟩,Z3458⟩,⟨⟨(R u77 Z639 77),(R Z4903 u78 78),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨(R u32 (R u16 Z1623 16) 32),(R Z6522 u111 111),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R u124 Z2707 124),(R Z7648 u30 30),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3758⟩,⟨⟨Z940,Z5201,Z940,Z940⟩,⟨(R u102 (R Z1973 u101 101) 102),(R Z6819 u30 30),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u121 Z2932 121),(R Z7779 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4056⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4573 u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1154,Z5768,Z1154,Z1154⟩,⟨(R Z2238 u111 111),(R Z7043 u30 30),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3237⟩,⟨⟨(R u65 Z428 65),(R Z4792 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1394,Z6162,Z1394,Z1394⟩,⟨Z2491,(R Z7271 u64 64),Z2491,Z2491⟩,Z3527⟩,⟨⟨(R u16 Z714 16),(R (R Z4952 u27 27) u91 91),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨Z1762,Z6610,Z1762,Z1762⟩,⟨(R u117 Z2748 117),Z7676,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3829⟩,⟨⟨(R u4 Z982 4),Z5293,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2022,Z6852,Z2022,Z2022⟩,⟨(R u57 Z2956 57),(R Z7820 u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4149⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4250,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1038 53),(R (R Z5430 u27 27) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2112 121),Z6911,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u102 Z264 102),Z4676,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1182,(R Z5865 u120 120),Z1182,Z1182⟩,⟨(R u124 Z2287 124),Z7122,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3351⟩,⟨⟨(R Z518 u27 27),(R (R Z4855 u78 78) u120 120),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1533,Z6386,Z1533,Z1533⟩,⟨Z2602,(R (R Z7530 u30 30) u64 64),Z2602,Z2602⟩,Z3632⟩,⟨⟨(R u1 Z814 1),Z5022,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1825 4),(R Z6690 u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2817 53),(R Z7730 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4354 u27 27) u91 91) u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1104,(R (R (R Z5495 u27 27) u91 91) u120 120),Z1104,Z1104⟩,⟨Z2173,Z6986,Z2173,Z2173⟩,(R u124 Z3100 124)⟩,⟨⟨Z332,(R Z4735 u78 78),Z332,Z332⟩,⟨(R (R Z1234 u96 96) u120 120),Z6022,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u102 Z2385 102),(R Z7157 u64 64),(R u102 Z2385 102),(R u102 Z2385 102)⟩,Z3412⟩,⟨⟨(R u4 Z561 4),(R (R Z4885 u78 78) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1573,Z6466,Z1573,Z1573⟩,⟨Z2663,(R (R Z7631 u64 64) u111 111),Z2663,Z2663⟩,Z3713⟩,⟨⟨Z897,(R (R Z5097 u27 27) u91 91),Z897,Z897⟩,⟨(R u68 Z1862 68),(R Z6738 u30 30),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2883 u64 64),(R Z7754 u30 30),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4013 u78 78)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4418,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1124,Z5571,Z1124,Z1124⟩,⟨Z2207,(R Z7019 u111 111),Z2207,Z2207⟩,Z3199⟩,⟨⟨(R u68 Z372 68),(R Z4757 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1325,Z6114,Z1325,Z1325⟩,⟨Z2426,(R Z7247 u64 64),Z2426,Z2426⟩,Z3472⟩,⟨⟨(R u109 (R u77 Z645 77) 109),(R Z4917 u120 120),(R u109 (R u77 Z645 77) 109),(R u109 (R u77 Z645 77) 109)⟩,⟨(R u65 Z1694 65),(R Z6538 u30 30),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2725 53),Z7654,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3775⟩,⟨⟨Z950,(R (R Z5215 u27 27) u91 91),Z950,Z950⟩,⟨Z1979,(R Z6826 u111 111),Z1979,Z1979⟩,⟨(R u121 Z2937 121),Z7787,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4088⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4585,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1161,Z5778,Z1161,Z1161⟩,⟨Z2242,(R Z7052 u64 64),Z2242,Z2242⟩,(R (R Z3258 u111 111) u125 125)⟩,⟨⟨Z459,(R (R (R Z4799 u27 27) u78 78) u91 91),Z459,Z459⟩,⟨(R (R Z1441 u91 91) u96 96),Z6190,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2501 u111 111),(R Z7284 u111 111),(R Z2501 u111 111),(R Z2501 u111 111)⟩,Z3536⟩,⟨⟨(R u77 Z742 77),(R (R Z4959 u27 27) u91 91),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1787,(R Z6626 u64 64),Z1787,Z1787⟩,⟨(R u53 Z2755 53),(R Z7681 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3837⟩,⟨⟨(R u4 Z989 4),Z5305,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z2027 u101 101) u111 111),(R Z6873 u64 64),(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7829 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩,Z4182⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4210,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1006 68),Z5338,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2047,(R (R Z6882 u64 64) u111 111),Z2047,Z2047⟩,⟨(R u121 Z2981 121),(R Z7836 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z4620,(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1166,(R Z5798 u120 120),Z1166,Z1166⟩,⟨(R Z2268 u60 60),(R Z7106 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R u124 Z3291 124)⟩,⟨⟨Z476,(R (R (R Z4808 u27 27) u78 78) u91 91),Z476,Z476⟩,⟨(R (R Z1471 u13 13) u30 30),Z6214,(R (R Z1471 u13 13) u30 30),(R (R Z1471 u13 13) u30 30)⟩,⟨(R Z2506 u80 80),(R Z7292 u64 64),(R Z2506 u80 80),(R Z2506 u80 80)⟩,Z3586⟩,⟨⟨(R u32 (R u16 Z761 16) 32),(R (R Z4965 u27 27) u91 91),(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,⟨Z1802,Z6646,Z1802,Z1802⟩,⟨(R u117 Z2784 117),(R Z7691 u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4314 u27 27) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1062 117),(R (R Z5466 u27 27) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6916 u64 64),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u124 Z3088 124)⟩,⟨⟨Z302,Z4692,Z302,Z302⟩,⟨Z1195,Z5974,Z1195,Z1195⟩,⟨Z2360,(R Z7131 u30 30),Z2360,Z2360⟩,Z3359⟩,⟨⟨Z541,(R Z4862 u78 78),Z541,Z541⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6410 u30 30),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2611,(R Z7568 u30 30),Z2611,Z2611⟩,Z3642⟩,⟨⟨(R u65 Z851 65),Z5041,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1834 4),(R Z6710 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2822 53),(R (R Z7738 u30 30) u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z3976 u78 78)⟩⟩,⟨⟨⟨Z88,(R (R Z4366 u27 27) u91 91),Z88,Z88⟩,⟨Z1113,(R (R (R Z5504 u27 27) u91 91) u120 120),Z1113,Z1113⟩,⟨Z2180,(R Z6995 u30 30),Z2180,Z2180⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z340 4),(R Z4742 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1271 121),Z6050,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2407,(R (R Z7171 u64 64) u111 111),Z2407,Z2407⟩,Z3422⟩,⟨⟨(R u68 Z580 68),(R Z4892 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6490 u64 64),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2672,(R Z7640 u111 111),Z2672,Z2672⟩,Z3729⟩,⟨⟨Z911,Z5150,Z911,Z911⟩,⟨(R u102 Z1964 102),Z6752,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u57 Z2918 57),(R Z7759 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4027 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4530,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1129,Z5718,Z1129,Z1129⟩,⟨Z2223,(R Z7030 u64 64),Z2223,Z2223⟩,(R Z3207 u125 125)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4769 u27 27) u78 78) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1331,Z6134,Z1331,Z1331⟩,⟨(R u16 Z2461 16),(R Z7253 u30 30),(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3493⟩,⟨⟨Z670,Z4931,Z670,Z670⟩,⟨(R Z1734 u38 38),(R (R Z6558 u30 30) u111 111),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u53 Z2735 53),Z7665,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3789⟩,⟨⟨(R Z968 u91 91),(R (R Z5221 u27 27) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1992,(R Z6839 u30 30),Z1992,Z1992⟩,⟨(R (R u121 Z2945 121) u125 125),Z7801,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4220,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1013 68),Z5402,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u102 Z2058 102),Z6892,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u57 Z3011 57),(R Z7842 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z4656,(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1175,(R Z5839 u120 120),Z1175,Z1175⟩,⟨(R u124 Z2274 124),Z7111,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨(R Z491 u78 78),(R Z4815 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u77 Z1479 77),(R Z6230 u64 64),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7506,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3594⟩,⟨⟨(R u32 (R u16 Z768 16) 32),Z5005,(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨Z1813,(R Z6662 u111 111),Z1813,Z1813⟩,⟨(R u117 Z2788 117),(R (R Z7696 u30 30) u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4330 u27 27) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,(R (R Z5476 u27 27) u91 91),Z1076,Z1076⟩,⟨Z2149,(R Z6972 u30 30),Z2149,Z2149⟩,(R u124 Z3092 124)⟩,⟨⟨Z311,(R Z4716 u120 120),Z311,Z311⟩,⟨Z1205,(R Z5990 u30 30),Z1205,Z1205⟩,⟨(R (R Z2370 u38 38) u45 45),(R Z7135 u30 30),(R (R Z2370 u38 38) u45 45),(R (R Z2370 u38 38) u45 45)⟩,Z3376⟩,⟨⟨Z546,(R Z4869 u78 78),Z546,Z546⟩,⟨(R u32 Z1555 32),Z6430,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2639,Z7586,Z2639,Z2639⟩,Z3683⟩,⟨⟨Z882,Z5066,Z882,Z882⟩,⟨(R u68 Z1848 68),Z6724,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2846 117),(R Z7744 u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R (R (R Z3989 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4388,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1117,Z5540,Z1117,Z1117⟩,⟨Z2186,(R (R Z7000 u30 30) u64 64),Z2186,Z2186⟩,(R Z3179 u64 64)⟩,⟨⟨(R u4 Z347 4),(R (R Z4747 u78 78) u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1302,Z6078,Z1302,Z1302⟩,⟨Z2411,(R Z7226 u64 64),Z2411,Z2411⟩,Z3428⟩,⟨⟨(R u68 Z592 68),(R Z4897 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1611 32),Z6510,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u124 Z2694 124),(R Z7645 u30 30),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3753⟩,⟨⟨Z917,Z5186,Z917,Z917⟩,⟨(R u102 Z1970 102),(R Z6763 u64 64),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u57 Z2928 57),(R (R Z7765 u30 30) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R Z4036 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4563,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1146,Z5752,Z1146,Z1146⟩,⟨Z2235,(R (R Z7035 u64 64) u111 111),Z2235,Z2235⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z422 65),(R Z4779 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1338,Z6150,Z1338,Z1338⟩,⟨(R u16 Z2469 16),Z7261,(R u16 Z2469 16),(R u16 Z2469 16)⟩,Z3501⟩,⟨⟨(R u16 Z711 16),Z4945,(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R u102 Z1749 102),(R Z6598 u64 64),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u117 Z2741 117),(R Z7672 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3823⟩,⟨⟨(R u4 Z976 4),Z5271,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2009,(R (R Z6845 u30 30) u111 111),Z2009,Z2009⟩,⟨(R u57 Z2953 57),(R (R Z7816 u64 64) u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4238 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R (R Z5424 u27 27) u91 91),Z1023,Z1023⟩,⟨(R u102 Z2071 102),Z6906,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R (R Z7850 u64 64) u111 111),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R Z251 u38 38),Z4671,(R Z251 u38 38),(R Z251 u38 38)⟩,⟨Z1179,Z5846,Z1179,Z1179⟩,⟨(R u124 Z2282 124),(R Z7117 u64 64),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3337⟩,⟨⟨(R Z514 u27 27),(R Z4825 u78 78),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u77 Z1490 77),Z6370,(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨Z2581,(R Z7525 u30 30),Z2581,Z2581⟩,Z3615⟩,⟨⟨(R u32 (R u16 Z777 16) 32),Z5015,(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨Z1817,(R Z6678 u111 111),Z1817,Z1817⟩,⟨(R u53 Z2808 53),(R Z7717 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4350 u27 27) u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1100 u30 30),(R (R (R Z5490 u27 27) u91 91) u120 120),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2163,(R Z6979 u111 111),Z2163,Z2163⟩,(R u124 Z3097 124)⟩,⟨⟨Z328,Z4732,Z328,Z328⟩,⟨(R Z1231 u120 120),Z6010,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u109 (R u102 Z2379 102) 109),Z7141,(R u109 (R u102 Z2379 102) 109),(R u109 (R u102 Z2379 102) 109)⟩,Z3384⟩,⟨⟨(R u4 Z555 4),(R Z4875 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1562 32),Z6450,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2660,Z7601,Z2660,Z2660⟩,Z3692⟩,⟨⟨Z889,(R (R Z5093 u27 27) u91 91),Z889,Z889⟩,⟨(R u68 Z1857 68),(R Z6730 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2878,(R Z7750 u30 30),Z2878,Z2878⟩,(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4406 u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1121,Z5549,Z1121,Z1121⟩,⟨Z2194,(R Z7008 u64 64),Z2194,Z2194⟩,(R Z3183 u30 30)⟩,⟨⟨(R u68 Z361 68),(R Z4752 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1317,Z6094,Z1317,Z1317⟩,⟨Z2421,(R Z7235 u111 111),Z2421,Z2421⟩,Z3469⟩,⟨⟨(R u109 (R u77 Z640 77) 109),Z4904,(R u109 (R u77 Z640 77) 109),(R u109 (R u77 Z640 77) 109)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6526,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R Z2715 u120 120),(R (R Z7649 u30 30) u111 111),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3759⟩,⟨⟨(R Z941 u27 27),(R (R Z5208 u27 27) u91 91),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u102 (R Z1974 u101 101) 102),Z6822,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u121 Z2933 121),(R Z7781 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4062 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4574 u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1157,(R Z5770 u120 120),Z1157,Z1157⟩,⟨Z2239,Z7048,Z2239,Z2239⟩,Z3242⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4793 u78 78),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z6166 u64 64),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2492,(R Z7275 u111 111),Z2492,Z2492⟩,Z3530⟩,⟨⟨(R u16 Z715 16),(R (R Z4955 u27 27) u91 91),(R u16 Z715 16),(R u16 Z715 16)⟩,⟨Z1765,Z6614,Z1765,Z1765⟩,⟨(R (R u117 (R Z2752 u101 101) 117) u125 125),(R Z7677 u64 64),(R (R u117 (R Z2752 u101 101) 117) u125 125),(R (R u117 (R Z2752 u101 101) 117) u125 125)⟩,Z3830⟩,⟨⟨(R u4 Z984 4),(R Z5294 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z2024 u101 101) u111 111),(R Z6855 u64 64),(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7822 u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩,Z4162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4252,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1053 117),(R (R Z5457 u27 27) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6912,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u124 Z3083 124)⟩,⟨⟨(R u102 Z270 102),(R Z4678 u120 120),(R u102 Z270 102),(R u102 Z270 102)⟩,⟨(R u32 Z1184 32),Z5868,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2290,Z7123,Z2290,Z2290⟩,Z3352⟩,⟨⟨Z523,(R Z4857 u78 78),Z523,Z523⟩,⟨Z1535,Z6394,Z1535,Z1535⟩,⟨Z2607,(R Z7551 u64 64),Z2607,Z2607⟩,Z3633⟩,⟨⟨(R u65 Z840 65),Z5036,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1827 4),Z6694,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2818 53),(R (R Z7731 u64 64) u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4355 u27 27) u91 91) u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1105,(R (R Z5498 u27 27) u91 91),Z1105,Z1105⟩,⟨Z2175,(R Z6989 u111 111),Z2175,Z2175⟩,(R u124 Z3101 124)⟩,⟨⟨Z333,(R (R (R Z4736 u27 27) u78 78) u91 91),Z333,Z333⟩,⟨Z1235,(R Z6026 u64 64),Z1235,Z1235⟩,⟨Z2386,(R Z7162 u64 64),Z2386,Z2386⟩,Z3413⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z4887 u78 78),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1594,Z6470,Z1594,Z1594⟩,⟨Z2665,(R Z7632 u64 64),Z2665,Z2665⟩,Z3719⟩,⟨⟨Z899,(R (R (R Z5098 u27 27) u91 91) u120 120),Z899,Z899⟩,⟨(R u68 Z1863 68),Z6739,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2884 u64 64),(R Z7755 u30 30),(R Z2884 u64 64),(R Z2884 u64 64)⟩,(R Z4022 u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4420,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1125,Z5575,Z1125,Z1125⟩,⟨Z2210,(R Z7021 u64 64),Z2210,Z2210⟩,Z3200⟩,⟨⟨(R u68 Z373 68),(R Z4758 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1326,Z6118,Z1326,Z1326⟩,⟨Z2454,(R Z7248 u30 30),Z2454,Z2454⟩,Z3475⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R (R Z4922 u27 27) u91 91),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨(R u65 Z1700 65),(R Z6542 u30 30),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2726 53),Z7656,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3776⟩,⟨⟨Z956,(R (R Z5216 u27 27) u91 91),Z956,Z956⟩,⟨Z1982,(R Z6828 u64 64),Z1982,Z1982⟩,⟨(R u121 Z2938 121),(R Z7791 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4094⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4588,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1162,Z5782,Z1162,Z1162⟩,⟨Z2243,Z7083,Z2243,Z2243⟩,(R Z3259 u125 125)⟩,⟨⟨Z461,(R (R (R Z4802 u27 27) u78 78) u91 91),Z461,Z461⟩,⟨Z1447,(R Z6194 u30 30),Z1447,Z1447⟩,⟨(R (R Z2502 u80 80) u111 111),(R Z7287 u111 111),(R (R Z2502 u80 80) u111 111),(R (R Z2502 u80 80) u111 111)⟩,Z3540⟩,⟨⟨(R u77 Z743 77),(R (R Z4960 u27 27) u91 91),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨Z1788,Z6630,Z1788,Z1788⟩,⟨(R u53 Z2757 53),(R Z7682 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3841⟩,⟨⟨(R u4 Z990 4),(R (R Z5320 u27 27) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z2029 u101 101) u111 111),Z6874,(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨(R u121 Z2977 121),(R (R Z7831 u64 64) u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4186⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4213,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1008 68),Z5375,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2052 u38 38),(R Z6883 u64 64),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2982 121),(R Z7837 u111 111),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z207 65),Z4650,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1169,Z5800,Z1169,Z1169⟩,⟨Z2269,Z7107,Z2269,Z2269⟩,Z3293⟩,⟨⟨(R Z487 u78 78),(R (R (R (R Z4809 u27 27) u78 78) u91 91) u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1472 u13 13) u30 30),Z6218,(R (R Z1472 u13 13) u30 30),(R (R Z1472 u13 13) u30 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7500 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3589⟩,⟨⟨(R u16 Z762 16),Z4968,(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1803,(R Z6650 u64 64),Z1803,Z1803⟩,⟨(R u117 (R u102 Z2785 102) 117),(R Z7692 u30 30),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4316 u27 27) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1064 117),(R (R (R Z5469 u27 27) u91 91) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6961 u30 30),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u124 Z3089 124)⟩,⟨⟨Z303,Z4702,Z303,Z303⟩,⟨(R u32 Z1197 32),Z5978,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2361,(R Z7132 u30 30),Z2361,Z2361⟩,Z3372⟩,⟨⟨(R Z543 u91 91),(R Z4863 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1551 u78 78),Z6418,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2623,Z7574,Z2623,Z2623⟩,Z3645⟩,⟨⟨(R u65 Z854 65),Z5046,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1836 4),Z6714,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2843 117),(R (R Z7740 u30 30) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z3981 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4368 u27 27) u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1114,(R (R (R Z5505 u27 27) u91 91) u120 120),Z1114,Z1114⟩,⟨Z2183,(R Z6996 u30 30),Z2183,Z2183⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z341 4),(R Z4744 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),(R Z6062 u30 30),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2408,(R Z7172 u64 64),Z2408,Z2408⟩,Z3424⟩,⟨⟨(R u68 Z581 68),(R Z4893 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6494 u30 30),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2673,Z7641,Z2673,Z2673⟩,Z3732⟩,⟨⟨Z913,(R Z5174 u120 120),Z913,Z913⟩,⟨(R u102 Z1965 102),Z6753,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u57 Z2920 57),(R (R Z7760 u30 30) u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4028 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4552,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1134,Z5724,Z1134,Z1134⟩,⟨Z2224,(R Z7031 u111 111),Z2224,Z2224⟩,(R Z3209 u125 125)⟩,⟨⟨(R u65 Z415 65),(R Z4773 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1335,Z6138,Z1335,Z1335⟩,⟨(R u16 Z2463 16),(R (R Z7254 u30 30) u111 111),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3495⟩,⟨⟨(R (R Z677 u13 13) u30 30),(R Z4933 u120 120),(R (R Z677 u13 13) u30 30),(R (R Z677 u13 13) u30 30)⟩,⟨(R Z1735 u38 38),(R Z6562 u30 30),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u53 Z2736 53),(R Z7666 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3797⟩,⟨⟨(R Z969 u91 91),Z5225,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1995,(R Z6842 u30 30),Z1995,Z1995⟩,⟨Z2946,(R Z7802 u64 64),Z2946,Z2946⟩,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4226,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1015 68),(R (R Z5420 u27 27) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u102 Z2060 102),(R Z6898 u111 111),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u57 Z3013 57),(R Z7843 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z228,(R Z4659 u120 120),Z228,Z228⟩,⟨Z1176,Z5841,Z1176,Z1176⟩,⟨(R u124 Z2276 124),Z7112,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3331⟩,⟨⟨(R Z492 u78 78),(R Z4816 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u77 Z1481 77),Z6350,(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7507,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3596⟩,⟨⟨(R u32 (R u16 Z770 16) 32),Z5010,(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨Z1814,Z6666,Z1814,Z1814⟩,⟨(R u117 (R u102 Z2789 102) 117),Z7699,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4334 u27 27) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,(R (R (R Z5477 u27 27) u91 91) u120 120),Z1088,Z1088⟩,⟨Z2151,Z6973,Z2151,Z2151⟩,(R u124 Z3094 124)⟩,⟨⟨Z316,(R Z4718 u120 120),Z316,Z316⟩,⟨Z1209,Z5998,Z1209,Z1209⟩,⟨(R u109 Z2375 109),(R (R Z7136 u30 30) u64 64),(R u109 Z2375 109),(R u109 Z2375 109)⟩,Z3378⟩,⟨⟨(R u4 Z548 4),(R Z4871 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1556 32),Z6434,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2645,(R Z7587 u64 64),Z2645,Z2645⟩,Z3684⟩,⟨⟨Z885,(R (R Z5088 u27 27) u91 91),Z885,Z885⟩,⟨(R u68 Z1851 68),Z6725,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2847 117),(R (R Z7747 u30 30) u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R (R (R Z3990 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4394,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1118,Z5544,Z1118,Z1118⟩,⟨Z2187,Z7003,Z2187,Z2187⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R Z4749 u78 78),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R Z1311 u30 30),Z6082,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2418,(R Z7228 u30 30),Z2418,Z2418⟩,Z3430⟩,⟨⟨(R u77 Z637 77),(R (R Z4899 u78 78) u120 120),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R u32 (R u16 Z1612 16) 32),Z6514,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨(R u124 Z2701 124),(R Z7646 u30 30),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3754⟩,⟨⟨Z924,(R (R Z5193 u27 27) u91 91),Z924,Z924⟩,⟨(R u102 (R Z1971 u101 101) 102),Z6794,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R u57 Z2929 57),(R (R (R Z7767 u30 30) u64 64) u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4044 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4565,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1151,Z5754,Z1151,Z1151⟩,⟨(R Z2236 u111 111),(R Z7036 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R (R Z4784 u27 27) u78 78) u91 91),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1339,Z6154,Z1339,Z1339⟩,⟨(R u16 Z2472 16),(R Z7262 u111 111),(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3503⟩,⟨⟨(R u16 Z712 16),Z4946,(R u16 Z712 16),(R u16 Z712 16)⟩,⟨(R u102 Z1750 102),Z6602,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u117 Z2742 117),Z7673,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3826⟩,⟨⟨(R u4 Z978 4),Z5276,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2010,(R Z6846 u30 30),Z2010,Z2010⟩,⟨(R u57 Z2954 57),(R Z7817 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R (R Z4130 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4240 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1027 53),(R (R Z5426 u27 27) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2081 u120 120),(R Z6907 u30 30),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z3036 121),(R Z7851 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z254 u38 38),Z4672,(R Z254 u38 38),(R Z254 u38 38)⟩,⟨Z1180,(R Z5849 u120 120),Z1180,Z1180⟩,⟨(R u124 Z2284 124),(R Z7118 u30 30),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3339⟩,⟨⟨Z515,(R Z4849 u78 78),Z515,Z515⟩,⟨(R Z1495 u125 125),Z6374,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2582,(R Z7526 u30 30),Z2582,Z2582⟩,Z3619⟩,⟨⟨(R u32 (R u16 Z778 16) 32),Z5016,(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨Z1818,Z6682,Z1818,Z1818⟩,⟨(R u53 Z2809 53),(R Z7720 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4352 u27 27) u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1102 u30 30),(R (R Z5492 u27 27) u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2164,(R Z6981 u64 64),Z2164,Z2164⟩,(R u124 Z3098 124)⟩,⟨⟨Z329,(R Z4733 u78 78),Z329,Z329⟩,⟨(R (R Z1232 u96 96) u120 120),Z6014,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u109 Z2380 109),(R Z7144 u64 64),(R u109 Z2380 109),(R u109 Z2380 109)⟩,Z3385⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4883 u78 78),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R u32 Z1563 32),(R Z6454 u30 30),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2661,(R Z7604 u64 64),Z2661,Z2661⟩,Z3696⟩,⟨⟨Z890,(R (R Z5095 u27 27) u91 91),Z890,Z890⟩,⟨(R u68 Z1859 68),Z6734,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2880 u64 64),(R (R Z7751 u30 30) u111 111),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4005 u78 78)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4408 u120 120),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1122,(R Z5555 u120 120),Z1122,Z1122⟩,⟨Z2196,(R Z7015 u64 64),Z2196,Z2196⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4753 u27 27) u78 78) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1319,(R Z6098 u64 64),Z1319,Z1319⟩,⟨(R Z2423 u45 45),(R Z7237 u64 64),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3470⟩,⟨⟨(R u109 (R u77 Z641 77) 109),(R (R Z4906 u27 27) u91 91),(R u109 (R u77 Z641 77) 109),(R u109 (R u77 Z641 77) 109)⟩,⟨(R u1 Z1663 1),(R Z6530 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2721 53),(R Z7650 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3762⟩,⟨⟨(R Z942 u27 27),(R (R Z5212 u27 27) u91 91),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u102 (R Z1975 u101 101) 102),Z6823,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u121 Z2934 121),(R Z7784 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4080⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4576 u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1158,Z5772,Z1158,Z1158⟩,⟨(R Z2240 u111 111),Z7049,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3244⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z4794 u78 78),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u124 Z1435 124),Z6182,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2494,(R Z7280 u111 111),Z2494,Z2494⟩,Z3531⟩,⟨⟨Z723,(R (R Z4956 u27 27) u91 91),Z723,Z723⟩,⟨Z1773,(R Z6618 u111 111),Z1773,Z1773⟩,⟨Z2753,Z7678,Z2753,Z2753⟩,Z3833⟩,⟨⟨(R u4 Z986 4),Z5296,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z2025 u101 101) u111 111),(R Z6862 u64 64),(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7824 u111 111),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩,Z4166⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4254 u27 27) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z5460 u27 27) u91 91) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6913,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u124 Z3084 124)⟩,⟨⟨(R Z275 u78 78),Z4686,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1186,Z5954,Z1186,Z1186⟩,⟨(R u109 (R u77 Z2328 77) 109),(R Z7127 u64 64),(R u109 (R u77 Z2328 77) 109),(R u109 (R u77 Z2328 77) 109)⟩,Z3353⟩,⟨⟨Z526,(R Z4858 u78 78),Z526,Z526⟩,⟨Z1544,(R Z6398 u64 64),Z1544,Z1544⟩,⟨Z2608,(R Z7556 u64 64),Z2608,Z2608⟩,Z3635⟩,⟨⟨(R u65 Z843 65),Z5037,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1828 4),(R Z6698 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2819 53),(R Z7732 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4356 u27 27) u91 91) u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1107,(R (R (R Z5499 u27 27) u91 91) u120 120),Z1107,Z1107⟩,⟨Z2176,(R Z6991 u64 64),Z2176,Z2176⟩,(R u124 Z3102 124)⟩,⟨⟨Z334,(R Z4737 u78 78),Z334,Z334⟩,⟨(R u57 Z1242 57),Z6030,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u102 Z2388 102),Z7163,(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3415⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4888 u78 78),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1595,Z6474,Z1595,Z1595⟩,⟨Z2666,(R Z7633 u30 30),Z2666,Z2666⟩,Z3725⟩,⟨⟨Z901,(R (R Z5100 u27 27) u91 91),Z901,Z901⟩,⟨(R u68 Z1864 68),Z6740,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2885 u64 64),(R (R Z7756 u30 30) u111 111),(R Z2885 u64 64),(R Z2885 u64 64)⟩,(R Z4023 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4513,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1126,(R Z5582 u120 120),Z1126,Z1126⟩,⟨Z2215,Z7023,Z2215,Z2215⟩,Z3203⟩,⟨⟨(R u68 Z379 68),(R Z4759 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1328,Z6122,Z1328,Z1328⟩,⟨Z2455,(R Z7250 u30 30),Z2455,Z2455⟩,Z3488⟩,⟨⟨(R u16 Z663 16),Z4926,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R Z1706 u101 101),(R Z6546 u30 30),(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨(R u53 Z2728 53),(R Z7657 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3778⟩,⟨⟨(R Z964 u91 91),(R (R Z5217 u27 27) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1984,(R Z6829 u30 30),Z1984,Z1984⟩,⟨(R u121 Z2942 121),Z7792,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4096⟩⟩,⟨⟨⟨Z175,Z4596,Z175,Z175⟩,⟨Z1163,(R Z5785 u120 120),Z1163,Z1163⟩,⟨Z2264,Z7087,Z2264,Z2264⟩,(R (R Z3260 u111 111) u125 125)⟩,⟨⟨Z462,(R (R (R Z4803 u27 27) u78 78) u91 91),Z462,Z462⟩,⟨Z1458,Z6202,Z1458,Z1458⟩,⟨(R (R Z2503 u80 80) u111 111),(R Z7289 u64 64),(R (R Z2503 u80 80) u111 111),(R (R Z2503 u80 80) u111 111)⟩,Z3550⟩,⟨⟨(R u77 Z745 77),(R (R Z4961 u27 27) u91 91),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨Z1789,Z6634,Z1789,Z1789⟩,⟨(R u53 Z2758 53),(R Z7684 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3854⟩,⟨⟨(R u68 Z999 68),(R (R (R Z5323 u27 27) u91 91) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2030,(R Z6877 u64 64),Z2030,Z2030⟩,⟨(R u121 Z2978 121),(R Z7832 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R (R Z4193 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4214,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1010 68),Z5381,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2055,Z6884,Z2055,Z2055⟩,⟨Z2999,(R Z7839 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z4651,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1172,Z5809,Z1172,Z1172⟩,⟨(R u124 Z2271 124),(R Z7108 u30 30),(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R u124 Z3296 124)⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4811 u27 27) u78 78) u91 91),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1473 u13 13),(R Z6222 u111 111),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7502 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3591⟩,⟨⟨(R u32 (R u16 Z764 16) 32),Z4972,(R u32 (R u16 Z764 16) 32),(R u32 (R u16 Z764 16) 32)⟩,⟨Z1805,Z6654,Z1805,Z1805⟩,⟨(R u117 Z2786 117),(R (R Z7694 u30 30) u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4326 u27 27) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),(R (R Z5472 u27 27) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2136,Z6967,Z2136,Z2136⟩,(R u124 Z3090 124)⟩,⟨⟨Z304,Z4708,Z304,Z304⟩,⟨(R u32 Z1200 32),Z5982,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2364,(R Z7133 u30 30),Z2364,Z2364⟩,Z3373⟩,⟨⟨(R Z544 u91 91),(R (R Z4864 u78 78) u120 120),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6422,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2634,Z7576,Z2634,Z2634⟩,Z3647⟩,⟨⟨Z859,Z5050,Z859,Z859⟩,⟨(R u4 Z1837 4),Z6719,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2844 117),(R Z7742 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4381,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1115,(R (R Z5508 u27 27) u91 91),Z1115,Z1115⟩,⟨Z2184,(R Z6997 u30 30),Z2184,Z2184⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4745 u78 78),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R Z1282 u91 91),Z6070,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2409,(R Z7214 u64 64),Z2409,Z2409⟩,Z3425⟩,⟨⟨(R u68 Z586 68),(R (R Z4894 u78 78) u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1603 u96 96),Z6502,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2678,(R Z7642 u64 64),Z2678,Z2678⟩,Z3743⟩,⟨⟨Z914,Z5177,Z914,Z914⟩,⟨(R u102 Z1966 102),(R Z6754 u30 30),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u57 Z2922 57),(R (R Z7762 u30 30) u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4553,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1135,(R Z5743 u120 120),Z1135,Z1135⟩,⟨Z2225,(R Z7033 u64 64),Z2225,Z2225⟩,Z3211⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z4774 u78 78),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1336,Z6142,Z1336,Z1336⟩,⟨Z2465,(R (R Z7256 u30 30) u64 64),Z2465,Z2465⟩,Z3498⟩,⟨⟨Z705,(R (R Z4937 u27 27) u91 91),Z705,Z705⟩,⟨(R Z1738 u38 38),(R (R Z6566 u30 30) u64 64),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u117 Z2737 117),Z7667,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3801⟩,⟨⟨Z970,Z5228,Z970,Z970⟩,⟨Z1998,(R Z6843 u30 30),Z1998,Z1998⟩,⟨(R u57 Z2951 57),Z7806,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4230,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1016 68),(R (R Z5421 u27 27) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2061,Z6904,Z2061,Z2061⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7845 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z249,(R Z4660 u120 120),Z249,Z249⟩,⟨Z1177,Z5842,Z1177,Z1177⟩,⟨(R u124 Z2278 124),Z7114,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3333⟩,⟨⟨Z493,(R Z4819 u78 78),Z493,Z493⟩,⟨(R u77 Z1485 77),Z6354,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7508,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3613⟩,⟨⟨(R u16 Z771 16),Z5012,(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1815,(R Z6670 u64 64),Z1815,Z1815⟩,⟨Z2806,Z7701,Z2806,Z2806⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4346 u27 27) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1097 u30 30),(R (R Z5479 u27 27) u91 91),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2154,Z6976,Z2154,Z2154⟩,(R u124 Z3095 124)⟩,⟨⟨Z322,(R Z4720 u120 120),Z322,Z322⟩,⟨Z1211,Z6002,Z1211,Z1211⟩,⟨(R u109 (R u102 Z2376 102) 109),Z7138,(R u109 (R u102 Z2376 102) 109),(R u109 (R u102 Z2376 102) 109)⟩,Z3380⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z4872 u78 78) u120 120),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R u32 Z1557 32),Z6442,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2646,(R Z7588 u30 30),Z2646,Z2646⟩,Z3690⟩,⟨⟨Z887,(R (R Z5091 u27 27) u91 91),Z887,Z887⟩,⟨(R u68 Z1853 68),Z6726,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2848 117),(R Z7748 u30 30),(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R (R (R Z3992 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4398,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1119,Z5545,Z1119,Z1119⟩,⟨Z2188,Z7005,Z2188,Z2188⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R Z4750 u78 78),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1315,Z6086,Z1315,Z1315⟩,⟨Z2419,Z7229,Z2419,Z2419⟩,Z3456⟩,⟨⟨(R u109 (R u77 Z638 77) 109),(R (R Z4900 u78 78) u120 120),(R u109 (R u77 Z638 77) 109),(R u109 (R u77 Z638 77) 109)⟩,⟨(R u32 (R u16 Z1614 16) 32),Z6518,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R u124 Z2706 124),(R Z7647 u30 30),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3756⟩,⟨⟨(R Z938 u27 27),Z5198,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u102 (R Z1972 u101 101) 102),Z6818,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R u121 Z2930 121),(R (R Z7768 u30 30) u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4045 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4566,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1153,(R Z5757 u120 120),Z1153,Z1153⟩,⟨(R Z2237 u111 111),Z7042,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z427 65),(R Z4789 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1340,(R Z6158 u111 111),Z1340,Z1340⟩,⟨(R Z2475 u64 64),(R Z7264 u64 64),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3505⟩,⟨⟨(R u16 Z713 16),Z4951,(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R u102 Z1755 102),Z6606,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u117 Z2745 117),(R Z7675 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3827⟩,⟨⟨(R u4 Z980 4),Z5292,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2013,(R (R Z6847 u30 30) u64 64),Z2013,Z2013⟩,⟨(R u57 Z2955 57),Z7819,(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4246,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u53 Z1032 53),(R (R (R Z5427 u27 27) u91 91) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u57 Z2086 57),Z6908,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3037 121),(R (R Z7852 u64 64) u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u102 Z258 102),Z4674,(R u102 Z258 102),(R u102 Z258 102)⟩,⟨Z1181,Z5852,Z1181,Z1181⟩,⟨(R u124 Z2285 124),Z7119,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3341⟩,⟨⟨(R Z517 u27 27),(R Z4854 u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1531,Z6382,Z1531,Z1531⟩,⟨Z2585,(R (R Z7528 u30 30) u111 111),Z2585,Z2585⟩,Z3620⟩,⟨⟨(R u16 Z780 16),Z5020,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u4 Z1822 4),(R Z6686 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2810 53),(R Z7722 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4353 u27 27) u91 91) u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1103,(R (R Z5493 u27 27) u91 91),Z1103,Z1103⟩,⟨Z2166,(R Z6982 u30 30),Z2166,Z2166⟩,(R u124 Z3099 124)⟩,⟨⟨Z330,(R Z4734 u78 78),Z330,Z330⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z6018 u111 111),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u109 (R u102 Z2382 102) 109),(R Z7151 u64 64),(R u109 (R u102 Z2382 102) 109),(R u109 (R u102 Z2382 102) 109)⟩,Z3386⟩,⟨⟨(R u4 Z560 4),(R Z4884 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1568,Z6462,Z1568,Z1568⟩,⟨Z2662,(R Z7622 u64 64),Z2662,Z2662⟩,Z3710⟩,⟨⟨Z895,(R (R Z5096 u27 27) u91 91),Z895,Z895⟩,⟨(R u68 Z1860 68),Z6736,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2881 u64 64),(R (R Z7753 u30 30) u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4009 u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4416,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1123,Z5570,Z1123,Z1123⟩,⟨Z2198,Z7018,Z2198,Z2198⟩,Z3198⟩,⟨⟨(R u68 Z367 68),(R Z4754 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1322,Z6102,Z1322,Z1322⟩,⟨(R Z2424 u45 45),(R Z7245 u111 111),(R Z2424 u45 45),(R Z2424 u45 45)⟩,Z3471⟩,⟨⟨(R u109 (R u77 Z644 77) 109),Z4914,(R u109 (R u77 Z644 77) 109),(R u109 (R u77 Z644 77) 109)⟩,⟨(R u65 Z1689 65),(R Z6534 u30 30),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2722 53),(R (R Z7651 u30 30) u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3763⟩,⟨⟨Z947,(R (R Z5213 u27 27) u91 91),Z947,Z947⟩,⟨Z1977,Z6825,Z1977,Z1977⟩,⟨(R u121 Z2936 121),(R Z7786 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4084⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4584,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1160,Z5773,Z1160,Z1160⟩,⟨(R Z2241 u111 111),(R Z7050 u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3246⟩,⟨⟨Z440,(R (R Z4795 u78 78) u120 120),Z440,Z440⟩,⟨(R u124 Z1436 124),Z6186,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2497,(R Z7282 u64 64),Z2497,Z2497⟩,Z3534⟩,⟨⟨Z724,(R (R Z4957 u27 27) u91 91),Z724,Z724⟩,⟨Z1782,Z6622,Z1782,Z1782⟩,⟨(R u53 Z2754 53),(R Z7679 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3835⟩,⟨⟨(R u4 Z987 4),Z5297,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2026 u101 101),(R Z6868 u64 64),(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R u124 (R u121 Z2975 121) 124),(R Z7827 u111 111),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩,(R Z4174 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4256 u27 27) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1058 117),(R (R Z5462 u27 27) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2123 121),(R Z6914 u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u124 Z3085 124)⟩,⟨⟨Z281,Z4688,Z281,Z281⟩,⟨Z1189,Z5958,Z1189,Z1189⟩,⟨(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),(R Z7128 u30 30),(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125)⟩,Z3355⟩,⟨⟨Z532,(R Z4859 u78 78),Z532,Z532⟩,⟨(R (R Z1547 u78 78) u96 96),Z6402,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2609,(R Z7566 u64 64),Z2609,Z2609⟩,Z3639⟩,⟨⟨(R u65 Z845 65),(R Z5038 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1831 4),(R Z6702 u111 111),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2820 53),(R Z7735 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4361 u27 27) u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1108,(R (R Z5501 u27 27) u91 91),Z1108,Z1108⟩,⟨Z2177,(R Z6992 u30 30),Z2177,Z2177⟩,(R u124 Z3103 124)⟩,⟨⟨(R u4 Z335 4),(R Z4740 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1268 121),Z6034,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u102 Z2391 102),(R Z7167 u111 111),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3417⟩,⟨⟨(R u4 Z566 4),(R Z4889 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1599,Z6478,Z1599,Z1599⟩,⟨Z2667,Z7637,Z2667,Z2667⟩,Z3726⟩,⟨⟨Z903,(R (R Z5101 u27 27) u91 91),Z903,Z903⟩,⟨(R u102 Z1961 102),(R Z6745 u111 111),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u57 Z2914 57),(R Z7757 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4024 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4520,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1127,Z5586,Z1127,Z1127⟩,⟨Z2217,(R Z7026 u64 64),Z2217,Z2217⟩,(R Z3205 u125 125)⟩,⟨⟨(R Z384 u80 80),(R (R Z4764 u78 78) u120 120),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1329,Z6126,Z1329,Z1329⟩,⟨(R u16 Z2458 16),(R Z7251 u30 30),(R u16 Z2458 16),(R u16 Z2458 16)⟩,Z3489⟩,⟨⟨(R u16 Z665 16),Z4927,(R u16 Z665 16),(R u16 Z665 16)⟩,⟨Z1712,(R Z6550 u30 30),Z1712,Z1712⟩,⟨(R u53 Z2729 53),(R Z7659 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3780⟩,⟨⟨Z966,(R (R (R Z5218 u27 27) u91 91) u120 120),Z966,Z966⟩,⟨Z1986,Z6833,Z1986,Z1986⟩,⟨(R u121 Z2943 121),(R (R Z7795 u64 64) u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4098⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4608 u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1164,Z5788,Z1164,Z1164⟩,⟨(R Z2266 u60 60),Z7091,(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨Z464,(R (R (R Z4804 u27 27) u78 78) u91 91),Z464,Z464⟩,⟨(R Z1469 u30 30),Z6206,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2504 u80 80) u111 111),(R Z7290 u111 111),(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩,Z3566⟩,⟨⟨Z748,(R (R (R Z4962 u27 27) u91 91) u120 120),Z748,Z748⟩,⟨Z1790,Z6638,Z1790,Z1790⟩,⟨(R u53 Z2760 53),(R (R Z7686 u64 64) u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3861⟩,⟨⟨(R u68 Z1002 68),(R (R Z5326 u27 27) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2038,(R Z6878 u111 111),Z2038,Z2038⟩,⟨(R u121 Z2979 121),Z7833,(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R (R Z4194 u27 27) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26215 ok26215)
