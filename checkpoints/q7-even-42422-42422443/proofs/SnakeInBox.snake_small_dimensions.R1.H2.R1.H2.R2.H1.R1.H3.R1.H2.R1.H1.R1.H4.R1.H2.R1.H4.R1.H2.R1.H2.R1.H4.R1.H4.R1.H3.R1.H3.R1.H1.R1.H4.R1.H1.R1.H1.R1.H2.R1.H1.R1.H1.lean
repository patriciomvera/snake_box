import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s14207 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 14765178902) (lf 155659) (lf 155659)) (lf 9224227824150619963546) (lf 8855486620552901755048) (lf 1884262)) (node (lf 14027071633) (lf 14564270277) (lf 974965) (lf 126458199326806)) (node (lf 12148088997) (lf 1761367) (lf 1711436585663037500) (lf 15234859020)) (node (lf 16174686383) (lf 140202833862871) (lf 3342673) (lf 1022431477910601798))) (node (node (node (lf 1384601) (lf 14765260832) (lf 1384601) (lf 1384601)) (lf 2089151) (lf 1958091) (lf 138552156323916)) (node (lf 1243022086067363858) (lf 12249124497688531337228) (lf 1728691) (lf 139653278580836)) (node (lf 7046766629) (lf 6510288983) (lf 1148555359906676926) (lf 1022435872601735188)) (node (lf 12550824099) (lf 123710025179297) (lf 3514795) (lf 14898978910))) (node (node (node (lf 13624369291) (lf 14765457464) (lf 13624369291) (lf 13624369291)) (lf 4765294659) (lf 16980484325) (lf 138553498501216)) (node (lf 3825410069) (lf 6375923727) (lf 16980549813) (lf 9150566962934502342742)) (node (lf 1433771) (lf 1117015867454455960) (lf 3211543) (lf 1022425977802244128)) (node (lf 12819259559) (lf 134705812644037) (lf 3482023) (lf 114358605185036))) (node (node (node (lf 2214731791) (lf 127557845188696) (lf 2214731791) (lf 2214731791)) (lf 126457260597442) (lf 16040911023) (lf 131953073193006)) (node (lf 102264984453258) (lf 1080987069898653896) (lf 136905574121688) (lf 9372063008604333998182)) (node (lf 1433647) (lf 139103322218701) (lf 3277113) (lf 1022435873809694758)) (node (lf 2039993) (lf 66527500755045) (lf 3506557) (lf 6789077440436839301140)))) (node (node (node (node (lf 1597579) (lf 96767358402586) (lf 1597579) (lf 1597579)) (lf 68723570860085) (lf 909421) (lf 2080894)) (node (lf 1812111379) (lf 15638143177) (lf 974931) (lf 139652339056726)) (node (lf 1324083581899038754) (lf 103367511432038939215151174) (lf 1139548160517701820) (lf 1022431474152505358)) (node (lf 1450153) (lf 1843297) (lf 3490133) (lf 1022435876628267088))) (node (node (node (lf 1138699) (lf 96768029491236) (lf 1138699) (lf 1138699)) (lf 12819341489) (lf 1663147) (lf 126458199326806)) (node (lf 12080840853) (lf 121510062301325) (lf 8121131109) (lf 138554572243056)) (node (lf 11342766245) (lf 8120901657) (lf 3178761) (lf 16845537300)) (node (lf 31339638464533) (lf 123709622460577) (lf 3506533) (lf 16846225512))) (node (node (node (lf 1207006482650996746) (lf 108864805060676) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 1613893) (lf 1941709) (lf 138553766936676)) (node (lf 10268893333) (lf 7583965261) (lf 8121147479) (lf 9150611998930776129622)) (node (lf 12550758563) (lf 12765696389844703002650) (lf 3162395) (lf 1022439171941974048)) (node (lf 104465954128022) (lf 9003074083391570215076) (lf 3252619) (lf 84671925010446))) (node (node (lf 3288473613) (lf 4899528773) (lf 62129454063665) (lf 112162668904506)) (node (lf 981886983751221386) (lf 1080987069898621072) (lf 136904768684216) (lf 1022401787203895308)) (node (lf 105015240155279) (lf 138553297944780) (lf 3522875) (lf 1022424879364341808)) (node (lf 1531963) (lf 66527500738601) (lf 3408255) (lf 87970862596116)))) (node (node (node (node (lf 106663500726410) (lf 127553684439066) (lf 106663500726410) (lf 106663500726410)) (lf 1548469) (lf 109412288176133264657432618) (lf 131953475846196)) (node (lf 12013707411) (lf 6107537483) (lf 2056437) (lf 138553095848026)) (node (lf 15503581351) (lf 122610110881943) (lf 14093884496544902529118) (lf 16845488142)) (node (lf 16174686353) (lf 53332287299617) (lf 3391835) (lf 16846028880))) (node (node (node (lf 9597722763) (lf 14765309990) (lf 9597722763) (lf 9597722763)) (lf 12685090993) (lf 7584194637) (lf 139652339056726)) (node (lf 14429642899) (lf 8117504253868195217548) (lf 1024117) (lf 8855464075059188760628)) (node (lf 11879653541) (lf 136903762043033) (lf 3293449) (lf 124809334931478)) (node (lf 101716973625493) (lf 1876195) (lf 3457383) (lf 82472767504396))) (node (node (node (lf 112159850864778) (lf 127556503011396) (lf 112159850864778) (lf 112159850864778)) (lf 125907840311491) (lf 8523735143) (lf 138553901154406)) (node (lf 10805780629) (lf 101553901350691461164236816) (lf 2039929) (lf 9298239996915272777818)) (node (lf 12685025421) (lf 122610245001371) (lf 3277089) (lf 1022408385884373028)) (node (lf 1515577) (lf 131407277777095) (lf 3449251) (lf 7674638246268285353998))) (node (node (lf 5436219409) (lf 5973286981) (lf 13577312605488510795824) (lf 139650460008506)) (node (lf 15100813465) (lf 14698602707) (lf 1007675) (lf 1022420478901846028)) (node (lf 8781505959783715651750) (lf 6510338135) (lf 3162439) (lf 1044959919931719728)) (node (lf 34638576050203) (lf 132506789404873) (lf 1425454) (lf 14765162516)))) (node (node (node (node (lf 1188989886728962064) (lf 107762877497376) (lf 1188989886728962064) (lf 1188989886728962064)) (lf 69823216705583) (lf 1941707) (lf 117661435084876)) (node (lf 14161207443) (lf 13758980235) (lf 2056419) (lf 139653010145376)) (node (lf 3288670247) (lf 972895731106496662) (lf 115457101795695841518534718) (lf 1022413882368851988)) (node (lf 1482931) (lf 123710025212121) (lf 3318163) (lf 15235481688))) (node (node (node (lf 10403045515) (lf 114361021104176) (lf 10403045515) (lf 10403045515)) (lf 855787295642878112) (lf 16175177957) (lf 136354072559706)) (node (lf 2214797335) (lf 8707854109071898083468) (lf 16980582645) (lf 9150666023434607001652)) (node (lf 15637815465) (lf 1008925627905540248) (lf 3211535) (lf 1022407286104293408)) (node (lf 9002839869819446395028) (lf 57731139018789) (lf 3375473) (lf 87970325725196))) (node (node (node (lf 9664848010) (lf 14765654096) (lf 9664848010) (lf 9664848010)) (lf 1630279) (lf 16175194343) (lf 139654620758136)) (node (lf 14563942553) (lf 123709085556881) (lf 13872496543863466033208) (lf 8855473106447699329120)) (node (lf 1062946280492531852) (lf 9224371956382669815962) (lf 3162407) (lf 1022435873675477028)) (node (lf 1515701) (lf 1071984270166999206) (lf 3391869) (lf 14765113358))) (node (node (lf 14026940559) (lf 14027399367) (lf 8892402629997261095088) (lf 139651667968076)) (node (lf 11208532131) (lf 14698569875) (lf 2056379) (lf 1022431474018287628)) (node (lf 62125695688745) (lf 8523604059) (lf 3490125) (lf 15235219512)) (node (lf 105016045559963) (lf 136905372803273) (lf 1753174) (lf 87970996813846))))) (node (node (node (node (node (lf 286739) (lf 127553416003606) (lf 286739) (lf 286739)) (lf 9224218816401005428890) (lf 9150634525732254580904) (lf 1966192)) (node (lf 14027202705) (lf 15638012101) (lf 958547) (lf 131955757547606)) (node (lf 15369412773) (lf 52232775720983) (lf 139104664395965) (lf 16845471756)) (node (lf 11879702697) (lf 140202699612375) (lf 3391829) (lf 1022435875957178438))) (node (node (node (lf 1646745) (lf 122056528871456) (lf 1646745) (lf 1646745)) (lf 17114325167) (lf 1958059) (lf 139651667968076)) (node (lf 10201768082) (lf 121509793849485) (lf 1126034062429536434) (lf 131956831289446)) (node (lf 3825606697) (lf 8120901719) (lf 3416479) (lf 1022439171136667668)) (node (lf 1482805) (lf 123709890961617) (lf 3391845) (lf 15235530846))) (node (node (node (lf 7453250302387237781643) (lf 122058407919676) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 13356277955) (lf 15906676941) (lf 126459138850916)) (node (lf 5972893717) (lf 12322920488879407054918) (lf 16443547829) (lf 9371927891819419615318)) (node (lf 1532075) (lf 1794139) (lf 3227927) (lf 1022431475360464928)) (node (lf 12819259543) (lf 128108474179749) (lf 3391859) (lf 14765096972))) (node (node (node (lf 3288473615) (lf 14899970142) (lf 3288473615) (lf 3288473615)) (lf 1035945575462789314) (lf 17114718383) (lf 138550143057966)) (node (lf 119857170497674) (lf 1008921229187940496) (lf 136905574121656) (lf 1022395190134030348)) (node (lf 26941189316623) (lf 1135030266232520908) (lf 3309881) (lf 1044959919260631078)) (node (lf 16711622837) (lf 66528037642343) (lf 3539325) (lf 82473304375316)))) (node (node (node (node (lf 1335443) (lf 114359544709146) (lf 1335443) (lf 1335443)) (lf 1548475) (lf 893003) (lf 138550143057966)) (node (lf 1812127763) (lf 8560262142083443769540) (lf 974899) (lf 123159932829786)) (node (lf 1324114368224616482) (lf 122610110882003) (lf 9335178535360133824700) (lf 124809334865934)) (node (lf 16174686377) (lf 53332690018385) (lf 3424599) (lf 124809335406672))) (node (node (node (lf 1006739467) (lf 108862657576996) (lf 1006739467) (lf 1006739467)) (lf 12819341473) (lf 9224444023323630321834) (lf 131955757547606)) (node (lf 1252047977019793426) (lf 121509793800333) (lf 991349) (lf 139654083887216)) (node (lf 11879653543) (lf 103972048137830297584074776) (lf 3211529) (lf 1022405086409916438)) (node (lf 33538661720085) (lf 1013431976446263456) (lf 3359079) (lf 5903597691702104670220))) (node (node (node (lf 147339658526733) (lf 114362363281476) (lf 147339658526733) (lf 147339658526733)) (lf 6778593349) (lf 7584211047) (lf 139653278580836)) (node (lf 10805780631) (lf 7584096337) (lf 8523800679) (lf 9372062999808240975958)) (node (lf 12684976269) (lf 12765696388194831515674) (lf 3178785) (lf 1044959918857977888)) (node (lf 101167016493206) (lf 57731273252903) (lf 3375481) (lf 6493974567954688507918))) (node (node (lf 5435957261) (lf 5436416071) (lf 13577312605488510992464) (lf 126456320278586)) (node (lf 158331889188880) (lf 8855446076609772716176) (lf 1024123) (lf 1022407284762116108)) (node (lf 105015105872015) (lf 138553499295948) (lf 3350935) (lf 1022431476434206768)) (node (lf 34638710399027) (lf 66528037642313) (lf 3441023) (lf 96766955749396)))) (node (node (node (node (lf 204817) (lf 7674638256163890004000) (lf 204817) (lf 204817)) (lf 16980091061) (lf 1958125) (lf 119859250413626)) (node (lf 14161191059) (lf 745547) (lf 2007267) (lf 139652607492186)) (node (lf 1035923583082487970) (lf 119311441649815) (lf 14093884496544902529086) (lf 1022399588717477908)) (node (lf 16174686377) (lf 1585320401457315920) (lf 3440987) (lf 124809335472216))) (node (node (node (lf 10403029131) (lf 107763951239216) (lf 10403029131) (lf 10403029131)) (lf 12685090977) (lf 8389501029) (lf 125358956118106)) (node (lf 117657945956498) (lf 8707800064226900869260) (lf 8389566517) (lf 9150611980239078457396)) (node (lf 12416524453) (lf 136904298930377) (lf 3326217) (lf 1044959918186889238)) (node (lf 103915996881045) (lf 1892579) (lf 3391851) (lf 84671790792716))) (node (node (node (lf 1215997189231337482) (lf 114362497499206) (lf 1215997189231337482) (lf 1215997189231337482)) (lf 112163609419970) (lf 909415) (lf 136355548954736)) (node (lf 12416393365) (lf 123709085556937) (lf 66527500640313) (lf 9372063002007264231514)) (node (lf 12684927117) (lf 9224371956933029675210) (lf 3178789) (lf 1022413883442593828)) (node (lf 66524279119897) (lf 131407277777063) (lf 3187075) (lf 96766553096206))) (node (node (lf 9731956877) (lf 7047028805) (lf 132506789224625) (lf 117661435084876)) (node (lf 15100813457) (lf 14430134467) (lf 2072827) (lf 1022421578413490188)) (node (lf 8781505959783715651726) (lf 69825498701911) (lf 3293511) (lf 15235153968)) (node (lf 94905178124558541550665770) (lf 132506789404841) (lf 1474612) (lf 127553281785876)))) (node (node (node (node (lf 1253521) (lf 108862389141536) (lf 1253521) (lf 1253521)) (lf 1564859) (lf 1941675) (lf 119860458373196)) (node (lf 12013756563) (lf 14698504387) (lf 2056403) (lf 126459138850916)) (node (lf 7046766631) (lf 999917878962077846) (lf 140204511707358) (lf 1022418280415428628)) (node (lf 1532083) (lf 123710025212113) (lf 3375457) (lf 124809469722718))) (node (node (node (lf 11476787339) (lf 14765391920) (lf 11476787339) (lf 11476787339)) (lf 104466222612656) (lf 16980517101) (lf 139652607492186)) (node (lf 3825410071) (lf 6376005703) (lf 16712114405) (lf 8486466156383682871372)) (node (lf 15637881001) (lf 1117015867454570648) (lf 3195157) (lf 1022408385615937568)) (node (lf 9002857884217955877012) (lf 107598678076773038304280644) (lf 3408241) (lf 7674638245168773726220))) (node (node (node (lf 11678122127) (lf 122059750096976) (lf 11678122127) (lf 11678122127)) (lf 6912925767) (lf 17114734831) (lf 139654889193596)) (node (lf 14564139161) (lf 132505178579089) (lf 136905641238745) (lf 9371981942711529554020)) (node (lf 1062952877965000844) (lf 123709890977997) (lf 3309863) (lf 1044959919126413348)) (node (lf 16711622837) (lf 1071983720075411622) (lf 3416479) (lf 122055320911886))) (node (node (lf 10805715085) (lf 14564270279) (lf 1085498367919390896) (lf 119861129461846)) (node (lf 11476967587) (lf 5973368901) (lf 1711436586065756268) (lf 1022435872064864268)) (node (lf 11216124826914795094032) (lf 8523604055) (lf 3408207) (lf 16845832248)) (node (lf 103916399648923) (lf 136905372803241) (lf 1785946) (lf 96767089967126))))) (node (node (node (node (node (lf 1204363) (lf 6493974574551758274586) (lf 1204363) (lf 1204363)) (lf 9224227823600260169882) (lf 9150666052579047833768) (lf 2031736)) (node (lf 7674638256168252850316) (lf 14564335817) (lf 958515) (lf 136353804124246)) (node (lf 1026919682362613922) (lf 48934106488855) (lf 1139548161054703836) (lf 1022405085873045518)) (node (lf 11879702673) (lf 1144037465621479638) (lf 3424597) (lf 1022439174492110918))) (node (node (node (lf 1646761) (lf 127554087092256) (lf 1646761) (lf 1646761)) (lf 17114325179) (lf 1859787) (lf 119861129461846)) (node (lf 98966248267922) (lf 121510062301381) (lf 2007157) (lf 138553901154406)) (node (lf 7046832169) (lf 8120967257) (lf 3514795) (lf 1044959918052671508)) (node (lf 33538930286629) (lf 123709890961569) (lf 3424613) (lf 16846143582))) (node (node (node (lf 1155085) (lf 114361960628286) (lf 1155085) (lf 1155085)) (lf 13624729795) (lf 16980484301) (lf 131956697071716)) (node (lf 3825475609) (lf 1712209) (lf 8523817079) (lf 9371954913417183887446)) (node (lf 1400971) (lf 52232909840411) (lf 3277079) (lf 1022435873407041568)) (node (lf 12013854871) (lf 9003074085041039229124) (lf 3424627) (lf 122055186694156))) (node (node (node (lf 5435957263) (lf 15571058792) (lf 5435957263) (lf 5435957263)) (lf 126458200121538) (lf 1144046262788341934) (lf 139649654702126)) (node (lf 119859250946194) (lf 1080978823225868432) (lf 136905573990584) (lf 1022398488668962828)) (node (lf 105015240155303) (lf 123160135155916) (lf 3359035) (lf 15235072038)) (node (lf 16711622825) (lf 66528037642341) (lf 3359103) (lf 6493974571253223391252)))) (node (node (node (node (lf 1597587) (lf 14765211674) (lf 1597587) (lf 1597587)) (lf 16980091067) (lf 909387) (lf 119858847760436)) (node (lf 10134659219) (lf 1663051) (lf 679987) (lf 126458467762266)) (node (lf 11745435815) (lf 119311441748119) (lf 2089087) (lf 1022439170734014478)) (node (lf 1450129) (lf 53332690018337) (lf 3227993) (lf 1022439175163199568))) (node (node (node (lf 1812045835) (lf 127554355527716) (lf 1812045835) (lf 1812045835)) (lf 12819308705) (lf 7584194661) (lf 136353804124246)) (node (lf 118207768879251) (lf 130306960629901) (lf 8121131061) (lf 139654889193596)) (node (lf 12416524455) (lf 136904298930391) (lf 3227913) (lf 1022431474689376278)) (node (lf 103915996995749) (lf 827491) (lf 3408231) (lf 6493893502061884063756))) (node (node (node (lf 13758472331) (lf 14765555780) (lf 13758472331) (lf 13758472331)) (lf 6778626117) (lf 8523751535) (lf 131956831289446)) (node (lf 12416393367) (lf 62128917192781) (lf 8523800663) (lf 9371954915616207143002)) (node (lf 12685025445) (lf 122610379350227) (lf 3211553) (lf 15235022880)) (node (lf 104465954029718) (lf 108203214782563847118798918) (lf 3408249) (lf 7674566188674247294990))) (node (node (lf 3288604689) (lf 7047028807) (lf 13577312605488510992432) (lf 131953878499386)) (node (lf 1297089471455625232) (lf 712787) (lf 1040507) (lf 1022408384273760268)) (node (lf 131403384938639) (lf 1826911) (lf 3547567) (lf 1022435874480783408)) (node (lf 34638710399003) (lf 136904835916005) (lf 3473791) (lf 101165002326036)))) (node (node (node (node (lf 335889) (lf 96767761055776) (lf 335889) (lf 335889)) (lf 2072765) (lf 1941731) (lf 125356808634426)) (node (lf 10403111059) (lf 13758980291) (lf 2007251) (lf 131956428636256)) (node (lf 1384489) (lf 999917878962176198) (lf 14093884496544902398014) (lf 1022405086275698708)) (node (lf 16174686353) (lf 1585320401457315872) (lf 3473755) (lf 1022439175700070488))) (node (node (node (lf 11476770955) (lf 108863462883376) (lf 11476770955) (lf 11476770955)) (lf 12685025441) (lf 7315693645) (lf 126458467762266)) (node (lf 1253401) (lf 8707854109071898132620) (lf 958565) (lf 8855473082258443518004)) (node (lf 15637749925) (lf 136904298930329) (lf 3195149) (lf 16845553686)) (node (lf 9002857885867424759972) (lf 1859779) (lf 3457387) (lf 6493974566855176880140))) (node (node (node (lf 96216999387275) (lf 122059079008326) (lf 96216999387275) (lf 96216999387275)) (lf 125357748953282) (lf 1040495) (lf 138554572243056)) (node (lf 14563877013) (lf 132505178579145) (lf 13872496543863466164312) (lf 8486529217773582450784)) (node (lf 846773498378748044) (lf 9224371956933029675162) (lf 3195173) (lf 1022418281489170468)) (node (lf 1405154423310975000) (lf 131407143297191) (lf 3219847) (lf 108861181181966))) (node (node (lf 10805715087) (lf 7047094345) (lf 1085498367919587536) (lf 126457528238156)) (node (lf 123156108083344) (lf 14430134419) (lf 2089211) (lf 1022424876948422668)) (node (lf 8781505959783715618958) (lf 8523620447) (lf 3342663) (lf 1022420481854636088)) (node (lf 94905178124557991190806554) (lf 136905372803301) (lf 1523770) (lf 84672461881366)))) (node (node (node (node (lf 1384593) (lf 114359947362336) (lf 1384593) (lf 1384593)) (lf 17114325179) (lf 1958115) (lf 123158993305676)) (node (lf 14161240211) (lf 1679437) (lf 1859795) (lf 131956697071716)) (node (lf 3288670245) (lf 999917328870719638) (lf 140204511707326) (lf 1022420479438716948)) (node (lf 1466531) (lf 123710025212065) (lf 3408225) (lf 1859804))) (node (node (node (lf 13624270987) (lf 122057602613296) (lf 13624270987) (lf 13624270987)) (lf 104465954111648) (lf 16175177933) (lf 125359358771296)) (node (lf 5972893719) (lf 5436399631) (lf 16712114357) (lf 9298194953222417596492)) (node (lf 8560118009301034123428) (lf 1117012018962432152) (lf 3293461) (lf 1022413883174158368)) (node (lf 12416606359) (lf 107598678076773038304280612) (lf 3441009) (lf 96766418878476))) (node (node (node (lf 1187857) (lf 127557308317776) (lf 1187857) (lf 1187857)) (lf 12027736550504451858498) (lf 16175194287) (lf 112161863598126)) (node (lf 1269787) (lf 132506252353737) (lf 136905641107641) (lf 9372063007504822370404)) (node (lf 1062952877562298508) (lf 139103322218715) (lf 3260721) (lf 15235055652)) (node (lf 1515689) (lf 1908841) (lf 3441021) (lf 127552879132686))) (node (node (lf 14026940557) (lf 15638012103) (lf 1085498367650955440) (lf 123159664394326)) (node (lf 1351717) (lf 5973254165) (lf 14020088513050675347516) (lf 1022439170599796748)) (node (lf 1369155862660448272) (lf 123710025195735) (lf 3440975) (lf 15235252284)) (node (lf 9224227824150620029098) (lf 9150666052579048063176) (lf 1835104) (lf 107762206408726))))) (node (node (node (node (node (lf 1335435) (lf 87971265249306) (lf 1335435) (lf 1335435)) (lf 1548349) (lf 9150666052578913616040) (lf 2064508)) (node (lf 1543675923) (lf 15638077641) (lf 974947) (lf 138552827412566)) (node (lf 1368103) (lf 52232641372183) (lf 1139548161054703804) (lf 1022413881966198798)) (node (lf 16174686383) (lf 139653010940122) (lf 3473749) (lf 1044959921408114758))) (node (node (node (lf 109962438312080) (lf 91270471270436) (lf 109962438312080) (lf 109962438312080)) (lf 12819341497) (lf 1859755) (lf 125358687682646)) (node (lf 12080816274) (lf 130306960662733) (lf 8389599349) (lf 136355548954736)) (node (lf 7046897705) (lf 8120901705) (lf 3383707) (lf 15234924564)) (node (lf 33538930286613) (lf 123709890896033) (lf 3457381) (lf 15571116136))) (node (node (node (lf 147335631970314) (lf 122058542137406) (lf 147335631970314) (lf 147335631970314)) (lf 8338874188302428700867) (lf 2072813) (lf 136354743648356)) (node (lf 5972959257) (lf 6510223437) (lf 8121147495) (lf 8486529212276024311894)) (node (lf 12550791339) (lf 12765696389844703002698) (lf 3326231) (lf 124809335013408)) (node (lf 104465954128038) (lf 9003074085041039229092) (lf 3473779) (lf 127552744914956))) (node (node (node (lf 2214731789) (lf 127558247841886) (lf 2214731789) (lf 2214731789)) (lf 1646665) (lf 1974385) (lf 139650057355316)) (node (lf 119859250946186) (lf 1080987069898653840) (lf 1121530463204868280) (lf 1022399588180606988)) (node (lf 97318524477583) (lf 138553499295962) (lf 3391803) (lf 1022418282294476848)) (node (lf 16711622809) (lf 66527500738633) (lf 3383707) (lf 6789122476433113088020)))) (node (node (node (node (lf 1597603) (lf 122056126218266) (lf 1597603) (lf 1597603)) (lf 16980091067) (lf 909355) (lf 125356405981236)) (node (lf 10403094675) (lf 630859) (lf 111830139851395718072385586) (lf 131956025983066)) (node (lf 15503532199) (lf 122610110881991) (lf 69826438225983) (lf 15234875406)) (node (lf 1974449) (lf 53332689952801) (lf 3359067) (lf 15235416144))) (node (node (node (lf 1812062219) (lf 96768163708966) (lf 1812062219) (lf 1812062219)) (lf 12819243169) (lf 8389533805) (lf 138552827412566)) (node (lf 14429659287) (lf 8707854109071898132676) (lf 8389566565) (lf 8486529193584326639668)) (node (lf 15637749927) (lf 136903762043081) (lf 3260681) (lf 1022435872735952918)) (node (lf 103916265447573) (lf 843875) (lf 3424615) (lf 81373255860236))) (node (node (node (lf 13758505101) (lf 122058944790596) (lf 13758505101) (lf 13758505101)) (lf 11953940561512800755778) (lf 925807) (lf 136354877866086)) (node (lf 14563877015) (lf 62128917192777) (lf 7986798679) (lf 9298194960918998990938)) (node (lf 11879620749) (lf 122610379350171) (lf 3244321) (lf 16845635616)) (node (lf 104465551376534) (lf 108203214782563847118798886) (lf 3424633) (lf 87970459942926))) (node (node (lf 5436088337) (lf 5436416069) (lf 111225344864161882050265136) (lf 138550948364346)) (node (lf 1297089471455625232) (lf 745555) (lf 1007707) (lf 1022418279878557708)) (node (lf 7010555477762724118670) (lf 6510338139) (lf 3195205) (lf 124809335144496)) (node (lf 33539064487963) (lf 136905372803303) (lf 3506559) (lf 114359142055956)))) (node (node (node (node (lf 598033) (lf 104464342564896) (lf 598033) (lf 598033)) (lf 1564735) (lf 2056429) (lf 131953878499386)) (node (lf 12013723795) (lf 14698520779) (lf 2007219) (lf 136354475212896)) (node (lf 2751782949) (lf 999917878962176150) (lf 14093884496544365527102) (lf 1022407285298987028)) (node (lf 3959857203) (lf 1585320401054597152) (lf 3490139) (lf 1044959922616074328))) (node (node (node (lf 13624254603) (lf 990906279042613296) (lf 13624254603) (lf 13624254603)) (lf 12416589985) (lf 8389501005) (lf 131956025983066)) (node (lf 1677910037) (lf 8707854107422429315212) (lf 958517) (lf 9150620987438333214772)) (node (lf 12416589993) (lf 1117015867454570696) (lf 3244301) (lf 15234973722)) (node (lf 9002857885867424759956) (lf 1859747) (lf 3285391) (lf 7674566187574735667212))) (node (node (node (lf 95667176464522) (lf 127556637229126) (lf 95667176464522) (lf 95667176464522)) (lf 125358017413317) (lf 8523735087) (lf 138555109113976)) (node (lf 12416458905) (lf 132506252353741) (lf 13872496543863466164280) (lf 8855464099248444571744)) (node (lf 1062952877965000868) (lf 9224362949183415074970) (lf 3309861) (lf 1022420480512458788)) (node (lf 1405189058262794264) (lf 1071984270166999238) (lf 3375485) (lf 114358739402766))) (node (node (lf 11879456911) (lf 13490512069) (lf 1085498367919587504) (lf 138552156323916)) (node (lf 2617548835) (lf 14698569923) (lf 2056411) (lf 1022425976460066828)) (node (lf 1450033) (lf 6376087639) (lf 3457357) (lf 1022439173552586808)) (node (lf 105016045559987) (lf 136904835899561) (lf 1671244) (lf 6789122477532624715798)))) (node (node (node (node (lf 1646737) (lf 118757993938976) (lf 1646737) (lf 1646737)) (lf 1564847) (lf 2056431) (lf 131955086458956)) (node (lf 7748434236364146507923) (lf 12249124497688531386436) (lf 1859763) (lf 136354743648356)) (node (lf 3825541157) (lf 1777753) (lf 140204511576254) (lf 1022425976996937748)) (node (lf 1466515) (lf 123710025179345) (lf 3490145) (lf 2056412))) (node (node (node (lf 11476885643) (lf 127555160834096) (lf 11476885643) (lf 11476885643)) (lf 103366442483872) (lf 1974509) (lf 131956428636256)) (node (lf 2214797333) (lf 6376005647) (lf 16980549861) (lf 8265123247394833252438)) (node (lf 3959808043) (lf 9150593986187843141784) (lf 3162391) (lf 1022424878290599968)) (node (lf 12416508055) (lf 107598678076771388835266596) (lf 3457393) (lf 107761535320076))) (node (node (node (lf 1140973581) (lf 122060286967896) (lf 1140973581) (lf 1140973581)) (lf 117661167575234) (lf 17114718439) (lf 123156980039726)) (node (lf 1270064574753816586) (lf 132506252353681) (lf 136904835801273) (lf 9298240003512342544486)) (node (lf 1062952877964951692) (lf 139103053766861) (lf 3309873) (lf 1022413883576811558)) (node (lf 1515673) (lf 62129454243941) (lf 3473789) (lf 5903633724897170210836))) (node (node (lf 11879587985) (lf 14027399365) (lf 1085497268139327664) (lf 125358687682646)) (node (lf 1315079681179164706) (lf 1531287650886631492) (lf 1711436586065756220) (lf 1044959917515800588)) (node (lf 1450159) (lf 140202833862875) (lf 3457359) (lf 15235317828)) (node (lf 9224227824150620029082) (lf 9150666052579048063144) (lf 1867876) (lf 114359276273686))))))
set_option maxRecDepth 524288 in
private def p14207 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9ec14483d691eb12c447348f3888212fc28248f18b82172e26a85a18b42172a477c03900ad173629185cc8abf034c052417b8a62157c0bd48ed87c2174e21a85d288171644291840a91d714fc29448e9888a14120c2c03900b1060e0c28183004d239e21b889e91cb11141af8504913b227444f48e180f2016a46ec3250725235604080f491870a441a3486d86b60d4a434c4b909c5179e09c84008bb70a4c1a34189831a062401345d589560c9426a45d3849a0eea2e8c13f03e9173e03b805a8b930c8c26a44eb852221a20dcc4eb0371104614784108b8f0b74470440b89d6102a17cc4f705f1170626788c289130de424445bf875e23722dbc4f110d914b61d7852c8b6b10fc46a45ab833617221ddc3ad07750f361d783cc8a2b13b428a43cf875e0f3a2c1c5db0b05168e2ed85a28b43179c2d5455d8b6e15722c4c5a10b1115e62d085788b3317042da45858b8216fa2c0c5d10b9d15d62e885848ad715ac2c0456f8ad615d22afc5990abd156e2cc855a8aaf16642ab45598baa15ba299c5d30ab1123e2e3848e803314cc00c45318a620062295c52b003114a6294801883e713c40f941f589e207d228cc4ed0a310d1e2778346869313bc1a4434b89de0d2a1dfc3ad077d170e27a85c28b5f0ecc2d741e789e6079a27dc14109f522b627988ac91631154458435589ee0d5228fc4f50a3d147627a851c8a3713d428d452189ea1482102c4f904090d6627b835886a713dc1a9435789ee0d5a123c3b5048d0f6e1d983da87b30ecc1ec43d787660f5a0fec4f903f907fe27c81fe840713e410143c987620f22285c4f30a15142627985088a0f13cc283450589e614121e2c4390789238e1a780e485eb128c04f88e285e70bcc17a801091c7109c21280431165237622883ce807b01e401e44e18926138201ec03d00b1176625d83f509c116762ce85d891ab063c0af451389d6144a468c495061a1392465c4af086613f627584fc91930a4c43444ff89d613fa436c13f10d9226e22c84768a2713f444d85128aff17042bf48bd89d622f427e47a5830e087c0f0823c8d9b045c3b146c380321b3402545c983c2086c0e345c388b614722d7c45907b1163e2c785e70b360e4a2d3c45d030e11da1e2c3b1078915f62d785d10af90f1625d83f5078915562e085a68a5b11441e6441f8b9214b400c41e7883e079c0c7847a877b00642aa80fe837312bc21983ad037206dc07e8207077a13f42d2c5a50ba217720b2c165022514fe2e9853e870b176c2e1848e83cf235446886c309220e1427283fb03cd150e46e85428a77175429d46c385be0b6c36146cd91b214aa362c54f01dd1b0e27b88c8870b13dc1c282df11950e161fd88e107091afe04380aa870b13dc27a802706620e143d284f50d7e0dbc1bc83770d891afe27b84f50d861b341bd86be8d8713dc27a837506e21b0a44ac0eb0a6b225429a48e1866a237e16f80268b8b17442e2848e8b1b17242c648dd8b92153a46dc1e109c923662ea853491af036403f802691ab1244469c1e109c5234620f849107f211d414284e0919f14d42ea8540919b13dc1b348cb85b623261b1879e8aab1554295487d8322009a2f2c079004d039e06d802681cb039c00280e4832b06540c9802689f7060422e8172881721a4258840b09f503360e781c7012a033405945b189ea117c28e458b90fa163a2bdc5d10b15104622782c9082215ec161456d8106009a2b4c56d0ad115962e085b08a2717942b284ed0a26122c0f948c788da05dc0b8459d8bb61672462c4cb08a21442100c07700b1051e0a382009187096c1e645498a96174c2a445b38aa214be29780188af716cc2ed857a8ac716642b148c1889a144245fc45d08f516d62da84108a47148c2ec4299853210aa2cfc5e70b1d145e27685168a4b007c01180f4867714942cf4337866e008c19d48bd914e22ee27684cb08a2144a280c4370962140245cc3b3076e044a446c43f111a055c0c081128b2f14942cb448386f20a4c22a84ed0902120c28882e7068d16462ed859090e313e40cd887085330a6414a8010916f1444173c2e70b2122d645285ea91670ed41db80108403086c27c8200916313341bd8510915f177c2bbc5c10aed22b61b084450a1116e61ff85b891571134454c4ed0a250f1e1d884bf08820f1a453c89b0bc922962e885ae9147063c0ab48a1885e227e27584fa8a2313b4288489d8b1e226e2f385d691330234052452f8b6e14ba44bc19f094602640e44129825203e408248958baa15321aac2f106a9024e03380ea8123024c04884a2912712f405448918616128a447c0d3004d0f561d983d508552236095812902ad0916122825e9117048c0ea488984fa009a443c82508d22072442c0510892055a2aac5d50aa915c62e98570844713d4111446385a6009a111c46304461472441c4f3088212fc28341e583ca079e0f3802691030234053487f8bce159243ec5e70b350b9e29185e885c30b8400f82e685f30be41ac42018416080243dc321072521e61d883c490ef13dc14b8356891313b422a82930a2212241a348758336128a439c3ff0b3521c610d81fc90df17a42b3c5db0acd21b60cb81f290d70b1c1c9452789da163c2c885270a46175c2f484fb08121442434c4ef05de0d1a1ffc5e70bc90be617b82f900210ff61fe802507fd) (q (ReplayFast.packedGroup 6 0xfc21549a9853a090a14fc28f053d23a60cc896c91a312e4474431b8636234418a468984f209820bac68906ee1a4a0b7c175084605ba4d3c3ef09d1269622482ae9347088428f45c38442170a478c19b0436268a17bc009001a0bdc0708356899f133c19188f0934707840e44589894e162204ec1450085026e04e809a934300ac02f8048933f09cc297499d84de14ba3a8c07d0ea10f0e06c834082bf0a241e1415582aa106c0af49878156156e2a3825c878703642ad42778786100a12ac34f06cd094e14182548487090c13b8252805b00b402441c38386128a4a1c03100e60142444c1351111023e04787709127224c05140918122028a499c01b003e0d02490c28501020b8a000c0010091224e44980908f2b04ec201455f835e157a01ac035006e10aa30ac2831265183e30a860f041219222b1c5fb06f218222adc07b004d028604481a9014114c61ce80f483ab14c42b181d48217156c0854775803e007412a800f02091dc606a80a28ec701b420f425f84ee097a3afc6090bea08642f8475b898212fc0824733860a1cca38dc5a30b59012e033804a8e2b00e445946b3884e1aca2c7c2ef0b1d06960d287550eea06ac38d46cd888e124c49046b382ba1d5c0ad41db83b61b5a061c71501861d12358c3b107661abe35786b307c61ac2090c1210d9a1d6a390c0c7017e1c8202bc07300ad1d5e1d883b712851c7606a83408e1301c403187088d730a0412a46b78192023405141a78d721ada0d2c1a70e3a069438b41a7834e06a43ab475185520142090c12102361d421dec0f707791be6033806f0df11c7e0ab81b183621b5a1c8c15703b21b5a02bc03100ad04661c8877102321d8a1c8c12502361d7a1c5c3910e8a1d241c5874287230e443c4838d0f190e461c8838f0f291c4e38f83050e25226632687a68a6710b4299464d87620ecc326465381a202a2326c6530c9a0f8c1f286428d730f7c35c46d9876e04a40828021113221ba36bc3b1076e261a36ac6d70daa0f9436c46d787c20f8c36b473f87721cfa4cdc0b90155029602880050149266624e83b3076a098418c44d38f4e1e6426987788c9b0ec41d9864d07c21912058c49f0161265e1d883b7026a04124cac13502b1264e3bf82fd0f3105ee1d883b504a9058e0b1817a93232364023498f831604ec23b465387620ecc3238653131b0f7c327498b81a602a2175c07d05d502c605881ca931301f41714987826604124c2c08f006622ca4c1c3b10766008c01084009303020c174497f889a1314454488b8a62158c445497d879204d443c491989522462486c0811219197e1ba865e92f7086c11e497988fa08dc27443fb83ca009c1fd84e892ef0a5c1a945898b12144223fc19508fb11fc209847c8bb7079427445c1875e17022c7c58f0bb5162e2c588dc8a430e0c29049758b7a11aa478c44f075e0f8c47849738bbe161423546c585e20c5220fc41f0d8925c61f284d492df08842d848718286082c43841038986040c4b6c211036925ae1be886c8b4313542d083cc8b7b16042de448f8b32123a4b4c5550b2916a61dd829f0af315e42d4496786fe146a4b2c28304ad14ce22684c507ca14cc454418d82ae05740c6805088db11b42f6496386fa0c522ddc5a30b7525064a085ea92330f941dd446d8b0a11b22dcc0d5067114ce2dc846a816712c444f4097812e033c059830d03860bca04cc3fb004d025e04b809905e7136c25140ad8016001405682f281ff06a407f441988c205c21edc41308420aca15cc3db08010ac615c841905610ab615682a3085505b60d08149040505860b68918821314cc084816100ad258620d84290569257e1d1847a8a8f15bc2a3495d88be14824adc83505821f4a175c2a905d5256603e82e89233112448c486788d2219a4abc025003a0ba24aac3df049d254e26f840492a309b420f494f88c204441ec409b8136128a4a6c1990945252e04780a2929306f425141c5838a128a499c3c304a9155e01980508a7b155c29e453991b214e20cfc0a1126602aa008c19f0021251e018807300b121be24f81ca83e721bc0f94945806a01f40284943826204124a0c58109ad24fe24581f2927b018c0308812927701bc03287ca8ec31e0c3b083cb0f2d0bce1798316916b132c45d88b50a5924e62c085ea926f03dc07f487589f221d249ac0d5015124ce29d85409257048429741ff841a066c10d81fe9253066c1128929125524c621a83be925f131428a492d812a02ca495c2250a3924a62118204924f111c2834925898a2452491c44712430854283491f841216da484c4b109fd241e10e820d120e2424283491d898e1712109c4c10426141a48dc19d022505ce0a081729233050421543bf849a0efa48bc1fb0945245644f88a70a29160e2c185e89227110c2618878922300c4008490f86460bfa0f1c4bd03c613922d9c5b301d5243603d82b29217007401080f49213104c28e4907892e147421181fc920b006c175490383f20392480c2ed05fd0d1e26284a7068d23fe2f48523113d23f621984af113d102e177840a90db0a5c436452788be146a206c4b70b89102e25883478816149c1a385e9081a144247dc3dd04b20f5a47cc31f09a9162645384fc8b0f16242f0425f8486097a190c435064212d4176824d05fe0a7c2bb858691d30d8447448f788be) (ReplayFast.packedGroup 6 0x131410c84570a3217a429188cb021b130430340dd898227ac49f817303d613140d184a501ba0c8435440dd82e6130449f89eb024e17f40f584c5094a043433184570a3217b42f585e90aea164406e848d03de07d433b843d05ae08ec1a4869084770d6c14b88df055e1a1c124890e83eb24fc26284570a3217b42aa89eb094a0efa06ec567027e24fc26284ed13d60eb426084a5092a17141c282ed03ea1a4434380dd11be0df41ac8677051a25c2086c4c3097a044410f845d021907ae1038217043207ac33182fb0d52076411d4173840e24fc0f481270bfa14344f58327042e07ac17d86030ebe10fc0c7845d13d205ca193c93f098a27ac21984a512290c861f4846d118e14cc193832906410bee17d88c087d3131446089390951049e49f84c5024e17ac2f7833b0b0224fc4f581a3094a0c942ea84d907ce05c61f48170824f24fc26284c1118a144422b81270d4a04443314127927e13142888409016624fc0d184a50bc20cec2ee8581098a0c942ea812709b10a86266862c808b063c10889ad0b6a0b1402282a0853f15e414f45178432145a4f9c0e50aae050c0ad435786b20e741ab493f897a181228ac555077f10fc0c78211077d103e28b8515081e24fa457c40308f921ee216824d115e23d22cec2cb0166167443d48af915e274226bc5050b4a13f20e8c5dd0b02177c2b284c7094a125c1e781d109ad049e0938325072609d40b8411183b2087c088489f8bba227a4f5c4c30bfd172e21780b2872b0a5c1ac41d585660daa088c497022105c61ca8393018a01bc0ea410d82e210fc0c0810d08ee11ec14384028b7f131c2e585be8af711541bc8510864301c42bd42c7858e0a3c19049d784f6098a4c7c03901c125d6165842f0726167444f43bd898a144208bc1170779014e015805292cf137418684a2903f206440f82fd0fd116f621e85bc92a7062c4c749318762275a127c273049d002e0a4800a8ba713344f5417f843e05fa2e6c4b51261141625a85d288430a244a942138876084a209c37f06ba104c282842112cd104e20989668477061c11d42e3850a0b8a2dec2d708f511ae1bf886c8037008c00d4441888223f2225c3e508d50a7e126829e88830f84220429f858e0a7a172c42d07ca12a42de846a8037006c17242ff88960f8c17f446b889e0b2c23544418b9a17520cfc441097e0c9425585750b02067a17fc9750ba9067e17f85d4810f021c0cf49c3889e0b2c4e149f1887e169a4f7c44d08d525c61d684350b3313c422b813f0b3112a62548970928b01b42d94173828205ca020c43f031e05540208157128a26ea0b8c14108ba06040b849e985ae27a24f6c53f133521ae1ba886a93d711541bd851893d310f445f452d87c614b24f3c36b06a527761e8831c8a0b277428249e5914e23f24f1c43f08ed27862238508911f04dc44749df81ae03d24eec49506a525fe17d897e931f04cc020898e86ab0bc41ac8355052e0daa4edc38312b923b625588ec9183131446049d981a203d24ebc3b307fa1e9a4eac3110391274e11089d28a17111428548bf830e22fa47dc2f110e90bee1f283ad098a13b425585ed0bd615542c082fb0b890efe21a83bf0ba603f41ee804108ed239e21d8508913b06640ec81c684a3175c1ff88b0848f094412341d389560ca40e984d891170f842df45b7913a23222bdc12311150c26264832305da15ec2c0830911f6172220cc2090b6d05fe0a0817f083100460ce8010916f15d42ee88e6835b06b425144eb916e13aa4dac3791191142e1af850a8d33115c454467d86f619f22dbc9b50b6d1a2e34c83790d1525ae22e896a85030a041a049cf807e273a4e9c3830a3d162e165836f0b1624724e2c283051227121ebc45f07ad095e1408256923b0dbc46444d5875e247217fc4d505fd246622182b4849f0ee412744d587ba092443c437786ee232217dc4d505f6246207cc0f902252746164829e939f026c07049cd85e2128a4e5c37d0d89172625585c8938312ac4e049c985da243a4e3c24d1231044608881c68b9313242e449c58042101a4e1c42d07ca11aa2ddc44f07ca10b412682c9123216ec23541d1820e07440e343d988be0f624b4c009001a03820c6c18d006605721a5c4b5085a0f94177824d05220eec4b4834a9383132419184d88db704b4089441982221062369c3e30db505ce0ad894302e51b2e36983770d9526fe25081fb06ad002e0d0800b040925f64be840510f10e1627782ef0709133e25584ce937b130449149bb831e26e621f847a936f112415b446385b2118a4a0c43f0286055a0b6c00b02d9231e1f2894112fd11b6226842d12fe0f94236446188c2253c08883dd118d25ae0a0843f0855237e178896a8017001c00580e287f30b7446f409987f20262208c4310821240625889008b1313142c448e983b223a2050c0c101410bde14d82f6931f10fc4c740ff823e03fa4a9c13b12a509de09a827692430ea44904937822e24da48cc42d12311ace20a86b28b83114c2e0493d80ca24f249dc071127516fe26585be8d7f02dc35f452d899614b20b2c12b02c9105e140817a83cf105c0f349b58ad2178c27f41038332076408149b387ea26c625d88d285070a241a040e7826e039a13bc28304ed26be03c8184935b10fc23c49ab80fa0aa42ab40418826108c0ab403f8082))) (q (ReplayFast.packedGroup 6 0x1d5a10fc41d082a116c10f843d08ed087e10f84150b4e22fc0978384843f061c0f0821f080608f21f0c3e107be1a9a1e7c3b10766124c1e784e28a1b1d0439d83cb0e9513f63ac82fd0e2d136637a86fb05fa1b92260c1af131512d63d3877f07721d72240c4810e95114e25a84528897112c3b6413b8d9a04ea0d4c289034b04e40d0413b834a130409d81a903c207641c286d70986107420a823108f5012e46c804a898306940d484c109af107420a823108ed13060d281a909821b5c261c427082a228a0aec427082a0572260c1d9034912f620e841508f5114e21984d6881b264c39342e7825e044a0d2c1a905ce069424f845b045e071a0d2c2e7081a06a420e849f082a124c25e822b08ee06d42298881034a199a25ec2e70352100e24f81c9038e032c20e83b1082a0ecc23d8477050e02040978099080512a624f822908b6071a252c11f02461d4a173c40d05ce124c474866685cf21c435682e7042e06a40c7823c85cf0b9c0d484a90cc90b9e33883b1123e15a42f1864b05ce1292254c21f030e08f2252c1a9031e109c206841502ad10360d4841d082a10343ab899708ed10360d4818f0352107420a840d08ed1236091806d02f91216098887c82cb127c1d983b70392059443744818e7e1ce2236c427082a056422dc181031622e20d4c1a90d9a1ab2206c49f08a6124c10886b7036d0ae609a888903730a2415c41a98902116c236845307ba10341d883b3092613941448401026a127c24987790eba1adc0dc87270352199a240c3b10d4111b6206846b8926234a206c40d0d55116e35581e1081b10344984453893e0724437821f0879112e38c82fd0ed111063ae877903521c9a21ec12f117110a61d883b3003e0074200440d876610341f283df0dc110361d883b30da61b72204c4690ee50f9e24f816902ce071a1e7c4e50512179a04ac0950e290efe1448400877b24cc1ddc28505d10e4e112829e870b0a1c0d043778836108c23b437380ce0d8e05f80ea86930a142f24329904221641c78862864f1374448432184e623aa008c01109450c263eb82c110a50bee42d8855057a1f6a176c2f112ed0b9622a83bc833b067425142af84420db428f403580a210fc01a417388ae05ca14fc3810a3d098e1a78362849709e41314205899614620f9c2ef081906861d983b1080505ce2898173090a07ca0b9c8a90902144a0b8c42f09f905260d081490409044609781cc821b13dc4e640dd842a2782022c9eb0222011408688fd0bae167c1bb404593d624fc088832301ba068c25281710bfa0ca414f8433008a125417d846b0d1a227c22f830906da146a0b8c37102e1037602285c3094a27ac49f811106460a7c02284c1092a092c2fe81730b760374235896f0d9d05ce19186d102e60dfc293424b93d624fc08883230992130417286a881bb130406e86bc82e30c8c21988fd0bbe17742f085550b020cec12585c902e227020b9c29f0dbd04460228221008a05cc2fe851f07020dfc33d89eb055e011428f836d094a0442157c04502e617f428f838109821a1a0b9c2af05da24fc192804513d613040b986910d0e148422d845f0d521a9426382e482e727ac49f8045055e10cc47e81730bbe161419085c308961a0c4ed86a2864327ac49f88fd0bc20cec0b9804505da0abc192868d12ba0db41c982cb0b861a3a125c24b07ce0eea176c36f05d90bee06e867485db24fc48e859f0b36237416584a513d6044402284c10b861aa2157c22100890a7e264825b08a60c9a0e8c435053e14120b9c4c70881044621985b6820f0a5c1ad82ae81fb10a41574045808a182206ec04512de19e2022c9eb05da10cc0e88107127e21c408880dd043205cc334824d11ea0bec2ef80450cd9037617680dd020e0d241b6893f13d6125407e865d10da197a07ec433049a23d417d85df0cc201162aa857708b2173428280fd07ba0112176c1d1020e130443881110cde086433141d193d6074449f84c508aa0bb20e8c173127e13144f584c1094a19dc22a85bb11521aa428a85ec82e70d2406e836d092a21b41ba85fc820f0d2406e893f13d6130424a8173020e0db4262832107c222ec2f685eb0aaa160447685c90baa0744339432186da1a94340832306e60ca42fe886d0ce90b9e10388ca83a321b42fe4173869203741b6893f098a1254083817303a211541ba88a90bfa17a4436852311ea19d20e8c0dd06da24fc17389ea82e70e14083c34901ba0db449f89eb0982125410b81d10d4a0c8444e823b020e21b4445871b02e5074606e850f042e24fc4f581d101ba0d241b6893f13d6129424a83750bfa21b433a88f505f6177c28a86a2864324fc4f584c1094a1a94190889c870b03741b6893f13d6130435282e787c21314252849505cd0d2606e83790bf50c8608383208653093447a858712010c9e1f085a086430f842df42fb938e169447a42ed93ca22a20e8c3e103a223f2173c8b5117609642f583150b0223e2146c91d05ce15ea11dc3250bf905ce33b88ed0d4903760b980dd098221c433741f593ca23120b9c93f13d6131447e85d707fe11542884127892a258a06ec93f024e17f426289eb098205cc06e8663043e044444e86a5020e0f8422883cf0b5a22942d185eb11da230433b81eb93d21aa206ec0dd127e27ac21984550b1105ce4f5893f01ba) (q (ReplayFast.packedGroup 6 0x105421282b283870c340e145698fa60af441a455b85f60afc15d87d48a1b143416e82df0b8e07940c9823c835b01140d644118556155a09fc13f0821154e09780268a8f18fc164861c8a8720244058469102114f61c787fe8a630dd433e447f804a008419c43fb83e6164a199c0f301e20fec04c8333075211fa1fdc0f301e20fec04c82dd12f1143616f82dd03ca13a4239823c8047008c4824155826e04cc0aa410b86ea042a208c3af04b61042182c2c9060913f61d884bb09450fce0cc81b4840b1144102410f821e0fcc2d743cb905a20ac1e5882689cf137c11f44c986be239a254c4f909ee039224dc75b0a0d1206142856c83e713bc0f9444b818a024a21ec4b10b6d106624d8064881b08c425440cb819614c20cec3b703390fc625589c8836b01140da41bb808a06ea0dbc045036d0f860c7820b12810bfe26382fe877312cc20c41398862274207bc2890272235a048c0f701210a6644b8298872b0fcc44d43718ad21a2c1b78692863309bc03780c50a550c16264844f04b60f8c1e6857d05850c0e0e6891b03910b361bd867a853f019c016406581aa01920a2c449028a01340ac4105888e05540ad80fb81f6041213cc3f108e9094e25988a0845b12e449342038972248a0b9c209043205ca0fec2cd10b105ce09f817282d7086448f410b90d621cc172410986ea0b92083c3990a3503fe258842f0b6d014e21783710b39011e015805f008e014a06bc2610639028e02281990219024607f853d0141019649a8045012100c62a180ea802f088414f401586d60e541b34003802a005c181801500060174299400380ca00c400b80150006127c24982010496028c3c980d7029e0a1c0da84e70ca60ee206bc015014600c402e8415084e055c24f849313b206dc1f040a380ca000c0a8876f00c6251c38540658d9a000c28a80168063005406b8017000601742138415006201940d880a30982055c002813708c60142032c015002e00c41d48100806301744ef4017802a000c02e8017006201940bd8249093a109c24f84150026250c04f89df045a08cc08381fd01c904060bd8249081900c60b28003128e00c200bc015093e124c00b865312da000c00a80170ca6127c0a78101006205ac0e54017802a000c00b801300cb08dc018c7090e0e01943b5401783620054001805d084e00141198237110900560018095093a127c0188015012a000c00b80950006004c38280630e7a0ec40a7817b04920a1c24085fe80630254001810900621d0a084c09500ba019403887050e7a10f4129403193561d1a00bc0050ea21d1a00ac74300ca01c4382873d0062004c0a7809f002e025439c81670e7603dc00a805d0346042449b401793160592009c3b7076a2442001c701040609e40018069012a1cf402e89d900d205ec124844a80070594380805f012a000c0b382370e09000e0b28547050e09e4100824b012a004c00b801502f60c6411b87450e7614343a08241060a09744c385730006042a18cc165012a08dc3954201893a080418c43b982f60ec427e82fd04761c9438983b90d91151e380806900d602543a181ed0ed509e6101805d0a6609e2183c41d082a026423b4279812a1d32101c701012a080c13c83a907461d1a13cc06b0f1d080e380806b093a080c18c84af0f1d080e380809504f2080c2a38553060e1cac1d387308aa71d141d387928a8f05ec1248425082a0adc1d3874c860f01a402f809502f60ec41d983030e0a1cf43a0828702ce0c1428686bb049a1b1a181c3a70f39080e380806b012a05ec1248425082a0acc3a1872d0f121e2c1ce82030f1909e61d983b504c9080e181817b076219fc1268672840309e44cc41ed846e059204ac01702f6019c030859b04021be4371828702ce1bfc37684af0dee09041e580950dce26bc374808b03da080c12e85471335080e25786f706020c1c18286fd0df60e7c14285b883db080403380950dce005c37c80610dc6166c0b386ed050e1bfc25786f7079605ec120805d0dca07b418286fb050a16820f6c55b0d7d0256033820100c21b8c04a820100ce166c03086e302ce1bb437c82870dfe12bc37b83cb084e127c1d986e90aa61bc4101866b03da1bcc0b488e08aa70804033859b00c21b8c0b386ed0df20a1c37f84af0dee0f2c0bd814d0dd60ee41d883b30d350426084855284030184100870e8b43039c0b24201806208042cd44af87660ed43444287850e12ba2cdc06d0ee50486136852e823304640a781208b231adc0b2458985b610a22c3c0c701721cba2bdc115117204820b5c49f07660edc089816b039113863cb87330f0d0f861d883b7121604120d3c3b30d62069c1f083e50d69094e0b3849f039d06ce0d9899682f71dfc20b877f04a605ec27041a78766069c358450f8a1e1a5a0bdc17b0efd138620e841509c115e623a8898810f02dc043456986ea1a2a270c47509c22262257c3b1076611cc2f34433886612bc45e451989a61a9c204c7a708121e3a13fc5190f1a0af43c2417b84fe05ea2b3c39f0a730204299c0d901e9148603d80f484a70ec41da82528a330afc1608780808f14e4023451585520daa289c2850e39143e1d883b30da9023604688b284970ecc1da824a80eb01d407a41678256059c45c445b8422265a21ac4350b5110f60b488ee8807127c249814d036e) (ReplayFast.packedGroup 6 0x2ac3d7406f824a01b405c86bf0b3a14fc139854b01261efa018c15f080e1ec43fd806708ce200c09280310aa2024a018c2e1054a267c3fe402582be091406f80b906021afc2a28025027a20e441f806f04ea24ac0a98828804b037c180808902be091435f853f0a96151405c803100da03ac09087a910ba05841b584b9004905861558851133a04740a9882c8243049423481210a5e214c13985490556090a075c0b901260f52018c08902be0cc4197830100621fe423383d705d605843da88050fca1afc2a088d901d600b414e82e082c3201c3dc80690f721fa441286bf016e04942a085450b3a048446c8273103600b44d488188063119c0af8161006203ae02e83ba806302240af8467065e05841758030815703ac000c54b0a9a14fc46c800101550586122816100da16ba0b0c0df06020d8a0afc1af126900c6233830102c20b8414e815f006202e4233802b01d21f220afc7f5080e057a0b0c7b100621eca0afc895053d04f6044830107ae169c045808f048a03f422285fd06c614f207ec34f0616095425c853481170f5c180854301be00c605c808b006202aa076c6bf119e00b204bc6070bfa12c44ba40898f3a025c09e808905120f0a044c13d012e03b407e808912660a0c2ab80db05da240c11e40fd861603b409e8289012e119c4ac8089095203f449989c50aae0f0410589a506a20392044c467027a0a240768959012e0c0414180d501b60222076c0ed02be0ca42fe415f81da04f404b84670506271406a80db047a057c4818351123207f20afc301011101ee03d8532827b16b4076c09708ce0ef204bc09701da137c11e81611216057c15881fc81db05842d640978456058407684f705e216b426d809705e607dc09e80fd0136263c20f413d90ee07f2076c22b044e080c0b08301056a136c410879f108204f442c883b00ca070c20381230fe2200435f85450a7e14bc2a582cf01d90ade27a81c2852b03442904247852a091a12fc0d51125087630485fd06ea0ba20b0c79d065e119c1708959043a0bc40b0829710ee0adc27b89bf03f20c9c12f42b7852e0bdc25181e105e221dc27b809b01c20bdc14b84e30892051430a82b6894712ec35c89b685d3181c2fe84b30be5087623382e1053a0204197895901d2128c174851f044e0872174c311083d087610e82e8837b06f44b344a3870e16e206bc38701ad009601980250d9a0bc407ec4a3013603f229ac4f901c90ba607282e880230c34008416185da0b82044c8210fe220342d6813d018a022414180eb019e152c4f68800827b01b4037883680af01cc02b815302c204f2225c4f300c902ee02f87350ef602ec2d442e980be203441088410f8600b429a844a81030a1404082e88b730dc443145a98e061d3c0158710883f017c20f88208acf256c41e40878ff6021c3f540e980f20eea012c4f3041e009407444f989f2245a2adc55b0d7d0d8e35f853f0a960d8a2adc54111b226822a4c8510b5220ca250c839057620d2222c85b10ce20f20bac175059b0de4166442b8d960de41bd86c0873f02141cf4309851225f41fe42fb8ab60c2417d40238046268a035c06900d620e202fc54900bd107e2dc8800880f02fc05c87e284db09cc1368848818b02fc06287ec873f2654013430382f6107c2dd82690f01097e2b3823c82230d3c48140ff8b62044418140fd806607ec07040258d9a026a011c42b004612841bf839f07320db4012846704be03fc47b844511e6101c07e45a988d2212a215c02309420dfc1b688d101ff181c07f85fa809b013419e842a8b4b11a43ee442b8892052c21544a189420cda15ac3670b590ac6158896108920ad40ac82950c2a16b22d1c493093e127417a454980da168a06fc8030ff611a43ff40618b521692017c81d10161ffc3eb80610172022c01780df01d505a60b485ce83fb17dc0fe85fc87ab1ef43e384690f810c0e11183028047008c2a48399066d0cfe2ff83d50c0a0f9442e42458b7e1faa011c4670a920914142839f00460cfa2dfc7f308d21fba2dcc0b90f8600ac3ec41af808a06bc27145ad90b220ec23488648a9312841cc839f048b091442c40df8a92037a267c20306d5128610185ac87af221c40a42c98942072a12fc6010bf2133c3024245859217da0ccc199036d03f61eb824504be03f219ec49f093a16fa012c02500420cf22d6c5f90bfa014e0298606877317c42fa85f30772181a259c4b312e9151e20a842702b5091647b824487b316b42dc43d588ce0b2c2a3424589ea0f641eb824507a90ad622482b48b8b02140134171885e25cc25981708b4f169c2e245b98b721f7c05d87e68b4f01b42d345c58b4e01c403487b68837106c34f83e30d35106e1f2898c81fb106c07e45bf813e22ca2ddc06f0b7516a603685a88b4b16942d445ad817e16b22d2c0710b4900ae0158093132215322ddc26f083d04ae095802680c301bc03045b9818202fc05b87f68b5f01bc41c426b84d62174136885284d709d413588568b4f169c033806f0f75169e3da806b1025017e2d387cb00be1ed22d6c0c501721f82039c073004d018603087d68b5324f449d87d08b4f019c03087ac8b4b018c3e645a380c601a43d5453b8052264218cc53b0631168625d88788b3b14a429f833906021afa2cdc27b062615f6067833e8ae708dc0a781b48adb)))) (q (q (ReplayFast.packedGroup 6 0x20ec42687f110ca1f644108831024a09cc05f816280670044101803106d6079c0328001040e0f741fa8033006e1874229863c806f137c2688207063e242441d87f11082178406081230676075c2b0855d02fa123403883968067080c320820307ea0f7431081d10c9100c61088011006211f44f882db03c2080c299823d042e0ee2018c011066200c2017c4db005d00ae23e88d5005500c621f83f501320b6c02789bb07b6108c3ba8158805f23c41868874805707844bd40118002180a006c6ef0dd21b9437580910dd9000610a800d000208a428f831f04220872000c0890002004420482850056119c204828505d60b8414e80810e021d3402587268057057c38e402587620ecc233841b1261004623380890002105c249841507660c244c182890852154c1d8841d05721084101836b028a02c445940018112000401280d90506004426d820306d60d9c178829709f214cc01889690892051430a890c8023009400080d90506080c008400d86da0c7c04b400180560004012808908ce00341448933050627142ab841102a6008406784430792052c2028491092a140c156825513b90036044800d00560094000828301b608f40fc84670512008420280cf138a022422184a91206238c1788297063a0ef41e882b30782273a015c2150023022418f8069005d003610a836a8003000426780888003009426d84df05120224233800d00020a9c01b8401002203f42548031007e0f4c1e8803300550046044804708ce00040128289001a00dc04482eb00aa0a7418f803906da004404b4039853a119c14482eb005e00461af8010806f000423389568067070c11e402b85920c72008c3310692137c05d83d900be119c144840109b60c0401c8011061e22441c385b108be07040dc40118a4e0dc40154001804a136c1988289002200dc0004011804a136c09a8001028a00c2000c00106220c3401d80888003009426d8001002200cc018401180020c7c4a3801080030224000805584be112c46640018002009201cc7e90f72201c07687f8806f00c40198036801b009426d800d088602241558153079100be1aa8366802317f41658039005d0036221802507da0fdc26d84df06620a240448467001a0c34189802d048e00441a48047095200c40e1803f038a05bc232404786220c3401dc20300290046198802706220c3401b8085002a13cc008400d804a0fdc198800d0692110c26d8089054a0f2416284df07ba0c7c10385fd089e02ec01c85fb05e223940d6860702e217ca01cc36f0b1d0036012828907da0034000c29d09be0c04000400d84be1dc420c84f509ee003406b4037806200e42e240318952026c07180e103f60432000c3d90b4e17f4165881d0fde1f0400087fe8057017c3e2802b0fb5004618681c30022067402a803b08ca0a62016c311056e147a012c02d08ce00941de402d804a24cc0238089005a0c3418885330062155c1b2803700a100c6012802d0d6e091418884450b360f5c2d380bf07ae17f41c7883900622172016c025008e00b40318153063e01a41e3833e805b0224499802d0aae0d9402882f1006f00dc1ac4047808e1adc122806b00f60f5c05f8025019e0a042cd8311053a0c041a082670bfa0f5c222838f128e20e442e884b10a60184092805680d7011c012859b06221adc22289330a6601bc1eb40478112011c012831f0bfa01a41af85fb0b161812034c36d012d018e044830b004a24cc29985a701160d3c12a85030a69011e06f804701120aac14e8025060201ec2fe844507ae02e41c78947107221744258061024a09cc02b852f10a6151413d86bf0e3a0912023c025005900060008372805b037c18089330a660f5c2d3808b011e0d8c12240258662009446a8089099e00b41898311004a011c17d402d804a00b403d83d4805b00940318047005a15a441c402d804a018c03680df008e0a74034802d10ba0af442b402d80d602240af8245016e11a4092885312a214dc01680fd0a8501b618e84950466138a031c0df01120094023815f048a0c04187844500c620e415f87d280c702dc14e806900c6156c35f83d50a8a04840b0885c80d316943eb4047866201d2012c02506220c4c02380691046206c16087ce80d30f5c23380e880af14ac00c85590ade01ca025c37300961532023c46700ae0b84233832f0112015c175802506260c4402380e90acd011e0af82a506260cc403487c70fe6215c42880bf04d2251408a81790692011c3ee4069854a057c189826d00d201b2039c24112aa0972034c30d017e0314394806880db04944a2406989ba252202bc02506220c4c044815f06620cbc180805706ca0dac27b81bd10d100c6135803080af091405f844500de0aac1518549094211140368069053a09ac09284690f22214c12085290a560bec2b8855900ae01cc12e824f026604b41e5406f84d6091405f85a700d200c4250406990ba0aec42b4031824a16ca012c08902be0cbc2338301004a0f5c3fc82eb05c20a943dc87e9104a205440c80b70d7e04940348320804b0094044846705c20a9c15285a1065e0bac0af8331060200c403780b90fd61ef441f88330d7e019c1398545010e24ac2ce81a31052046c094882e80df0cbc0af8331060201b405c829d08ce0bac03780ab0f8d01be03680b908ce0bac14e82a500de) (q (ReplayFast.packedGroup 6 0x1402dc157036208fa002c751000a00041d983b107fa157c26986a704222204028824b08361384342401980260e8c0804013883a004c0008415003206a42bc40578002226200cc41d002610544af8018809b000420e83b1082a0ecc23d83fc80271b340094043841a238a00cc00107620ecc1fe88988027004c35b8042802700640098043093e015c038404380260064021804c80af08bc11b81c8809b127c2a386b3046e06da009c019093e015c009804d110215cc048404d80ae006420e8001093e01344dd8573046e053c03d404d884e10541c8804c8027004c4c28100802700641ce849d062e015c00980d1000205ec124841d07620ecc1da89bb07fa02440c482650515015e00c8043846608d40264013893a0c5c20e851b0276109424f83b3076a0d5c04f801304ca026200cc3ab00b6006403e80570a8e05740d8804310e2238a02bc49f00ae1aca02dc07d00be0eac03b807d0032016c2a38165012f06c40ae405b893e01f424e849909260bd402d816702d2073a03ec07d0d6e01f400c809102ca000420e84150af2006403e80911316068c1d883b7029e025c0018427016e00041d983fd111a02e2048c427082a1c7c026407d8032127c02d814f037601f4047c001011b107420a857880fb0ec400083b301220ff202dc00102f610741d88415076611ec1fe864d0f2e0bf439240198756006402f805b00ef0d3c1b4405b80320404038823102ca010e2128427011a010c03b83e700b501c62138415009a06c40ac40198032130435b8165009b000420e83b1082a0ecc23d83fd0a3100661d58001083a0ec420a83b3011e00640a8811108f614741fe813b08120db403e401982a20a7405680b70712000420e83b1082a0ecc23d83fd08121a9c269804d037e046400083b30762107420a847b07fa102403880190ad60b443c7404d883a109424c804c811f0eac1b68001083a0ec420a83b302a20da423d837f07fa04ec204807d87620ecc35186a903ea1a72000c08f000201f41d48538811f01f40008493013602fc03e80bd011e026c0508000811f0cb404740bd80fa0004249809b017a02fe07b84e2817b01f400083a50136028606c841d082a124c271847b085203d204dc001046e0282047c001083a0e8428d808e8003026c24981e109c601f414483cf000202f424f81b7036a035424240bd813607841e780010eae130a055c77d0e4e06ac3ae40a189be12f420481db02f609241d8809d896a191204dc46b0002139c03e408f884a12741a9808e812b06c405d400180021e72047c1750f35000603e80010926026c06a84c1011e027403e841d084a12741cc810706b20252000c32d0001027619c828909c5026e24981e1013602ac24981e109c6116c03e809b04060e8c21384150a2a056204dc1e10926138c03e81e10512026c04e820302f60924212841502a2075204ec3cf00fa0cd40ca409b80fa10741d88415076611ec1df809b000211fa04dc07d03c2107420a847b0852260c03880bf013a028414483b3076a0e241968399020e275c05e817506b6155c04d40bf883a0ec420a83b3080604d423d83be814307840bd874d0f1e1d7439387370ef2047c18c80a0817b1d243bb872301820c0a05dc427082a056204ac1750f45022604a817b0492022436184d880e302543a180710e790226044817a81731d7408b8764813b0274252811d0ea9025e2c38096816f05ec13782710f1102c624c8167037e168a056c721018502ae14384e2814f107428d813b0a621e8a052c6cd0a290276252876681370e8c1d2841d084e10544af8429030a0e7a04cc27f059a1c3204bc745017a1caa03ec49311b500d603e82a90069024e064808d02f609242128427082a06440c0819501260acc131805b0085024e16a88e104c60272016c41d082a0c440164091883a130c0c7899713c500b6016857c80c301840e4408b937611f422c8794811309a41388782810f007401080a4810b01fc4ec408184ee11f203dc9310882069a028c0a9014e24d4056401f803e014203cc3fb119101d61fc827880e715d41f8406f83b208e41f9819902621adc07c81cc80db1634195406b898a1a62013c027032a0e52034c5d707fe23142ef85850aca132c1e682bb13dd018e47f88b080c31b6c0e7405f82f609242b6405d87de0b9a02bc1d9036d015627484e509762592027c0211259012e10c85d0808f063c21f85b502b6055407d40458c2219541048616807f01144a6403b88e608fa01cc1df03ba009a01bc4a7124900ce192810a8063143c498402b805622ba016c289050a11e2015c289050a11f2008c17b04e609a43c340018406004400084930056138c10f841d084a127c20a8331005a063c23d81cb060e0c442c48030805b00041b3879c8057137c26b4001865e0cc40158195005a000434a402d841600b4019802b06620cbc0ca4033840600ac198832f0306081c000803306da1aa435589090bae0ffc43f866d006e103a019c001005608d411486ab006600de33682190cc100ce1978981108e205c1c7884480630bc44f3402f890613fc2eb859f07fe1222016c02d03c20884469851f092e2752016c4db09be00b411080fe805700440188331005600bc018c21100620cbc00889b304ae080c21f836b03ce0194000803308fa0ddc17189891242017403c81590252) (ReplayFast.packedGroup 6 0x18ec21784b100c5004e30485f904a2006a008c34300160e6c16280110cb60da416c82d305ae004c32a829306f226d42ca85970afe16142f782c31182096432b81e5063613a431783dd0ba6096c10b8651047a0fb40bb8649085a11ba008c00b07360e24008829d054a0b64154834300520c0430485631046217c42787c5018e019c13880ef0816153c262806c80530d0c0ba882310be1f14063806701de153446c8049134200a402c87da8003000401a402f8002028a012c00100c90066000896a802b043c1fc401186860da2007c2df05ba066c10d8039047a071c0e480af0255002e007800b06b617ea005c6070022003c1d5836d0016232421e8597085e178448482070446170c4b7822100de0112008c0110c0d004e22b844d03d6182a008c01307560bbc008401390e218240f185f30bea0824017401186da18241a3860480170d6c112800b033608941c98223125216c40668061009e044a007c013002a0da412189cb002a0da400780250032004412483ab06da00fc018875f006e18bc32b83f10b06174a01bc605006e24bc21b85eb00e6186201fc4550a2217b42f485770a46006c31081390ca9006e01680b28033090c00c89cb0c61006632d84b10c46092400d803f0cb1003e000801504860da400c80250086005430383ab0022003c1b684550c06144445385ca80870004012801504860da412486230086006431840438cb212ac32d803f916e0fc2016c42f086e187a007c02d13750026004800f05360be2018c187117e11f421c8964805b063c1f084590101009600a801b83c2015200cc12711f5005600a80138b86004a00ac369002a0da400983ab0c120db41a786070032006c47a85f68037175c1ff82e4803318141e2801903c607843d289a709d21d7c1ee85f7003608142e98628803717b42f485550a4614143078500803316ac0f0821b028e13a40a4805c8027004c1d58369069a006a009c60306d2004c00c40218be6181c2fa825302e6177c2f88565129e14b4300401987560df400c401b800213dc01f40198be617e430386091162229c129401586fa0eaa009c37f0755004626282a0801b07640cc4005801a13f4002400d892e1392002c5f70bfe181c43d860280070ccc28640018f3a00440068005010a008400c8015001a000c00280010026010c04b801a8027107420a847500250086008823500ad006e26980310d2d006600a80110006001400081a504fa127418a80a680231b340084015801a000c0028001093a0cdc38e827b0d6e0c72008c00d000a005406888d50022006a00ac015001a000c0028001083a105423b80130e9a144c3d187a70f320e342874015800a0d9c000841d07660ec41fe841508f60e140108003001a109424e807080230014006849d0006261400a400d801a004400c8237080608d40ae400d802200640a78043046a009420e841508ea0032012c0110032001400085250349006e02f802480330064008800500020134485838480230014001801b005a015c03b808f00b60044201815c80af006c002800300ee103402b4077800206a4143838b0bf9016e2fe80318f461d341c68798805b0014001801b0086063c0094025800a0daa00dc01900020014001801b070a04d402180ba8037107420a847b0027000401887a30f1e0e3c3a6400d8f4e00040bd8249093e0ec41d984b5037602ac35740038026000c03f80cb03d9000e00184150926141c009802d00b6001400d80770002144c006814f0002009426986a70126059203bc01b0026016c0d8800102f609241d88025031e027202dc003082a124c283802d0006127c021805b036e1aca02dc013000a00b402184af00360044056836b04aa0a7405887650e9a022408d87a68023020c0084043800a0292001c013046a004c00280010036000c118802d0a260534006c00102f609241d884d3096a191a001c00300860032008c28501cd003600d802d095e004c0a8849900ae08c40c98187043e003424080cf11c2168a006c00102f60ecc269864f0e4e0bf43b04003800a095400d8013029a001402b81810af600b40a8846d031612bc008805b090202d406780db00060cf4006853b0a55016e056836b053a02243a6402d8002023400dc3b30762004c000818f07f9004e009801b01a2001446a802d0026006c002800100b6149438e405b882a107423b800108121a9c26981b1052a02ea016c0130036001400083b307620ff4068841d082a235423d401b8036004c213841500b5006e009801b0002107420a801908f606cc1c28427082a08440ac82a9010d006e00083b107660ff400c401380260066000841d082a11dc44c40138002040414481a1025e00141d983b107fa00b43ca886e800b004c00280830032006c16e888f032a03240b2401b80261054249807b0a0e00640028287074601f4269841d0736146c1d180010d6e006c100835b00ed01f60098415092601ec2838019000a0e6c069813708c6006a03dc019000a08c42c840058002004c20a841d0032001423b82dd0342008403d8213015101ee00080130032001420a841d08ee0b740d08021073616f4212849d06d201c64a58358800b0e6c1d183a7000a01c404a823e80ef10ac3d1407187460e9c1cd8005012a109c1d8841502b2084436c401b884a12741b483590036252a002c427082a))) (q (ReplayFast.packedGroup 5 0x1422000c36106ba17ec00480110002080c10a818f001e220c11f800303ba0e8c015400986ba17ec1b085f70c0600242fa8215137a17cc0cb8431000e182422682ef052212dc276822d110618142ff84c512fe0eb41a581f1091d005648480150be6082443885f4802b040c47e85fe800f268c2e18603000e181c2178017002a17f200bc5c30c06005c2fc800700a5005e15789a3000e181c2e18603085e12c41c185b70bf500561b6837f087a17ea009c1e303ce0092008c20f115a0022000c459042a220c000400f842610ec2778343000e080c2fa85f30c0a17dc256819705de003c30084d50b26158c461400f81e603c422c810f00ea009a003c96f0c02080c30283af0026170c2638007042a03744de89a3110618441b68645032e01e431b841313a60d7c2fe862b058e187a003c0130b86241c10183e3042a037444183fd001e008c0088006801f268c11185f1042a220c1c183810bfa003c1658633085a0bfa009c9070be9001e00385fc8003084c21d84f3042a03740c789b9072a00040824011864a2182007c2030c0a003c2e1858b0c05003e304838906860dc40f480e5042a0864262892f0bd6003c10983871086203c3d085f303de07ca007c219125e17ac26283890c060bbc11d819f07d217fa005c019007a13ea002c2190b32121c45540038006001400585c3000f0d841ae80070c2618dc30d84f10446268c4b780170be20db431a813f0c49001e1b085f70522180c1018605134625bc00b836d0c020c142fc4005800600141b089bd0876080c491818f042a12fc11f8041008e254c24d80070ea2007c045400b80060d741b08009841e05b4223814303fe063424d801d026227ca002c00306c20d742fb86090ac617ec301844d000a1314275400584061812001c00b00060e6c4d140038c0e002c002800305ae0da41cd800f00120042007c00b000a000c16b83690736003c4b4801185e20b74362831704c202bc00a400380160e6c00185f90c121814191837b10bd000e002800b05ae0b7416f82c503ca176427483dd00260fbc1fa83dd05ba0b7c0f280030076085c10380110c5210cc31340138c96188c258824d051e10d2008c5d30bda17a42b285230b82232c32140058022002c1cd82c50712004c00282a506b6006c31b863b0c7210bc22685cb098a177c2ee85850b0211c44f783dd024a0fac1f2863312260144306881f03a61d8a00dc2d305b20b1431b863b085e172c2ef858513de0f742ed40058026002c1cd82c5005a0da400280b30bbe161401786c504b21824438860313de0f740108604800b004c1b482f109ee078400240138022004c1ad86370c4a) (q (ReplayFast.packedGroup 3 0x1812007c0010c0e00542ef8585000e182422680050be20504217821708c201a4300400d8002181c00a85df0b0a001c304844d000a17c40a0842f042e118430083df00d1001643885f50006000430380150bae21fc1ff85df000e18240b582190be60034301842f000a1a6424584cd009617e41a2802f0bf5003600386090002181c00a85d707fe21c42fa821900d6181443f816b0be60844009800c8007000430380150bae0ffc0038609118a180443885f5000600260bf85f08007115c28b4001842a001c30480010bfa080c30281090bda16142628033051a17dc2fd850b099212fc30189c30bfd00062238001042a) (ReplayFast.packedGroup 2 0x8607002a175c1ff80070c12002430084cb08a222a400285f100060034301845d000e085c4dd800b09ee158a004c0050011003600285f10002181c00a85d707fe001c304800d117605fc300400d800e182422680010c0e10bc00285f1028200542ef8585042e1184300800d0bfe003c1ee83e31362)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14207 : (runProg 6 (evenMask 217) (s14207,get4 s14207 0) p14207).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h79 h86 h91 h96 h103 h106 h123 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z3973 u14 14) u15 15) u78 78) u79 79)
  have u66 := (R (R (R (R Z3974 u14 14) u15 15) u78 78) u79 79)
  have u3 := (R (R (R (R Z3975 u14 14) u15 15) u78 78) u79 79)
  have u67 := (R (R (R (R Z3976 u14 14) u15 15) u78 78) u79 79)
  have u39 := (R (R (R (R (R Z4740 u14 14) u15 15) u78 78) u79 79) u103 103)
  have u42 := (R (R (R (R (R Z4741 u14 14) u15 15) u78 78) u79 79) u106 106)
  have good : Claims4 f s14207 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1497,Z2715,(R (R (R (R Z4746 u14 14) u15 15) u78 78) u79 79)⟩,⟨(R u68 Z378 68),(R u68 Z1859 68),(R u57 Z2914 57),(R (R Z5024 u15 15) u79 79)⟩,⟨(R u86 Z901 86),Z2189,(R (R Z3184 u46 46) u64 64),(R (R Z6026 u64 64) u128 128)⟩,⟨(R u86 Z1212 86),Z2433,Z3696,Z6630⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u68 Z171 68),(R u68 Z171 68)⟩,(R u96 (R u91 Z1586 91) 96),(R u117 Z2744 117),(R (R Z4847 u14 14) u78 78)⟩,⟨(R (R Z461 u2 2) u14 14),(R Z1950 u46 46),(R u121 Z2944 121),(R (R Z5046 u15 15) u79 79)⟩,⟨(R u4 Z986 4),(R u42 Z2243 42),(R Z3263 u123 123),Z6150⟩,⟨(R u121 Z1279 121),Z2487,Z3763,(R (R Z6705 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u65 Z219 65),(R u65 Z219 65)⟩,(R u1 Z1663 1),(R u117 Z2784 117),(R (R Z4887 u14 14) u78 78)⟩,⟨(R u4 Z560 4),(R u39 Z1995 39),(R u121 Z2979 121),Z5793⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z2294 u106 106),Z3424,Z6322⟩,⟨(R u91 Z1378 91),Z2600,Z3830,(R (R Z6873 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z339 4),(R (R Z7848 u64 64) u128 128),(R u4 Z339 4),(R u4 Z339 4)⟩,(R (R Z1814 u67 67) u103 103),(R u117 Z2845 117),(R (R Z4933 u15 15) u79 79)⟩,⟨(R (R Z646 u78 78) u79 79),(R Z2077 u103 103),(R (R Z3099 u123 123) u128 128),Z5867⟩,⟨Z1129,Z2388,Z3585,Z6430⟩,⟨(R u96 (R u91 Z1427 91) 96),Z2668,Z3878,Z7042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7342 u64 64) u128 128),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1507,(R u53 Z2721 53),(R (R (R (R Z4750 u14 14) u15 15) u78 78) u79 79)⟩,⟨(R u1 Z392 1),(R u68 Z1864 68),(R u57 Z2921 57),(R (R Z5028 u15 15) u79 79)⟩,⟨(R (R Z938 u3 3) u27 27),Z2210,(R Z3208 u128 128),Z6078⟩,⟨(R u96 (R u86 Z1219 86) 96),Z2454,Z3713,Z6654⟩⟩,⟨⟨⟨Z175,(R (R Z7511 u64 64) u128 128),Z175,Z175⟩,(R u96 Z1634 96),(R u117 Z2751 117),(R (R Z4871 u14 14) u78 78)⟩,⟨(R (R (R Z492 u66 66) u78 78) u106 106),Z1965,(R u57 Z2948 57),(R (R Z5052 u15 15) u79 79)⟩,⟨(R u68 Z999 68),(R u42 Z2258 42),Z3351,(R (R Z6168 u64 64) u128 128)⟩,⟨Z1302,Z2498,Z3782,(R (R Z6712 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),(R (R Z7802 u64 64) u128 128),(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,Z1712,(R u117 (R u86 Z2789 86) 117),(R (R Z4892 u14 14) u78 78)⟩,⟨(R u68 Z574 68),(R u39 Z2033 39),(R u57 Z3002 57),Z5804⟩,⟨(R u117 Z1067 117),(R Z2318 u46 46),Z3441,Z6338⟩,⟨(R (R u91 Z1390 91) u123 123),Z2611,Z3854,(R (R Z6931 u64 64) u128 128)⟩⟩,⟨⟨(R u4 Z346 4),(R u4 Z1822 4),Z2878,(R (R Z4967 u15 15) u79 79)⟩,⟨(R Z650 u78 78),(R Z2081 u103 103),(R (R Z3103 u123 123) u128 128),Z5966⟩,⟨Z1163,(R (R Z2399 u78 78) u106 106),Z3596,Z6462⟩,⟨Z1447,Z2681,Z3882,(R (R Z7081 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z7397 u64 64) u128 128),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,(R u96 (R u86 Z1537 86) 96),(R u53 Z2736 53),(R (R Z4795 u14 14) u78 78)⟩,⟨(R u65 Z421 65),(R u53 Z1879 53),(R u121 Z2931 121),(R (R Z5034 u15 15) u79 79)⟩,⟨(R u91 Z961 91),Z2222,(R Z3232 u64 64),(R (R Z6100 u64 64) u128 128)⟩,⟨(R u86 Z1224 86),Z2472,Z3735,(R (R Z6672 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u65 Z202 65),(R u65 Z202 65)⟩,(R u96 Z1643 96),(R u53 Z2756 53),(R (R Z4875 u14 14) u78 78)⟩,⟨(R u91 Z535 91),Z1972,(R u57 (R u42 Z2952 42) 57),Z5404⟩,⟨(R u68 Z1008 68),Z2278,Z3357,(R Z6218 u46 46)⟩,⟨Z1328,(R u121 (R u117 Z2538 117) 121),Z3789,(R (R Z6763 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),(R (R Z7817 u64 64) u128 128),(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,Z1744,(R u53 Z2817 53),(R (R Z4896 u14 14) u78 78)⟩,⟨(R u68 Z583 68),Z2056,Z3052,Z5833⟩,⟨(R u86 Z1116 86),Z2336,Z3472,Z6350⟩,⟨Z1394,Z2645,Z3861,Z6976⟩⟩,⟨⟨(R u4 Z353 4),(R u4 Z1833 4),(R Z2883 u64 64),(R (R Z4978 u15 15) u79 79)⟩,⟨(R u96 Z803 96),(R u121 Z2121 121),(R u57 (R u53 Z3123 53) 57),Z5990⟩,⟨Z1177,(R u39 Z2406 39),Z3642,Z6486⟩,⟨Z1461,Z2698,(R (R (R (R Z4734 u14 14) u15 15) u78 78) u79 79),(R (R (R Z7169 u46 46) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R (R Z7467 u64 64) u128 128),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,Z1568,(R u117 Z2740 117),(R (R Z4840 u14 14) u78 78)⟩,⟨(R u65 Z428 65),(R u117 Z1907 117),(R u121 Z2939 121),(R (R Z5041 u15 15) u79 79)⟩,⟨(R u4 Z976 4),(R Z2239 u123 123),Z3237,Z6122⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2481,Z3756,(R (R Z6686 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z7677 u64 64) u128 128),(R u65 Z212 65),(R u65 Z212 65)⟩,(R u96 Z1653 96),(R u117 Z2780 117),(R (R Z4880 u14 14) u78 78)⟩,⟨(R u4 Z551 4),Z1976,(R u121 Z2973 121),Z5412⟩,⟨(R u68 Z1015 68),(R Z2290 u106 106),Z3384,Z6294⟩,⟨Z1338,Z2576,Z3826,(R (R Z6792 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R (R Z329 u67 67) u79 79) u103 103),(R (R (R Z7839 u46 46) u64 64) u128 128),(R (R (R Z329 u67 67) u79 79) u103 103),(R (R (R Z329 u67 67) u79 79) u103 103)⟩,Z1765,(R u117 Z2833 117),(R (R Z4902 u14 14) u78 78)⟩,⟨(R u68 Z590 68),Z2071,(R Z3075 u64 64),Z5843⟩,⟨(R u86 Z1125 86),Z2347,Z3498,Z6382⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z2661 u123 123),Z3874,(R (R (R Z7033 u46 46) u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z367 68),(R u68 Z1851 68),Z2908,(R (R Z5001 u15 15) u79 79)⟩,⟨(R u65 Z840 65),(R u121 Z2128 121),(R u121 (R u117 Z3149 117) 121),Z6006⟩,⟨Z1189,(R u39 Z2415 39),Z3677,(R (R Z6530 u64 64) u128 128)⟩,⟨Z1476,Z2709,(R (R (R (R Z4742 u14 14) u15 15) u78 78) u79 79),(R (R Z7201 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z7292 u64 64) u128 128),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1498,Z2716,(R (R (R (R Z4747 u14 14) u15 15) u78 78) u79 79)⟩,⟨(R u68 Z379 68),(R u68 Z1860 68),(R u57 Z2917 57),(R (R Z5025 u15 15) u79 79)⟩,⟨(R u86 Z908 86),Z2196,Z3203,(R (R Z6028 u64 64) u128 128)⟩,⟨(R u96 Z1213 96),Z2439,Z3708,Z6634⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z7487 u64 64) u128 128),(R u68 Z172 68),(R u68 Z172 68)⟩,(R u96 Z1588 96),(R u117 Z2745 117),(R (R Z4848 u14 14) u78 78)⟩,⟨(R (R (R Z488 u66 66) u78 78) u106 106),Z1959,(R (R u121 Z2945 121) u123 123),(R (R Z5047 u15 15) u79 79)⟩,⟨(R u4 Z987 4),(R u42 Z2245 42),Z3331,Z6158⟩,⟨Z1288,Z2491,Z3776,(R (R Z6706 u64 64) u128 128)⟩⟩,⟨⟨⟨Z225,(R (R Z7767 u64 64) u128 128),Z225,Z225⟩,(R u65 Z1689 65),(R u117 Z2785 117),(R (R Z4889 u14 14) u78 78)⟩,⟨(R u4 Z561 4),(R u39 Z1998 39),(R u121 Z2981 121),Z5795⟩,⟨(R u117 (R u86 Z1058 86) 117),Z2295,Z3425,Z6326⟩,⟨(R u91 Z1379 91),Z2602,Z3835,(R (R (R Z6880 u46 46) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z340 4),(R (R (R Z7850 u46 46) u64 64) u128 128),(R u4 Z340 4),(R u4 Z340 4)⟩,(R Z1815 u67 67),(R u117 Z2847 117),(R (R Z4935 u15 15) u79 79)⟩,⟨(R (R Z647 u78 78) u79 79),(R Z2078 u103 103),(R (R Z3100 u123 123) u128 128),Z5954⟩,⟨Z1135,(R Z2395 u106 106),Z3586,Z6442⟩,⟨(R u96 Z1433 96),Z2671,Z3879,(R (R Z7052 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7387 u64 64) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 (R u86 Z1528 86) 96),(R u53 Z2724 53),(R (R Z4782 u14 14) u78 78)⟩,⟨(R u1 Z398 1),Z1865,(R u57 Z2922 57),(R (R Z5029 u15 15) u79 79)⟩,⟨(R (R Z941 u3 3) u27 27),Z2216,Z3209,(R Z6086 u46 46)⟩,⟨(R u86 Z1221 86),Z2459,Z3719,(R Z6658 u46 46)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z7551 u64 64) u128 128),(R u1 Z176 1),(R u1 Z176 1)⟩,(R u96 Z1635 96),(R u117 Z2752 117),(R (R Z4872 u14 14) u78 78)⟩,⟨(R (R Z515 u3 3) u15 15),Z1968,(R u57 (R u42 Z2949 42) 57),(R (R Z5053 u15 15) u79 79)⟩,⟨(R u68 Z1002 68),Z2267,Z3352,Z6174⟩,⟨Z1305,(R Z2505 u128 128),Z3784,Z6716⟩⟩,⟨⟨⟨(R (R (R Z254 u2 2) u14 14) u22 22),(R (R Z7807 u64 64) u128 128),(R (R (R Z254 u2 2) u14 14) u22 22),(R (R (R Z254 u2 2) u14 14) u22 22)⟩,(R u42 Z1726 42),(R u53 Z2807 53),(R (R Z4893 u14 14) u78 78)⟩,⟨(R u68 Z577 68),(R u39 Z2038 39),(R u57 Z3010 57),Z5815⟩,⟨(R u86 Z1110 86),(R Z2320 u46 46),Z3469,Z6342⟩,⟨(R (R u91 Z1391 91) u123 123),Z2623,Z3858,Z6934⟩⟩,⟨⟨(R u4 Z347 4),(R u4 Z1825 4),(R Z2880 u64 64),(R (R Z4974 u15 15) u79 79)⟩,⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z2082,(R u57 (R u53 Z3110 53) 57),Z5974⟩,⟨Z1172,(R (R Z2400 u78 78) u106 106),Z3613,Z6470⟩,⟨Z1448,Z2683,Z3883,(R (R Z7117 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z7428,(R u4 Z152 4),(R u4 Z152 4)⟩,(R u96 Z1539 96),(R u117 Z2737 117),(R (R Z4818 u14 14) u78 78)⟩,⟨(R u65 Z422 65),(R u53 (R u39 Z1885 39) 53),(R u121 Z2932 121),(R (R Z5035 u15 15) u79 79)⟩,⟨(R Z966 u67 67),Z2224,(R Z3233 u64 64),Z6102⟩,⟨(R u96 Z1226 96),(R (R Z2475 u46 46) u64 64),Z3737,(R Z6674 u46 46)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z7666 u64 64) u128 128),(R u65 Z206 65),(R u65 Z206 65)⟩,(R u96 Z1644 96),(R u53 Z2758 53),(R (R Z4877 u14 14) u78 78)⟩,⟨(R (R Z541 u67 67) u79 79),Z1973,(R u57 Z2953 57),Z5405⟩,⟨(R u68 Z1010 68),Z2285,Z3359,Z6226⟩,⟨Z1331,(R u121 (R u117 Z2544 117) 121),Z3803,(R (R Z6778 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u15 15),(R (R Z7822 u64 64) u128 128),(R (R Z302 u3 3) u15 15),(R (R Z302 u3 3) u15 15)⟩,(R (R Z1760 u66 66) u106 106),(R u53 (R u39 Z2818 39) 53),(R (R Z4898 u14 14) u78 78)⟩,⟨(R u68 Z586 68),Z2067,Z3072,Z5836⟩,⟨(R u86 Z1119 86),Z2342,Z3488,Z6354⟩,⟨Z1410,Z2646,Z3866,(R (R Z6981 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z361 68),(R u4 Z1834 4),Z2904,(R (R Z4993 u15 15) u79 79)⟩,⟨(R u96 Z804 96),(R u121 Z2123 121),(R u121 (R u117 Z3136 117) 121),Z5994⟩,⟨Z1179,Z2407,Z3649,(R (R Z6490 u64 64) u128 128)⟩,⟨Z1469,Z2699,(R (R (R (R Z4735 u14 14) u15 15) u78 78) u79 79),(R (R Z7172 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z168 68),(R (R Z7473 u64 64) u128 128),(R u68 Z168 68),(R u68 Z168 68)⟩,(R u96 (R u91 Z1580 91) 96),(R u117 Z2741 117),(R (R Z4841 u14 14) u78 78)⟩,⟨(R u65 Z430 65),(R u117 Z1914 117),(R u121 Z2940 121),(R (R Z5042 u15 15) u79 79)⟩,⟨(R u4 Z980 4),(R Z2240 u123 123),(R (R Z3258 u123 123) u128 128),Z6126⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2482,Z3758,(R Z6690 u46 46)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u65 Z213 65),(R u65 Z213 65)⟩,(R (R u96 Z1654 96) u128 128),(R u117 Z2781 117),(R (R Z4882 u14 14) u78 78)⟩,⟨(R u4 Z554 4),(R u39 Z1982 39),(R u121 Z2974 121),Z5675⟩,⟨(R u68 Z1016 68),(R Z2291 u106 106),Z3413,Z6298⟩,⟨Z1339,Z2581,Z3827,Z6823⟩⟩,⟨⟨⟨(R (R (R Z332 u67 67) u79 79) u103 103),(R (R Z7841 u64 64) u128 128),(R (R (R Z332 u67 67) u79 79) u103 103),(R (R (R Z332 u67 67) u79 79) u103 103)⟩,(R u39 Z1782 39),(R u117 Z2834 117),(R (R Z4903 u14 14) u78 78)⟩,⟨(R u68 Z592 68),Z2072,Z3092,Z5856⟩,⟨(R u86 Z1126 86),Z2376,Z3505,Z6394⟩,⟨(R u91 Z1424 91),(R Z2665 u123 123),Z3875,(R (R Z7035 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z371 68),(R u68 Z1853 68),(R Z2909 u128 128),(R (R Z5021 u15 15) u79 79)⟩,⟨(R u65 Z843 65),(R u42 Z2138 42),(R (R Z3179 u46 46) u64 64),Z6010⟩,⟨(R Z1207 u32 32),(R u39 Z2418 39),Z3682,(R (R Z6532 u64 64) u128 128)⟩,⟨Z1479,Z2710,(R (R (R (R Z4743 u14 14) u15 15) u78 78) u79 79),(R (R Z7237 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z7295,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1499,Z2717,(R (R (R (R Z4748 u14 14) u15 15) u78 78) u79 79)⟩,⟨Z384,(R u68 Z1862 68),(R u57 Z2918 57),(R (R Z5026 u15 15) u79 79)⟩,⟨(R Z914 u66 66),Z2198,(R Z3205 u128 128),Z6042⟩,⟨(R u96 Z1216 96),(R Z2448 u103 103),Z3710,Z6642⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z7488 u64 64) u128 128),(R u68 Z173 68),(R u68 Z173 68)⟩,(R u91 Z1592 91),(R u117 Z2747 117),(R (R Z4868 u14 14) u78 78)⟩,⟨(R (R Z490 u66 66) u106 106),Z1961,Z2946,(R (R Z5049 u15 15) u79 79)⟩,⟨(R u4 Z989 4),(R u42 Z2254 42),Z3337,Z6162⟩,⟨Z1299,Z2493,Z3778,(R (R Z6708 u64 64) u128 128)⟩⟩,⟨⟨⟨Z228,(R (R Z7786 u64 64) u128 128),Z228,Z228⟩,(R u65 Z1698 65),(R u117 Z2787 117),(R (R Z4890 u14 14) u78 78)⟩,⟨(R u4 Z563 4),Z2030,(R u57 Z3000 57),Z5801⟩,⟨(R u117 (R u86 Z1059 86) 117),Z2310,Z3427,Z6330⟩,⟨(R u91 Z1381 91),Z2607,Z3837,(R (R Z6882 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z341 4),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u4 Z341 4),(R u4 Z341 4)⟩,(R (R Z1817 u67 67) u103 103),(R Z2857 u103 103),(R (R Z4936 u15 15) u79 79)⟩,⟨(R (R Z648 u78 78) u79 79),(R Z2079 u103 103),(R (R Z3101 u123 123) u128 128),Z5958⟩,⟨Z1160,(R (R Z2396 u78 78) u106 106),Z3589,(R (R Z6446 u64 64) u128 128)⟩,⟨(R u96 Z1438 96),Z2677,Z3880,Z7070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1530 96),(R u53 Z2728 53),(R (R Z4791 u14 14) u78 78)⟩,⟨(R u65 Z415 65),Z1871,(R u57 Z2928 57),(R (R Z5031 u15 15) u79 79)⟩,⟨(R u91 Z948 91),Z2219,Z3211,Z6090⟩,⟨(R u96 (R u86 Z1222 86) 96),Z2461,Z3727,Z6662⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z7566 u64 64) u128 128),(R u1 Z180 1),(R u1 Z180 1)⟩,(R u96 Z1638 96),(R u53 Z2754 53),(R (R Z4873 u14 14) u78 78)⟩,⟨Z523,Z1970,(R u57 Z2950 57),(R (R Z5056 u15 15) u79 79)⟩,⟨(R u68 Z1004 68),Z2274,Z3353,Z6210⟩,⟨Z1319,(R u57 (R u53 Z2512 53) 57),Z3786,Z6719⟩⟩,⟨⟨⟨(R u86 Z264 86),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u86 Z264 86),(R u86 Z264 86)⟩,(R u42 Z1729 42),(R u53 Z2808 53),(R (R Z4894 u14 14) u78 78)⟩,⟨(R u68 Z580 68),Z2044,(R u57 Z3011 57),Z5822⟩,⟨(R u86 Z1113 86),Z2322,Z3470,(R (R Z6346 u64 64) u128 128)⟩,⟨(R (R u91 Z1392 91) u123 123),Z2634,Z3859,Z6940⟩⟩,⟨⟨(R u4 Z351 4),(R u4 Z1828 4),(R Z2881 u64 64),(R (R Z4975 u15 15) u79 79)⟩,⟨(R (R Z783 u15 15) u32 32),(R u57 (R u42 Z2086 42) 57),(R u57 (R u53 Z3116 53) 57),Z5978⟩,⟨Z1174,Z2401,Z3620,Z6474⟩,⟨Z1450,Z2694,Z3884,(R (R Z7127 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R (R Z7433 u64 64) u128 128),(R u4 Z153 4),(R u4 Z153 4)⟩,(R u96 (R u86 Z1541 86) 96),(R u117 Z2738 117),(R (R Z4820 u14 14) u78 78)⟩,⟨(R u65 Z424 65),(R u117 Z1903 117),(R u121 Z2933 121),(R (R Z5038 u15 15) u79 79)⟩,⟨Z970,(R Z2236 u123 123),(R Z3234 u64 64),Z6110⟩,⟨(R u96 Z1228 96),(R (R Z2477 u46 46) u64 64),Z3738,Z6678⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z7672 u64 64) u128 128),(R u65 Z207 65),(R u65 Z207 65)⟩,(R u96 Z1646 96),(R u53 Z2759 53),(R (R Z4878 u14 14) u78 78)⟩,⟨Z546,Z1974,(R u57 (R u42 Z2954 42) 57),Z5408⟩,⟨(R u68 Z1012 68),Z2287,Z3373,(R (R Z6232 u64 64) u128 128)⟩,⟨Z1336,(R u121 (R u117 Z2550 117) 121),Z3806,Z6781⟩⟩,⟨⟨⟨Z310,(R (R Z7831 u64 64) u128 128),Z310,Z310⟩,(R (R Z1762 u66 66) u106 106),(R u53 (R u39 Z2820 39) 53),(R (R Z4899 u14 14) u78 78)⟩,⟨(R u68 Z587 68),Z2068,(R Z3073 u64 64),Z5838⟩,⟨(R u86 Z1123 86),Z2344,Z3489,Z6358⟩,⟨(R (R Z1415 u27 27) u32 32),Z2658,Z3868,(R (R Z7021 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z365 68),(R u4 Z1837 4),(R Z2906 u128 128),(R (R Z4997 u15 15) u79 79)⟩,⟨(R (R Z806 u78 78) u79 79),(R u121 Z2125 121),(R u121 (R u117 Z3142 117) 121),Z5998⟩,⟨Z1180,(R u39 Z2409 39),Z3651,Z6494⟩,⟨Z1473,Z2703,(R (R (R (R Z4737 u14 14) u15 15) u78 78) u79 79),(R (R Z7187 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z169 68),(R (R Z7478 u64 64) u128 128),(R u68 Z169 68),(R u68 Z169 68)⟩,(R u96 Z1583 96),(R u117 Z2742 117),(R (R Z4842 u14 14) u78 78)⟩,⟨(R u65 Z431 65),Z1924,(R u121 Z2942 121),(R (R Z5043 u15 15) u79 79)⟩,⟨(R u4 Z982 4),(R Z2241 u123 123),(R (R Z3259 u123 123) u128 128),Z6130⟩,⟨(R u121 (R u91 Z1276 91) 121),Z2484,Z3759,(R (R (R Z6698 u46 46) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z7686 u64 64) u128 128),(R u65 Z214 65),(R u65 Z214 65)⟩,(R (R u96 Z1657 96) u128 128),(R u117 Z2782 117),(R (R Z4883 u14 14) u78 78)⟩,⟨(R u4 Z555 4),(R u39 Z1984 39),(R u121 Z2976 121),Z5700⟩,⟨Z1018,(R Z2292 u106 106),Z3418,Z6302⟩,⟨(R u91 Z1370 91),Z2582,Z3828,(R (R Z6828 u64 64) u128 128)⟩⟩,⟨⟨⟨Z334,(R (R Z7842 u64 64) u128 128),Z334,Z334⟩,(R Z1789 u3 3),(R u117 Z2836 117),(R (R Z4925 u15 15) u79 79)⟩,⟨Z599,Z2073,Z3094,Z5861⟩,⟨(R u86 Z1127 86),Z2377,Z3548,(R (R Z6398 u64 64) u128 128)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z2666,Z3876,(R (R Z7036 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z373 68),(R u68 Z1854 68),(R Z2910 u128 128),(R (R Z5022 u15 15) u79 79)⟩,⟨Z864,(R u42 Z2151 42),(R Z3180 u64 64),Z6018⟩,⟨(R (R Z1208 u22 22) u32 32),Z2428,Z3683,(R (R Z6566 u64 64) u128 128)⟩,⟨Z1495,Z2713,(R (R (R (R Z4744 u14 14) u15 15) u78 78) u79 79),(R (R Z7271 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R (R Z7306 u64 64) u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1500,Z2718,(R (R (R (R Z4749 u14 14) u15 15) u78 78) u79 79)⟩,⟨(R u1 Z389 1),(R u68 Z1863 68),(R u57 Z2920 57),(R (R Z5027 u15 15) u79 79)⟩,⟨Z917,Z2207,(R Z3206 u128 128),Z6054⟩,⟨(R u96 Z1217 96),(R (R Z2451 u79 79) u103 103),Z3712,Z6646⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R Z7500 u64 64) u128 128),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,(R u96 Z1633 96),(R u117 Z2748 117),(R (R Z4870 u14 14) u78 78)⟩,⟨(R (R (R Z491 u66 66) u78 78) u106 106),Z1964,(R u57 Z2947 57),(R (R Z5051 u15 15) u79 79)⟩,⟨(R u4 Z990 4),(R u42 Z2256 42),Z3341,(R (R Z6166 u64 64) u128 128)⟩,⟨Z1300,Z2495,Z3780,(R (R Z6710 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R (R Z249 u2 2) u14 14) u22 22),(R (R Z7795 u64 64) u128 128),(R (R (R Z249 u2 2) u14 14) u22 22),(R (R (R Z249 u2 2) u14 14) u22 22)⟩,Z1706,(R u117 (R u86 Z2788 86) 117),(R (R Z4891 u14 14) u78 78)⟩,⟨(R u4 Z564 4),(R u39 Z2032 39),(R u57 Z3001 57),Z5802⟩,⟨(R u117 Z1064 117),(R Z2316 u46 46),Z3430,(R Z6334 u46 46)⟩,⟨(R (R u91 Z1389 91) u123 123),Z2608,Z3839,(R (R Z6883 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R Z7852 u64 64) u128 128),(R u4 Z345 4),(R u4 Z345 4)⟩,Z1818,Z2859,(R (R Z4951 u15 15) u79 79)⟩,⟨(R (R Z649 u78 78) u79 79),(R Z2080 u103 103),(R Z3102 u123 123),Z5962⟩,⟨Z1161,(R (R Z2397 u78 78) u106 106),Z3591,Z6450⟩,⟨(R u96 Z1439 96),Z2680,Z3881,Z7071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z7396 u64 64) u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u86 Z1535 86),(R u53 Z2729 53),(R (R Z4793 u14 14) u78 78)⟩,⟨(R u65 Z418 65),(R u53 (R u39 Z1874 39) 53),(R u57 Z2929 57),(R (R Z5032 u15 15) u79 79)⟩,⟨(R u91 Z952 91),Z2220,Z3231,(R (R Z6098 u64 64) u128 128)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z2463,Z3733,(R (R Z6670 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z7577 u64 64) u128 128),(R u1 Z186 1),(R u1 Z186 1)⟩,(R u96 Z1640 96),(R u53 Z2755 53),(R (R Z4874 u14 14) u78 78)⟩,⟨(R u91 Z529 91),Z1971,(R u57 Z2951 57),Z5403⟩,⟨(R u68 Z1006 68),Z2276,Z3355,Z6214⟩,⟨Z1326,(R u57 (R u53 Z2518 53) 57),Z3787,(R (R Z6747 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u86 Z270 86),(R (R Z7816 u64 64) u128 128),(R u86 Z270 86),(R u86 Z270 86)⟩,(R Z1735 u2 2),(R u53 (R u39 Z2809 39) 53),(R (R Z4895 u14 14) u78 78)⟩,⟨(R u68 Z581 68),Z2047,(R u57 Z3013 57),Z5830⟩,⟨(R u86 Z1114 86),Z2325,Z3471,(R (R Z6348 u64 64) u128 128)⟩,⟨(R (R u91 Z1393 91) u123 123),Z2635,Z3860,(R (R Z6945 u64 64) u128 128)⟩⟩,⟨⟨(R u4 Z352 4),(R u4 Z1831 4),Z2882,(R (R Z4977 u15 15) u79 79)⟩,⟨(R (R Z784 u14 14) u32 32),(R u57 (R u42 Z2089 42) 57),(R u57 (R u53 Z3122 53) 57),Z5986⟩,⟨Z1176,(R u39 Z2403 39),Z3633,(R Z6478 u46 46)⟩,⟨Z1453,Z2697,Z3885,(R (R Z7162 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R (R Z7460 u64 64) u128 128),(R u4 Z154 4),(R u4 Z154 4)⟩,Z1553,(R u117 Z2739 117),(R (R Z4822 u14 14) u78 78)⟩,⟨(R u65 Z427 65),(R u117 Z1905 117),(R u121 Z2934 121),(R (R Z5039 u15 15) u79 79)⟩,⟨(R u4 Z973 4),(R Z2238 u123 123),(R Z3235 u64 64),Z6114⟩,⟨(R u57 Z1242 57),(R (R Z2480 u46 46) u64 64),Z3739,Z6682⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z7674 u46 46),(R u65 Z208 65),(R u65 Z208 65)⟩,(R u96 Z1649 96),(R u53 Z2761 53),(R (R Z4879 u14 14) u78 78)⟩,⟨(R u4 Z548 4),Z1975,(R u57 (R u42 Z2956 42) 57),Z5409⟩,⟨(R u68 Z1013 68),(R Z2289 u106 106),Z3375,(R (R Z6290 u64 64) u128 128)⟩,⟨Z1337,(R u121 (R u117 Z2551 117) 121),Z3823,Z6787⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),(R (R Z7832 u64 64) u128 128),(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,(R (R Z1764 u66 66) u106 106),(R u53 Z2821 53),(R (R Z4901 u14 14) u78 78)⟩,⟨(R u68 Z589 68),Z2070,(R Z3074 u64 64),Z5839⟩,⟨(R u86 Z1124 86),Z2346,Z3495,Z6362⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z2660 u123 123),Z3873,(R (R Z7026 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z366 68),(R u68 Z1848 68),(R Z2907 u128 128),(R (R Z5000 u15 15) u79 79)⟩,⟨(R u1 Z814 1),(R u121 Z2126 121),(R u121 (R u117 Z3148 117) 121),Z6002⟩,⟨Z1182,(R u39 Z2412 39),Z3675,Z6522⟩,⟨Z1474,Z2707,(R (R (R (R Z4739 u14 14) u15 15) u78 78) u79 79),Z7191⟩⟩⟩,⟨⟨⟨⟨(R u68 Z170 68),(R (R Z7482 u64 64) u128 128),(R u68 Z170 68),(R u68 Z170 68)⟩,(R u96 (R u91 Z1584 91) 96),(R u117 Z2743 117),(R (R Z4845 u14 14) u78 78)⟩,⟨Z436,(R Z1945 u46 46),(R u121 Z2943 121),(R (R Z5044 u15 15) u79 79)⟩,⟨(R u4 Z984 4),Z2242,(R (R Z3260 u123 123) u128 128),Z6142⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2485,Z3762,(R (R (R Z6700 u46 46) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z7687 u64 64) u128 128),(R u65 Z218 65),(R u65 Z218 65)⟩,(R (R u96 Z1658 96) u128 128),(R u117 (R u86 Z2783 86) 117),(R (R Z4885 u14 14) u78 78)⟩,⟨(R u4 Z557 4),(R u39 Z1986 39),(R u121 Z2977 121),Z5789⟩,⟨(R u53 Z1038 53),Z2293,Z3422,Z6318⟩,⟨(R u91 Z1375 91),Z2585,Z3829,(R (R Z6862 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z335 4),(R (R Z7847 u64 64) u128 128),(R u4 Z335 4),(R u4 Z335 4)⟩,(R (R Z1813 u67 67) u103 103),(R u117 Z2843 117),(R (R Z4930 u15 15) u79 79)⟩,⟨(R (R Z621 u14 14) u15 15),Z2076,Z3098,Z5864⟩,⟨(R u86 Z1128 86),Z2382,Z3550,Z6402⟩,⟨(R u96 (R u91 Z1426 91) 96),Z2667,Z3877,Z7038⟩⟩,⟨⟨(R u68 Z377 68),(R u68 Z1857 68),(R Z2911 u128 128),(R (R Z5023 u15 15) u79 79)⟩,⟨(R (R Z885 u2 2) u22 22),(R (R u42 Z2157 42) u46 46),(R (R Z3181 u46 46) u64 64),Z6022⟩,⟨(R u96 (R u86 Z1210 86) 96),Z2430,Z3684,(R (R Z6626 u64 64) u128 128)⟩,⟨Z1496,Z2714,(R (R (R (R Z4745 u14 14) u15 15) u78 78) u79 79),(R (R Z7282 u64 64) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14207 ok14207)
