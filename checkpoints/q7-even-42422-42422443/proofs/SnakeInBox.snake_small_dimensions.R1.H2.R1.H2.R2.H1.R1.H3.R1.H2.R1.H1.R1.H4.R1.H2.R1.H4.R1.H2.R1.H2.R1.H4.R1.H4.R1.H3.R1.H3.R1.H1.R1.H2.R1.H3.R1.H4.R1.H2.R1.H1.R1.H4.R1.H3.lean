import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s28942 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 95666438127662) (lf 90117) (lf 90117)) (node (lf 88859811120682653817520134) (lf 8456732726) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854109071898132676) (lf 1130525564877914172) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859763) (lf 6125012669280108625942) (lf 1859763) (lf 1859763))) (node (node (lf 1006739467) (lf 1026938371710943318) (lf 1006739467) (lf 1006739467)) (node (lf 792729753094504590) (lf 126452159529056) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1098999269854576788) (lf 7674512144379207122956) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 3162383) (lf 846761396502233114) (lf 3162383) (lf 3162383))) (node (node (lf 10403094675) (lf 963872580610506780) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 1130525562193559572) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 7674692288364302270476) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162439) (lf 7969786163542802956324) (lf 3162439) (lf 3162439))) (node (node (lf 18143888236565) (lf 963865986225324078) (lf 18143888236565) (lf 18143888236565)) (node (lf 1630279) (lf 1130531060557086752) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 7674521155976508391444) (lf 15638241449) (lf 15638241449)) (node (lf 3506557) (lf 936852081955291196) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1335435) (lf 98964502642693) (lf 1335435) (lf 1335435)) (node (lf 3825541157) (lf 981886981804605498) (lf 3825541157) (lf 3825541157)) (node (lf 122059750981774) (lf 124809335308356) (lf 122059750981774) (lf 122059750981774)) (node (lf 974903) (lf 990882088041611286) (lf 974903) (lf 974903))) (node (node (lf 1946296333) (lf 126452763508832) (lf 1946296333) (lf 1946296333)) (node (lf 12550840499) (lf 1022418279878557708) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748119) (lf 6125012663782550487052) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293463) (lf 7674584212968361459744) (lf 3293463) (lf 3293463))) (node (node (lf 12147925139) (lf 117656200593436) (lf 12147925139) (lf 12147925139)) (node (lf 1548349) (lf 138003474464790) (lf 1548349) (lf 1548349)) (node (lf 53332287299617) (lf 999920072951316492) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178841) (lf 792724798043455526) (lf 3178841) (lf 3178841))) (node (node (lf 14966595739) (lf 98964502659124) (lf 14966595739) (lf 14966595739)) (node (lf 7047028807) (lf 124805710331942) (lf 7047028807) (lf 7047028807)) (node (lf 1859755) (lf 6936696429023057936404) (lf 1859755) (lf 1859755)) (node (lf 98964972404764) (lf 120960775290942) (lf 98964972404764) (lf 98964972404764)))) (node (node (node (lf 122887) (lf 8456159237) (lf 122887) (lf 122887)) (node (lf 1400875) (lf 981896877409255500) (lf 1400875) (lf 1400875)) (node (lf 14027432137) (lf 1130525566220091472) (lf 14027432137) (lf 14027432137)) (node (lf 1040507) (lf 120956345892886) (lf 1040507) (lf 1040507))) (node (node (lf 11745222795) (lf 126452897923174) (lf 11745222795) (lf 11745222795)) (node (lf 101716973740181) (lf 1022407284896333838) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571222) (lf 7674566187574735667212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3375405) (lf 7231952427191074488352) (lf 3375405) (lf 3375405))) (node (node (lf 3825410069) (lf 6862999539014284247086) (lf 3825410069) (lf 3825410069)) (node (lf 69823216672815) (lf 1022425977399590938) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598678076773038304280644) (lf 6789095451536813932558) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375461) (lf 990906278371524646) (lf 3375461) (lf 3375461))) (node (node (lf 53328528777233) (lf 98964503003188) (lf 53328528777233) (lf 53328528777233)) (node (lf 15638143177) (lf 1022431476434206768) (lf 15638143177) (lf 15638143177)) (node (lf 8523735087) (lf 6789194534027151147028) (lf 8523735087) (lf 8523735087)) (lf 125351036682245))) (node (node (node (lf 1187975) (lf 102262903357447) (lf 1187975) (lf 1187975)) (node (lf 11068532865974057385996) (lf 117656200675414) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 14832787605) (lf 6493893502061884063756) (lf 14832787605) (lf 14832787605)) (node (lf 115457101795695841518534718) (lf 8191075029336124031002) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10805715087) (lf 981883680853491740) (lf 10805715087) (lf 10805715087)) (node (lf 34638441930775) (lf 1022401787740766228) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232909840411) (lf 747674508118507532) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277113) (lf 120957016981536) (lf 3277113) (lf 3277113))) (node (node (lf 50029725442067) (lf 8043618181331607306286) (lf 50029725442067) (lf 50029725442067)) (node (lf 13624713411) (lf 1130504672277626912) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 7674638246268285353998) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424627) (lf 990910677089189936) (lf 3424627) (lf 3424627))) (node (node (lf 6778331173) (lf 1026938369496236086) (lf 6778331173) (lf 6778331173)) (node (lf 42336231399437) (lf 1022435875017654328) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 990895282047123476) (lf 811091) (lf 811091)) (lf 837765197262700590)))) (node (node (node (node (lf 286731) (lf 918833288956182580) (lf 286731) (lf 286731)) (node (lf 127005338427555) (lf 8412634134196832010298) (lf 127005338427555) (lf 127005338427555)) (node (lf 8707854107422429315212) (lf 124808529051710) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958565) (lf 6051252714582900473878) (lf 958565) (lf 958565))) (node (node (lf 5033385995) (lf 119853210615813) (lf 5033385995) (lf 5033385995)) (node (lf 1450033) (lf 125352782299236) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 8559955859918876213260) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293455) (lf 8191201130125690634266) (lf 3293455) (lf 3293455))) (node (node (lf 12013723795) (lf 1035930175722176540) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665770) (lf 1022413882503069718) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690034775) (lf 8560136003903971360780) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293511) (lf 828752495550857252) (lf 3293511) (lf 3293511))) (node (node (lf 33537051025429) (lf 1026916379263762478) (lf 33537051025429) (lf 33537051025429)) (node (lf 12027736550504451858438) (lf 1022420480512458788) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 892971) (lf 6493947549655459119124) (lf 892971) (lf 892971)) (node (lf 3408255) (lf 7969930291925018607676) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1597603) (lf 112159112134710) (lf 1597603) (lf 1597603)) (node (lf 7046897705) (lf 102263037886522) (lf 7046897705) (lf 7046897705)) (node (lf 53331750395921) (lf 1022431477910601798) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986798647) (lf 990883187553255446) (lf 7986798647) (lf 7986798647))) (node (node (lf 81000833945388945089052676) (lf 9060712544) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550824083) (lf 1022424876948422668) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 693631312589963276) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244315) (lf 6936723457217891975200) (lf 3244315) (lf 3244315))) (node (node (lf 10256632912558071889926) (lf 119855089664028) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4094124061) (lf 1130531059885998102) (lf 4094124061) (lf 4094124061)) (node (lf 1585320401054597152) (lf 6124985643284297842702) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3359067) (lf 6936804525309719674918) (lf 3359067) (lf 3359067))) (node (node (lf 10403111055) (lf 837768493180338228) (lf 10403111055) (lf 10403111055)) (node (lf 5973352521) (lf 1022431475763118118) (lf 5973352521) (lf 5973352521)) (node (lf 1126029664382959786) (lf 7969714097152671875092) (lf 1126029664382959786) (lf 1126029664382959786)) (node (lf 8925921308) (lf 990906280519008326) (lf 8925921308) (lf 8925921308)))) (node (node (node (lf 1171591) (lf 918836583665713157) (lf 1171591) (lf 1171591)) (node (lf 11745452195) (lf 112158642536524) (lf 11745452195) (lf 11745452195)) (node (lf 1761491) (lf 1022439175700070488) (lf 1761491) (lf 1761491)) (node (lf 2056379) (lf 8191291199919214952470) (lf 2056379) (lf 2056379))) (node (node (lf 1187857) (lf 95661135872028) (lf 1187857) (lf 1187857)) (node (lf 103916265447573) (lf 1130504671069667342) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777753) (lf 8560009903114404757516) (lf 1777753) (lf 1777753)) (node (lf 3178801) (lf 8191183119025716002848) (lf 3178801) (lf 3178801))) (node (node (lf 5973155865) (lf 810743598760230958) (lf 5973155865) (lf 5973155865)) (node (lf 12685090977) (lf 1130522264061280282) (lf 12685090977) (lf 12685090977)) (node (lf 9003074085041039229124) (lf 6493974567954688507918) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359079) (lf 8560118009296671146032) (lf 3359079) (lf 3359079))) (node (node (lf 10625756950164750401552) (lf 963872580610506806) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 6107521091) (lf 124809335144496) (lf 6107521091) (lf 6107521091)) (node (lf 1941681) (lf 990888684977258516) (lf 1941681) (lf 1941681)) (lf 8321728517))) (node (node (node (lf 1187973) (lf 112159112298572) (lf 1187973) (lf 1187973)) (node (lf 34637904994347) (lf 117656200904790) (lf 34637904994347) (lf 34637904994347)) (node (lf 14832836757) (lf 7305550241306580729868) (lf 14832836757) (lf 14832836757)) (node (lf 3514795) (lf 747682204699901978) (lf 3514795) (lf 3514795))) (node (node (lf 11879456909) (lf 98964368424988) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730989123407855638) (lf 1022413882368851988) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696389844702937114) (lf 792710504392294412) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3440955) (lf 990899680899006496) (lf 3440955) (lf 3440955))) (node (node (lf 10404368996933625331722) (lf 837765196524503086) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 55530505183301) (lf 137999447212064) (lf 55530505183301) (lf 55530505183301)) (node (lf 1044962122311188646) (lf 846754799432466446) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3375481) (lf 990895284463042616) (lf 3375481) (lf 3375481))) (node (node (lf 125906229436579) (lf 119853210615862) (lf 125906229436579) (lf 125906229436579)) (node (lf 12249124496039062568972) (lf 1130525564609478712) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056437) (lf 120956211675156) (lf 2056437) (lf 2056437)) (lf 981880382318559237)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981883680853491719) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583082487942) (lf 8043744288718243676218) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14966988999) (lf 16846127166) (lf 14966988999) (lf 14966988999)) (node (lf 7852564533) (lf 7231844335302459260950) (lf 7852564533) (lf 7852564533))) (node (node (lf 13624254603) (lf 119855089664005) (lf 13624254603) (lf 13624254603)) (node (lf 1450153) (lf 1022395190134030348) (lf 1450153) (lf 1450153)) (node (lf 52232641372183) (lf 6493929530858903093260) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227925) (lf 990906277566218266) (lf 3227925) (lf 3227925))) (node (node (lf 7748434236364146507923) (lf 112156629106716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124557991190806554) (lf 1130506870629826582) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1576312652513886294) (lf 999876089398935564) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3178833) (lf 7969840206738331500580) (lf 3178833) (lf 3178833))) (node (node (lf 33537319477261) (lf 1026916381008625710) (lf 33537319477261) (lf 33537319477261)) (node (lf 15503777987) (lf 1022431475628900388) (lf 15503777987) (lf 15503777987)) (node (lf 811051) (lf 7674539170375017906196) (lf 811051) (lf 811051)) (node (lf 3539327) (lf 8191327249606954909756) (lf 3539327) (lf 3539327)))) (node (node (node (lf 172037) (lf 9060483126) (lf 172037) (lf 172037)) (node (lf 15637749927) (lf 1035930177333149754) (lf 15637749927) (lf 15637749927)) (node (lf 1513262256791060496) (lf 1022439174492110918) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 7852597305) (lf 7674674279463350894614) (lf 7852597305) (lf 7852597305))) (node (node (lf 112159649513604) (lf 1035953267547095140) (lf 112159649513604) (lf 112159649513604)) (node (lf 33538930286629) (lf 120955675107340) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976631447) (lf 8191048000041778364428) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244321) (lf 6936768493214165762080) (lf 3244321) (lf 3244321))) (node (node (lf 14429659287) (lf 8322285596) (lf 14429659287) (lf 14429659287)) (node (lf 8389107765) (lf 1022408385213284378) (lf 8389107765) (lf 8389107765)) (node (lf 1876195) (lf 5903633721598635327502) (lf 1876195) (lf 1876195)) (node (lf 3490139) (lf 8560118003799113007142) (lf 3490139) (lf 3490139))) (node (node (lf 87971266216078) (lf 8043744285419708792884) (lf 87971266216078) (lf 87971266216078)) (node (lf 14027399367) (lf 138003474595878) (lf 14027399367) (lf 14027399367)) (node (lf 8389501005) (lf 6493992585651732906004) (lf 8389501005) (lf 8389501005)) (node (lf 102258473926663) (lf 999920077514719312) (lf 102258473926663) (lf 102258473926663)))) (node (node (node (lf 139271) (lf 981886982274367546) (lf 139271) (lf 139271)) (node (lf 12550758539) (lf 981902372954128470) (lf 12550758539) (lf 12550758539)) (node (lf 14698602707) (lf 138003609256030) (lf 14698602707) (lf 14698602707)) (node (lf 1711436586065690684) (lf 6125039693076896153626) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 5435957263) (lf 95663954444316) (lf 5435957263) (lf 5435957263)) (node (lf 6936804533563976614036) (lf 1022431474152505358) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510288969) (lf 7231862344203410636812) (lf 6510288969) (lf 6510288969)) (node (lf 3309873) (lf 7674692299359418548256) (lf 3309873) (lf 3309873))) (node (node (lf 14563877015) (lf 963865983540707374) (lf 14563877015) (lf 14563877015)) (node (lf 1548449) (lf 1130525562596212762) (lf 1548449) (lf 1548449)) (node (lf 1892455) (lf 738668408375377934) (lf 1892455) (lf 1892455)) (node (lf 3539303) (lf 8191201142220318539824) (lf 3539303) (lf 3539303))) (node (node (lf 11208532131) (lf 1035930175722176566) (lf 11208532131) (lf 11208532131)) (node (lf 14698520779) (lf 1044959919931719728) (lf 14698520779) (lf 14698520779)) (node (lf 15638077617) (lf 7674674278363839266836) (lf 15638077617) (lf 15638077617)) (lf 8926511132))) (node (node (node (lf 1253521) (lf 112158508154885) (lf 1253521) (lf 1253521)) (node (lf 61027123601455) (lf 119855223930970) (lf 61027123601455) (lf 61027123601455)) (node (lf 14832672917) (lf 5903624713299868942348) (lf 14832672917) (lf 14832672917)) (node (lf 3211529) (lf 7231916395095520575514) (lf 3211529) (lf 3211529))) (node (node (lf 7674638256168252850316) (lf 117653515976732) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339772813353) (lf 1022424877485293588) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510733439179) (lf 8191147079233580695564) (lf 121510733439179) (lf 121510733439179)) (node (lf 3277119) (lf 8560226086891635212320) (lf 3277119) (lf 3277119))) (node (node (lf 12550627475) (lf 918829987938271278) (lf 12550627475) (lf 12550627475)) (node (lf 13490495683) (lf 1130517866417356832) (lf 13490495683) (lf 13490495683)) (node (lf 57731273498697) (lf 972855590743687182) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473785) (lf 120958627594296) (lf 3473785) (lf 3473785))) (node (node (lf 8412526037914533249156) (lf 125351037239350) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 121509793849485) (lf 1022424880169648188) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056439) (lf 7969930269934786052116) (lf 2056439) (lf 2056439)) (lf 95663954444295)))) (node (node (node (node (lf 1204359) (lf 1035926879268028468) (lf 1204359) (lf 1204359)) (node (lf 3288670247) (lf 963872583295090746) (lf 3288670247) (lf 3288670247)) (node (lf 14966939791) (lf 1022425980218163268) (lf 14966939791) (lf 14966939791)) (node (lf 2023543) (lf 8191075027137100775446) (lf 2023543) (lf 2023543))) (node (node (lf 11476885643) (lf 119855693938778) (lf 11476885643) (lf 11476885643)) (node (lf 3959857203) (lf 1022405085738827788) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215052822) (lf 7969669056758351577100) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3162391) (lf 6493992592248802672672) (lf 3162391) (lf 3162391))) (node (node (lf 10182728842672787832836) (lf 981902372551442460) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1126003273486450842) (lf 1022431474689376278) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1827031) (lf 990900779068473356) (lf 1827031) (lf 1827031)) (node (lf 3342673) (lf 990900780679086116) (lf 3342673) (lf 3342673))) (node (node (lf 10478020865789331144716) (lf 837768490630168628) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1646665) (lf 1044959919126413348) (lf 1646665) (lf 1646665)) (node (lf 2056429) (lf 8559982885914686996500) (lf 2056429) (lf 2056429)) (node (lf 8926511111) (lf 120959567183934) (lf 8926511111) (lf 8926511111)))) (node (node (node (lf 1220741) (lf 126452763508790) (lf 1220741) (lf 1220741)) (node (lf 12416589993) (lf 963882478765523020) (lf 12416589993) (lf 12416589993)) (node (lf 1712333) (lf 1130522267685158992) (lf 1712333) (lf 1712333)) (node (lf 1693418338862825528) (lf 846759197478977558) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 9961448974183116652550) (lf 125353386295396) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93091568025198314593337380) (lf 1044959917515800588) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653068439) (lf 6493974566855176880140) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260709) (lf 8191147090228696973344) (lf 3260709) (lf 3260709))) (node (node (lf 2214797335) (lf 126452159528988) (lf 2214797335) (lf 2214797335)) (node (lf 12685099188) (lf 1130506870898262042) (lf 12685099188) (lf 12685099188)) (node (lf 1876069) (lf 8191029986742780477454) (lf 1876069) (lf 1876069)) (node (lf 3375457) (lf 936839987327385638) (lf 3375457) (lf 3375457))) (node (node (lf 122056529330318) (lf 981883681256456244) (lf 122056529330318) (lf 122056529330318)) (node (lf 14564270277) (lf 1130504673351368752) (lf 14564270277) (lf 14564270277)) (node (lf 1941709) (lf 6494001592850987663380) (lf 1941709) (lf 1941709)) (node (lf 119855827861532) (lf 1044957174105440350) (lf 119855827861532) (lf 119855827861532)))) (node (node (node (lf 598033) (lf 1035930177802911802) (lf 598033) (lf 598033)) (node (lf 4094042125) (lf 981902374967394390) (lf 4094042125) (lf 4094042125)) (node (lf 14698569875) (lf 5682236762817187397644) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902529118) (lf 720660606935629850) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3288604689) (lf 98959670804508) (lf 3288604689) (lf 3288604689)) (node (lf 9002857884217955877012) (lf 124809334865934) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384921) (lf 8191093036038052151308) (lf 14564384921) (lf 14564384921)) (node (lf 3424567) (lf 8560136014899087638560) (lf 3424567) (lf 3424567))) (node (node (lf 14563942553) (lf 1035923578652377134) (lf 14563942553) (lf 14563942553)) (node (lf 1450145) (lf 1022408385615937568) (lf 1450145) (lf 1450145)) (node (lf 108203214755541699262988326) (lf 8191102044336818536462) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3539307) (lf 999895880608235568) (lf 3539307) (lf 3539307))) (node (node (lf 12013854883) (lf 112156629106742) (lf 12013854883) (lf 12013854883)) (node (lf 1663115) (lf 1022424879901212728) (lf 1663115) (lf 1663115)) (node (lf 958547) (lf 846758097967349780) (lf 958547) (lf 958547)) (lf 95666571755566))) (node (node (node (lf 1646745) (lf 112159112544332) (lf 1646745) (lf 1646745)) (node (lf 97318524510375) (lf 1035947769384976474) (lf 97318524510375) (lf 97318524510375)) (node (lf 990910679371776148) (lf 6789068428839538032652) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 3326217) (lf 8560081968405024210970) (lf 3326217) (lf 3326217))) (node (node (lf 3422724115) (lf 126450682740764) (lf 3422724115) (lf 3422724115)) (node (lf 11511025036863824265240) (lf 1022435872601735188) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956933029675210) (lf 990893082486964236) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178821) (lf 6936723459416915230756) (lf 3178821) (lf 3178821))) (node (node (lf 14698373275) (lf 963865984212058158) (lf 14698373275) (lf 14698373275)) (node (lf 125907840344261) (lf 138003474546720) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257893) (lf 990910674807488526) (lf 15638257893) (lf 15638257893)) (node (lf 3391869) (lf 8191291218610912624696) (lf 3391869) (lf 3391869))) (node (node (lf 56628540153895) (lf 1035953265466703926) (lf 56628540153895) (lf 56628540153895)) (node (lf 130306155323533) (lf 1022435875286089788) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056419) (lf 990910675210141716) (lf 2056419) (lf 2056419)) (lf 95666438111278))))) (node (node (node (node (node (lf 548869) (lf 95665967710215) (lf 548869) (lf 548869)) (node (lf 88859811120685952419553286) (lf 7896125300132025040954) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8117504253868195217548) (lf 1044959920737026108) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1728691) (lf 6493947550754970746902) (lf 1728691) (lf 1728691))) (node (node (lf 1812045835) (lf 1026938371845161046) (lf 1812045835) (lf 1812045835)) (node (lf 96768768688270) (lf 126452293746784) (lf 96768768688270) (lf 96768768688270)) (node (lf 1761367) (lf 7969660049559096819724) (lf 1761367) (lf 1761367)) (node (lf 3211535) (lf 7674692296060883664922) (lf 3211535) (lf 3211535))) (node (node (lf 12013707411) (lf 981886979388424220) (lf 12013707411) (lf 12013707411)) (node (lf 34638710399003) (lf 1044959918052671508) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832853197) (lf 7969840193544191967244) (lf 14832853197) (lf 14832853197)) (node (lf 3211591) (lf 990888686051000356) (lf 3211591) (lf 3211591))) (node (node (lf 18143888236557) (lf 981880382721572910) (lf 18143888236557) (lf 18143888236557)) (node (lf 12027664485213765386246) (lf 1022408385884373028) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1049465172316979368) (lf 990874391325884436) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3539325) (lf 120958896029756) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1597579) (lf 98964973010996) (lf 1597579) (lf 1597579)) (node (lf 7046766629) (lf 1026922976333529146) (lf 7046766629) (lf 7046766629)) (node (lf 122059750949006) (lf 1022439174357893188) (lf 122059750949006) (lf 122059750949006)) (node (lf 8523800679) (lf 8191093041535610290198) (lf 8523800679) (lf 8523800679))) (node (node (lf 42333143965709) (lf 8322285573) (lf 42333143965709) (lf 42333143965709)) (node (lf 12148170915) (lf 1022420478901846028) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 6493947545257412608012) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326231) (lf 990882088712699936) (lf 3326231) (lf 3326231))) (node (node (lf 12147957909) (lf 119853210615836) (lf 12147957909) (lf 12147957909)) (node (lf 4094124085) (lf 1022439171270885398) (lf 4094124085) (lf 4094124085)) (node (lf 1585320401457315920) (lf 1044956069225103372) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227993) (lf 990888686185218086) (lf 3227993) (lf 3227993))) (node (node (lf 10805764239) (lf 7527109350565335220276) (lf 10805764239) (lf 10805764239)) (node (lf 5436416069) (lf 137999849865254) (lf 5436416069) (lf 5436416069)) (node (lf 2056395) (lf 720657308400746516) (lf 2056395) (lf 2056395)) (node (lf 98959536390151) (lf 999917870841004094) (lf 98959536390151) (lf 98959536390151)))) (node (node (node (lf 188423) (lf 8926511158) (lf 188423) (lf 188423)) (node (lf 385067) (lf 1026932871938179148) (lf 385067) (lf 385067)) (node (lf 14027432081) (lf 1044959922079203408) (lf 14027432081) (lf 14027432081)) (node (lf 1007707) (lf 8191237156723686408214) (lf 1007707) (lf 1007707))) (node (node (lf 1171595) (lf 8926511228) (lf 1171595) (lf 1171595)) (node (lf 103915996995749) (lf 1022408384407977998) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076770979996205891734) (lf 7969714092754625363980) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3457325) (lf 7674674284960909033504) (lf 3457325) (lf 3457325))) (node (node (lf 5972893717) (lf 7896017207143898185774) (lf 5972893717) (lf 5972893717)) (node (lf 1432179320012849198) (lf 1022431474957811738) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 107598678076773038304280612) (lf 693632412101591054) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391845) (lf 990910676418101286) (lf 3391845) (lf 3391845))) (node (node (lf 1297054836503805968) (lf 1035926878798266420) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 8560262142083443769540) (lf 1130517867491098672) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941737) (lf 6936768486617095995412) (lf 1941737) (lf 1941737)) (lf 125351036682247))) (node (node (node (lf 1253511) (lf 102263642095674) (lf 1253511) (lf 1253511)) (node (lf 11068532865973654683660) (lf 8486529212276024311894) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 14161584277) (lf 6789041407241773760524) (lf 14161584277) (lf 14161584277)) (node (lf 3162371) (lf 8560009910810986151962) (lf 3162371) (lf 3162371))) (node (node (lf 11879456911) (lf 98962489376796) (lf 11879456911) (lf 11879456911)) (node (lf 31339772698647) (lf 1022405086275698708) (lf 31339772698647) (lf 31339772698647)) (node (lf 50033349713947) (lf 990883186882166796) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309881) (lf 999887084515213344) (lf 3309881) (lf 3309881))) (node (node (lf 50031738724379) (lf 837765194645454894) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161600707) (lf 1022420480244023328) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 990888684574605326) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473779) (lf 8191327243009885143088) (lf 3473779) (lf 3473779))) (node (node (lf 6778429477) (lf 1035945568885194806) (lf 6778429477) (lf 6778429477)) (node (lf 44535388872717) (lf 1130522266074546232) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 8191201126827155750932) (lf 679987) (lf 679987)) (lf 918829990421299246)))) (node (node (node (node (lf 548875) (lf 963869285229969460) (lf 548875) (lf 548875)) (node (lf 783718705347707014) (lf 8486421110491804434490) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8707854109071898083468) (lf 138002668585022) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958517) (lf 6125039690877872898070) (lf 958517) (lf 958517))) (node (node (lf 9597722763) (lf 119855693693018) (lf 9597722763) (lf 9597722763)) (node (lf 1369121227842846736) (lf 126452293927014) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 48934106488855) (lf 5682272791614206427148) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326223) (lf 120956614328346) (lf 3326223) (lf 3326223))) (node (node (lf 14161207443) (lf 102262903357468) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665754) (lf 1130500273559961622) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701915) (lf 936825693676224524) (lf 69825498701915) (lf 69825498701915)) (node (lf 3342663) (lf 990893084097576996) (lf 3342663) (lf 3342663))) (node (node (lf 33537051025421) (lf 95665833902126) (lf 33537051025421) (lf 33537051025421)) (node (lf 14430052551) (lf 124805576114212) (lf 14430052551) (lf 14430052551)) (node (lf 909387) (lf 6789095454835348815892) (lf 909387) (lf 909387)) (node (lf 3441023) (lf 990906279847919676) (lf 3441023) (lf 3441023)))) (node (node (node (lf 7158066364012550996100) (lf 117656670355510) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 8486529196882861523002) (lf 11342766245) (lf 11342766245)) (node (lf 1513262256791060552) (lf 1130517868967493702) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7986667575) (lf 8191102048734865047574) (lf 7986667575) (lf 7986667575))) (node (node (lf 112709673787531) (lf 8926511200) (lf 112709673787531) (lf 112709673787531)) (node (lf 837768498751226002) (lf 1022425976460066828) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311441649815) (lf 7674539165976971395084) (lf 119311441649815) (lf 119311441649815)) (node (lf 3490077) (lf 747685503234785312) (lf 3490077) (lf 3490077))) (node (node (lf 10256777027746147745798) (lf 119855223881756) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8389107771) (lf 1022405086678351898) (lf 8389107771) (lf 8389107771)) (node (lf 1859683) (lf 6493920524759159963662) (lf 1859683) (lf 1859683)) (node (lf 3391835) (lf 828753595062485030) (lf 3391835) (lf 3391835))) (node (node (lf 14966546583) (lf 837768495059386420) (lf 14966546583) (lf 14966546583)) (node (lf 7047094345) (lf 1130517866820010022) (lf 7047094345) (lf 7047094345)) (node (lf 8389501029) (lf 990879888884105236) (lf 8389501029) (lf 8389501029)) (node (lf 9060139036) (lf 990910678565584966) (lf 9060139036) (lf 9060139036)))) (node (node (node (lf 1237127) (lf 918836587491065914) (lf 1237127) (lf 1237127)) (node (lf 12550791339) (lf 1026932873683042380) (lf 12550791339) (lf 12550791339)) (node (lf 1794259) (lf 1130525566756962392) (lf 1794259) (lf 1794259)) (node (lf 1711436586065756268) (lf 990910675344359446) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1140973581) (lf 837765192095219740) (lf 1140973581) (lf 1140973581)) (node (lf 101716973625493) (lf 124804099719182) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348809) (lf 6789140486433576091660) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211569) (lf 8560118000500578123808) (lf 3211569) (lf 3211569))) (node (node (lf 10268893333) (lf 810743598894448686) (lf 10268893333) (lf 10268893333)) (node (lf 1548473) (lf 124809334964250) (lf 1548473) (lf 1548473)) (node (lf 9003074085041039229092) (lf 7674566188674247294990) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408231) (lf 846773491130138672) (lf 3408231) (lf 3408231))) (node (node (lf 1319065) (lf 981886979388424246) (lf 1319065) (lf 1319065)) (node (lf 6107521035) (lf 138003474677808) (lf 6107521035) (lf 6107521035)) (node (lf 15906513073) (lf 8191147083631627206676) (lf 15906513073) (lf 15906513073)) (lf 8926494748))) (node (node (node (lf 1253509) (lf 112159246516300) (lf 1253509) (lf 1253509)) (node (lf 34637904994343) (lf 1026940568519573594) (lf 34637904994343) (lf 34637904994343)) (node (lf 16443449541) (lf 7674485122781442850828) (lf 16443449541) (lf 16443449541)) (node (lf 3547567) (lf 990883187821690906) (lf 3547567) (lf 3547567))) (node (node (lf 14026940557) (lf 98964502642716) (lf 14026940557) (lf 14026940557)) (node (lf 93696104703966975552176150) (lf 1022418280415428628) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12765696388194831515674) (lf 7674638245168773726220) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3473723) (lf 8560172043696106668064) (lf 3473723) (lf 3473723))) (node (node (lf 10404369013426366930962) (lf 837765196658720814) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 11953832472922519257092) (lf 1022424878290599968) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1108012517094375590) (lf 990895281644470286) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3408249) (lf 8191201146618365050936) (lf 3408249) (lf 3408249))) (node (node (lf 125906229469349) (lf 1026940568519524406) (lf 125906229469349) (lf 125906229469349)) (node (lf 12249124497688531337228) (lf 1044959920468590648) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2007267) (lf 999880487445446676) (lf 2007267) (lf 2007267)) (lf 981880382318559239)))) (node (node (node (node (lf 1138821) (lf 98964972765236) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 963872581281824826) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027382927) (lf 138003608223806) (lf 14027382927) (lf 14027382927)) (node (lf 2007269) (lf 7674566193072293806102) (lf 2007269) (lf 2007269))) (node (node (lf 10403045515) (lf 119855089664007) (lf 10403045515) (lf 10403045515)) (node (lf 1450129) (lf 1022398488668962828) (lf 1450129) (lf 1450129)) (node (lf 103367511432038939215151174) (lf 6936651388628737638412) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277077) (lf 990910675612794906) (lf 3277077) (lf 3277077))) (node (node (lf 1220629) (lf 1026932871938015260) (lf 1220629) (lf 1220629)) (node (lf 103916399648923) (lf 137998776123414) (lf 103916399648923) (lf 103916399648923)) (node (lf 14967070935) (lf 1044912086343729164) (lf 14967070935) (lf 14967070935)) (node (lf 3211601) (lf 990895283120865316) (lf 3211601) (lf 3211601))) (node (node (lf 33537050976269) (lf 1035923580129165358) (lf 33537050976269) (lf 33537050976269)) (node (lf 127008023044291) (lf 1022435873675477028) (lf 127008023044291) (lf 127008023044291)) (node (lf 614443) (lf 7969687075554907602964) (lf 614443) (lf 614443)) (node (lf 95666437472263) (lf 999920076172542012) (lf 95666437472263) (lf 95666437472263)))) (node (node (node (lf 303109) (lf 125351036895237) (lf 303109) (lf 303109)) (node (lf 11879653541) (lf 102263038115898) (lf 11879653541) (lf 11879653541)) (node (lf 1513262256791027728) (lf 1130525565549002822) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 7852466233) (lf 7969822184643240591382) (lf 7852466233) (lf 7852466233))) (node (node (lf 112159850864772) (lf 1035953267681312868) (lf 112159850864772) (lf 112159850864772)) (node (lf 33538930286613) (lf 124809334849548) (lf 33538930286613) (lf 33538930286613)) (node (lf 118211661586583) (lf 8559982881516640485388) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277089) (lf 7674638256163890004000) (lf 3277089) (lf 3277089))) (node (node (lf 14429642899) (lf 8456503324) (lf 14429642899) (lf 14429642899)) (node (lf 68723570810909) (lf 1022413882771505178) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892579) (lf 6124994650483552600078) (lf 1892579) (lf 1892579)) (node (lf 3539291) (lf 846767993571999782) (lf 3539291) (lf 3539291))) (node (node (lf 999887088542466190) (lf 963869282746941492) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 14564270279) (lf 1022439172344627238) (lf 14564270279) (lf 14564270279)) (node (lf 1024109) (lf 6789140490831622602772) (lf 1024109) (lf 1024109)) (node (lf 102263641554972) (lf 1044956073788506192) (lf 102263641554972) (lf 102263641554972)))) (node (node (node (lf 335877) (lf 102261024309255) (lf 335877) (lf 335877)) (node (lf 837765199679471754) (lf 8412697199984778100822) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14430134467) (lf 127558584336488) (lf 14430134467) (lf 14430134467)) (node (lf 14020088513050675347516) (lf 6493974574551758274586) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214731789) (lf 1035923578652311580) (lf 2214731789) (lf 2214731789)) (node (lf 9002857885867424759972) (lf 1130517865209397262) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288921) (lf 7674584201973245181964) (lf 6510288921) (lf 6510288921)) (node (lf 3424565) (lf 7969840204539308245024) (lf 3424565) (lf 3424565))) (node (node (lf 10805780629) (lf 981880382318624814) (lf 10805780629) (lf 10805780629)) (node (lf 12416589985) (lf 1044959918455324698) (lf 12416589985) (lf 12416589985)) (node (lf 57731273252903) (lf 7305649321597894688782) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359083) (lf 936845484885524528) (lf 3359083) (lf 3359083))) (node (node (lf 11476967587) (lf 102262903357494) (lf 11476967587) (lf 11476967587)) (node (lf 13758980235) (lf 1022420481854636088) (lf 13758980235) (lf 13758980235)) (node (lf 1712305) (lf 7969822183543728963604) (lf 1712305) (lf 1712305)) (lf 9060728860))) (node (node (node (lf 1384593) (lf 112159112527948) (lf 1384593) (lf 1384593)) (node (lf 34637770711055) (lf 8486529214475047567450) (lf 34637770711055) (lf 34637770711055)) (node (lf 16443482261) (lf 6051198665889813790732) (lf 16443482261) (lf 16443482261)) (node (lf 3227913) (lf 7674638252865355120666) (lf 3227913) (lf 3227913))) (node (node (lf 1204243) (lf 119852807667740) (lf 1204243) (lf 1204243)) (node (lf 3825655861) (lf 1022425976996937748) (lf 3825655861) (lf 3825655861)) (node (lf 121510733439131) (lf 6936804511016068513804) (lf 121510733439131) (lf 121510733439131)) (node (lf 3309887) (lf 990910676015448096) (lf 3309887) (lf 3309887))) (node (node (lf 14698111123) (lf 918829989817319470) (lf 14698111123) (lf 14698111123)) (node (lf 13758931139) (lf 1022435873407041568) (lf 13758931139) (lf 13758931139)) (node (lf 7047274537) (lf 120955809021966) (lf 7047274537) (lf 7047274537)) (node (lf 3187075) (lf 999900278654746680) (lf 3187075) (lf 3187075))) (node (node (lf 1026919682161262724) (lf 126450683084854) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 121510062301381) (lf 1022425979681292348) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023651) (lf 990906277163565076) (lf 2023651) (lf 2023651)) (lf 95666572099630)))) (node (node (node (node (lf 1335431) (lf 98964368424965) (lf 1335431) (lf 1335431)) (node (lf 3825541159) (lf 981886979791339578) (lf 3825541159) (lf 3825541159)) (node (lf 14966907023) (lf 1022431477776384068) (lf 14966907023) (lf 14966907023)) (node (lf 1040503) (lf 6789140491931134230550) (lf 1040503) (lf 1040503))) (node (node (lf 13624369291) (lf 119855223881735) (lf 13624369291) (lf 13624369291)) (node (lf 3557187603) (lf 1022407284762116108) (lf 3557187603) (lf 3557187603)) (node (lf 103367511432038389123694614) (lf 990874390789013516) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3211543) (lf 6789140497428692369440) (lf 3211543) (lf 3211543))) (node (node (lf 10182836929063844724740) (lf 117654187327516) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1126003273486385306) (lf 1130517865746268182) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 53332690018385) (lf 990906276626694156) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408215) (lf 990910676283883556) (lf 3408215) (lf 3408215))) (node (node (lf 10478020867438799912972) (lf 963869282075590708) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4899528773) (lf 1022413883576811558) (lf 4899528773) (lf 4899528773)) (node (lf 1941707) (lf 6125039689778361270292) (lf 1941707) (lf 1941707)) (node (lf 95666437472284) (lf 972891874627551294) (lf 95666437472284) (lf 95666437472284)))) (node (node (node (lf 1351813) (lf 8321941509) (lf 1351813) (lf 1351813)) (node (lf 15637815465) (lf 963882478899740748) (lf 15637815465) (lf 15637815465)) (node (lf 14027432081) (lf 124809335406672) (lf 14027432081) (lf 14027432081)) (node (lf 1693418338862694456) (lf 990895282181341206) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1215997189231337478) (lf 126452763689062) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 93091568025196665124454420) (lf 1130485979371716622) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804116066455) (lf 6789122472035066576908) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162407) (lf 8560081971703559094304) (lf 3162407) (lf 3162407))) (node (node (lf 3825410071) (lf 126452293746716) (lf 3825410071) (lf 3825410071)) (node (lf 34638576148527) (lf 124804905025562) (lf 34638576148527) (lf 34638576148527)) (node (lf 59930430971973) (lf 5903651735997144842254) (lf 59930430971973) (lf 59930430971973)) (node (lf 3408225) (lf 972868784883220518) (lf 3408225) (lf 3408225))) (node (node (lf 122056126677134) (lf 981883683135504436) (lf 122056126677134) (lf 122056126677134)) (node (lf 15638012101) (lf 1022420481317765168) (lf 15638012101) (lf 15638012101)) (node (lf 15906676941) (lf 6936723450620822208532) (lf 15906676941) (lf 15906676941)) (lf 8926265372))) (node (node (node (lf 335897) (lf 1035930177937129530) (lf 335897) (lf 335897)) (node (lf 4093943821) (lf 1026938369496318038) (lf 4093943821) (lf 4093943821)) (node (lf 14832836819) (lf 5903597691702104670220) (lf 14832836819) (lf 14832836819)) (node (lf 14093884496544902529086) (lf 7674566195271317061658) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5436088337) (lf 837768490630152220) (lf 5436088337) (lf 5436088337)) (node (lf 9002857885867424645268) (lf 138003474399246) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311374549144) (lf 6494001588452941152268) (lf 119311374549144) (lf 119311374549144)) (node (lf 3522871) (lf 882793492458749984) (lf 3522871) (lf 3522871))) (node (node (lf 14564139161) (lf 95665833558062) (lf 14564139161) (lf 14564139161)) (node (lf 103366442483872) (lf 1022413883174158368) (lf 103366442483872) (lf 103366442483872)) (node (lf 108203214782563297027211302) (lf 6936768483318561112078) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3285391) (lf 7969930285327948841008) (lf 3285391) (lf 3285391))) (node (node (lf 12013887651) (lf 112158508154934) (lf 12013887651) (lf 12013887651)) (node (lf 14698504387) (lf 1022425979412856888) (lf 14698504387) (lf 14698504387)) (node (lf 958515) (lf 7231970434992514236436) (lf 958515) (lf 958515)) (lf 837765192095219717))) (node (node (node (lf 1646761) (lf 981902375437156438) (lf 1646761) (lf 1646761)) (node (lf 97318524477583) (lf 119855224160346) (lf 97318524477583) (lf 97318524477583)) (node (lf 1098999269854691476) (lf 6936642381429482881036) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 3195149) (lf 6936804518712649908250) (lf 3195149) (lf 3195149))) (node (node (lf 5570207763) (lf 8321941532) (lf 5570207763) (lf 5570207763)) (node (lf 12416622761) (lf 124809334915092) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029675162) (lf 8191183108030599725068) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195205) (lf 747687702258040868) (lf 3195205) (lf 3195205))) (node (node (lf 120409073868947) (lf 8412679163596036030510) (lf 120409073868947) (lf 120409073868947)) (node (lf 15369576645) (lf 1022439171941974048) (lf 15369576645) (lf 15369576645)) (node (lf 15638257865) (lf 999920073085534222) (lf 15638257865) (lf 15638257865)) (node (lf 3416479) (lf 990910677626060856) (lf 3416479) (lf 3416479))) (node (node (lf 56628540203047) (lf 125352647884854) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793800333) (lf 1130522266342981692) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056403) (lf 8191327227616722354196) (lf 2056403) (lf 2056403)) (lf 95665833492487))))) (node (node (node (node (node (lf 155655) (lf 95666572345390) (lf 155655) (lf 155655)) (node (lf 96218610196643) (lf 8043699252721969889338) (lf 96218610196643) (lf 96218610196643)) (node (lf 8707800064226900869260) (lf 124807723647038) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224480056518695862450) (lf 693636810148102166) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812062219) (lf 1035945571099918422) (lf 1812062219) (lf 1812062219)) (node (lf 96768768655502) (lf 8456732768) (lf 96768768655502) (lf 96768768655502)) (node (lf 52232775721031) (lf 990873291277369356) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244303) (lf 7969840201240773361690) (lf 3244303) (lf 3244303))) (node (node (lf 14161191059) (lf 102261024309276) (lf 14161191059) (lf 14161191059)) (node (lf 33539064487963) (lf 1022405086409916438) (lf 33539064487963) (lf 33539064487963)) (node (lf 14832845004) (lf 990895281510252556) (lf 14832845004) (lf 14832845004)) (node (lf 3227975) (lf 8191147092427720228900) (lf 3227975) (lf 3227975))) (node (node (lf 33537319477275) (lf 981880384600621102) (lf 33537319477275) (lf 33537319477275)) (node (lf 12027736542807803314182) (lf 1022413883442593828) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 909421) (lf 5903651739295679725588) (lf 909421) (lf 909421)) (node (lf 3359103) (lf 999902477678002236) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1335443) (lf 98964502642695) (lf 1335443) (lf 1335443)) (node (lf 3825606697) (lf 1035930175722487866) (lf 3825606697) (lf 3825606697)) (node (lf 122059348295822) (lf 1130525565414785092) (lf 122059348295822) (lf 122059348295822)) (node (lf 8523800663) (lf 6936723451720333836310) (lf 8523800663) (lf 8523800663))) (node (node (lf 5167521805) (lf 8926494816) (lf 5167521805) (lf 5167521805)) (node (lf 12148170899) (lf 1130506869958737932) (lf 12148170899) (lf 12148170899)) (node (lf 135804653084887) (lf 6789095450437302304780) (lf 135804653084887) (lf 135804653084887)) (node (lf 3162395) (lf 6494001599448057430048) (lf 3162395) (lf 3162395))) (node (node (lf 810731505810817156) (lf 1026940568519524380) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33539064504349) (lf 1130525562327777302) (lf 33539064504349) (lf 33539064504349)) (node (lf 1585320401457315872) (lf 5903624714399380570126) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277145) (lf 8191147093527231856678) (lf 3277145) (lf 3277145))) (node (node (lf 14966595735) (lf 7896044232040197341236) (lf 14966595735) (lf 14966595735)) (node (lf 5973286981) (lf 1022424878693253158) (lf 5973286981) (lf 5973286981)) (node (lf 2056363) (lf 7231844334202947633172) (lf 2056363) (lf 2056363)) (node (lf 98965106622492) (lf 122060555403326) (lf 98965106622492) (lf 98965106622492)))) (node (node (node (lf 319495) (lf 8456159239) (lf 319495) (lf 319495)) (node (lf 483371) (lf 1035940071327137868) (lf 483371) (lf 483371)) (node (lf 1728595) (lf 124809335472216) (lf 1728595) (lf 1728595)) (node (lf 1007675) (lf 8191246163922941165590) (lf 1007675) (lf 1007675))) (node (node (lf 11745222795) (lf 9060728956) (lf 11745222795) (lf 11745222795)) (node (lf 103915996995733) (lf 1022413881966198798) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798002144061472918) (lf 990879888347234316) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3457327) (lf 7969822190140798730272) (lf 3457327) (lf 3457327))) (node (node (lf 3825475609) (lf 8043591159733843034158) (lf 3825475609) (lf 3825475609)) (node (lf 1432213954964701238) (lf 1130517866014703642) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 107598678076771388835266596) (lf 990876589946519566) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424613) (lf 6936804530807277813808) (lf 3424613) (lf 3424613))) (node (node (lf 10625756950164750401552) (lf 98964503232564) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1663051) (lf 1022435874480783408) (lf 1663051) (lf 1663051)) (node (lf 15906709681) (lf 792714902438805524) (lf 15906709681) (lf 15906709681)) (lf 125353386082332))) (node (node (node (lf 1384583) (lf 102263507894330) (lf 1384583) (lf 1384583)) (node (lf 11068532865974057336844) (lf 1026938371106963542) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 14832836805) (lf 6936615359831718608908) (lf 14832836805) (lf 14832836805)) (node (lf 3195139) (lf 990882088310046746) (lf 3195139) (lf 3195139))) (node (node (lf 14026940559) (lf 1026919677798285340) (lf 14026940559) (lf 14026940559)) (node (lf 34638307680279) (lf 1022407285298987028) (lf 34638307680279) (lf 34638307680279)) (node (lf 12765696389844703002698) (lf 6789194529629104635916) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3359035) (lf 1044923081460006944) (lf 3359035) (lf 3359035))) (node (node (lf 50031738707979) (lf 8412553062806469427246) (lf 50031738707979) (lf 50031738707979)) (node (lf 8338874188302428700867) (lf 1130506871300915232) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108013067185963206) (lf 8191147080333092323342) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3539315) (lf 999920075367235632) (lf 3539315) (lf 3539315))) (node (node (lf 88255274414891845003001860) (lf 117656066375734) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12248998395249496195084) (lf 124809335210040) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 111830139851395718072385586) (lf 8560136008302017871892) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 963865983540641797)))) (node (node (node (node (lf 286739) (lf 981883680853491717) (lf 286739) (lf 286739)) (node (lf 8486285992611741450374) (lf 918836586887086138) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14966989003) (lf 138003205521470) (lf 14966989003) (lf 14966989003)) (node (lf 8389566565) (lf 6789122477532624715798) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403029131) (lf 119853210615815) (lf 10403029131) (lf 10403029131)) (node (lf 11879702697) (lf 124805710831654) (lf 11879702697) (lf 11879702697)) (node (lf 52232641470535) (lf 5903633720499123699724) (lf 52232641470535) (lf 52232641470535)) (node (lf 3178773) (lf 990899680496353306) (lf 3178773) (lf 3178773))) (node (node (lf 12013756563) (lf 102263037575196) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550600218) (lf 1022418280549646358) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825498701911) (lf 972854491232059404) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375437) (lf 846766894060372004) (lf 3375437) (lf 3375437))) (node (node (lf 18143888187405) (lf 95665968119854) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023060679) (lf 1022424878559035428) (lf 127008023060679) (lf 127008023060679)) (node (lf 909355) (lf 6936669407425293664276) (lf 909355) (lf 909355)) (node (lf 3473791) (lf 8191291220809935880252) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1089541) (lf 119855693643830) (lf 1089541) (lf 1089541)) (node (lf 11879653543) (lf 1026922978078392378) (lf 11879653543) (lf 11879653543)) (node (lf 12396644407632368042000) (lf 1022435875957178438) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16577781975) (lf 8191147084731138834454) (lf 16577781975) (lf 16577781975))) (node (node (lf 79174300680324) (lf 8456503303) (lf 79174300680324) (lf 79174300680324)) (node (lf 1482805) (lf 1022431474018287628) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 7969687071156861091852) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178785) (lf 990883188224344096) (lf 3178785) (lf 3178785))) (node (node (lf 84023517546404981246148614) (lf 125351037239324) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 68723570860061) (lf 1130491477735243802) (lf 68723570860061) (lf 68723570860061)) (node (lf 827491) (lf 666610814337318926) (lf 827491) (lf 827491)) (node (lf 3440987) (lf 7674674288259443916838) (lf 3440987) (lf 3440987))) (node (node (lf 14966546575) (lf 837768495193604148) (lf 14966546575) (lf 14966546575)) (node (lf 7047159881) (lf 1022435873809694758) (lf 7047159881) (lf 7047159881)) (node (lf 7315693645) (lf 8191075026037589147668) (lf 7315693645) (lf 7315693645)) (node (lf 102258473926661) (lf 999920076843630662) (lf 102258473926661) (lf 102258473926661)))) (node (node (node (lf 1368199) (lf 918836583665713159) (lf 1368199) (lf 1368199)) (node (lf 11745452171) (lf 1035940072803582028) (lf 11745452171) (lf 11745452171)) (node (lf 1728707) (lf 1044959922616074328) (lf 1728707) (lf 1728707)) (node (lf 14020088513050675347516) (lf 999920073622405142) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214731791) (lf 963865983540641820) (lf 2214731791) (lf 2214731791)) (node (lf 134702591025317) (lf 1022424877082640398) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288983) (lf 6936714439023520940044) (lf 6510288983) (lf 6510288983)) (node (lf 3244337) (lf 846764695037116448) (lf 3244337) (lf 3244337))) (node (node (lf 10805780631) (lf 837765192095285294) (lf 10805780631) (lf 10805780631)) (node (lf 12685025441) (lf 138003474497562) (lf 12685025441) (lf 12685025441)) (node (lf 9003056068993060733092) (lf 990879888481452046) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424615) (lf 7969840213335401267248) (lf 3424615) (lf 3424615))) (node (node (lf 1319057) (lf 102261024309302) (lf 1319057) (lf 1319057)) (node (lf 1679563) (lf 1022439173015715888) (lf 1679563) (lf 1679563)) (node (lf 1908945) (lf 6936804515414115024916) (lf 1908945) (lf 1908945)) (lf 8321728519))) (node (node (node (lf 1384581) (lf 1026932874152804428) (lf 1384581) (lf 1384581)) (node (lf 26941189316623) (lf 1035947767908532314) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564237461) (lf 990869992742436876) (lf 14564237461) (lf 14564237461)) (node (lf 3383707) (lf 6789194537325686030362) (lf 3383707) (lf 3383707))) (node (node (lf 11879587985) (lf 102258474139676) (lf 11879587985) (lf 11879587985)) (node (lf 93696104730988573316399126) (lf 1022420479438716948) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825607806998102042) (lf 7969786150348663422988) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3506491) (lf 8560181050895361425440) (lf 3506491) (lf 3506491))) (node (node (lf 10404369013426366930954) (lf 7896125293534955274286) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 11953940559313576148996) (lf 1022425977802244128) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 8191201123528620867598) (lf 1908841) (lf 1908841)) (node (lf 3424633) (lf 936849882932035640) (lf 3424633) (lf 3424633))) (node (node (lf 810740302977712260) (lf 119855089664054) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 114912724082829) (lf 124807186726972) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007251) (lf 7674728321559367811092) (lf 2007251) (lf 2007251)) (lf 981880385338818606)))) (node (node (node (node (lf 1204357) (lf 98962489376775) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 8486466146488078221370) (lf 1384489) (lf 1384489)) (node (lf 14966988943) (lf 127558583386174) (lf 14966988943) (lf 14966988943)) (node (lf 16443547829) (lf 7969714098252183502870) (lf 16443547829) (lf 16443547829))) (node (node (lf 11476787339) (lf 119855828140122) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 1022399588180606988) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 675616914080448524) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293461) (lf 999920073890840602) (lf 3293461) (lf 3293461))) (node (node (lf 29139004497941) (lf 112158508154908) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916399583387) (lf 1022424877619511318) (lf 103916399583387) (lf 103916399583387)) (node (lf 14967070935) (lf 7969876222341210996748) (lf 14967070935) (lf 14967070935)) (node (lf 3244369) (lf 8191201135623248773156) (lf 3244369) (lf 3244369))) (node (node (lf 10478020867438799962132) (lf 1035923580263383086) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 15503909063) (lf 124809335046180) (lf 15503909063) (lf 15503909063)) (node (lf 109412288176133264657432618) (lf 990876590349172756) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 125353386082309) (lf 1044956072446328892) (lf 125353386082309) (lf 125353386082309)))) (node (node (node (lf 565253) (lf 125353251864630) (lf 565253) (lf 565253)) (node (lf 12416524453) (lf 8043744298613848326220) (lf 12416524453) (lf 12416524453)) (node (lf 12396644407632368042000) (lf 1044959921408114758) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7047159865) (lf 990893083158052886) (lf 7047159865) (lf 7047159865))) (node (node (lf 1171471) (lf 125353252061284) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 138003474382860) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068487) (lf 6051252709085342334988) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326241) (lf 7969786161343779700768) (lf 3326241) (lf 3326241))) (node (node (lf 963853893275631750) (lf 125352647884828) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389107741) (lf 1022418280818081818) (lf 8389107741) (lf 8389107741)) (node (lf 1859779) (lf 7305586271203111387150) (lf 1859779) (lf 1859779)) (node (lf 3277151) (lf 990895283255083046) (lf 3277151) (lf 3277151))) (node (node (lf 122056529363094) (lf 963869284625989684) (lf 122056529363094) (lf 122056529363094)) (node (lf 15638012103) (lf 1044959919260631078) (lf 15638012103) (lf 15638012103)) (node (lf 893005) (lf 738671706910261268) (lf 893005) (lf 893005)) (node (lf 112159246352412) (lf 999920078051590232) (lf 112159246352412) (lf 112159246352412)))) (node (node (node (lf 204817) (lf 102263641866298) (lf 204817) (lf 204817)) (node (lf 4094042149) (lf 8486484176279750525014) (lf 4094042149) (lf 4094042149)) (node (lf 14430134419) (lf 1044959923018727518) (lf 14430134419) (lf 14430134419)) (node (lf 69826975096895) (lf 6789122479731647971354) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 3288473613) (lf 95665833492508) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759956) (lf 1022435872199081998) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691792317210438467608) (lf 7969732107153134878732) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3473717) (lf 990895282852429856) (lf 3473717) (lf 3473717))) (node (node (lf 12416393365) (lf 95663954509870) (lf 12416393365) (lf 12416393365)) (node (lf 1515697) (lf 1022407286104293408) (lf 1515697) (lf 1515697)) (node (lf 108203214782563847118798918) (lf 6936723447322287325198) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391851) (lf 972874282441359408) (lf 3391851) (lf 3391851))) (node (node (lf 12013838499) (lf 102263037575222) (lf 12013838499) (lf 12013838499)) (node (lf 1663171) (lf 1130506872911527992) (lf 1663171) (lf 1663171)) (node (lf 129757943038128) (lf 990893083023835156) (lf 129757943038128) (lf 129757943038128)) (lf 810743599364210734))) (node (node (node (lf 1646737) (lf 112158508154887) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122169894) (lf 1026940570130219098) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16443285653) (lf 6124985642184786214924) (lf 16443285653) (lf 16443285653)) (node (lf 3260681) (lf 7969786158045244817434) (lf 3260681) (lf 3260681))) (node (node (lf 1543675923) (lf 6442893340) (lf 1543675923) (lf 1543675923)) (node (lf 3825639465) (lf 1022431474555158548) (lf 3825639465) (lf 3825639465)) (node (lf 121510733373595) (lf 828739301411323916) (lf 121510733373595) (lf 121510733373595)) (node (lf 3350935) (lf 999920074293493792) (lf 3350935) (lf 3350935))) (node (node (lf 12550627467) (lf 918829989951537198) (lf 12550627467) (lf 12550627467)) (node (lf 15369543875) (lf 1130522264463933472) (lf 15369543875) (lf 15369543875)) (node (lf 7047258185) (lf 999877188910563342) (lf 7047258185) (lf 7047258185)) (node (lf 3219847) (lf 7969930289725995352120) (lf 3219847) (lf 3219847))) (node (node (lf 1026919682362613892) (lf 8322285622) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 114912724033677) (lf 1022431477239513148) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 8191291198819703324692) (lf 2023635) (lf 2023635)) (lf 1026916381478387758)))) (node (node (node (node (lf 1597575) (lf 98964972994612) (lf 1597575) (lf 1597575)) (node (lf 7046766631) (lf 8486484160886587736122) (lf 7046766631) (lf 7046766631)) (node (lf 122059750981830) (lf 1130517868833275972) (lf 122059750981830) (lf 122059750981830)) (node (lf 974951) (lf 6936714444521079078934) (lf 974951) (lf 974951))) (node (node (lf 7453250302387237781643) (lf 125351037239301) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959873587) (lf 1022408384273760268) (lf 3959873587) (lf 3959873587)) (node (lf 122610110882003) (lf 8191029985643268849676) (lf 122610110882003) (lf 122610110882003)) (node (lf 3227927) (lf 6936714450018637217824) (lf 3227927) (lf 3227927))) (node (node (lf 10182836931263069331460) (lf 1026938369496236060) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9224218816401005428890) (lf 1022435872735952918) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690018337) (lf 990910674673270796) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424599) (lf 6789194543922755797030) (lf 3424599) (lf 3424599))) (node (node (lf 10805797015) (lf 98962489393204) (lf 10805797015) (lf 10805797015)) (node (lf 5436416071) (lf 1022418281623388198) (lf 5436416071) (lf 5436416071)) (node (lf 1941675) (lf 6493974571253223391252) (lf 1941675) (lf 1941675)) (node (lf 95666571690012) (lf 120960238354494) (lf 95666571690012) (lf 95666571690012)))) (node (node (node (lf 1613957) (lf 8926494774) (lf 1613957) (lf 1613957)) (node (lf 15637881001) (lf 981896875395989580) (lf 15637881001) (lf 15637881001)) (node (lf 1712329) (lf 138003474939984) (lf 1712329) (lf 1712329)) (node (lf 1693418338057388088) (lf 936831191234363414) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 11745239183) (lf 126452897906790) (lf 11745239183) (lf 11745239183)) (node (lf 103916265447603) (lf 1022405085873045518) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076798002144061571270) (lf 6936696424625011425292) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227943) (lf 6936804522011184791584) (lf 3227943) (lf 3227943))) (node (node (lf 5972893719) (lf 8456732700) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705591) (lf 137999044558874) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139018789) (lf 6125012664882062114830) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490145) (lf 120957419634726) (lf 3490145) (lf 3490145))) (node (node (lf 1318945) (lf 981883683269722164) (lf 1318945) (lf 1318945)) (node (lf 14564335817) (lf 1022424879364341808) (lf 14564335817) (lf 14564335817)) (node (lf 8523735143) (lf 747678906165018644) (lf 8523735143) (lf 8523735143)) (lf 6442680327))) (node (node (node (lf 598057) (lf 102262903357445) (lf 598057) (lf 598057)) (node (lf 11068316686594471133196) (lf 1035945568885276758) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 14564352197) (lf 6051171644292049518604) (lf 14564352197) (lf 14564352197)) (node (lf 14093884496544902398014) (lf 7969714100451206758426) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5436219409) (lf 918833285130780700) (lf 5436219409) (lf 5436219409)) (node (lf 31339772796951) (lf 1044959917650018318) (lf 31339772796951) (lf 31339772796951)) (node (lf 1794139) (lf 6789149493632830849036) (lf 1794139) (lf 1794139)) (node (lf 3178809) (lf 936836688792502304) (lf 3178809) (lf 3178809))) (node (node (lf 7969822190145161576596) (lf 95665967775790) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4765294659) (lf 1130500274231050272) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288199) (lf 792711603903922190) (lf 135805324288199) (lf 135805324288199)) (node (lf 3482023) (lf 990906279042613296) (lf 3482023) (lf 3482023))) (node (node (lf 8338730055520019054755) (lf 112158642372662) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698504331) (lf 1022431476971077688) (lf 14698504331) (lf 14698504331)) (node (lf 974931) (lf 7674692292762348781588) (lf 974931) (lf 974931)) (lf 837765197128482862))) (node (node (node (lf 7379454317793767374980) (lf 117656670437462) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 96218744414351) (lf 125352647884896) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098997070428668052) (lf 666609714825691148) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 3244301) (lf 828746997992718362) (lf 3244301) (lf 3244301))) (node (node (lf 1812127763) (lf 8456159260) (lf 1812127763) (lf 1812127763)) (node (lf 12416622745) (lf 138003474448404) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029609626) (lf 846753699920838668) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260741) (lf 6789194542823244169252) (lf 3260741) (lf 3260741))) (node (node (lf 120409073868939) (lf 8486466139891008454702) (lf 120409073868939) (lf 120409073868939)) (node (lf 15369609413) (lf 1130525562998865952) (lf 15369609413) (lf 15369609413)) (node (lf 15638257833) (lf 5903633724897170210836) (lf 15638257833) (lf 15638257833)) (node (lf 3441021) (lf 8191327247407931654200) (lf 3441021) (lf 3441021))) (node (node (lf 88858040197222780681601030) (lf 125352782102582) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130305886822541) (lf 124809335242812) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056371) (lf 999920073488187412) (lf 2056371) (lf 2056371)) (lf 95666572329006))))) (node (node (node (node (node (lf 155659) (lf 98964972421172) (lf 155659) (lf 155659)) (node (lf 127005338443943) (lf 918836585008037946) (lf 127005338443943) (lf 127005338443943)) (node (lf 8707854109071898132620) (lf 124807857881150) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1024117) (lf 990876590483390486) (lf 1024117) (lf 1024117))) (node (node (lf 2885902347) (lf 117656804884566) (lf 2885902347) (lf 2885902347)) (node (lf 96218677297294) (lf 1035953267077333092) (lf 96218677297294) (lf 96218677297294)) (node (lf 65427317923927) (lf 8191020978444014092300) (lf 65427317923927) (lf 65427317923927)) (node (lf 3260687) (lf 990895282449776666) (lf 3260687) (lf 3260687))) (node (node (lf 10403111059) (lf 1026922976333217820) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115739) (lf 1022408384944848918) (lf 34638576115739) (lf 34638576115739)) (node (lf 1826911) (lf 8191201122429109239820) (lf 1826911) (lf 1826911)) (node (lf 3260743) (lf 6936804524210208047140) (lf 3260743) (lf 3260743))) (node (node (lf 15944730714125) (lf 981880384734838830) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821732469624815622) (lf 1022418281489170468) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893003) (lf 6125012668180596998164) (lf 893003) (lf 893003)) (node (lf 3383707) (lf 990900782289698876) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 102263507337270) (lf 1597587) (lf 1597587)) (node (lf 7046832169) (lf 102262903668794) (lf 7046832169) (lf 7046832169)) (node (lf 1712209) (lf 1044959921273897028) (lf 1712209) (lf 1712209)) (node (lf 8523800631) (lf 7674593214670058078230) (lf 8523800631) (lf 8523800631))) (node (node (lf 5167620109) (lf 8322285575) (lf 5167620109) (lf 5167620109)) (node (lf 12550824099) (lf 124803965501452) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 6936669403027247153164) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195163) (lf 6789149504627947126816) (lf 3195163) (lf 3195163))) (node (node (lf 1237015) (lf 1035947767908483100) (lf 1237015) (lf 1237015)) (node (lf 68723570860085) (lf 1044959918186889238) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585320401457250336) (lf 6051198666989325418510) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3342681) (lf 8560081975002093977638) (lf 3342681) (lf 3342681))) (node (node (lf 14966595727) (lf 8043618184630142189620) (lf 14966595727) (lf 14966595727)) (node (lf 7047028805) (lf 1022425978204897318) (lf 7047028805) (lf 7047028805)) (node (lf 1663147) (lf 7674566191972782178324) (lf 1663147) (lf 1663147)) (node (lf 3624108037) (lf 127558113624126) (lf 3624108037) (lf 3624108037)))) (node (node (node (lf 581639) (lf 9060728886) (lf 581639) (lf 581639)) (node (lf 3959808043) (lf 112158508318796) (lf 3959808043) (lf 3959808043)) (node (lf 6107619411) (lf 138003475005528) (lf 6107619411) (lf 6107619411)) (node (lf 2056411) (lf 990906277297782806) (lf 2056411) (lf 2056411))) (node (node (lf 1433743) (lf 810743593928343580) (lf 1433743) (lf 1433743)) (node (lf 99517816152213) (lf 1022418280012775438) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798001593970114710) (lf 8191075021639542636556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3522863) (lf 990893083829141536) (lf 3522863) (lf 3522863))) (node (node (lf 5972959257) (lf 810743596881182766) (lf 5972959257) (lf 5972959257)) (node (lf 12685090993) (lf 1022435873004388378) (lf 12685090993) (lf 12685090993)) (node (lf 128108474179749) (lf 6125039686479826386958) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457381) (lf 990893084902883376) (lf 3457381) (lf 3457381))) (node (node (lf 1297089471455625232) (lf 918836583665713206) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 6107537483) (lf 1130522265537675312) (lf 6107537483) (lf 6107537483)) (node (lf 1941713) (lf 7674638249566820237332) (lf 1941713) (lf 1941713)) (lf 126452897726492))) (node (node (node (lf 1646727) (lf 981896877879017548) (lf 1646727) (lf 1646727)) (node (lf 1433647) (lf 1026938371241181270) (lf 1433647) (lf 1433647)) (node (lf 16443482329) (lf 639588117061419020) (lf 16443482329) (lf 16443482329)) (node (lf 3416479) (lf 6494001596149522546714) (lf 3416479) (lf 3416479))) (node (node (lf 10805715085) (lf 1035926877187244060) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 1022408384810631188) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844703002650) (lf 6936768482219049484300) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3391803) (lf 7674728328156437577760) (lf 3391803) (lf 3391803))) (node (node (lf 10404224881745549475850) (lf 8486340039101441851438) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1613893) (lf 124805307678752) (lf 1613893) (lf 1613893)) (node (lf 1108013067185963174) (lf 990893082621181966) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3252619) (lf 846777889176649784) (lf 3252619) (lf 3252619))) (node (node (lf 99517145063587) (lf 117656200593462) (lf 99517145063587) (lf 99517145063587)) (node (lf 12249124497688531386380) (lf 138003474743352) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2023669) (lf 936830091722735636) (lf 2023669) (lf 2023669)) (lf 963865983540641799)))) (node (node (node (node (lf 548883) (lf 981883683739484212) (lf 548883) (lf 548883)) (node (lf 1035920284480454790) (lf 918836587021303866) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027415695) (lf 15235514430) (lf 14027415695) (lf 14027415695)) (node (lf 8389566517) (lf 720658407912374294) (lf 8389566517) (lf 8389566517))) (node (node (lf 11476770955) (lf 1035947769988956250) (lf 11476770955) (lf 11476770955)) (node (lf 1450159) (lf 127558583541864) (lf 1450159) (lf 1450159)) (node (lf 47834326425623) (lf 6124994649384040972300) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195157) (lf 990900780007997466) (lf 3195157) (lf 3195157))) (node (node (lf 14161240211) (lf 963882476215304220) (lf 14161240211) (lf 14161240211)) (node (lf 94905178115550791936065562) (lf 1022420479572934678) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825364451415) (lf 120955674804236) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457357) (lf 7674692301558441803812) (lf 3457357) (lf 3457357))) (node (node (lf 33537319477269) (lf 1026916380874407982) (lf 33537319477269) (lf 33537319477269)) (node (lf 14430036163) (lf 1022425978070679588) (lf 14430036163) (lf 14430036163)) (node (lf 811083) (lf 693635710636474388) (lf 811083) (lf 811083)) (node (lf 3506559) (lf 990910677894496316) (lf 3506559) (lf 3506559)))) (node (node (node (lf 106501) (lf 8926265398) (lf 106501) (lf 106501)) (node (lf 12416524455) (lf 1035930177198932026) (lf 12416524455) (lf 12416524455)) (node (lf 1513254010118275088) (lf 124809335324742) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16577773782) (lf 6936804516513626652694) (lf 16577773782) (lf 16577773782))) (node (node (lf 918813498284261508) (lf 9060728928) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339638579221) (lf 1022435872064864268) (lf 31339638579221) (lf 31339638579221)) (node (lf 122609976631495) (lf 990876589812301836) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211553) (lf 6789194540624220913696) (lf 3211553) (lf 3211553))) (node (node (lf 10256777044238889312262) (lf 126450683084828) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4094074909) (lf 1022407285701640218) (lf 4094074909) (lf 4094074909)) (node (lf 843875) (lf 990873291411587086) (lf 843875) (lf 843875)) (node (lf 3473755) (lf 990893084231794726) (lf 3473755) (lf 3473755))) (node (node (lf 14966513807) (lf 918833288486420532) (lf 14966513807) (lf 14966513807)) (node (lf 13490512069) (lf 124809335062566) (lf 13490512069) (lf 13490512069)) (node (lf 893029) (lf 8560009907512451268628) (lf 893029) (lf 893029)) (node (lf 102263507337244) (lf 990910679236673616) (lf 102263507337244) (lf 102263507337244)))) (node (node (node (lf 1630343) (lf 963872583764852794) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 112158642765900) (lf 12550758563) (lf 12550758563)) (node (lf 1728659) (lf 124809469722718) (lf 1728659) (lf 1728659)) (node (lf 1711436586065756220) (lf 8560289131788860375062) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 3288473615) (lf 981880382318559260) (lf 3288473615) (lf 3288473615)) (node (lf 103915996881045) (lf 1022425976594284558) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973401673) (lf 738667308863750156) (lf 5973401673) (lf 5973401673)) (node (lf 3260721) (lf 7231970441589584003104) (lf 3260721) (lf 3260721))) (node (node (lf 12416393367) (lf 918829986595913774) (lf 12416393367) (lf 12416393367)) (node (lf 1548465) (lf 1022439171539320858) (lf 1548465) (lf 1548465)) (node (lf 9003074083391570215076) (lf 6936714440123032567822) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457383) (lf 990895283926171696) (lf 3457383) (lf 3457383))) (node (node (lf 2617548835) (lf 1026922976333217846) (lf 2617548835) (lf 2617548835)) (node (lf 13758980291) (lf 1130525564072607792) (lf 13758980291) (lf 13758980291)) (node (lf 1908913) (lf 828743699457835028) (lf 1908913) (lf 1908913)) (lf 9060712476))) (node (node (node (lf 1646725) (lf 1026932871938015239) (lf 1646725) (lf 1646725)) (node (lf 34637904994319) (lf 119855089713242) (lf 34637904994319) (lf 34637904994319)) (node (lf 16443449493) (lf 5682263784414951669772) (lf 16443449493) (lf 16443449493)) (node (lf 3178761) (lf 792718200973688858) (lf 3178761) (lf 3178761))) (node (node (lf 14027071633) (lf 112155286749212) (lf 14027071633) (lf 14027071633)) (node (lf 1515577) (lf 137998641905684) (lf 1515577) (lf 1515577)) (node (lf 122610379350171) (lf 990888684440387596) (lf 122610379350171) (lf 122610379350171)) (node (lf 3522875) (lf 990906277968871456) (lf 3522875) (lf 3522875))) (node (node (lf 10404369013426299748362) (lf 8043699246124900122670) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 11953940561512800755716) (lf 1022431475360464928) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7047274597) (lf 936826793187852302) (lf 7047274597) (lf 7047274597)) (node (lf 3449251) (lf 972878680487870520) (lf 3449251) (lf 3449251))) (node (node (lf 1026913085091496068) (lf 119855223881782) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 112713566560397) (lf 138001326260284) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007219) (lf 8191237155624174780436) (lf 2007219) (lf 2007219)) (lf 95666437881902)))) (node (node (node (node (lf 1138823) (lf 1026919680013271092) (lf 1138823) (lf 1138823)) (node (lf 2751782949) (lf 963872583160873018) (lf 2751782949) (lf 2751782949)) (node (lf 13624729743) (lf 138004279394366) (lf 13624729743) (lf 13624729743)) (node (lf 2007221) (lf 990879889018322966) (lf 2007221) (lf 2007221))) (node (node (lf 13624270987) (lf 119855223881733) (lf 13624270987) (lf 13624270987)) (node (lf 3691421747) (lf 1022401787203895308) (lf 3691421747) (lf 3691421747)) (node (lf 103367511405016791359471638) (lf 7674521151578461880332) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326229) (lf 1044956070164627482) (lf 3326229) (lf 3326229))) (node (node (lf 83417800140907063963435012) (lf 112158642372636) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1126003273486450858) (lf 1022425977131155478) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1827035) (lf 8191237151226128269324) (lf 1827035) (lf 1827035)) (node (lf 3260753) (lf 999889283538468900) (lf 3260753) (lf 3260753))) (node (node (lf 10478020867438799962124) (lf 95665968349230) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8486466154191170060422) (lf 1022439172210409508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941731) (lf 8191048004439824875540) (lf 1941731) (lf 1941731)) (node (lf 126452897726469) (lf 120959432949822) (lf 126452897726469) (lf 126452897726469)))) (node (node (node (lf 1155205) (lf 125351036895239) (lf 1155205) (lf 1155205)) (node (lf 15637749925) (lf 963882476886474828) (lf 15637749925) (lf 15637749925)) (node (lf 14027432137) (lf 1022435876628267088) (lf 14027432137) (lf 14027432137)) (node (lf 1693418338862825560) (lf 8191183113528157863958) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1215980696489771014) (lf 125353252077668) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 33538661720085) (lf 1022439170599796748) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976533143) (lf 6125039685380314759180) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195173) (lf 990888685782564896) (lf 3195173) (lf 3195173))) (node (node (lf 1677910037) (lf 125352782102556) (lf 1677910037) (lf 1677910037)) (node (lf 12685107381) (lf 1022420479841370138) (lf 12685107381) (lf 12685107381)) (node (lf 1859747) (lf 990874390923231246) (lf 1859747) (lf 1859747)) (node (lf 3318163) (lf 8191201136722760400934) (lf 3318163) (lf 3318163))) (node (node (lf 122056529363086) (lf 963869284760207412) (lf 122056529363086) (lf 122056529363086)) (node (lf 14027399365) (lf 1022418282294476848) (lf 14027399365) (lf 14027399365)) (node (lf 1941733) (lf 990882087907393556) (lf 1941733) (lf 1941733)) (node (lf 117656804573212) (lf 1044956074325377112) (lf 117656804573212) (lf 117656804573212)))) (node (node (node (lf 335889) (lf 1026922978548154426) (lf 335889) (lf 335889)) (node (lf 3288637453) (lf 981902374833176662) (lf 3288637453) (lf 3288637453)) (node (lf 14698569923) (lf 5534662810227242549260) (lf 14698569923) (lf 14698569923)) (node (lf 69826438225983) (lf 6936696432321592819738) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5435957261) (lf 95665967710236) (lf 5435957261) (lf 5435957261)) (node (lf 9002839869819446395028) (lf 1130522263255973902) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384969) (lf 990882087370522636) (lf 14564384969) (lf 14564384969)) (node (lf 3408183) (lf 8191201133424225517600) (lf 3408183) (lf 3408183))) (node (node (lf 14563877013) (lf 1026916379263418414) (lf 14563877013) (lf 14563877013)) (node (lf 1515681) (lf 1130493677161185312) (lf 1515681) (lf 1515681)) (node (lf 108203214782563847118798886) (lf 990883187016384526) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457387) (lf 120958090723376) (lf 3457387) (lf 3457387))) (node (node (lf 11476983971) (lf 963882476215304246) (lf 11476983971) (lf 11476983971)) (node (lf 1794251) (lf 138001057824824) (lf 1794251) (lf 1794251)) (node (lf 974965) (lf 8191183112428646236180) (lf 974965) (lf 974965)) (lf 95666437537838))) (node (node (node (lf 1384601) (lf 112159246745676) (lf 1384601) (lf 1384601)) (node (lf 91277957943849737030778894) (lf 1026940570264436826) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1098999269854691524) (lf 6493920523659648335884) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 3293449) (lf 990888685379911706) (lf 3293449) (lf 3293449))) (node (node (lf 1812111379) (lf 125351036895260) (lf 1812111379) (lf 1812111379)) (node (lf 3825639449) (lf 1130517865612050452) (lf 3825639449) (lf 3825639449)) (node (lf 122610245001371) (lf 7674674273965792755724) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 1044956070567280672) (lf 3547567) (lf 3547567))) (node (node (lf 14698111115) (lf 8043744282121173909550) (lf 14698111115) (lf 14698111115)) (node (lf 13758963909) (lf 124809335013408) (lf 13758963909) (lf 13758963909)) (node (lf 7047258153) (lf 990906276760911886) (lf 7047258153) (lf 7047258153)) (node (lf 3375485) (lf 990906279579484216) (lf 3375485) (lf 3375485))) (node (node (lf 1368103) (lf 8456503350) (lf 1368103) (lf 1368103)) (node (lf 121510062301325) (lf 1130517868296405052) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023603) (lf 8560226080294565445652) (lf 2023603) (lf 2023603)) (lf 95665833492485)))) (node (node (node (node (lf 1204363) (lf 98964368424967) (lf 1204363) (lf 1204363)) (node (lf 3288670245) (lf 981886981670387770) (lf 3288670245) (lf 3288670245)) (node (lf 114362766901390) (lf 1022435875822960708) (lf 114362766901390) (lf 114362766901390)) (node (lf 974935) (lf 7969732112650693017622) (lf 974935) (lf 974935))) (node (node (lf 1155085) (lf 125353251864672) (lf 1155085) (lf 1155085)) (node (lf 3959840787) (lf 1022413881831981068) (lf 3959840787) (lf 3959840787)) (node (lf 119311441748167) (lf 5903651734897633214476) (lf 119311441748167) (lf 119311441748167)) (node (lf 3277079) (lf 738678303980027936) (lf 3277079) (lf 3277079))) (node (node (lf 10268876947) (lf 117656066375708) (lf 10268876947) (lf 10268876947)) (node (lf 1126002723126591642) (lf 124809334931478) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332689952801) (lf 8191327223218675843084) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490135) (lf 6936768496512700645414) (lf 3490135) (lf 3490135))) (node (node (lf 10805797007) (lf 98964368441396) (lf 10805797007) (lf 10805797007)) (node (lf 5973286983) (lf 1022420480646676518) (lf 5973286983) (lf 5973286983)) (node (lf 1859787) (lf 6789122476433113088020) (lf 1859787) (lf 1859787)) (node (lf 98959536390149) (lf 999913472794427454) (lf 98959536390149) (lf 98959536390149)))) (node (node (node (lf 1105927) (lf 9060712502) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034123428) (lf 981896877275037772) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1712273) (lf 1022439175163199568) (lf 1712273) (lf 1712273)) (node (lf 1024123) (lf 972859988790198294) (lf 1024123) (lf 1024123))) (node (node (lf 1187983) (lf 126452763705446) (lf 1187983) (lf 1187983)) (node (lf 101716973740197) (lf 1130491476929937422) (lf 101716973740197) (lf 101716973740197)) (node (lf 8191327264458147414166) (lf 720652910354235404) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3309863) (lf 828750296527601696) (lf 3309863) (lf 3309863))) (node (node (lf 2214797333) (lf 810743594062610478) (lf 2214797333) (lf 2214797333)) (node (lf 69823216705583) (lf 1022424877887946778) (lf 69823216705583) (lf 69823216705583)) (node (lf 64328208785445) (lf 6493947546356924235790) (lf 64328208785445) (lf 64328208785445)) (node (lf 3514795) (lf 999890383050096678) (lf 3514795) (lf 3514795))) (node (node (lf 53328528777241) (lf 98964368785460) (lf 53328528777241) (lf 53328528777241)) (node (lf 15638077641) (lf 1022425978875985968) (lf 15638077641) (lf 15638077641)) (node (lf 7449927727) (lf 990883187419037716) (lf 7449927727) (lf 7449927727)) (lf 9060483100))) (node (node (node (lf 79791760605869320014184452) (lf 102263507877946) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11068532865974057386020) (lf 117656066457686) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 14564352149) (lf 6124958620587021942796) (lf 14564352149) (lf 14564352149)) (node (lf 14093884496544365527102) (lf 990879889286758426) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 9731956877) (lf 963869282075574300) (lf 9731956877) (lf 9731956877)) (node (lf 34638441930791) (lf 1022399588717477908) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232909905947) (lf 6936723446222775697420) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227961) (lf 972865486348337184) (lf 3227961) (lf 3227961))) (node (node (lf 1269787) (lf 7896044228741662457902) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 1022418281220735008) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288167) (lf 7305703364793423233038) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359091) (lf 8191291214212866113584) (lf 3359091) (lf 3359091))) (node (node (lf 1351717) (lf 117654187327542) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 1130517868027969592) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 7969840197942238478356) (lf 974899) (lf 974899)) (lf 837765192095219719))) (node (node (node (lf 1138699) (lf 117656804655190) (lf 1138699) (lf 1138699)) (node (lf 96768768688294) (lf 125352782102624) (lf 96768768688294) (lf 96768768688294)) (node (lf 1098999269451923604) (lf 7231790286609372577804) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 3260685) (lf 990893083426488346) (lf 3260685) (lf 3260685))) (node (node (lf 10134659219) (lf 918836583665713180) (lf 10134659219) (lf 10134659219)) (node (lf 101716906541208) (lf 1022439171136667668) (lf 101716906541208) (lf 101716906541208)) (node (lf 9224362949183415074970) (lf 7231970430594467725324) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3342661) (lf 6936768495413189017636) (lf 3342661) (lf 3342661))) (node (node (lf 981886983751221386) (lf 963865986091106350) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8412634141899923931268) (lf 1044959918857977888) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241481) (lf 6789077440436839301140) (lf 15638241481) (lf 15638241481)) (node (lf 3473789) (lf 882808885621538876) (lf 3473789) (lf 3473789))) (node (node (lf 88859811084653856798556166) (lf 126452293746742) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306960629901) (lf 138003474776124) (lf 130306960629901) (lf 130306960629901)) (node (lf 1859795) (lf 5903651740395191353366) (lf 1859795) (lf 1859795)) (lf 95665967710213))))))
set_option maxRecDepth 524288 in
private def p28942 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x115401550bf8b42167c04e9030a17b16f42ab50bb8092013414050b98b5e078c12f50b78b8216f44c950b5889211f2859cd0f1bd2063477050b187b2030c04e50af87660ee41b250ad8302063465750ab879a108269dcdfd031a3482692cd3b18b6061c69246538c7e194a7e8c52f0b7e18a47e850a98c1a091c372c33f0dc93f460fd85568dcb170432dc63f0cb519b633686e49ca718342d5864d8c7e1932361c75d0d8539467298d9d030e32e2327c63f0c9d366e1238fd0996f394465b81871b351d1e01c803700761d1a80ac4470a1e139a32dc64d202a196a74fc50f0cb1395e6538cbd030e395a653c181031a329a329c6530dc9127e24f8604999f1914123833b06111d1e6da8e9f031a333a36ac2b90e8e1d7436a46c58d8a1baa853c1e31711429610b8bb4a1471d743a346818a16410205bc0410ee61a0405b50a1808202da38bc5bd0aa910ce21981c70e2e1d6c35946738ece19cc02f46b58e32071437a86b4a13f10cc83bd07700bd427614e89f6a13718342d5852d05ae0b540ef83210a8619343a2c7450ede1df284cc4a3095606e284bc7210d331dcc34c468f8eea1a3a84ac6b10391424e07a812aa1231b7c366508f950a29bc2878a5ea11b0d044b4507f93a641fc50046d98ede1b62845c6110ec31dbc3b085e48e471d9c39150898d5a421e3b98680a10b1d3c37550838676280233dc7750cf503b60ac80ed00f9420619e907f867e256a83ec0ef00f941ee0b18b3894a7142c52942db80be0b6c3925077a0ee19ca83cc72320ef1d9c38a507580920a1a45cc8b7117201f2839c0e500f941c60ad807c89030a4c148807c88f311e42f68480a0df0d8c1af8476a0db0aa415390368ddf1bbc37b87328e7b191419e873c8e3b1dbc38e4ff58c8a058c7fa501f8dee1bba3a7c75d0e9d1e16322833d203d196e3c286e50c82196c2ef8308a0d73fc43bb5069888e142427250678c4616f432c506587ae16a2819c64b2065418e2f782a708ee0dcc01550618872107a82fc3bb00f93efe1e8844b0a0613fa7dec6491f7a0c747df82a7055240ea352c7730d494176359905b85b6017a7dec6490b4e093c1288fbc8dbf1d9c36f46e38e6e1b8a82cc447092940e62b085828cdb19b436050218e5619623abc7570b291de63248603054e0aa481c85008ccf199c3bc472b8c861e143c4866d0cce1ddc39590210b0e1942815c643078e16c481550578c92092c18d5055849616a2829c0c7084141461be8400a09f17bc301847a8e531e1c39450338c8613a4273858b2065197e320865e8e7b189c32e464b8c7e1e143c4866d0cce1ddc395864a8cd319a439e464b89d2139c2c385d90c9541062d990410cb1113e226844f00550c7e324831e898b19240bc902e897f13142fa84bea09b170432086270682196a825c3d907aa00aa824c6410c961b1c823c6410c4616f432d50458476160a2adc52f0ab5410e29983950c5a15aa820c6c70ca140fe118822b0a950836299853704191d563aa86588ea716543bb87870ea51cc63348730a07b1dec395503b87ba40e61ed802aa06f0f4c1e7802a9fd73fac39550358e9a1e2a819c5dd0cb140c629a8537005540be22885150a011c3e3ae870ea05b029c1f3502b8f12199c39587850cda1ddc32585d909c940a6320865aa04f07641095025818e408e12582828d8f40543c2466b8cd61b1a3a6c76f0e99408632184e50bb2193a80fc29d06114076123829d0621406e31f864a8cb3190432c501989ca0f9c386c7290f0e1c3280bc729202b1e1c3bb46c58eba1b1233ac641048e0cfc13b86610d8a1d743c642db8eb619d2168c03b045607440f8416d85a217bc16d416b82da001c0b5501381a6070a082c10502061812808c2a1062d02b605980ad0b72024412685a89d9717dc30184bc893b127425286049d773b2c75782291d753b2e11282271d95403e01c815500f912d62b083b509693bc60e881ee9dd7185c16a4ee79dce3bac1d18ef0a01b2db41ce8b6ea017075c1294ee787560e9c77344b5809a12d2804c04d045e01f2803c1010249401611282f889ef13dc2d4500382020554092500187a216a225ac20f00520e5a257c4b5095e18127ffc04f076a01f27fec101059604927fdc03701591ade3ba86b69ff308ac7fc4009801200042d781e49ff301340e8820e8e031dcc38046538cda1ddc3294ff78c7e1b94376866d0cd21ddc39884e709d217642c386529feb0c3c2f184ea9fe705cc0bb802a9fe31e1c3724fef8c820a7431383111fae196a7f6cfe30a453fae33387889fbb191c28b844b1fb93fa606381ba9f773eec2804f81871e00aa7bfcf7f19fa0f8c7c04fe7818e0a0a373c6410dce1bb433386690f121cc432c858b09d13f4e2da8fd29f9f14b430885af1f9d3f9615082d88a9314c42a44fc98c8e3f227f1cfc10e713f8632384510a260f5c27c4fdf8c8e11442898fdd87ae14027edc53106fa153a7ecc60f0b660cc43264fd78f123f563bd86e69fa7029c1314fd185320c227e7c1e30a893f3632087290e5619b433387770f12192c2c286589f971a043b987109f8f190432e87890cce1cac1e385b51f8e17842724fc987ae11442804fc78c821704121865b0eab16543c4877b0ea93f1630385b10c993f0e14e830e9f831e1c3c24fbf89fe180c18e4fbd89fe3eee22b84590055) (ReplayFast.packedGroup 6 0xeb42e68ee4a33b02340574edba33a3b741d18edaa347020485080a90cf61a0a8cec5cd1dca0e9c76dd19d1db5468608b91730255467e04080b8a33b1194770519ba0523f5e7eb8308a3330f5c28b8500a2fb11548be84bd1f0304cc7c05197846607c28cac23503dd417e01e905ea327143c88851918b82260a249c61f099a14242494f899f223e2428f8ed2a31f185c227847ca31b14342878a6aa317161481451898e8a15028c3c0cf019a3aca8c2c085214110c606d80d11a91080e10c8202885710ac02c8430a3070ea462151819d6e45fe7b085211eb945f622a84c0a2f7188c82390350e2d45e6088802a9bff0ebc6ff4a5394ce294c52d51538c4e454a24dc381093545de19a916c8337029c0cd517581ce02ca8b9c68f0d3545c606f80b2a2df17dc18f516d8c0e193a33fc67f0d2545ae1e383e8a2d3186c32e50c1a1820c5a8b3c5dd0b161392174c29705d145963c787810cbe19742c285d72035458e30b8604a2c318b41ca8564a2bf078c3088542a2bb18743b0515b83c60ae28acc2a1218240428abd04b0b5145563039153a0361b1c32e51518c5a18128a7c3cd220d453630a8548a297163c2725149811600aa8a3c5b3203543ae30790eaa1a316c486851458c1e3f367e69032a2870a8418e5141a06a3f4289fc62d0acd44f61d59076a2770a8418c513984a20c6a89bc24b220544d619991338c1e193a82ed05d038544c63398684a25f0e0424c512d8c0e41a2895c22f042144a603a837ea24f112423d5125a02e13a2891c37308ed448615082d4a23f1a3c337511d8b0e406a88dc245061944661508604a22f09141875115875608a483bd077085d444e398878f0cb9444630d860721f1443e2d5860d203544361278251089d442e0478ffaa2131e043558196a20f0e5420e5105a2021492881c337202143e67e684e50b0e162c87c51018e761ce43338fc121ff406c2c28658a1fb3f04272858b0cb143ee8518540a1f3196487bc7890cce406a87ac44b08ed433e363864ca083140c22590cf20820df41e084db02ae11fa879c64d20d60c2a878c44908ed43be118820aa1db40f427250eb86661932874c36b0dea017a383c7070ed1439e0af831886f316ec1bc8548a1cb199c3b550e382b6136a870c6090ade18e286fc6ff0e59437614182850492083a0aac1550249436e1258316a08316ec82050d9820a049286bc0d921ab19c4869c6d10515434680b864ca19f112c281837d08ed433609690cb8d321992864c6130a9141462dd9050a17b0f1c3ac509b8a06424e22584f8a0d316c480d50638b76184c820c37d0a91407630390198b623ff480b901aa02b128c26d4ffd888e3fd61e384e49fdf15b41c085549f8708cc0fa4fbb899a18da6ffc35f072d366e2b78636994f0aa48314787808e37fa3bdc63f21351dd632190188ee718fc82046818c7e1a023b7c3c71fe902b601b80ac8edb191c7dd46758b8219d23b3c33d1fdd1d9629790bc8ec7063c653475f8c8a366a3aec04321251c5e29787168eb7190480a47598c8641a23abc33b20391d260aa8ffc8ab314bc2ac430d8c8a0c322a0c52d0a81045e01881168aab14bc2aa41e5806607921b5c03506d50db601a836c815300bc054412d808604b2095c043025504be021812e8253010c094411b8062046a05cc041017102ee02080ba83ff01140ff4201808a08020fec04503f90476018811c86df00d41b74203808a080a08cc03102311d0e3228fc2870b011c1c24387808e0e1a1c1c04707050e2602383888cbb190432e45578a5e155a39fc77b0e8519de3c386768e0f1e1c3a446fd8eb61bf235cc75b0d7119fe3ad867e8d9f1d6c36746878eb61a1a382c75b0e0d1af63b386bc8d3b1d9c34e46918ece1a4237bc7670e091b6e37b86da8e3f1cfc38f46ab8e7e1aaa39bc75d0ead1bfe3b7876c8da71dbc36946f58dea1bfa393c6f50e4d1c6637a87188e171bd438546f38e6e1bca368c7370da11afe39b86be80231dd400846fb8eea1bea353c7750d4d198e3b986628d771dcc35d45e58eca179233cc7630bc919de3af85e48b2b1d642ca405f8cf2017a338c67700bd19be338805e8ccb19bc02f40118cca0042184c64506110c46322831086171914185430f8c8a0c3a328c63f0ca13f1631f8fc48cc3190433044e98c8613a2276c64309d9139632184e489cf190c27344eb8c8613aa2a1c52d0a8515162968544a15f14d485750ab887242aa813c04d204d431e0748ffaa07f14c481f502f8c8e40ba808c64920213bc61158ef0a00700e480144b5846212d2803c039200d43160468ffa84170134105420f809a083a109c04d04250e5e02783968423013410841ef807607ba27ec64709f913ee32384fa8a03191c28044f98c8e13e227fc64709fd02c601b80b083bb14dc0ee43658a6a0d92092c039024915ae299856a826b012c09a40af806e02ba059c0370165152e298854a8a9b14c42a645698a6615a22b3c5330acd1596299856483db00ec0f641f5807607d20f8c03b03e107ce01d81f286ff00f41bf43178c920c5a18cc64906310c6e324831a863b192418e4fd98c7e3f622a7c5310a9d3efe3238fbe841b013410646638cc600426ffc39d213d025e04b85a886c70e5c29a83630c0932366468d7d030e37fa861c605022242fa860c5a104a2093c302845588a6)) (q (ReplayFast.packedGroup 6 0x158410752e786ba0e0a972c3b5072d4b8e1fd80aea4e349c40e152e181ce02ba96fc0e71ff54a5e08b868f252d020e04180a8a5bb08f403e52af8dc61a8294ec137255e4a7296dc0810196428296cc10702694b5e11b8ffea5ab112c27d52d3877a136a8ddc04723750b3600a801900f9004e009801700f90afe16682bf0c094b46021905c86c30d841bf52cf808e0d7487452cd847a160a8e7c13f239d4b2e087844b02fd4b261649002a58f023c04885a8800b00c40e486af0d621a3c339800502314b1613980b8a44f08ac913529980624a62961c35d0aa60e12960c0df1ff54afe22484c6a57b00dc073807ca577103c2d452b987360d741c1836b0df61c0a95bc51709f1105e20b85a8a51b03dc15a811684cb086c946425d84ba162413246718ce24ad637182f884031afc10052b384420b8417c52b1842e073c0f252afa2e60462956c70520b6000c1c14c6f81b248b23b1c76318de061463d4b37966e06440c28a96a557122c59352a9955a148455752a7989a147462a52a5812640c2951cb470a422d0a572cae5170e2f4c15b8aea95a3033456852a18566050408b529f826e4a7607a8128a51b0b7c17c5289a512309c1d18c42a14b4a348528b98a537051c09f8af8a533416c3498118a52f1abc0e14b37966e060c55152958c6a2aba8cbc5310a6e465a949c0dd019e2b42572d29315da0ac4572529385660ad45c4529197ea14845fc528f87ee02ba946c223043a2e0a945c03500662e32944c3ab074e306a943d287031e0614570528795da060459b5283a50619ba942c0d301b62ab2941c68f023949f693e8aa3031a2bb293ec18f24f94a061659244a4ff310c2908c4ca4fb0644549527ba4f62f4410c8bb4a4f7089c10e8b9a8f4b0ecc3d24c49989230dc28e8c3e9893148428f8c48a4f32be42908af4a4ef2dac0c08b3ea4eb2bcc2458adea12f04ac84b84d4a463052c9185273a10e02e2938d1d70d5949162988537248949be2988533125e15bc496526d97ca18d4622526b8a7a2daa934c1390255499e0238043162d49962f985ff0986104426052638782160a930c0bf0841497e2998537041d497661d85211889496e2988537046e07c292cc509088e139a3d2c5330a6a128c1cb47a18f421e9403e525787e649561db837ea47b00e491e525397322c0c15a8beaa4a3017c37a836ea49f2acc0c68afaa49b2ddc559818d03062bec8f98b4aa45b19cc916524b82ee05cc81852498b3e491e024804f0849491611a81f0a48704fc10e91d4a4832d7c5aa82b515c548fe6188c4909162c8a91ec101011a40c291dc50f0a16284a91cca110a1a286a81cc3b520710b6e16d84d4a46f19c43719004a46b1674141523383b20aaa8d2c151234948c607f8124a07308c481c522f87ae1082259c4b309761812916c6b1038d48ae117820ea45303fc0a58134a44f07440f64f1f84e63c7a249c4470925485e153824f062d47fe2b590ef0ac93be62a782370a9138767868ef905ce38728f9c157200d43466838f1504ae3d427f1c5d306b5233e7f18524919b172c2d448c7809601240dd479d8f3a1e6c90b88c7119a235c868850f119e05e43bc91fea1a3231c466862511aa47cc91390d1119d489e90b9209889648228ffc17911a60c7a3bcc6030ef1234e2d3824f04a21db2463c8d111ae485c8ff8449118e1df43bb86ff1f82419c46991f322c248142b684c90c3618da912c3cd0872441a463d225118e3f6446a52258542235c8ff88d523e619249128667228d48963c49067243e234a911c23503e948863169158a43f14cc3169162a43b11f41fd847aa42f485c28c88cca2c711248b1521b8c4a434622390f89ffb43447fe5219a19e196290bc50723e6235c3128517119e111c87c88d4a42b405c27552138c3e1334908d01b241f439431b520987ae4822906d0e50c75482e26484c08ef314041ee8778a41305e4280520782be0c7a902c3950c5a12f274fc6251d3d42563399094a3ff14348ff88cca407023418d520182f20c628ffc50b119e47f622891f6a3f71bfc31b51f9a03e1e4481443d187a240ba7edc6131fb547de0bc91988e0f18dc3838554a3eb0eec1bf51f38c0e23528f8c7310f0219428f7d01709cd47b61228308a3d70dcc1b251e98bee0b4a39fc73f0ed543ee87d8770a3cf183c193864c9fc73f8c32c51e582f23efa8f1c37d08fd456632491588ea33f440fd87510db60bb2084c1350216042430251e18492082413f51dfa3ae1992205c0f50235100e205859b080547761ff83f10b51476e06d86b58d6a10b28e0c39b06ba04648e0836a83ff154c0ff51d9829e08bc17f51d78d3204a28eac0d3005e010c07a866f0d1e47428e9c59d0b4e101a8e8c18d0231473e07b8181023147361e085830a9e16dc2c151cb8c2a153a351c70b0d45391602380431c89472603b84daa38f01c426d51c5825200340fe509b87a2426a8e1c5e70bea11ea8e0c6f50d2d46fe0ac84daa37b021405b51bb874219ca1fcc2fb06b50fb61f683f90b5146e61108033008604ec82d446b828603d4245812c88bb11742358604a36f46bc85051b5821a0234189817ea36703ac05951b181d60fd405951af8d221a128d6c10d0c0946ae07a8118a3530b1c09251a78456082a8d2c4ab02693b9607b818702311cd634387349db73b6c76f83a91dba) (ReplayFast.packedGroup 6 0x1cf43368a6f0a1e4fd452f466da69a407c3c8873d0a0e09148fc86ed0d561bac361870f0b16229c451829d067a4cfc8cd844b07ae426c2808a4702be19b40538fd30332065c1f383e9043e04fc06c83a321a9198680f87910dda1cc4223850f0cc213b62c584eca83718843038784a833142c7fa5417818e0a029d4c0a7275150560b1937a8b1f058c2c75413872a131a867c5b908720d3c2ea466d848a19b49fe4785853a0cf499f864d0f0a433a336c66d27095046316838d0979503e2bd862d071a1592a06d3fd125147b619e93fd23da23a2984c5c12611502e2d2828287271144323862d22a20e4c25e42e985e60ba2867d33f219d1e163bb858d1fe21e128a8c53322a150263c48667221d501e99f90cf0b1a194e3298308a80b1b4c15c538386aa4e0aa01c38f06c95006025804903614ffe1a093c4a6c71bfc9b14393854613ec1c98ff2a2a311448a853fd86524d329fdc1e31e114fd628c80c727e94fe603980bd21b9452e3be87770ec21ca48a553f788724e529fac39526524c429f9c14f02694fc61188210a7df17047f5c75b1fd63a7a9f6d32302fd4f061e693c0a7d70234970519b867e1704123919aa7d3031c82985a705054f9e1478284a7cb170491d53e38b6e15228c5d18b20354d869af936109f14f862b787648ab716f42ad46e5865609142d986e4a7bf0a3c1ad5237844a48da3afc3270ebd4f762f585311de20b4a9edc2c30c094f6601d803905b1482e093920aa7af0e549eac62d23fd4f4e2bc9160a7a3031c14253cf82f24da29e6c4390ba94f2e28791130eb54f2684380baa78f031c85553c58b8240a29e1c439275a4e2a9a4c0c703711d7e9a4875ea78310e428c9052a77f16e401e803727754d9e21c9366a77b15e42ea538b8b7210e49c553bb88724ee61e68404a76f16c4521538fa6464e3a64fc193193d4ed69b891fea76718844ea515d8a5e45729d8c56d0ba94ebe2fd85ff26394eb69a8841ea7574b1c05853a9884e0f9a9d3cd05274b095c78953a38b3e181227dc2a309f54e8698f8604a73f0eac339539d830e33129cdc04d009e15aa9ccc3c707cd4e5e2dd8548a72b0f5c82946158c2a4d1a9c9c0bd01e14e460538d04861b13ac2c9830c9d9f02340bf4ddb9d9e06346ed538fa35a05fa2c7c4eb0b1e1d829c6c127098d4e2e1e68406a713166c2ea50018b7240029c3d351036d4e1605385b504c14e0e0b682d5046618540f753819bc234140c68ed491a7064c76a477991a61de418e43fd9b9239dc0c38cee87df0fbc1fe85a8a6ff39fc763818319f14df60c7819119114dee1e384eaa6f3063c0c88c78a6ef03a405953758ada077c2a553739baa39fc0c38cf8a6e3013c1c9802aa6df03ac862536d809601240dc536b8a9e3be40f6536984960c7a9b3c3cd0b7242ac397d351080d16561e385950e6e407c397876ea1db3a7c223850f21da1e229b2c08d016147a62f391e8a6c70bbc31c503b817e108a2a1c5ab0c1a150a27dc603054a40ec280445989f613f422c936187ba00aa9afc45707b613e2892c3c7224a443a901c0a7065e3332047c0b1011e480a867d0cf205147b614c832323d94d7617986210c71001609f8004a65f14cc8ab517d8a3245f2860c6492181329e3018ca6a56b088495a52cf87364b3a956c04725590d8e02783628eeb0f1c3ba51f98c4e47e2985c3ad265d4ace09c92b2a477186c9855239a47648e28eac13923a9473611e91cc8ea318a43a850418c2641029a6c29d26994c9e0a09326829b012c0a6528d82824a328c2c0d123094d6e06890a0a5870e9c96151d1827e47428d1c0cb234507fe10e81fea1c31874870533982a24ce223ac23708e94d660ac92d2a31f04848c75357847a4baa974c23125d14ade1eb92b6a6ab032c8cf5353846607ba8c3c0d1230d10c606e84308ecb188c3b2475d826e1d7238bc6230e2d1d5e32287568e9300e43a45273819e0a2c93986c891971e74465535181164b02778c03b1de14d3e0638286a3f30cf48fc8784a69b091419e8308a63f0a9498f534b831a37329a4d01f0f06193a9a3c57f06f14d160b184e8a68713a49a0cfeb0cc14cfe2c28589233541c611c9070a67b08cc0f6533b8bce08bc2af91cca67312b409a52ef8c26153223ac3bb25dd118e23184750c094cde03d80790416009409a514d83da45340f753358a3212fa04bc24d012d4cce2ea93318b361082997c229265b0524339532b81d24312994c5a708494c9e15a811ca64b03ac1fb919ca647026c04c85a8a643184c98352fb81d64bea81fd03f041d4c7e151802aa34f07448d3531d879a16e42d4507d8eda05ee0bd802a829b053483e51198c92446298dc2a3054a412a98cc47908ee185c8035317a10e1a6485080070251471e03a91c6a62b0d4416a5313865624122a2c77f21461512988c28f05054c3e1ac85d4a61b039c862530b8c0e4862984c2470ecd13fe27f81a109f14a7607a929ca35704dc8d553078b6e152a8d6c10f23594c1604093049fb716ec7ed5305819602a2981c01f1ff54c060e781fca5ff00d41d1905aa5fb0ecc03e52d182724b4297dc3f5015d4a3e075928ea26344c485052f187824bc297cc0472531463e00f8019002a00948c752f78d3e1c141c152f5825a4bce3518386a5e3056495e52ef8a8e160a976c55f041d4bae0ad82fea5d3))) (q (q (ReplayFast.packedGroup 6 0x1c5a9f0c77f0efa1d3c37f93e105be43828ebd1d70dba4012383c56f0e0d150e2a182f8a8573f04826542984c6035412f45438aee08842a15427a84e149c06c80d304c1509e06e80d704c1509650f831113d943f639490fca8470f1c87654138622276a219c14701b610caa06c38f0839501618888faa7ff058c2859032a7fb027c8f6538d848a1d0a3c2c32b0f094d06176838127194cce3138784a4030cdc90052dd87ae14028c9d1610b9a441a8b2c38f098d3e062928523028a036c3384a31866e0c62517c5b920a9289614785d48eb7143c9a0875a943b0ecc1cb42f785ee285686a8225044e18e24e8d02b22ca197439885dd2831259e1df92dc90b70f5c46a428d944a0a3450a84cd145e2894518828d142a1894286885b0a46109c4b387772665259e5128a31051a2854312850d0e523f0432c858b0b821d644b391df1439216e303910090b3111c8c946d5852e1b522a5c6130a950a3651889d10c4e0a3442c885b27fa1e24826865912ce031c7c0828f21ba0a141028909144a142c50e53fd945e4fe633393338c0e451a832c24920c9233e30d850b119d23360ac807d07660ef4211470d8716108a146c28d12ce1704518428d90b2216c06393f9051a1c3450e864707ae477c92589090492233486e470da7f213743868a0b804200940bf470d851a4fe406385192156282c1079333084e28943868286a6670a3410780c70a3210842d3934e851b4fe406385192156282c1469333084e289438682829213031c28c83d71fe60e3c212470d82be28c406385190b16161442c885b04924ca41c78ff3143a242428580a709d21c349cc5333851a031c21093330b4e08c413f53f990b2216c7c0c519018e0a3c14182850376075c1268f8126514fde063841e84f308b40eb82790415471634e86bd238941c630291ad09e605fa071c3b9007a01240719070a1f743842b790faa6eb4dd42d653dd82a6401a9ebc3cd087210029dec5b926d21804836d06d20a94eee7ec833103c650143be53a98a864e563a2910ea6bb112c95b534382c60f1c9cc84e90a3e065a99fc3c70e6d489630093dca0ab192482a48d3831a234a800c6472001486e285921aa40b16dc9de51518c8e45422adc6230ab547b62dc93baa3bf145c9ca515f8b5e457a7ffcfff00fa012421151a1808a477a36ac5af22be078c36a518b8af2418a69dc5af0ade457c39f90e08e6734ec77a45918e5a1ccc3b0901f0b220c3a85bc4390839333e0eb821294eb14cc2ea8a4da58e431a4c7d03d0eb125ce0238043092d23560638424914741ac330473d8676252a330c29d199d18f607a91a08c67091c18446158c5a504a1f4c35f06fd0c4619e86210cc24d741f483110e7a411c8c5850b0a1a29e49fa8a5686230fa49ae8661067a188414e86450f1a1e2c3c48fd5281a4d0c12283110c2a29d4902852d0c1216bc46a8761088e138c39b85bd27ad1856310833d0cc24d741f48789207a3f54a06829d268625cc285878b0dfe1c743c6874f20c615b44518615123e133482c863d05c61d9431948a38f123f549ae866107d25034310833d207a0a749a1897320c615b43c6874f28463f44319c579127118563c48fd526ba19841f4940d0892188419e903d053a4d0c4b990630ada47b47ed81eb06fa1f3c3e5850b0f161bfc451898f0c6618f417785cf0c2a15e41ad93f9039601f2319c4490c2e1324319847d059614647b9498f853a188419e866126ba0fa43c48fd5281a4d0c81e897320c615b48f68fdb03d60df430b87cf0f961e2c37f8637099211f4091828f0c2a15e49fc807c92e7142c2828915217a247c28c8fa48dd7031c0d843e9a6ba198419e86210dd65094814873d27fe4cfc85b85070a1a23544c7897f07d248944b946eba84a1cf428393f726ba0cf4a1290470c4240a4330873d0a1a141c2c5858511464f5c9fe86eb0e1e0ca4133833d08960f5c2809365275233f49fa80a714995096122829d067a1e247ea8311283f112ca0f43938a2a0e4a53aca75268624d2a11c8d52686261299fd35d0cc20cf431090290e7a4ffc85b850d0af245844bf50658c8e41928c5c73d27fe142c4c250978ed61da43338fc123152a06220807c8ecf04f484b466d8c2e11dc23d8377267d19869ae866d126218840b1930913160cf412293fd0ece19842de8a5f27ea2a02902c621053a19148cd93ff26120ca43c6878b126a14b430485af0ec2138c902466d8c4229bc49883290cd94d76195941aa40b19142e082470e6d1e4628c92048b5b182c9ae43e98b5a09149fe8329014e0fa48fc86eb203e162c387879107ce146c39e534382c6142c3739342a8430d9c26484768dd33b840c88d0e87d31824310824527fa0ca405391f90dd61ba42c5870f0d861bfc1f48fd30a7a18daa0fc15f233150768b881b2a69b0ee423f5343862216342c99342a67f048c03e502d86ce11fa451c3211146506c310829d233609149a691f9203e16f43c8873d0a1a142c8168a57130a4fd453c502d8602228c1908621053a0cf499f941b048a47e49a686eb0e1e407c3c8873d0a1a141c8cd83390b7a40b446a93d792724fd448f502da136191c2de858b27524f5c9ca93f5084e40b452653d7a16e4f5c151921ea75325fc51c93a92729228e190862128360c8414e919b131624c4122934d23f2407c2de87911502) (ReplayFast.packedGroup 6 0x14dc500860d0ade18745f58bd123f607dc1098ff904ce2a1c19083511ca62dfc3bf877d028a03643a786ff142a15641cf8636a3f730245e886330b4209fc5da826b12b93026500856d181214c44fe860d0c6616845f6827f12ba14cc4ff85bf0ada0c841a88e530efe1df43a786ff0b9a27dc30e86370aae09ac5e0852116b53026a188a868c6714c431989fd1402183429989ff0ade1874a4385cd13ee50c4543832106a2394c5b38c090efa14848fd4a878a6227f45fa86010bd62a1a853d0a7134150c6298943113f9521e299863313fe14c44fe856f18292a1e1699487134118ce543834f0c6541d62998537045a083a423c847009a168483a8846a983021493948478c02211a319c6330b423f9a329c0390a6e14d40498101005518cea6086330a62194c4a594bd1715194e31989970a6226442d5860d150e0c8432954c18c66265c29889910b56183454383210a6e07cc329c33712d60a741228652a97b078c4c84bed8a6614dc118820e950f2a1c5f654ad8d5a070a543ca870c66436aa52d4a506660c9451954a5927a0c9c48650db8c02511486d879d065e252aa22d4a514660c8c4e24a878c662fd430085eb05a62a1ca0bd41706522fd430094390b4251144b5928b063951162f58bf50c020b4ca3e85331ff22e82a0bc5eb17ea1804169947d0a663fe446b8ba18b42505a543c5310a6e01940f749c383c62e1a270c4e107d518ce299853704ce084c5d086330a660a342998531150e168429b9103138607cca2254338b4218041a783168c6718cc299853704ce084c5d0c1fb174102de04280b70d5918ce14e85330a622a1c545832b286618ca5fad4af29822fd4a5e833b295a2e825facbf50c020d2c2d083170a6214cc516856f051952b6a6086010696168418b8355295e09fc29994bd297e2fb429983550b4252bc13f860106960c5ca5e94c103f652b41958a8aa9832fd4298853313fa15bc4ff54bf867652b2a5ecbf506aa1684a57827f0a6214cca5dc9950ade2642a56c28d03f625aa5fac6010696168418b8355295e09fc1ab8bf50a662ed46018bd116fe3054402826b12d62574400830305ce2d4c593810720620234a5688d6a97348c459354b7a96a30a2a59d4b316d9460e8c183ad075630da8c1d1831899495e298853524ad52d66218553175152ce5ac855316fd15162d5860d0a8a443aa58c3a7075a307aa57c5330a6e48aa460cc190a7a2e3a423d28b26d1201642388c103f62012a56c19115714a469358b7ea51705c40ba90308e7b1cf44d6509f9402268419389d497eb14cc29b823d041e168430085310b0651cca4f839907820d2c1ab83170a6214dca238bf517f24a425facbf517f352b4519833512192fd69458b6317f22fd45c48b9f028e036c0228217213d52b61958329127952ae07480131ff552a61e094a695c306340c18ae0a94f08eca2654a586620cac4d6549f8a6214cc11e949ea94748741bf54a195462fc41f18bf4a93f0eec2c1549d95322d6c12b8b54a9372cbc5998257152d52665aa8b5f05622d8aa4bc3c12899525603a80732899524e5e48b9504ae2acaa48cbb7170e095c550548f844208945c2548d8e0a1b821fac3f506fd522e299853509560e5aa44cb830a7a2e92a43c331214d49ae9358b54a5234a445b154858186108206fc0df00f9520e14c832705715206118820ca8ff142453b547d8a6214dc9a9547b972a14f46105479800e4742a3bcb8f186a14f460c52a5820e4a92a3ac2b3056a3c4aa39c3bf28994f6649b856f1275456630b93d922b151c6069813f031a070a839c3bd20e551be7518eb704ae3312a36c417037151ae3259066a8d31f2c197881ca8cf0cc419a87a0a8cb1f4419a88c2a8c7419c1464ff5a07a199c7fa85d920d15186033806309b541860278049079a41826cdc61d1b35517e1d983bd083951761eb8517083911669af8ff308b14b5e01d92d6a4030a8490053418096013c263455b8c4607ec82683410f1a1e2c3a786d92682156aa2dc51b1db9516628c81b4a5fb013c97e5457879a0fd41af841e94630a8451854559f06343c0c98de89bb711441eb8ddaa2370ca488d50338e5240ca13ac5bf04e950f619585e1848a0cfc2e085d68b2b512c398832902c60f1c2ca941509d2195ca1e4595848a0ca432194150b6a17842ca54538b660cd4326545186664082a27c18d19f940d630790188ecb411c81a8764a7430ec41cb43dd8c2e191c2cf83dd27414e8e32393a30a011d4e1ec80c308490fae29685ab0ea6394a1f2c3eb0b0e0f92a26c5330a62160aa15c5b127313f5ea1587768cb7407c3c186508baf196c2eb85db1fad175e81485d70cb5512e19585b3048a1bb43c081630c9a176c18746c58d861dfc3284275867619840fd86c504e9512630b91a7041608bc1695447846e07ba153c2a7049e0c7a884d1091fb151160f18b8a89db3f0439484470a1e13b474f544387b60d92a20c5b121d550fe046802aa227444c274543d8bc617642c685850ca541ae835864ca87706d404981b8a873185c01d803905ad50de21d9260a443185c15093d9244141ae835830e9f37147c7cd50b7879a42daa1ac5e309cd50ce8358e52a863077c9d44fbb8c3e3eea2aac5bf0aa950be0e98252a72b16ac9ca8540a85b169c2004ddb872a18540d4842499ff376c67f47178ade)) (q (ReplayFast.packedGroup 6 0xacc365c35117e115c62358b6b15022aa4365814d17b205045168acd180a15c44564a2d88d6067c5b546cb81aa0d645de446b88d603640698a2d177911ae0a68bd90282070c0a68bd908d62e344e182ad0d95270e298853703e51b2e0a68bd90d5e1a3c0a0811c88d71abc3479326829b1b2c4e18bbd06ae2dac09f814d10061ac42358a158b9a309a401c0d9038511ae4e18bbd044e0d5c5b580d9027e11ac018869d0ce6200c50a414d829a1b2c0c68aa915034c9461049c3829a270c516d32b1551270ea3e8a81171905364e18b6b029a2aa451683531779053659f814d151911ae0228b0e829b0d4c5de814d150e03dc235868f0312045c15682b7248a2e320a6c6cb006e050c09b8c1f162a0ef40a68235171a0d2412a8bf0961f52bc5d24a8d96d6270e59f846b0d1e473a365c0310d9652bc5d2899513862ef41ab8b6b027e301410c804504d64352543c34917e128b6298853704ae46545c649c3945a270c5668a8715520204a578ba5132a01143658031027e51f45c6821722612a1e1a385370a624d4c5c6846b0d1e2fc415b90c7011a2cfc07b8189022e04fc51649c3850e270c5c68aa91503096c1a38bf0938708e4298853703dd265660d863381ba034406b86328d970e644e1446ba95e1a6c0188ba5008a1b2c58a8137132a2854337846b1502306a235cba50d962c5434d8a1508d61c0c1de83b1077e307c60c8c270916154c1c44a8181ba036c5de8a2d86a62daa235cba50d962c5434d85f30c0217e429985eb1502307c9328363183228b42354a81974a1b2c58a869b02b62a0424184da950303d409b812d145b0b9c6024a15962a14cc29a83991386285461383a118320e5c241875c942b08f4a3949c38a6214cc4e146cb8d9630124e1d2cd25111b2e5d286cb04d60d545de46cb974a1b2c1aa8bbd0432270c60d80dd0515270e5d28355177a086402280310b9a309c4018a150cde03644e14a15827e270e1ab8b6a932b086410e8bbd0b9e309a4a5c4830a6614d42448491183e287460c48bf808a087433748ad959a02e48cf91af022d21161ac8b6a908302ec8e28684900b15bc6134803873252c41d087ffa91630623bdc399294e4a2235ec2df180918ce5668aa9177a0a1e04590c683fb0ab40f940b98b4202e41439075050502e65668c050ae2020406580b90d0a1af400685330a6e084c5d28633162a03f407a82e7167e2bc40fe821b042e2f643a48b8c8c672b3460285710102032c05c90870d5a1a1435e80f3013e012c3198b3f217e03dc01c8af08c67012c60281ab033a308c5b5814b0c6600e4a388af08c6714cc29b8213174a00349258633067a0b7c4658bd903220d2c5f8463383fa254c02d850b038d15c6299853704ce09cc2b840b98a6614dc05c92c504ce15c61098ba48ab3033406c8ac489c3060482e414b8a6614dc2b887ff0ab2052c3bd820f17da01b442384e0829715c4133814b0642436a2acc7ff0ae2052c2ac863317ea168430081f705ce0b7c14389c3161a06a418f47ff8ae2052c2ac863317ea168418094450ffe07dc16f827f069e2f4a3ffc14b06022fd43198559288a1dec83a85710b420a0c19c835b17a6068c1708b0e8ef715c42d087ff04fd15c63bd8537029614c40f985590c662fd416f8b870ae214cc40285590c66168430094bf03f60c7c45f928a8ef714cc29b8213029614c40f985590c662fd42d08601173a2e0c1708b0700961dec18f923125162b9c15a88228ef71cf40f1877a8fff0d3c5cf477b945a0cec4c844e18c66052c270855917ea14c429989ad051a28b42b78a868ae352f44a544e18b4214cc7fc919704fd052e2998537142a084c5fa85590c66168429891030296210417082df160e51f45cd84e1132a1ffc4c88803132e15c450a85330a6e084c2d086332206156442082df05c22c1c0a5804b28fa1384a0b8b9e8ae3089430085eb059e0d44573877b16b205042b890d689c32e6c54685590c662fd42f985ff0c0214c42f5833b04d209c41378a33145a2b0c0d481af03462cc49d18bb306b6288419084e09083285429885330b4218cc88185590a6e084c5fa8b9d297e26444ca88410ade2112420c537029614c4a23414b8a66285429b821317ea22b45ce88050c0250e42f582d70c6615641738b0d01fe40c403f82d30b42440ca5f814b0ada210410b834f176e52449399351158d22b65fa86330ab2052c2b68841006617ac30082d305ae14cc29b8a1504260b7c11088ad175a11a45d748ad8ab218cc16f81490b9e0d442e68b9b16b22ea429083a9115a31ba0a5c5a1220628540a58bf50c6615642998537042621142988b9d297e52ea0a5c5eb17ea180416982d70a6614dc50a821328721564319859705c20b7c5838b830096052c1a7823f0baa2f4454e91b301d62a025e8c257173528562ac863317ea168430085330bd6285485d827f05063fe45f682d305ae194c9a88351214e30245e850a797ea14c429993d9293a526ca488183252a060c2348ab29813210412b8ab8942b2fd41a78a14950f2fac92982e12971270e2988a2d17ea14dc0f989c3135928562d086010bd64894169947d04fd21165f582df176921065c38b9905be2fb45c1455997ea18042f5855928fa0d3ca1982d3213e14c44fe8bf50c0217ac16990a68ab3302429989ff1082211429889fd17ea) (ReplayFast.packedGroup 6 0xfec5bb499581722654546c5310a6a0edc21c837e932b02e405a859f083e167c2998994950f0e7c9964a8186561932536c5ff0a6214d42f5837f077211ea52eca5d0312061c5514a5d9526062c5764a2da4ae00f42cf85ff0c0214cc0278dff217e108423884b7022128562cb930e929700f42ff85310a6a01e403b806300e205644a5837e932b37fc28c84208e2346f4388494b8cda17fc2f5837708f6054c166812487eb14c429a83b707e9249e6278c2f09222c7a422c60d2729201691f8805090a122458b4805985a124458e47ff8a6214d404683fb22524b8a39ac04b020e2a02365d25716ed1ade2cf841e8c6714646ff44c38bfe14c429a85eb0776528a21ac3b329150e5e2f985ff0096013c261412d8092452205cc0b90a2e04b20b7c26f24e505860ab92d2829b1a9c0b7412d817204b457885a10c0230840a684690a0a307c21c8c1b02c214845b5835106ae2fc4602831717b206840d28b3f162a0c0c17088ec82c305342988533125a24bc35b89310c1216ac87d414d984218cc0a680b9025a2bc42d0860108d2141460f843918360ea41cb84cd09a614845b585cf06a206840d28bbd06ae2fc418e81a7167e30141418b1501ba2f641818acd02c209bc17087db008608948664397825a2bc46108469183e141421c8c1b0752167c2cb840507be18cc0a685310a661adc5ec92cd00ce0ed491e8b3f02c60e5c56680d1230a3f2c21a4397825a2bc491e803901160e5c35ec0ff20611ade0968af1184211a460f85050872306c1d4859f0b2e10141ef86330a6614d40a485cf177a037421a87150e46135424192e5275918ce610812d15e211a46138597183e18d45ec850508720d542ea4511a2e2107a1cbcc19099217cc2ff85a10c022c54261848b063e284a0a6c12d15e230842828469183e0e5c2888b6b029a148460d83f7155206440c18bf1167e4b245ec863514290536298853314d629b4537860d0b560532288c0b9034a069c5668c05162a16841ac8357177a0a0c5ec826f05c2254a1cbc9290a6224942d5860d0a66249c0a6c397221d02e661080b9029a2aa4235c0eb07ee02ca0a6c12d15e211a40a68c23183e14745b5835106b22fc412c8bbc829b308c05c814d183e18cc0968af10be617fc30085eb08d613749d193251552194c2888acc8ca701243294633890612140fe8c188a23308c96d87350a2111ae0a685ff0be6308c05c846b097a104c2b8d0ab0a0911ae60f81fd1832121448d8a5f0a62296c2d5860d0a662974a2983978efe428c2b7854083fb14cc29a93a083cb029c51b414d825a11a457840b98172306c611812d15e2146c0fe40b9825a2bc41cb8b6b183617cc2ff81e5167e04042348c1f075205342358b1509821d9c43f8a810ca602e4554446b825a2bc401c859f00964a9421041e5825a2bc460d8c230072057c2348c1f08d6079439090870d3218cc58a804b01fe15c4818808b00fe4d6c566463381fa252c09545718072012c07f81a3217d11ae0968af1027a052458a8bd924624a041648b8d17e211ac12d8aa888d704b457880ff0072012c818859f011610821cbc12d15e20e5c0a381fc872f306c06d812d15e2071c358872303ca07f62348c1e83cb306c611812d15e20ea426a894b029a03fc58a414d984604b457880390b3e252c58a804b290a40c2096c14d17b205041cb81e508d62ef43198aa9006e07f42b88b6b24ee03640468c21264a306c0968c230a3e30140e392490d6240c436f810705f20b8458a412d872e07942b892770c662aa45b58c21264a11ac5de80d9029a2f640fe814103562c5407a812d023515c63198aa9006e11ac08985ff0b42180429985370a6a1adc026857104260a0c04581a322f11ade2358bbd029a2f6460281fd022618042f58ba5174209ac16f9315127d18ce1cb81e5031a2dac0c986ca8ae316842998537033e0a0c109446b872e07942358aa9031a2112235c359072e07949959276872f05345ec822504422ef4a3e8b8c83cb11ac0a68bd90282079458a80f503fa045c4ca812c83fb05345ec85310a6e0ab42b8412d81ea010c60d814d17b2050401885330a6a1a34349869920b60e64944839d18320e5c241812d05c62fb45d241e588d6306c0a68bd90282044c01886010a6617ac02586bd0ffe1a4c31981fd159a010433786b7145a2e3416b82b5251a045c59f80f3001a07945408aa904ae2ef447385cf10092a0629b8535006e50fa516c46b115b14c42cb853728fa200ea2385d483fb1ffc349804b029a2f640a085310a6e200c5c6803b254a2cfc07b81fd022d200e3ff869310062ef4025814d17b24a3459f92a5006e2a02401c14d17b251f45c6928d03522cfa3ffc46b132a1ffa106c22d04f608323ffc03108d6306c35e814d17b2050482d8045174a05345ec85310ffe0b445c682b50f451ffe08986010a6617ac7fc82d68d7b0e641d4839d0ffe307a235c46b167e03dc0a68bd902821af415681170d2a1b8c08986010bd60b5c2998ff9174a099460246bd88d62cfc07b814d17b2050445681170d1e1abc35e8b6b0ba6200c5de46bd86b21af45c68bbd145a2a0612b8aa8945b46cc1fb8c208d7b11ac59f80f7029a2f640a088ad022e1a54371853128fa0b445de8ba50d7a4012456c14d17b214c429b8571856a07cc5c6446b829a2f642358b6b0ae2)))) (q (q (q (ReplayFast.packedGroup 6 0x36434a8c2917820e2410694b48d6b135439286b5255a30a2393c0b9023e495c07185310a6614d41d78dff06fe120c23883df07f6270c94287269387047c05c85310a6a0ebc1bf83fb08e2495c0718c490a4249e45608aac8e4f051c26a86b50e4e2ab457a802f031a1ef402f422381c6051c05c811f24ae14c42998535188649fc06d8223075e37fc1bf848307be1ad2111c0e3028e02e408f925724fe088c55c8ac31886036c8c18c35008e00bc84a4223986a011c07180b9023e495c62180db24fe051c8c18471160600c454640058172047c92b918301c614c429a89c3044600145168c4d18862ae493f80db08e20fec581837f00620ebc61a8047151b0b6c33782d50d1e1cd48e78b52945b02e408f8223000a038c4e19257230614c429a8471145a2f845ee8aa115d6148406d83fb00620dfc1d78bdb008e0b6c337848b0d1e2c348e78735166928b605c811f24ae11c45638223000a038c4e19183151a047c05c847124ae038c31a8c3701b628b256ac0f725312b1e018863515f12a3605c811f044600140208635155e2ef456a4a2d823e038c05c866f0d1e18d457c8aaf239e1ffc5a342238a6214dc10a8a2d0452088c0f78b86945b0854299853717d6086c1078bb4800b28b407180d30172047c92b9183151a2b0c238800516052b0e07180b9031a11c45814a8d823e038c05c8a8d158606342388aea958728b49374a8d8172047c546863508e22be2546ca2d01c606349374a2d81c6270c05c811f24ae460c2998c4924fe2a3493c8a2d17c208a45618c2d1bfe12dc8ea8b1c958708a4071818d01a600bc2988537008e19bc347811d264e0ab40f98b92945b038c05c811f24ae49fc5469279031a3124069802f1386460c01e852117ba08a45168ac11852011c337868f0b3e46ac58c804b254a107a560c0e3017214cc6ff84b723aa2c62516c0e3031a02e408f92571892034c04f92a3158230a420d8a2c958303dc97c4a8d817211c408f494b873e0b6a08fc11f0f2f2a3405c4767847a417a08fcc4501c630ec05c85310a6a165c08f859f080e0dfc1d783bb00f629b4629876704522f9429985372502083c852478795364a0455047678ece00bc4a592810c6a2a823b3c147185e036c92e8786823f038c05c83f5023e130e06d8c3a823f02e408f83f518761d9c53683df01c64a6c261918324ba476a3b3c11f0986038c3b38c528f2b2d2c0c08afa8ecf2bec0c78bfd069649b208fc0b907ea167c08f8653247a013c20f4155807e14c40aa856f0ae61e5402f4155807e14c429988b30f2e15dc02f411f823e02e4261876702aa04923b3cac701c60b243b38b4b030a2ff23b3c597158e4a0405c83f50986460c071925d0baa2dac3b3814718891d9e2cb80b907ea175494080e30ece2e348528ac122e20f7c8ed8c3a95832b0456e8ac2971b08e492f4b6b847214cc29b8b53168e2cbc0a3822315ba083c5984add8066011484a46bd80961af2563c4c3158d05561fa801f0b2e431c2ea411f8172130c01e85ff0a6214d42f5807900ee018c038837f0cda11ec08f8155158d130e298853501720eec1bf83df01c60fd492e8533188a051c2618dff090630ec35ac3a9085a41e426a44c3985e311405c83bb0986038c1fa925d0d6a51341cf8047028e019410a8237047648f45998b2f006631ba35acc45073e011c071814701720eec26183f524ba1ad40c28bfd17522e54019944d042a48b235ac39f008e038c0a380b907760fd435a944d042a08dc56e8b908d6b0e7c07181470a6214d405c83bb06fe0f7c35a4add80664252568c0d901a62a7a565c047008a2e9a4e1c147132b05145f0494b806600bc54d476781c602dc0e2469581b62b4216acc4d255630d2071c0b901c61a543b3899501c2012401e86010a6614dc29a85eb12960d44565846d07720d6403e8357171a0b5401589c30182084c11f4acb86ae2b1e9368c5295532d1c5a986351669285647883111201265607186950172495c50a47678d2a038c4ca80b915b2119456a8add06ae18d4563472f85c24a72365c0fd0ecd1a5605c89950d2a0eeca538ac5293e2b1c298856d0b422b2c1419481158609ac16f895b108a255a34ac0b9077614c429a837f01c600f42cf85970b9a1a5436584651736101a365c0b901c617342cf81a716d6107234ac3bb0a6214d41bf859f0b2e11c439740e3932a02e455e80e30776529ca4f86cb0172265455e8aa901c60eeca268b5f16b608945b780dd15c6050401885350a620eec1bf8049007a167c2cb8537046208dc5ac8b55248201145d28b7308ca101c045802b01e6046c349869520b64ad480682e329162c125d2c4c909862e92071c6cb01c62aa62388b7681c72dfc5b783ab15c62aa454c80d717b22f440a0814316be038c5b94bd197a22d541068b59008a2dfc1118033007a19bc3478bf11dca2caa5f8c20d16b2012429b853501264a940158b0501e646845b3c2e716cd2f665548bd129392f4e2ff860126560442554caa922e12f465bb8b7f17a22d7c232863516e52f46298853723292ef61fd917097530b3c92d4ba58a6214dca23949c973714dc29a8049011600ac5c6c5ff0c02068c0cf811096d717cc2ff85331bfe068c2604b3f91b20c4446d4b158f660c443d54b0f867a052a578c1370c792bb62d7832b21512b3604092729553) (ReplayFast.packedGroup 6 0xc01a85a10a6214cc5d98b97169e30c462a81cf06ba14f42a992c314e61c0c008831f02ca28aa05cc08b009200dc81880f3251e020a054d2f70255020e093805500b2000c20a8413124e30bc095835d25ed001606c80db0ab22b445e0808b251e2f22001c0b901c6020c00181c515a1000e071811f027e02e4001846508da0e24002924f0385001605c8003023e038c1fa80a90e6a101c8e78693000a088c34184650772522c617804702a2012c09f8031007a30ec1ce918520b62b6410a80de815302e41fa811101c6047c09f80310106000c23280a90d2630ec5e48b1f0a3e010c62787a5185e0e7482d8227044a314ca4f8be481530444071811f027e00c404180b9000611942988c3b17922c7c28f804301ea46ac627811b01521e941568c2f073a07c482d869f253e0d2c5f282b505c62e541688bae83e314c429b8215043e07c45ca43898222038c08f813f0062020c05c800308ca11b429885370d5e1acc3478223249e00141fa873518762c7c28f804301ea313c08d87a5055a30bc1ce905b042a07c45ca821f1791088e05c8003023e038c34791cf08ca11b453683df044646ac1c484070e6a2c7a203c0b9000611945a543898172000c2328ab282231e5c08842238cf61a3c11141118b2e020c2ea80b900060ee429885330b06019403b80b9000611942368a6d07be044438a842b1875044605c80030b3e0ee4088841d023b146426d41118b2e02e4001846508da29b42cf8407077200f42998dff0f4a522c2418421011640c40798b1f0d3a49a40714083822202e4001846508da29b41ef80e3023e2acc069811d185e0e240418b4a823b02e4001846502222acc2cb846d14da167c203811d07be104c8d18ad88713038c05c800308ca044455980d30b2e11b4536859f080e1744629811f027e00c408e83df07420e2456c93050cfa19ec8dd88bf04522ebca578be4871302e400184650b2e11b4536859f0222101c2e88c531566047c071803d009208349528baf24862c7a041d1cf0cfe020a0e4d0751539044605c800308ca11b457d932b0172000c23280e302220e2456c8b4b239e1a3484391848223038c09f932b01d202e41fa811d000611941dc846d007a17fc30080490116083481880f302220544a45807d159630bc10a823b03924a641ce83a118850e2605c800307ea119461d41c9817207161fa800308ca130c071411f8172000c236846515f5047605c800308ca11b4071924f26560012054c0b900061194071818f17f9001605c800308ca11b43ca80e2800702e400183bb0a6614c482280b90006527c00280e30172047c92b85310a6a000c1dd837f07f64a141ef84710ada14cc08e8c3715f22abc5f08bad178a00c40c68225008a071462480a9073a18cc61641c5925a2114498411d8172047c00183bb01c614c429a837f07f611c401e85a10c0217ac08e927d289a08dc16b8339063e0194945411d8172047c92b80030ada038c298811d108a24b40e281c8823b02e408f925701c624c408e81c98a422f020e2c0e30172047c92b85310a6a000c1dd837f07f64a141ef87c3125a1f04624852117ba2ab411280a90996146448e411d81c602e408f92570a6214d400183bb06fe0fec94283df0f9a1f244988c490a422f7455682250152132c28c891e800b2fb4001c003042a0014298853703de52bc85240038172047c238800315f2038c94d8005038a055405c811f24ae30dc06d91830e4a2d1c08e87ff155d047600180e30172047c92b929b15f230dc06d81c50062313461691bb0d6204740e441c5823a038c05c811f24ae000c61b80db000a0bbc8c185310a6a0ebc1bf847107be0fec94d8af9085a2abc1c4818d0e2a1ef4339411d800602e408f92572306038c2998c49023a2abc0e28dff096e11c458e91d524f10716002811d00062abc05c811f24ae460c0aa81c4815302e408f925701c611c494d92790cde063433d80a9000e4a620e2c0e30172047c92b8c49186e036c238929b24f247543928b1d03564a8a08ec0e30172047c92b8003186e036c00291830a6214d423883fb253649e41bf8075075e0554392919d2545000e05c811f24ae038c35a80e30006148400280b9023e495c8c1872702aa051c2988535038a00c4337805f0cf61a3c385848506fe01d44e18725254604748ce8aac823b30a40c691d123aa04740078b19055a0e1c8ec94b6890b02e408f925701c614841ef83fb155a0634111d4790151071607180030172047c92b847124f1000e00280b9023e495c8c1872702aa088c071814705de000c1ef84710d221c841c4867305b61ac43c38af3152649d42428aff03562b840e2478782aa051c177838905b61c943c3926f031a2aac2458485152a06ac55b4787952e2b849374721823e02e492b91830e4e000c1ef85118b3e1442348c0b924ae038c34a91712509000e08f80b924ae460c1118727000507260c681c88107060c0414389806200cc017878715250556a578aca8007038c0a380b924ae00f429883890e42270c21687150e321a440aa800308e22bcc01891cf00be2d040209267254a2b3a001c6f72376000c1c2856f1139270e07181470172495c6148047090a122c61f8b1903562d0c392847115e91c960c08ad48e4302e492b80e30d6b032434a928501164b8a1c4c14709aa1c8438086b501b6)) (q (ReplayFast.packedGroup 6 0x132423e844508961124a0c887a83c307c49df806d00de21b40f08583116a181c896877d0dfe3eec9fa888083e315b40f0c03d00764bbc1478169106a0c4481288568107141c84d808282d300dc01e816923da21e20b4c8c3039e22dc0b4889903c2208c2d78609226e21941958a81048a1ddc3948ff10ede1f420f0c1cf116e1824421829705e64eea0e7c03b007a184c0e4c5b70a9d05a64618267225a1dfc3c0870f0d861aac0b491de838b01ac01c803d00de11e47f084da82d322ac2138799005a3f740af81790fa2519443280a7048a0f940cc81971fa64e141b4813f0382078486a41658a5a422a096c1e3240504ae12c8f04823f36a466181871cb9045e301847e8223180c23e40e39b564e7472f40df98f636840c18d8c819305146e940b98c0e484a054c83d05e62072051c6090e0d022e0f18089814e332a043c8690a16219a041c8231026142c407405180a216e40288e450b6e020c0448e49008a38ac02885b71de2388c0438c9d07c621bc12b853d1c5a17147274089808a38ac02885b71de2388c0438c9d0b96095c716408780824d4469c40839c8601661d783e880a3010469c80451c5639145928b2300a2105c0eb820b1c8a011471580590ac2010469c8413045a175202cce45008a38ac0288b25008234e45918ccf082d01460208d39008a38ac7228b25164609f420b4011827249c2006c45f08de1812004c009001a46cc1fb93510022014202bc00306ce17fc2f5847680a32f240678ad8801b0034008c359002100360068011001200dc5cd8056801b0044004805101924c0c0a986010a6214dc2f5800d024a015c9a9834d05a50146008800900a200341a98057a5262b140688bc080a30024064930280230024002801100a22dbc06880dd157a2d6c006865317a501460048011000a4c945bb40118012004400681b0802300440028009003e4a3c5bb4011800a00245b780d126a22af2006c0370a6e14d4096400980220354028808324ca07f40068bbf161203545e2848b00060d740658ac500aa194c0048b3280ab000c1b385ff0bd611f2006c005010e003483a8353160a2d9c5ac400d810e00440658005001a08341a98abc801b021c04185d100a249940fe800500aa016402b800301120d4c5b98b5929662db41ae848b070e4bd4384800d04010226043800506a62c12043c0830ba20144002835916be2dcc31a8b7e8107020c008405180220144041c0d7000a2dbc06a8359178101460018051002203540658ac508262efc1ae8b0900b210545e6849107064ae438180a30d1e2f248d5846915d101461ac801101aa032c0028abd16b6105420980050ba20834a598b7f16da2c1400183670be617fc298853316f6131c2488a6328fa49aa008c0111556001454c80511522033c0414051800a2a64209808880232a540288a9301ea021c248800306ba0042043c00515322adc04381a71521021e55b8051152a021c0028a99019e2a7c549805503420d3454b8aa314ba18f415682b7232e2a6a043c0d1155a033c54f85d115722adc0028a99152603d4001835d00aa016424781a1069a2a5c52e80852356470434686930d4a1bf40b4836d0a761dd2028ca9500a2120c2458aaf010e2a4406881611559021e0028a99010e022655680dd01070d6454f405180a22ab406e8a9f000a0d6454c4051800a2a64001835d152a015402c80511522033c54f85d11572020c55b81a1152e03f4095869f0e0a0e1c2a981c881070e042cf850708490146001835d152a194c54b800981fa0042002c0590006034c066800500124a1454885d1041a2ae454e841315560d742a98051152a020c54b80fd010e0e1c3519268810f104c5558491082a2ada041c00308262aac1ae8653082a2a4c55b849125e61d72028c0d30012001494285d115720334548820d153a104c55585530106012495280508107000c2988533007622c429e8a9a80a3034c0048005019a2a441068a9d250a174455c84131556154c00185a10c0214c4299947d153614f4553831f051a2c3c4fc4009800a002414386948023015402c80a880130334004846b15b10026004932500921cd401b808b206203cc0418b1e801302e40248037011640c40798005041a174429b853126a6014402a805900ae000c01a852b082a104c06f8011186a2c9c5da8b5317322a3c1ae86bd039e2c0c60a81810296195432b80e3022e1a3434987010d4a198c35c83830112021c00492b1091a143c39b853f02d60c1c33c40e3960614dc298935317320adc92983471805004629b80050a624d4c2098011041a000c2d086010a662cc45978b412586073c2a98709063e2cec14686bf02960cfc0ff4011818e14dc002853126a617440458049006e40c407984150826037c30085eb0be617fc9d1820d037a015400183670b4206d418f814b0d7a00445798ba7171e23040c081110d721a4c08b928d056e038a088d2b1056e0ad4071cbf3068e2f6a008c049006e022c81880f3000a083429b853126a6014402a805900060d9c1ae801115ce52240c080e30d1a1c048c6838281c7083429b853126a62e0c0248037011640c40798117251a0adc5ce8347173d0046001835d0a66154c961828d0e0600445c5833f067a2562008c003006a14c429981cf0a7a00440b28a7281bf18042f585f30bfe4e8c002820d00a2) (ReplayFast.packedGroup 6 0x1b0c3698ff11f9e097ca14826329060aec18783a7044a061c0a08ad4860f005483642e5852e0bcc05442758046009c0bf41cf827a04ec7bd402d830600b2062c617054a0b62044c24d018a0272035c6ed203e1cc43c184eb0b0e194201ec2e1253d00ee7ce8d0f07c63e5a016c02f01a64b4200ac02d108600ec035832b007600540358e530eee3fc43308306807702240168864806f3f448428660802b022400a803d006e215c01d8274802b00540358037007600f40e782e523960cac41a8661203e1e0c328806a85cb073c035832b002a0b9432d866085cb16dc41a4015806e005401d803d0fea09d62db91ca839f16cc035408985ca00da037cd4904e63a92036cd2b1b7209cc6e2406b805a230a034c5a7080900de13a806b00da0bfc0e7802d00d601a401b803b00da01bc42187d111724efc17981e3011221e2183c02d002a200213ac02d1045088e0c68181194507861238274815318448ad4087856e0ad467940398c2e3f92016c02d0072088c40e81e1005a02a404387cb06a21d1c1a0883c815300b401c8223103a02a40f0c1e3039e22d2054c02d0072088c035803b00da0bfc0548f06807300b401c803b06420c1c40e86171fca0782183c02d055a51a212ec2992335088e04382430b8200b4172883d23f2217a08ac4f502fd021e01680150ff1020e3128306805b073c0438083002a088c3ea87f51fb2078c3bf90a31f9e457c1b480150faa3f643bf86c30e1e0cc43c985b1007200dc016803b0f36029c7e98c7304ba164c08a822707ce1fbc21490d48447021c11183471fb21ddc7e0904d1069088e035806900da01bca3382430b82020c320806b00d201b40378e5307d61dfc8518223014e0f847e787a08447394c3bb8fc1209a1dfc3618083048616c413181e3100d021e00a81cf05ca088c04181cf05ca16c42e0808710ae090c1958352810f0b9430686e5010e0cd43d740878c1a1b9472987771f8241344134083810e020a1a9c33f0bad021e0e7801505ca021c111c7f50fba1f5c3068222810f073c01b803d23da021a1a6c32b0bad021e4368aed1095020e3038083066216cc00a93bf0fc61704372923b109607fc04340838b660054035806900da01bc3ea88090b82020ca33923a868f073c40b43078a1a1962172c0390076185c19b8fe4853736b46fa85211bf5088e3138784841b3f643a28fce83ff112c8fb41f183fa148a0f0c85f062220f20b4c50f1ff900569df801503c205a44148311109644dc4048873052e0bcc0e2c609277500560f081f10ade15b40ff81c5002a08340b4913710720c44146420d8c2e4efc0358039007a01bc8b084db011711f42258504802b07c42b681e10ade08340358069006e00ec01e806d00de022c00a881922c21e8426d880b014e133468a853d19a907160358039007a01bc23c81c509b645844474015841a07840f881690c3644b43be86d30ade15b4304801522c220e40f18331014b0bcc14b82b8802b01b403582ff002a01bc26d81350aee15d401b803b03c6029431a82f319aa029c3d440a583c644b43be86ff0c1200e401b802d00764eec6658db30c76386c14b829b014a04dc26680432199022e0f0806b006e00ec036881d0f960bfc054808a83e307fc0f0816903e220b41888851226e203c8af873f0b5907c60358039007a01bc225822303e2185c23e84db05a3144c6ed8fde83e30714111844b041a078430481f1103a51a441e80a90da907c60b4861b225a07c43be84670dfe1e447dd863910560bcc405422383c205a430d81ff041a088c18382d105ca411a183c1690c2e07c441e8311226e217a172c2d105ca44b40548d3b10390b963bf93e12146457c40342d191762064143c1e32751088e304878b28121bfc7dd822310f611241684223a812112c168420d83fe078430481690c3600e401e888b08962294834877d0dfe083431b84c908fa185c40985ad105d08360ff888b03c21eec225806b007200dc01d803d00da01bc11184db08fa20bc30b80a710260bfc0f182f3199507fe035806f03c207fc10684db099218240b4861b044618dc3b5866720d22292111c56d0ade4584450420d8c1205a4452906910b21ddc43e8fc108921e44450904727c220ba0ffc1ff03c218240b4861b0a7200e401e806d00de0804111856d0b060b9414386370c721324106847d0c2e02a2106c16908920832143c1690a16186c0f0806b007200f403787710ed2428c87e915f088a0a1c23e93f509b50b9685e90df1f75088e183816903c2142c0ff86090c3614b4320802d068e506487e872d0e621ce43b4871d0ec21e3c83388bb0446133482c84931f7618ec291897305ca0e742bb882705323e021a3c1690c360784222844704460d1c168906711750b463c6878b21461bfc168434783c215bc45d430782d2078428581ff0c3619743c6878b0f12428c37f903d283242f422282d10ada15bc11188ba85a3182401c803d22be18dc264847d050f185c40e422382d24584106c84f062220aa100c28f204907fe0b4850b22220784892815f088a05a481590670c1240640ff8201062216543d44201851a4fd442741ff818e01ac01c803d00de092c9b4831b204a17bc23e834d09b614640db41fd884e477a0f0c1e1039e227a0f0c1cf03c107c630d8039007a181c896877d0eee1bfc39486371f76))) (q (q (ReplayFast.packedGroup 6 0xdd41b8893700fa15049e8820727b122e63e982a3054a18042fe85a9049a00ac499860306ca22e421385d525d24f4245cc5270a52141c26484fb0a0a22e24b3c7d305460a9430085fd0cf616e42d4824d128300ac1b991ec857f196c19e833b11ae1f4c15182a50c0618042fe85ef0c420afc33d893d0c0e16cc195864d0efa1bfc14785b906b616a417782c1049a18ec01584c906e611f215fc65b067a0afc49e4881826a06c215fc2a11102196c19e86210676235c30186010bee17f42f78607225a1df437f828f06b60bbc16082bf0c7618e4264856d08fa4c1c02c89278aca4f6232dc8f511f623f419f88c9124e23bc2d8894111e60a3c3d582a3054a180c30082950bfa4664417870302be0904195865b061d2506285902b20ce23e49fa88f106561f42493c8fd067e232447d87ab05460a9415086030c020a542fe867b0b7216a4120824d065616cc01586510eee3f047f8830f02be4664420850b20ce23e421c80c70722107a48ec5150e1613ea484c17f288600aa466c2c120051cb63969054860f1804183434d848a0d32461c61727b523062d9943c917f450482640158092005245dc1d303d91b2e1d486ca917317bc3018476916f050c0a381491b3d22d60498099050522c60db84b7036122ae1d5842e914b151c77848a181ea49a244fd1a704621eba44ec5230f421492155c2ab0b51226631588fc911f08c40ee420f9b1e39640c68ca883b30764107488ba6ca03c2440c8ef122e0cf447f487d867623f243dc299053a268243cc91b0a1e248a439c9790a1e260a311c6270c4618944f148578532215a437c33b067e2772436ca190a122882434c1870306368a433c1cb02b92196a1d817e90bf0f3420f42ab83b6094c00f82aa90b71ce42924857852e2732428c04d046201f241cc0c721b910ae0a2842a83ab07540f946558caa20e2427c193032236b2425c84b0a1614344d8484b9372143c4d94813938226f428489b682574344095825504b633c2095c12b19b11e4e3c98f848fff1ffc65f8ecd0326368a3ffc813031e1ffa423c3411195210e6838de3031a3b5a420c92b12060cf4479483d867a236241ccf0f04ae340241ac2571a05195e32b8d4f04ae3192417c0c7246920b64f9833d150520ae01a8033005e3342414c829145227dc19d898c905320a44b18341139920a619f833d12a90b3639886ab1051004e00982cd02fd20a605385b52685209e4ea82971359208e4e78fd112c91cfe7ea903d02c64d1427385930e7d20762c385d909c91b960bc86e49033183c193933284bb0c9412e48179e1a3d9c15a8dd89027513c6ec480f854607ba1eec3db07b9202e302847706ce000a404c1c10ce1201e1548171063120066f182b51e291ffe6d1819118f91fe617986210c751fd60ba802a8fdf064c65d47e382f219fa3eecef10f823fe23ebc237047a0b5a3eac1df05ad1f462d891f121791f2e87e87768f8315e49f147bd8a1a143c53747bba69a11ea23ac56b08e91cf639e833d068225023d7c2d30546082a3d4c61b0a1619623d3c52703064e6220cc32708311e8606d863b0c6e0fa488a479b8b360fc496392e08cbf142c3ca865d0cbe1cc48b34799843221023cbc23305a51e56285878f22d11e4e688825b1e2d0c2e2f1830a8f0f0f1c90a9068817f02fc0e681b88f0b10fc930455f8abe3fe2362c5b1066a1b147e94779839a072c03e46438c864cfa3bac375024200aa3b6c3cf06c91d7e092802503d91d6e0148753889e0d923a3c3350f4d1cfe2f1830e8e6f401c03890c48e6b04ec17091d6802b0054839472d802a211a393c01525150f7600a83dc8e43005497e4459802a1162385c01512111c2600a93bc8e0f0054466466d802a19b2382c0151ffd1c0e00a91568dfb00549da4393802a0e4a372c0150ef11b5600a8ff28d7f00549b046bd802a4dc227dc01509f51ae600a931a8d6b005498f46b3802a41f2352c01524951a8e00a910c8d2b00549974693802a45f2348c0152181115600a84548d0f00548614481802a1202341c015194d19fe00a8fbc8cfb0054825467b802a40da227c015089d19e600a876c8cdf0054804402b802a00aa03ec01500f9198e2e0854e8caf096412a8c5c8cab096412a8cd28ca717fc81680028c7b16ac304910f27c24122319c1310371184609d81288baf0ccc8844433875210ca2e2c34f2705004607e80108b2b011c5434559854245622a7c6250eb514fe28589d082f702640bd43698a320da229dc5b3150114e61e6943687c303dc1f0452b87364b9a1ecc23125d902261ec8088842f085c98044eb8a2e216a229c4532805138630b91208997185c88c42d38c2e0b4a16cc61705b1014602180508987190c8a5448f879a4f0a246c60f0ebd121601a92ce8477142c87c40ed802a0f0411d80ec885b0b3c913442b844a31ba214c335066223aa20cc6671faa0a648f385890611101e7eb906887eb18b49cd43eb998a3bbc1f18ee887d3051c0a2863a87cf0eec1be858282f70054127817a87cb10642d443e183124a8216bc61705ad0e2601880d909c10e0e00a896680171a1c38290a100160e0a1b6c6490542487a1b4c0150c5a0e542b588d50ea6082482584550266131a1a9d2af025d0d1e137826d1e790aee6b18d5704d635ca12fc323048a0a640f186110b5e1dfc3be87772146) (ReplayFast.packedGroup 6 0x234e57a88d31b552bd69c08191031e3212469c8d319892a0676c8daf03263322531ca6315012bc66d78cc9030e398a577c18719812bb60ab90d895d302349654ae7831a31b2570d2d903712b760e981f295ab0a14141804d0b4e0924126875295a33bfc7a282b51b852b3e154802a959738bc7b382e71e511d4e3a9802a958f054496c4ac582824a62560c031006a00bc63f4a7994f22b0237cc0470df12a065408d7d0276367a108c21504222472561c0450086382a53cc0d914f12b0653c80dd01aa330255ec031006600bc6394a9f953e2eec12d8b8487670ecc80a46538bd6194a55bcab71eda38f41718f38956f2adc71882df1c4d2ade17082e71e592abe17082e71e5d2ab617082e71d4d045e2f7811695571674a164aa7810a1a32549c043152510c606c843095430b7c70549c3938610c2531c13f14c52a7610f82251d35270e06e89c2952f0e7477641d583aa07cc29b8604952b00cc29e83a724a12a4e02280411a652a360218a8c952326e40f58058951f147c2908f62951b01046984a8780624a0a064c8b701912a060a0813f026e383253cca7901a6036c6754a799972035c7594a738cfa1092516ca2d1a92032c65c4a6d94da29cc06b80d118b529ce66080cb1a9529b606980db019a31aa531c145027235fa52ecf650a3e3d72218d18708623582516c0d3019a3182515c3c109b5287e15182a50d6a1af41b249f99ca618348c4455b9ba2156c6c049c3819e352a4dcc04f075e01f24b9c01f026922860ec8ff905b11cd63168ff88e4b3ecc2908fb683a301340e846f9808234d234bc0cf01aa316a0e8c6b50056074416c468da142421ca5642038d76080a2adcd9101ee379a0b5c26b04de34a207bc0fd0e6903d62dc93d681e703cc0b5864716e22de428285a30b3225cc232840526a21082079c647138604fc079851d0a3e156c61c850508ca0f7c60e80f5168a060407b91cf23821a34615869905e2228458d84ab1232142c49042f18a1a142449540f581e6147c2ad851d1872191c23285050b461664202816b0c9202340bf8107258206e2079c9c3027e191c2d185990c92310406d852118963144282846507be309420283a301ea30cc242835d06d61be437a86990d2e473c5a8808d02fe03cc08391c102362c940c7929f18020bc41a58be881eb210462083a301b604fc0288b2501ea26e4038815b17d243145a881810e4a0044178929693732c9407a80510766013c62080db027e26e426d8481031e120c5e78c0124d21a7c1a592ff044a2fa24e1c9c318822c042908c4b08d231424e1c51d0a3e156c61c846915ed204e42588129373136c241886d8eba45cc8d54841876612ac353c15109b5156e28f8c3c860b0ed420e416b860a156c625816b06ae0d4460085a308422fa46098649033e068c5a88b2506060b8426689c8860b0d442ad886d0b46146c6068bfb20a60c122adc55b0b320f04987455b82d646fa182c9dd060905ae2d191070842414c0d1819f02d60c142ad835706a221045ea455b8c8e19244f789d506a241ec47e43058c922fe20b5c5fb0be2130426481bd0c9205ac609852516a21ce41a88fc11802419c181828c82d717ec2f884c10906142c4ee8b13167a30441a88bef060a05ac2348aee82d71d740c4869b15e21a9c193816a860b191c2fd85f10c92287c4c289ed14f20c142ad486d9372067c5a281a31636302c62086470b46414c4ee886d06062fdc4e189ef02c623f24e1c2e1138521b662089dd1636191c2fd864913aa21b417382e10c2a2eac8958bde93bb191c324850b13a2272c1a0896093a30cf419f895293870d245ef49b98b4610824d0c5970b3e10124b9cb7d0a362dd24b3c0d70cca421c96d42c78c2e0b1c3024927924e3d1c10f8f0a924f08841128f02923b2474493822704323cc2493c91d1e3a08747a4491d843608a41128f2692033ab410d8ec691730acc15b8f08916304049f6484197de0b8458847b384524e7a3ccc721078215923b1c27b045a082a363c13705c200f495782f88d7344e4015465b81be06443b1454d8c363f1a2a0c189031631c206fce5701bd1266136879886d3354c6af825718d10bae285891883e30dcc01540c181820a84476890d0682232c482890b03e20bac48088410c0e142c3d991470eee3f041b4946285d7030415082a311da24344858341119624140f889010f66247215fc6c7228d07c6303921b120613342868627220207c2060c2a3054a180c14a85ef0cb60cec19e87d311ae24cc15f8321058a0b0c49e82450b661ae431086070c9a41ac3bf877d02be428c36c871d0dfe0bac060802b093215b431b8fbb11721324490847d06be3b2a24cc7d305460a9401586210c0617dc2f7854d0a8211f4264863b0c6e0b849ec85650702469435e81b51242141c24c4541926e0d9c1af89270a8115361ba854c85d718842f781b7117215b4175930727b10bae2b681b70a0e06c409386210bee0a542b3856503ee0e0445882eb124218d424c48b9927a181c49986030bde18dc7dd84c9124211ec23e851506ce14142a08fdb126d0afe15f86b98cb60cf449e86070676235c14781cd039606f41508601052a17f41228bf90b6602b4326906b0efe1e040af90a30cd2259c35c882f11711ae63e986b8917324f430387d305460a9430085fd0b52093401588b906ce)) (q (ReplayFast.packedGroup 6 0x2e5e1178b969a970cac19888da9a9334149aa8d6a9a8b504c5064ca7994e242a6a1cfa11f3a148477049919322255c18889649a7b47d492a85d49a77189431389de97b3095c74e41cf97b2073c70b4d399ff2074c14282529a6b3e3c76a851d1f2534c67c78ed50a423e2a221c4431a62147428f8fae88873bcc77a851b1ddd1106221844100f934ce2908d1a9a633ec42908fb49a5f051c2908e91154e35da696cd1d26ca3a4a695d0bd0e621e52694c4ed0eed348e91c8a28989b31345134a1f8c2e114450f4d158a3e3e925c7cc69141d2a560018a95090a2e3a685c5a10c021c9c18f4d09932e420c5194ceba6a202c48d9809108412f5639990c517a9339e5148a71150a27dc12285b302c6181c14e906a99b730c49c74cd9888603c2669cb4d19a32de40c18ab49993141423291ec9983372c0c68cf095ff2bfc70b4bd398ee11a45e94ae795ce353265ac31111e532ce6718dbf031a3ab2658cde91d16061c6874cab94fe288c18889f0994f501449e4c4d989a2a1264fca2714520a344e6863d144532260538a4898ef31dc6d68cc7030e3982640c93311ea0c444824c5f9902301e603826b04de317a603cc0718cd32060b5818718ff31fc135826f1a7931fe6a1826d1cd105ae0b58dbd04da34b263bcc771b2e060c6434c77831a06046584c738b8e16a252eca5d1d6d31962d98c6498d70f041de85d498d316cc14c8c65848a41aa397cec71b561cbc70b40d981b2034c6784c5d98ba3adc06a8cc498bb03640698cee98b7509453d4c55850a082410290dc986b000c1d3839b1869313618889f49897167c352902e98930a8c15282530e052076328881d0c9d31169c4841c9887289c4c5930913e931062dc93cc987f0e3c85b4acd84de2b3261cc367041930ce1709316943f287c8a84c318b32168c2024c2b86222552613c1db00552fce3808386979b4d4486281ba80171d74005869e96fb03f49344b0f92a6142c4ae42ab8bfa0aaa57ec6ff0b5927e66608b7d1d6500364fc800c8147187405144338a4210ca385c70b1fbd27e62f78b0e90f744ac5e640c9827e0322413c5ab13f11e6e43d8826822b026c08a440b812a2fca09bc1370815114e2d1879a87ab0f5422946fd8c5a1bf21c9c61707252a5e1d58a9690f32bf443c8b78984b3a6c12b8cba984706e49b68107005530860eb81d3047d307e0d884a7036d30769c9885104fd306e34b8cef1ac60d1c75b4c19a132305628c84229827129425681b88627192418987270c09302617082df1c51301e1368ce0980b33a41398cda980335348d18cc4961f17f43008b0e97eb184c8f14a9d953a3a641108eae97e709f48054bf1844a1b1a58acb150fa52fbe7fd807303dd294e529918d28fe29fa5f4ca49147a143c51b487983022d320d9d22903650bae175893305e22482175c87905e20baa5f0cf931d2a061477a4bdd91e60c444814b3d97ba2cf46d581851b292cf65ee818f16792f766f08ed503023a1a5ecc145027238d25eace951bfa060477a4bd39a423a540c18ef497a3095412c8cb4979f2ffc0c28b4c979b469c10982a305a52f16198832314192f0608091f3054205fa5dfd32b11a52ef66f08dd5056236da5ddc13f1ba92b3e35a8339054e2b3a5d9c67b03e92eae6978c6d030e35125d3c0211ff52e96885831a96cf04040bf4b358a0a28b62258500864b289c19289be8d2f1a5c5164b2f965e060c0c08c7895df2bbc6c88b671cb52bbe5778b6703063202577caef1b4d2c4e5898eb295a32cd45684b9f917616a25cdc6b505b12e165c28edc972f075c10542238446394259acb351b820ac46d8469781b21a5a5c9c1931955270e0c381891a0910c621889c297230ad43634b319eba2cc40678d7696632cc47ae4b439d2e060c69146e18306346a1a3c0810d19038e37080e285770d1c15d8b431ead2e3622592dc95db132c5764b8b9dde37cc0c68d1a970b342c0c68de697071b1c7094b4f9e9e2d3c75b43d397060f4c63b81911b852e0e7588cb9032636725bec2571d412d668d382d69663391c7bb8f411aee126609d849887a706340c78ce680d31674034409d87a60272584c34b05ad2c065808b091a0a060c7434b09830a2c220eccff903b20b5a593cb591d6d2a065938a8096232c445be8d9884472cc4111818318ed2df60c68cb296f70b843384b6b91d20cac46d4b67830206346554ae795ce34ba5acccef031a3722407c5970b3e1002204c5970b3e102233dc80f1dd507c633d81f10ea51ae690b88070d71203e407816c96a33bbc7c581911a352d3e0c88cee968f03dc7a74b4384e63c8a5a0c4ef0a092cf60c48e5e96771ad477549e38c3e188430e89e2966b2b4415b82b31df92cce90b802a89330b8c24c46f980861be258bc2a305ad2c4e675818d1b8d1b868568d950306321232dc00924ce000c82d848516261b846038b8f17b62c5c15a92b28a83369c0c98cc081bf196c06f8541193e3612598c2231b112cbe652818d1b152c9e9be8d09031a3792592c18f03223202591c3250666274a58dc07b23912c4e0018af315d605142424b118302060c6444b0f801a0b145764b09832232ba580ced5198a062c72f4aff993606346c14afb91c624c41938904868f0d1c15d4af984d609bc6a34af79b8e0624739410582ae04148d4800c95eb3bdc69181911f29) (ReplayFast.packedGroup 6 0xbc63d480b8bd618042ff880a8fc71804a3e82d8810f31ec0438ccc8f3b08dc5d946838b0215fc03e467f83a64d4a331c08502dd032e33180cf0196328a331cd3f01aa31621ddc3bb10a106ce1fb80f323b902fe453881510a612343f840b78b3a175202bc2e10c21002e02b80b7001606cc3ce867f0fc605d46cc8873017e48a40dc8ffb02ea36640b892170cc61a0c0f88373062e104c555466385d6057c5f48663272121ce175887311a502fe03892d9017d21ce23c8373011d1f8e3f181b28cff19fc0da82eb24522cf23cec1b3016e002c439905717c224cc47a879d06823e92439c1b3016e002c7c9815f0fc6198a1c4c44f224600aa1c1c383179e0e221b0c5c124310b9e1b08d82836702dc00582e710e64b54691908f05d60cb459e81b3018e1b2c743816314e20cfc7c1487380160b9c05b8be1190113ee27d8eea85cf002c9ae82e71a46423c175832d10e6204c30b8f8f1daa2ffc0a388cb02fe04048e191ac919701fc04680931ad636348509089038d21ce005935d05ce348c175908f065a057c14c860f18c91b2e439898c85cf02dc7c9935d016e002c61e8ef51ae606440808ecf1a4103360468b668177058c74340b7801602ec05b9057146203349a881af0d962c0449988d1068223d2066c1b124522cf44988389154d02de05b9351160224cc48281af018e232c36540b78d1a3a1c7c78ed51ad6051c06680b7038d02ee0d6815f001606ac60d87e3242e198c7c78ed51c7635ac7c18c01028e033417382e1038e3cd47b486ad045e421c05d820a8cc7198c5e79137066a27d2331c9311266246c49188f5071244dc33188d0987b24c4499891b186721644914c1b8d1a3e3c76a8d6b1f06051c06681c70d5a421c41480bb84ce02ea5e7c33507051a363468afb866a0ca451349f594de297c54289f51316198e1a08662864b2bec5e7832498033e3c76a81471daa38ec6b580cd19da071a5e7cafb065a0ccc4d44aa79f1e3b540a38ed51ad6033455346cb882a106c7ce8e8b1f4239047cc848b0d952a9e7438d6b154e3b52546d423148d27664bc898b10b2260a4b3c5ab276d232e19f88d0914b0c444f44835937e291c0968a7c8e33281c524831113b11a3698989308d1717241ad462386aa0b4a1f6c61f14c10e2619888e2870724c419789be827b183c14c906a81cb04f407241c381d60fb2072c1491c1901760a281391c65016e66a8f11106a3d32005c05b0886174c02d862300164d74221835b029e48a40db8b3d01ca104c17583831f5a352474a8ef51f6a37f47dc8047073e051c113838880b7188c00581af00b6070c1aa92290e5e34c459e805d1cbe3bbc7638dab010a03448db83e080bb033402e8d2f010a3a4a344c0c11dd5070e2e9805a80bb03343468d2f028a3dea02dc623035e002c9148b3d114a34c46a1918108621cbc13780bb0d121a2c84386d10e321ab4465828b07be016c02e842f03863bba465c34723020a2c1138d330e4a170c9d548a58016188c1ad9229167a06bc0a7843d087e19bc14282bb0ec7232c46b831111911cbe6bb8d788c47002c0da800b03624d44580800b0362106c2478622868f2de41a38c3c8c471cbc9ae800b036210546a18d3108361bac2838da3242e0c64518879d0ec617dc59185c1068215ac31188f311f640ac47743eda366442c1f6472f801606d400581b1082a34c420d848f22e234ca342cbcf16f1004606d8010868f1484623400ba6ba002c0d5844326de06a40d58901068e48a4469434785d63bd47da8d7b028e034c1a3400b80161a1460d84428d0b002c9ae872f27164d74005872f035a358c6a18d3102be36441aa88a516a20d5453685cf1a5a1c942908d77198a2a3476392db005e4c2c34248a5839e30cc7778cc518023bcc6a68a8d1d8e0ea401783eb12ce08a44524d919a6634c26b1c00b18373f8c80182fb172f10f421f900e8e5f0404046936502fe485c6cc868303e20dcc18b84111555002e9ae800b0e5e234c48082eb1c9a3bd46fe813920261abc34791aa8e5f002c2218d911ac5002e005938b26ba3674005c1ad26ca234c0058d311a861cbc1aa8d328e5f30cc397400ba6ca234c0d68411081a002c2e9935d06b62e5c1338c1a972f368c324879d18e62e5c15d4da397f2329c50a8bdd0c0e486a6bbcd770a4235326cec47906fa0dcc046932b218a0d6c03980711b32282c0bf81ef018a0bfa6ccd2171b2f201c0154d918872110a005cde11ad63e3c76a8f871c7603341cf848b0015363e91388bb269d35267b28f610a3a3ada480cd211a3a147466248a58442240439288a51d45306e60d8cc51d6e096476a4c1b9836051c09c8e4a98371a5c60d81c30d5a421c6a480bb04b231b2619c1cf14da070c35690871b1e14847238d7718663dda6c7cd1d25b635e26c6c0d3019a31b26c2c5f508ed360e02c84249aff242c19188e89ae73bd40c78dfc91e3189431388f0964710a449e493fa13e2c8c6b9833f127d35f6a5289ad065a27126b9cb231331358e075919c8c47188c32c4d33a302358c12c8d331989358e68e825922fe3ad2392c7251ded33b698b86ac99ab3354676825b1e01335612c825519a9358609d8e149abf188c32e4d2d9a5a06447794d5784964c420edd42f04a6076c1694d53876e0ec41b24d4f83ce0b4a140c5a9258e50ba104c2090501))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdcc034449b8572480421541e5857210ac9008505025a0cdc518808f09360794267833514bd133e19a884f1152133a0f2c2b90856480419b8a310936057c04791370a0a341427681e489371414283908f066a2aaa215c2b90c920e0c21585b90936297c43f85b31a160f3498e872d049e25e42e0923b1366297c2dc850721564d4436591ed1872296a24dc2b904020ae40ff849b08551b2e1be884a899f0684005449b8c4a16e41c18649099e13b40af86cb0e821ddc8b688a9137e262c5378d0b0b82111c8768e9f078a1e2c38e8439263a09443de935125be06c420f812709351ef69dc836706fa3f3c53e46cb8c4a3f0432c85c11306111c87e44ed89da1ddc8b6850f93164fbc53744ed8c4a3f0427691910cb1133e2dc85070f7a143c40990ab08720f349a8840506ce0df41068a6a88570ae410082b903fe04b42158a5f136628dc4bc860f080e277a215c3830856202c2e08983128e262c81a89708857141428387bd0a1e2fa436585b322da222444680a704861dfc6758d1d1a0a1b0c1a5835104c233e466284cf0855202e312865910161e2453788538cce45b2427cd21014e291c42c8a3c9097184c9b5480b8a1e408454647d58532182c2c8c6450b2119d6223941486c717cc40542b995f61f541b182b90c2e2154514828f10a6112c33a85310b6e4f444259065207d19d622588551096327a15cc3631352215c513860f139a28a4179884f144616dc30986750efa1b4c37f93750571213e729877d0da60b923eac36312c62bec51489cd209a1e243338a271ca6288c33ac8531f8a33321b1cc4d06c627dc196916d0eee3fc46738245283e1d0a237d41f20d50d8e42787d50c2e34ec237832d051e18bc188860710a620c44f98647089616f42d983dd2432141c33a93e911aa0a5421e8362909f11bc14783111062214c225884b8a6620bc83284eb0a2e0e441f747d588de0a3c1888607133a16cc14c8675865a031c141824120d6057c0b18fdd13d111be18888c112a90fbe36a92dc84d32cbc427409181663fec0e191dd07de16e40488400825b04b41348931123624cc7ee8c3284d304b461e8179190104b6134812d0932212c24c812d131109a61a7826887cb06c420a81b484d31f540969461093209a468583371312332407183e508de117c576859d22dd09a63ea812d09320ce44c4826919924e2a134c499025a1f541908269238e518458d850501c605842368157059e0b140908a2b0e422f8405b8c4521622a9c9fb841f0a0e077405a8ced03ee284c33a89d89313471c05993511ff60244a308b1b036205444208441083d212e06f846916011f560968fdc8f0f181c1f6d20f22d909a630d83ec825b09a48e390c528c21264096817102ea05e490b802b089e332446991f302ae440c26d85a7215d09a6096833723e60c54a3087270c92471c862849906960d3c3ea8b272166409498e812d02f2057c1348a61150a29c45248607088e1e1a134c12d02f247cc8e390c509322764134826f15ce06b45ea908f17d2212c05386c5190a0ad467c47d582f2471c8628cc887cb038c926816102ae48c451581b1036a02dc66983e48d9f0544367412da38e431457d812d09321f54469816108da100c4c48c7a8fab471c862812d27160d3c1a591c7025a2c6c3ea816102ae04043908be126ba05fc049841e8fab0ce457d815f13122a145148a490c0e16c43ea4989825a4d744294835a1a61a823e0c1570d9f31ac26d425f8d9e1bc2096c46908ca119c8e394611636126426487c1218a47b457d815f0a0a191c35284f5025a2a145148a490c0e16c4122909d20d504b657d861b025a3134303916d0efa1bfc31b863b0ada0bbc9f1867a825b2bec3f881f504be281c4d4812d14451fc62db8b9f0391097e0fa88350c36181c8b689670efa178437f86370c760bbc9ef89470fe2097c4c4485394260c446268cd513d11f0623291c7218a47b419c91c7218a0d3c1a5832108d2057ca3084990a0a2d0432386a50f82214c53f8a851452292430485ab0fab091483586c5052a1f52429c46508d22b04264861b1a5e214c5138a071446181c8b680a70efa1e0437f86ab0c6e06640cb85750aee04fc6378d33105233a23e0c46508b6119c0e487c10c5e230a697cd2f1a6713ac42093489a5f313418889670bc22552509ca13144e216450d4d2d82ae0eca452c8a514e1348e518838299db232c5308a8514e245b422391ee99ab21644ef4ccda0821c62370ceef0dc23a4265fc5170a092bb63248aec990f4a1c5b14c7d8bee042263dcc8926ca34122c2c5850ca120064008f6a90d33e4c2348842841f083c4348cbf030231f2600c5ff0be63002427cd9f1976061c72a4843909e210a555d3651f262aac6824c4388b2424c2d381dc909f213c663818f190d306e6218a8495c32b840db4a2d82d6063460340afa136467405780911459300630086a527452f8651593889557029c5f44499a6b22aaa067c0cf09312f3e13782731e492aae555815906b228ac9c4945f237d2ece1028284921305dc0b9845908ca2422555d35915552d9e7408dd9030e33f2555c1a702b20d6451583b313e92a9e33e875293eb4e2420f49a199e637340c38e7a920b02dc14148cb94e2058c514431f863e0ce21f0c031223e0f82453c00306ce2682439cec71b560ad475148158062) (ReplayFast.packedGroup 6 0x18dc31d86591156170438a87e90fd61eca1d0c60b099a18942828f8f238e02cc68283a111aa0ad40538a0c87431334286862510b20e84063828f246a1cfa17ac6490146182c09684cd03361434312820105ea0f7c1e690610b72342c2d48251049e0fac1f6844721fa1da431b856d1882433c526880712810fb64488893130a170432c878b0f1e1bfc334889c87d719241e690611a1616e42d4824f04a2182c2668625226a1cfc3be90c70dfe47b431b856d06e6433c6cb42f58c16133428686250d460fac223885921fa1b0439c87690a4a148c31b863b038206fc1d582f507da21c443a907687db029ca1185b50b1a170413087fb0fee43521f5c505074223544c28d0f068227b21d0c60b226a44043bf877d0eee149429186c30dfe3f040e081bf0c6e18ec32c83ab05ea16342e0896f0fd21fac86a9384868b0ae481c41f5818e14145ff8bfd051e3d3c91a93d12756489c9d3419b825a143428b9209067213340cd81ed866a23420cdc51707ae3e4492387611636517c3bc8868814707d409680a3102627148bb8825104226f4303877d0f02187c26684470b661c7437f8669098602e424990590c7614941d082dd027608a440440a3825a07d438481ed01460fb42b68c4105120a3c266819b0a121bbc1f5913512d61dfc3bb87810b66090c36187290cd21bc4130419b8e1229ec5109177048a1dfc3619063217229da051c12d03ea07b41ef814b0c92418498e8201068a094412788070336187c266860b014644d43be87810b221bfc334889711362272051c02b132e0ae40f88a8907020e4454585bf01451646223877709861ca414a90e724b10d16324870902964c74867824f0ada182c7dd87710ed6428c333864f22be0ae454442b5888e0a640b1859083db07d409687090a0a133415a81ed0b260ce47c791c7016634143a08509203a0fac50742b5902624b44e241ed8d4604b40fa8709099a141415a92171f1e341458d81ed1e26029c0f1825714963d3c30985cf260d0ad609681f50e1208043e886a306021334282879b056a141c1a28741014e293c8b687770f021ca433486f1923649621a2cd0f06a20d2c1a78cf918ba33bc179826f04d60d146368ce30de210540d7841b244e346c64d8d1919ae0e748dc42b58d46141415a87410a120d445e991f30e650ad635185051a4214241a8834b0486290453d888919f21b148f982b519091e6e7d08d1d06a20d3c3a08ef31ec214240c1826f1f6a3a4c0d68d7883eb256c28b92090e123f740af81f5135a271412285b30c0e1e6c83541f5825a1c2428b920906724d741eb87851fba4d940af8647029613343058087014e2e3c5274087a48e340c58d846728be47cc232807d0fe2056c0fa80868dcf0cbc122829902c61b9c187497192be285c2e0945089d313a44b4473f8c1613342868625226a44043be85230dfe109c9d88fba87db35f41f689c522da187c2668607241d0fb66be83ed0c3e133430586370ed6199c3278a7b0a121cfa1f6ca330c3e133430583ec92b7145c84d425d942209744bb4947934a0c444cd45939466164c53d492d937a40744d749238b821dca48dc1830a4916162c2902091ab029c51f46a3a6ca45d43514675866a19d2468c32f065226aa377ca33053209140b1830f0dde4962384c4290e1122361378b26911314143518853036916462c8925891032d9459c8bfb0306148455283f717ed1f464cb89870fa225d242acf4f019e3cd2429d23101c5213e01082b890973adc73b818319dd202e6ea8ec7031a33e23eacca31ce20f8c73947bd99e64d2c75e4761a6a242ac6754741814e2902396c52f0b7e190a384c32f13891b2e19a832f13751a8e05880b326a219e600f8071110119d619789b48c97192c32c420984920822330d0811a1118ae36a86788b27058c5348a4f138a187c2238675294a1f522c7c6070c6d143e0a7810887d7181c30f829907d644d212ec61b04b913b6188899e89d30c444ad44e78c364f1224dc0b5024e06ea243c8530f1110ce18889d687d71ddc394877d0c7e111c2c7433386660cb44d34361a3da37fc85b430d8c264f8a0b2cff10e520594185c16306160c321a4c19f08410ae62dd86ca855f440c35184ca83cb19343bb872902c613a427385930bc641aa0b2c9830cc227a2096c12d02ca30f20b4d063125905960b29201025a24c4499891b0c4a1efc471860f03ca059469185b3055e0bac491816912221c241b088d0855f3f740f2c12d1262238c499891b02be05940bc89231a523f620b2cc81025b0ae40b2812d1461066e3248507263a42ac1279351128104b615c81e514c204b40b2920102be29c42238a850e5a139c39886070f02514a0b2c1e5150a16cc096814b057219244e091e521d64c7412789f70b721df45308a71088e2a144e0863f0c560a5c0b286cb14fd04b60f28a85066a32245248a61057204b40ff8a710a0a066c4e0833718f628c20cdc447066a16c431f860f28823ff43bf877d0eee1e04283870f0e521aaca15916b26f633ac213836702be2ac46828d1d0866121c1f5819b0ec20d2408982af26e510ae125828f21761c220f2c49b08560ae40f291371462057c27683350a1e297a276c74109da297a3a0d16d09da1ddc8198a5083cb079421582b90e5b141c85580c320c210e419b92172022201c9a8802b099f)) (q (ReplayFast.packedGroup 6 0x7b467f83d302ee44fc0ea835b07da1ffc625826b05562644838856f0a7a12b470e895883ab337c6dd818d1d51050e56e81d50be631ca05fc5c70076145490481770c8e015463980bf04924db438540bf83da0ce4106884307a6057c01d8253285e075c2a5913f0f1e147438740318f3600ec189851524120ce41e98a81044e210c0f6848314f202dc018826704fe0a2c1ad86cd045e1c8c975820d02860eb415a84d48063057c189803b0a2a482427a87830f360ce40f68a8107a6089c53c803108ce11949f180bf10860ce40f683d306b6488c32a851f0e1d02fe01d81ed23261e3a018c815007614544219209090608340a183ad056a20a405f82da800300c401980011b6236d40b78d268f374c941898783007614548b8922e8f1f156c42b88291836327c655860912ce43ca3c1c3130076145484d404180821c52189c505062611c439b91ec8e1f3a7412b8cbc86270c4c387850526ae3102189c03b0e1e1194282831323d91dce68b818d1bdd0c4e233844926a20d6c6098339218a018418947558b724e24202470f8b0a1c3a3a2c73b0e72199c7e0864f0e8341fc3308d09209a25a238ac26f21a91c3e01d84490a0a1c5438784c10bda18b423e837706fa3104966835a8e7f06a4855471580aa141401d84490e1e13042f8931d062a0ce2387c1a90ae11bc61ac834f036a48c406f46ef841a18d43de436186c232da1c5c4d7071612fa376d217100e1b12373c8c70d720c6c1c793288d8b00ac22a91648bdb179c2f684c083eb34140fa8e868d8348c4a2c46a59d161a8e77081831a1d1a6e74986819a3a060c77946759bf23dec78d8b911c9519061d4839d1f55127e254849e8baf35347568e171d8e033c75b45939c2e21cc7638dab0d8e3b822c8c51b1d6916369a881b88b0f0e3c25f44ed8d7a084a0c0c1811906060c6c94181831a0604656434384d60b7c1a1436186c231d40c18d8686c306340c08ca0865f2d845c0863516e9032606488b706c103960a380e4830f20a40c3812b00b60cbc28d84ec86c33b140a081451b510d2681191a6841b0d24769418786c2083428d8e851a06061c6ef41438b0e36840a18ed28b0f051c09f8dde8b0b146401d455b9382267418889a88a832a8470644ed95ee156c0c48b9289872c942a0446f966e2d8a219c7ef1b3d0fb6032806305fd0fae65e8bd91d610ac645c8db50562373a1e3cd691c72033c79943a184de35521b0ce831bba061c68043499bbe063468143459ad6215471d42f791a642cc573834f11190b3679a8f8304e635aa15ccec9031a33ea15ac51d0a363b42138d2171415098e09b9173253d097678f8d5a841b3a246f181871a0d07d60c38de083cb0d24768414d829a1a6a0e2d0fd10b5066e7c685211dad02e67dd80b90ed6161c4c740a3888e142426140878c161fe201dc0a3025a19d401d80870336204c4d889b50c36181c2d9868103ca17044d282011285066e09680a3010e00ec33a861b033610e40fa820d0dce07144b880c7051e0a0c42f8c4127a209241a241c5825a028c33a803b010e186c0cd81f5041a16e483083cd0c92080468585a90482093c0e2897f0b8219643c690a30d860ae453285af03c6098c7e741c58c16186c89a85b304761a04880877f0efa178c2e085bd21461b0c37f87e50fce25f4a13918b12f6457c85c857505ee0712106c43914ae08343b980c7051e217c2de8c4127a229542bc903883eb142c52b82710e8a44d20cdc12d0cea00ec305861b03360ad419c81f504ba1b9c4b842b58a0a190410086a3041a0ad451c897f014e0f1c2da85c104862ac43aa42b5a26a16cc340914522021dfc2c685c10b7a1c3c361896d12fa1e9c3629385084e078c144920512f5083652b892312ed066e28286750a0e142c3b08a35014e34145598ab506720d441a78201111233146778d0f12ee0c5428f8d1b04de171c95d8c6c810f028c01d812d0a2e48244ad89470a2e1d841eb8785248e482419c86470cea3f740af86a50c16066c1068087014e28e46348a02810f1d840438d04841b145c904851d1a0e029c2198a028337066c14c8245061e1bb480f86ab0f06065c7ec80a71471066e5018a17014e175a01dc67514d226dc89a877f0f02066c01d8a59136e44d43bf86c32146183c2d9814b04e2079450c8649263a090412782b914ce08340f1826386ce4ff413142718a0e1d841b091ed23160d9c7e78a5280772964387812d14d216cc2828a3b014e45ac166939906ce286421382010d4600ec4c08d0515620d3c121864304e233ba0cdc9b714d2183c2d986750a2e482450c8299048a11ba051c12d01461434312819b056a0e84266833511a226ec22390fd0e7214940c28feb0b8208044a443a1856a028c0cd812d07d60ce41d084ed13550e86266850d0c4a2164303916d0742204440691010efa07d429285230dfe0f7c3d043eb825a028c286819b056a133431282010742206c40f89bb1292111c2e0824321fa1964467942321da3fac36087390f1607040df85870306148c38e826304c2124c10f839d20ed0e86286862510b2248c4a242f58b0a111c3e542b5865e0bd419c80a30c1604b4266819b0a1a18941d083df0b720fac62d8447056a43f4430885d0e721da444e43eb8c161334286862510b244d4880873f0efa1ddc2928523051e1bfc7e081c1037e) (ReplayFast.packedGroup 6 0x13da376c5c3258d1b46251841e8d5b1ab417082df191e38040c18e0a8d5b1ab41718ce11d56060c73446cb92a213344aa46c38b6e4daa35cc13b02923852356ce0f192a060c702469fa4fa2a645b1819315c519562428b6c8bdb4e9c7a745e982de1cba2ebcfa71f4218d47b8440d881a31ca2c9cebf05c63aaa029c0df09de234a000c05300010bfe03c807b05fd03961b3800301ca471a252c39b074a30b222ecd45149d0396252845c80bb039402e8d611d8916161e8850489d3113c13044c1975e2c7c56c80cf17c911ce39b8f82862b0c544d043e798820f9c8f643d1a3da11c49c543a18fea1ae212ec3a104b90eee22492bf0e4213021d8c26f04d613a21d7cdeb031a3b8a1d6d1ad1d9d0e0e31083b082bb057496b42f785ee2b2c71c82e31e6509e66ee8d01031a3b42130c37d0c2611f20c0c47102020454202411f8302047a0f2cb1115e1059671f8d711ede3cec0678f548143315c3318c8a807720a41e887771f8205948b48a2880631614018803b06b20d3c9b6838301422efc918810123e650ec25f85ed1fc241bc0eacb3302fd0286018834f0b9e0d641c1932b075a2a041aa83bb04521ffc2c2936d051e17242e9828900760ebc3239209189613d42d481ed048209e440a86ef0c62075402282df20fe451c2d9877f0d864e1413080a103ca04c426b848083cb298c89e81e5031a37721d7d32b0a0a1cfc9b685e9216e47b41d78480875b00c41c1932b02be16141ac936d051e0d3c2e785d3007648c4234810108e650ec25f844908e218541c791ed27c600ac90b81ed03361e3a1c1c03106b216140db93510de10c96374834318120c9482d874710750d0e763819119f10c9634f8c090c6a04bc7254315862a062c0c98d8a862b31e40c48ca485ef2b2c17082df1c49020659883250bad00c601d80311fc202020a0caaf181238d2040c585010200c401d8655075a1c3c0a08351033e515439b870907060bdc28586ca85ef37f40c98d20828300c401d80810b0a19541d6870f0dda192418084831016234c593936d062a08943938c5d028206a457382f705164f2436441418282202c11290b30e6606e457f82e1025e1a8434c86d10de61ab4145834304ce32cc8d38593038e147c5c585c725751c3e1a5835711a51bb61d680810b0a1bb438747379ed23d3c6b58d050e47089456646ed875a00c401d80810b0a19541a89455033a067c0e681cb0dda135c009821503da3d3c6b58acd1a091c3e01d80310caa0ce44694141828205145dd41419d8e05046d546ed8bda449a32ad23127ba401c08091f30e6e112403184bf0bda130483784770be217cc9c580590b6e4c8c9f6802b049e51b22f4c4d910cd13a65168d4687fb2b346b34325a3021cbc2908e4b1e86033c7bd42b589d2265a040c03b0b0a17a41a88081056a068c37342b5863217dc18d8251118e1bb2040c3ad0bd20d441ab803106660ad491881a319620ff45d582250cc605bc0408cae856b00c42f4835706a20eb419985850076120c15a826703da3d3c71d8d051f060894170813b01aa20d409742b58caa0ad41928d05234e4e92199cf691cfe062c67c43258caa0ad47c98e3b1f063cd4170826b161e20a215acd7d064a0ad4199850b1f491b0634190628cab3d5c15a8f4e8bd3161401881b5036e4d44429458390f24c722a5d10b050512c670b8c9b0306381a219c2190cc50cce1998c5a87df312c832870a87771ef49bc83ba85730ae46eb43bb88663af2106c04b096212e425b876d184e18120c3cccf042614dc639403180760eec282820d009a00c47ef819f030e0a0c0eb870a877700c40e581cd075a08342dc843927720eec62043d1a2da3132189c8290626149a106d3d1030f083401881870a0a00ec28a85cd1fbe067c91743b18c3a27fa0c3c031030e06940d190aa830f00c40c381a1033e42aa0c3c03106ae0d441d6820d0b9a00ec2e181cd03960f4428c9061216e30fc9dc8cc925ae1ae4238818703da2d9a106c03106ae00ec10681a1033e3104282864708a213d49238425071e48bc62583ef0762171c2d48c210ef10e8613583a0878f3d9c1e38f4a856b0ad449f44d585be38aa1f6cf331e9609b46b443ad807614643b043138e721d147e086070e810ad6179873c84bf09ac5874031807600c4360825e83373e2415a819a85b714840c28b4885572d7429081851ce9097e12f80311fbe00ea12fc0310076141412f8519216e12aca2c425f8a0a0aac2e6803105b6088c06f8a79069609a412f8338854f147c28d811e84bf08941078301054e10ac877836104d60d0c12f828a85b700c401d8fdf055600ec282844900aa48742f4861323ba00ec224910b00ea01cc3c88582855700c4106c03b1fbe050e6208504806300ec1898515241200c4801833906b500c601885c30b9a15b43c1879b062613d401d85152412057c19c814326ae0d6a0a1c03b0a2a482419c884303da191c02a820d0b520ad4120855b189a1c6442b860b22da16c4835877d15fa273205fc04f06be1b52018c7830f360c4c27a803b0a2a48242288647006202fc0a1936d189631cc1248909082642620a1c783062613d43cd8031017e119c0b9803b0a2a48243238143009a48cc6259151199e31ca0a1c3130c8e00ec22884f500621e0c3cd80bf08ce171c23290c90286145490483391502))) (q (q (ReplayFast.packedGroup 6 0x40188517069618042cb85330a6a0ab40ae88ad0baa0b5c97286b7035a4d4406480b082bb16842998537082a10e41418505042613045e4400186a2000209bd1a7162e082a08fc70f0c5d01fe27b93ec8083054442092d3083d001e8b9813680030c840188507066e000400382c9059e010403f815d0c8e047c234834f02de06bc14181c308d600ec0f28b5d16d22cb455f8a9d0cc507960f2820d0a422f7c1128bc2841b2f1c1128be283cb07942908bc318162d143318ad283cb2f1c5a48c0d0cc62b5a0e1c6470b0905be32381b126a2161208fc6470b46166401882cf05920cdc19082ad0a0e0d3c08f81af050610e4200846d068e00ea08fc34f023d057603f80012639047e0d89351016101fe0208031000e0b3c164834f00fe191c2828b79169a2f2c4938c110cc6060c56d9171156901fe65f807e8163212c9bf86a502ba12c203fc34f008200c400382cf058a0b240008617124e05bc9a881c3016602c408f8075004601fc376930706fe43c409691810bd2350a0b7c0310c2e0ab4425937f0d4a057425881af023e1b84096840d0d35047e3a38c1f1a5a047c20f415d81ee32bc12b8e64823f166c3e04073893a136a020c1ab000e04040188337035a0b3c164800106420ab42838041069e0a0c2dc811f0c8e03340bf8697002e01fc0398469024611c40c084411056109c2e68215065e00ec0df815d041a07941708b0b02de2aea0f2d07f0c0e1d1429184d103c908365dc816f15910796338863500862ca20aecbd7181a18d460b411f8b720404800817f013616a2040c291088101060188b41000e040419b81ad059e0b24000834f0082191c0bf807f00e7249c6088adb02de2f2a020cb4126ca06ac0808517141605fc00b809b0a3231cc01882ad025a1c0c20f85c31a5a46043978d4304de0ff2003c34f000d00f628280b10a2a25ca003c03d000e4d440188617008201cc1fd808101cb307c85a40818082001c9a881b1000200f403983ff0062185c36793af243901ce00393510a0a02cc05885150cf10106003803d08d64d4401883370c2e2d048628ae9243a30648e3403d8002001c01e8583000e0d2c01e8031066e431403980411d9e46d4505810f05ae2fd40f740418002001c800803da6a24d9405980b1003e01c40d885190269001e1a5834f0062001c28b8505008209a41078001044600f40d78283263a17f416b91a70a3233241b08c5f023e0b7c365403d808200c400385170a0a00f42f885fd05ae06c437591ed1882106c8d38474807b000428b803d000d01060038001069e13bc0d581ad168200c402085a30bfa0b5c66c8439199231040ae841e80834c745a0403da63a1412000c031066e185c2d2803d26a20004162808108c2010430281e5036102060188001058a0b2401e910b00e216942ce93ab03864d4452685a7066e10042318081036203fc25c8134810316742d281c30b4e4eac200846d221601849a892c70062185c06681ab020214541c480810259000601e910b0b4a16749d5803100020fec07285a50b3a4eac1fd910b00e24d4452692c7066e185c1a581b105020a941068202850316942ce93ab07f64d4430b828105ad080e30b8c7c81cb00c419b861709de3b3c8da918f093a471a000c5a50b3a00f452680010386169c9d5840122164b1c01880b706960394827820305ad00062ce85a5007a070c9d5910b26a22934963859d0b4e100405b834b0002080e0e9854717dd00060d58a63086200c416b8001054646d428a80bf025a471c37c91810e5e350c49387150cea19041cf8fa8807b0d3c01e41e5897248a201ec3e5007a032628b8584808316942ce84ef116100f628c834b025a00c419b83e507ce088c10782ad04d2089410182a3058601040d780950816298c12986ad04ce0be439386dd01aa070434c8c71007a3232020cabd044609a4112812d041e167434b81b10d9e047c064856304ce0a1414586cd0b2a18d426881e500824ba41b44203844609a4112940100620ab416b83d9035e02542058a630e8250bc356836104ce18bc17c855104061b721ecc03105ae074c1118269025a083ca00859d03621b3c08f8563049a0a141ec87408ac70894129807f02de34942908aef0b9a18d40f243e78b4a1674018861709de2d0499181ad271e1bbc5058253050a158c16b822b1de210e490283e68ac70bf4915856310be10dc21d866e87cb0d3c3648031000e0b3c16282c90b4a0cdc30b82ad1096175c1f28c5d0d721b8625c91628d731a949bf81b10962102c55780f70d7209ac73543e5a45204b41f2869ba8de1b84290869a8baf169424e85d68e8f12740b046c98062001c19b86c88e1f055c1d98a2b0ad11b262d2859d0202145c9f6408183ae02022ebc59d0f810ff634b870f07fa089414586c9210e175c1708c9b26aa34da387c6970d720ff67b8892707fa33e235cc6b90e4d001e07181ad03560d3c003834b1015001e57390b3164e09bc3878225000e05ba3a0c5a50c2e0b5c30281d3089d0a062d385a50b3a0a043ee828481cb01840728373159d1cfe0c18ce28e7b50bc58b82528e4f0894145909105f11ae60a286b8894f129c36743d984d2167425c83d90d9e079431a811e86a70d4c802470f964e0894859869705161b3434e805715fd1bce227847a8de30e8c33846ef8bfa04349f644f78c8e) (ReplayFast.packedGroup 6 0xc1b3928901d21804298853305b20d5457287a311ca239c948856f000a087c5818b9906862faa074c6010a6214dc018935305b103760ad8014811b0d3c007403d8b9e003a016c02d039d003e00785070b421804299803d037a023406e80e9084e11a40d081a506ae0c5c0d39265050604b429387391f82052c8338d5f051a0c4c1818aa881d3165c2ea80dd807a173408f408d86a200f6007846901d20d6c01e80e9001e4a04046846b01632a7c16d81f0811b165c2ea403d81d2003c00180350c0214c429b85cd02fa03740c2808f0356511c169808d24622fb4058803d20ba52620d5c5310c0214dc018944705a506162e68185114e32fa0c2c5310a664b341da85cd26a21ada074c00f08d2003c000859701d21754208834b08d607940f1808f030a000c01a85a10c020c7c167828b011a06aa074c00f00022ea42e6816f01d24d440d7834b011a023c2e680dd02fa000c01a8bed007a06ae82e949c82df000c1b3859f0b2e2d0491e8404801f0154007859718d614648df41558c0214c429b839f03e5003e007835b00aa003c0d587a5186a05540b794af24f6070c00485970baa000c01a860105b200c42358105055641720d5c00f00aa180429885330782513496687d7046e00c457280b18a6214cc47488e511ce236431e814a801f01543d28223186a000400180350a660d2c1608b4103560f7c00480b124ce0eb47fc927b21d212140078bdb158a2bca1d6d2670162002461a8003006a023454a865b16fd0b0602a82230be617fc30085f90b2e17ac2ea816f08d61054343422380aa0f04a2685310a664b340b780b1001208dc30087d7042a1e9400185cd0582083c5a0822307be1952140c60105010e960228bb5173a18d45d6439f83863baa1c4d47d0c450dfe2f58c0086ef000c1b3880f22e9047e2998535034e146408f436997922ebc1368ad886c3000c5c4853d18050d1e1a38229043a2e721a3cbeb04362ed21a1c221150d0cbea46852a864b2ff45e4825517290b6e12a825915350b06001839b074630a2155c13f02722b7a145c00306ce14c402394770f850a0616b833884d30b3c0f94223843e000c01a8b4103560f7c32d421f827e0514575402d82fa4a8c01692311632148458e420f8b42180418f420d80060d9c2cf8597080a244434694a083e32a8c12b8b8883c700145ad80d51531073e9548a988387000c1b385970a6e08d48a640dd800a2dbc06e8b5a830b1294001418180060d9c2cf8597080a14c4a508b891226078c46e408d811a523c10f8b86811f023c4ca8b7282fb000c1d183a5186d053e6278c3b0a3e2dda0a3c23705a5047e97286b6820b2d545b1825b153103a60d885192451039683f8661211903361a88eea811f05240a38b5e811b523c5db407f8b3e14dc29a817d0d6500f60228043160d00ee6439287165606245714039966e11bc54c818b1655006600c8001006206ac89d80190356012c0008031011a00f42fe86470d0a141401d8355007100ee00081ab0c8e1a1428283f70bf616942cc81af0062141c141835b00fe11a4165803b1102023c15582db04aa2d5a047cb45030a2dc203fc3fb035e06ac0188617243a0394367403d811a00f49bb85b9149900f600c803d000200c404784b900fe458a047c019245200f60468019035e06ac0008031167a00f41fd83f70b72185c1ad80e5029e143c10181350c5e0b640129205288e29d201ec08d000200640d58b3d06b6053c01e408d803206ac000820c80ff0b041ad403981d20b4c7758123218e1b040109352803300e400c9351036101ce165835a80a7008c972401980720004018808d00320a840b88317011e1674885936f265617540308001242e00c415086490c2e113c0f884cb095e1574317401980720234000803100a613bc06682751d9e006459d810f264a06b430b82fd168248741f883b3083d00ee346803a80a7014c28b80cc80a700045df800100620234965861708fe4bec23d81ad06b6056c02983b30b3216942f885fd0c8e175414182d9141643bc23a4053811a4b2c018861708f61eec029815b0bee136c28a83ac80a711ec3dd815b00e500e6000820d03860a4401c80010062083c0298b4109de11c4034812320220602029c1c306aa0004018861703860a3c029820f16a206b453680390202141c34585cf2646088c57a82d30756469c03f81050a92047c1348d31039e120c549834304520c92134c00b009e15a43178462823f0b4c0f4812d22c6418c3ba861910d622bc3f98831115216c41a0915480ff4d4c33f921700fd04160188617020a127408f4223a6460a8c150825300fd083e2e981c2841b083401c41c3807200040e1820d81922c020e1c039038607961e88b40830316e4080817f0302005c22041c3800200e41ad874900022d3ca3785ed0322095466b405396f22ffc0c88ab48073000401880df11a6014c5a085b904e200e41aa85c509c21bba01cc00101be014c46982710062185c5a085b906b60fe417e81ad19b2079483181ef00720b6421c85f7038507962dc81e500721bbc16c41e58b9a0794808824f00d20df40f741e59416004c2bf81ee8387004c1bb8cda80030d44000416f8b2e129a0aec06700ca5132058c0b116be04ec58240b1827205145864041874e2dea000c5190002167c05881af008248a402a40b1869e)) (q (ReplayFast.packedGroup 6 0x280c134832d1fee0914a25830f0e6250d2134ca3504d228da10fc505146a243c0188a37147228c419b82a1226e09c44b68335043e3e4c134c50b1475087e0d6944905990716487803102be058c5188a02829b181c51c40ed8a160712065c00100ad004639886690e3e496429285230022416205dc75711f9028602680bb05ee1f6202bc01906b200c400c8057034244ec0d38517014102ee12e8357078d028602682850a0a0aec3f687e101761ff202bc01906ae03b400c8031034206940d382ab22ea185c1ac821f00ae062c0c982591b1239bc7018e751cee0b8431a84711cf217343ea833513b5015e30b821f0142328c6748c9118c233bc181808501fa141402b84dd029902861568617043e0894050826919523434633808524e6099c44f86351a25028611280a101ee04ec17080cb0516316210fc315043e0a041578ca519ca198c12a83330432332c23887dd19b90abe0c582591cd90aae00c9175034e0d6428b850508e50a2e1378726850335040c58c6284d333a464a8c67019e338210fccf5031639f2076c01902b245d401881a1227606940d381cd06ae087c1e08a2b10a203b428a82850a0a0ccc15d834504470cd415a421f843e146458d421f803205641d981a70ef20ef41ac89f4843b469c3d7420f91e2226449040bb865a02ea037caf900dd08366a58d7e8407181c90841f983f2235c43e890c83f3017c476833f119107ce33e940d005507c69a982d283cb031c0af81b683c748a4775406380c623fa001c00304050066001801883ab000c24f4091800602420e7c003055d06ce00181b28393000c16341c3800641920d5c003149906160018c72801b000c006418180063122084c003021105f600188c282df000c9f6415d8006114a0aac003145d053e00190708297000c99140978006025a0a1c003263904f600184ca823f000c963411d80064aea082c003082d03ae00184b281d3000c8b140ad800602b2058c0030b51023e0018604811b04c409182fd10cd01fe14e88fc80cf3f6447540658c2e07a40e44063862223ba02fc33d108d01561ba81ee808b0cdc270403fa42e0e8201eca31066e05d40ea403b83f2155a01cc3af1a2100d6193813c804742ac17340138046004a004c079001100b630d8382803b308c0db4013803a1d6a007cbbf1679002603d8798800b16cc1a64003801e0014009865328c2120c0ae804f186a012c004804d007e000c01a83670a6214cc58f8baf185e314c10e835d0aa622cc1c3947b0e024a04332813b17c90016002801302b213240de800f0b3e17fc2cb802d18a60d645e48c6b0baa109c077835706a201f427f8d0b17ca0c94115814b181e2ebc5d0882905be09ac294861b0c6241fc5879100805b003c00980052952525c11b85cd06ee524a002c00f16ee00142fc800f06c65184241815d009e30d40258009009a00fc0078003006a2c7c5d78c2f18a604e410e835d0aa62fcc33240058026003c001803506ce2ddc002865302ae00b462983a700720f7c4078409077a0584075923d090601f45a5821500762c7c021813921962df201dc483001e000c21a92b9185d00e601c85d32366003c55986530a6214dc5e4803b04b209a45fe403b801e524a01cc00f0026194c0078c3b02ae00b45bb80030072053c3d28c2f00760f8c2888ab28077000c1ae800f1876314c1d3800506d61bec389842e8073003c61d8c530006165c2ea803907c64ddc55940398a6214cc521856f148900b60078b77000a000c1b385310a6652a4a4a83c1292e2f249668851042a08dc5f28baf028a00e407a802c8073003c001839b074630bc61d8413086a2b640678b1e805b003c5d780451792000c01a90d5292645c41b440138bf20d8c007c013001e0574032800306ce18042cb853700720d5c1a88031229a0b4a009c00f00c6019c01d811d001e00ec03080171ff6004c016403b82ba013c026804b0be617fc298853326825184402887f110622142b792a7296500e600785310a661f3c3e287c7005a181c887861d0ade13249074013801e018c030806500ce1684300800100720c5c009402d872e0574027804b0a6214cc3db87c50f8e15bc16a401389de004a007c02d001e017c1bf8584805b00b41ac803b00be015402f85cd114e003c2f58c010a0900ee1a8802d801e00f4016803b00fe1a7ca3e87e306aa2b94298853311ca239c1b0856f023d00ee2cf85d1060a529a016c03d0a6214dc9a9807f0b9e180416c800306ce14cc995846b00761dec1aa8ae511ca239c3d1856f005901fe1a7803c80ab0554058403d801e17ac6008143007a173429886010a6e017c34f88a7288e0b640c086010a6e14c4a2382d90d3e003c00183670b3e17fc29985eb0a0a015428091cd00fe2b945b5405f801e1d8201ec5cd001e167c2ff85310a6600f445385050a02015403f83c1289a4b3411b8280807b5254300803d218a0d2c16b820e807b14c429b9446805b300c5bf8beb17322c0c5a98005043e08841f0400f801e0d6400785d302fa03a4046803d001e14c429b816f030a11a49a9808f0b42180418e800306ce4a241699075068e0e9402f8105005a083202fd2310012000c01a805f0dea0d9c9bb83df06de4174948418586aa003a0bec031011a003c300838881d3003c2e980e8823f2e6412d8ab881d3003c046803d28fa) (ReplayFast.packedGroup 6 0x212c12b82da85e348a404f42e9824e00040da42dd8e7e3ab2166cea30306335a14fcc9b0306385a0facc9b031638ea04fc0e3013e0d440fa89c30316321204fcd95195e044c04f819303ea0d44071411b993633bc6578d0f01ee33e208cce211e36122c78c40e982320aac08d40aba6424952039cb790a3a3142038cb2117ce2b6c5e580cf1761014e1e6861306fa418c03980710bf611f48f684390ec24d44074841f1ff6128c029407186fa02ac038829e800b23e447e85bd00090a7e8f6910b028505a62dd861306fa3be40b48fda815716ec309837d1df23f6c05581699176050a033c067127902ae1be85bb20c6184c77c80ab077e10ec03e40aba0c615fc1be85bb27723f6c0f480730c263be403e80ab07ea03a62dd93b926a20f348e386d10ec101ce2dd861306fa3be47ed934723da03a43af836129560b3c03940e980e2048c4278ffa817712b4074405580520152051c61727c607a41cd408b825a146447a893301461d8c02f80bb125e07ec498860709ce1d943c4856d0ade199c834808a817704b464088f51266028c02f84490c4e18b41b688e301761e2c36c86ff05d2482c04340bb91ea0c5449940a384023202045c169122101fe0458478806b458449c40118c0e02ec03f8fbb0ada0a7c00880351fb90046303807f1f7615b414f861f099a18ec49582f120361df43c080a30e3a0b74008407f8c0e1dac81e866700fe24ac88e875880ff1dac333912d122e4794486876b0cce44b448b87690176181c31f861f0906410449b852d00fe19da05dc4471256133430f80bb0b1e1dac333912d12b6245a05dc56d01760a7e2d885ab122e418c49b40bb888e24ac7ee8179121a057c2f18607048a0b3201ac15f0c0e406c3bb872924b224ac0bc890d0c3e1334101877d0dfe18ec1148ff10e3a02ec24b813b048a0cac3a1803520d60be414f86dd0d32184205dc15f0c0e406c3bb872924b224ac0bc890d1fe20e0427580bb0ec510569b1877c88232854490440d8b821d8a01fc807007d102628c936687fb0ff43b142dd85ba41621fec40907fa25a2204c96300ca257c286896a87fb0ff44b18607055e0ab4032895f099a187c3ef87db0a4a148c0de81bf0382109c8bb877d0eee1c7437f8fc10c763eec11483ab0ce200644b5921b0cba258417083d7225e10721fec6070e76199ca29406592d2258c4b5861b0c0e01944b0823b088a142c1fe8965221e1ddc7e0851920ce100614683ff81b21e421fec76300ca258428583fd066a1caa1fed06727a60a32032c4510c8e144c96e83d705a23f84146878502ee1d8c018894d0c7a25942db80b10c2e094ca178065260e119404683b486131774272404f809e3b14761851b1d9108c601882ea840f15f4103913e81b30e5411840d581b23ae406a8cc685cf0a7418440b98c0e02e200bc01705cd0b1e00b82c6843f005c10f41f3802e07ca01fc017007d0fee00b84fa807b005c01e4081802e02021fac01709d10fc600b86f287df005c1f743e7802e1b021f2c0170d890f8e00b862a87c3005c37243dd802e1de20e7c017039d0f6600b8aa687a3005c62143b5802e1a0a1d9c017172d0ebe00b8a1e8017005c00543ad802e11020c0c01703010e9e00b8b3a874b005c5cd43a1802e1d4a1cfc01714e50e6e00b8774872f005c3b3417b802e05ea183c017060d0e4e00b83dc8713005c22c4387802e48821c1c0170e150dfe00b870686ef005c336436f802e0e4a1b5c0170da90da600b86be86c7005c35a4361802e4af21aec01725e10d3600b8558868f005c34a4345802e1a4a192c0170d210c7600b8454862f005c2404303802e19f2116c017089d00ae00b802a80fb005c03e420d951e3d6a050c0a1155a164a050c5411c1d00e601c82b905c21352030ca8f1ebd013e106822d1ef101360268fa30a423e7a026c51d1f35012e7ce8d151dc1012675c83031d65005e0268351009a0d5c00b8317009a0c7419a804b00920d64050404d862e00649b6401b87ae109200bc31700c2005c7fd8049068a355c3fe804f003623142e08031146248040af8895107e0d04026832527aa153c443404d862e013467080a720c221da1a2c8c5107e0c4443143439fda1962193c62527950c963fe88bd03f620fa18fc2430e590c76026804927cd0c5e3e7831d118e1efc18b87c70fa60c740af8b1524121ee4285946a863b1efc28387d3062e1f1c833878920c2145c3da8ff50f710c5e3e9804f009a15a42b5856d162a0fd42fb86070f561edc90d8fbb0f721da49e78fc1062b41343b143138b6617843b14231a2c20f0482182310c5a4e6c224861502a201f481d84490c2a05448b0862d27360f048218231087e01f2182c86503690c0e28f859085ef228c32742e78c2e1ad404742778a0a11da123c29d0676091c33586db04ee126c17642db9a1e33bc1358ce2823f0cac4cf4089823e022216ac44928410b36195906a858f184c01583750d850b062f38d84855f00c43b142ab855a00c2145c3bf10a10a0699c84a1011d09a67608cbb07c63b0a116c5211ef9083628f851d1ee907b60f6820c843b08b410e4007800e1d72054c331015108ce2bc8567244e4c1a10fc45107ba40ba0e2cd8f244e08cc9e8414d838a507c4878a39006207149008a03065a16cc122814d20d60a744eb41c5921e28e451a81c5043e)))) (q (q (q (ReplayFast.packedGroup 6 0x5a213bcc99192e146c64e424b818e08860618252800f001c155886c812f093404b828283e331fc73741dba8ea3c2c15b8f68835708dc1ae410382060c62040c5b90809003e0188359052602041a780190356076c0058449001e0d54148861702460ddc878831726ee26e41bd8b01097a09c49a991e883b73f8400541ab8356099409641ab86b20064040834f001e174c2e4835505220a4c07984430356055c58083170e42052c088945d02ae401c1388bc103e10206148808103b60d3c1aa85cf0a0a418c33d803083b70884040835904960d6400c92090062191c0b981da84cb136426b831683b70d3c1aa81da84970d3c06f4221a6a24cac1ac80a3803206da040c0310102174c0518359003206ac2388221166a0f5c28242218b724ee2040c0a306b200642d18b3508e2048c04093871861028e99580a30c8e141401884710246020461841db851e0d6434581da81470404147834f06aa173c2e4814b0062076c150901105a6028c33f41db8296076c08a80b08437074ca17802b074e0404518416787120c12026c04d1dbe516c771406380c6245a094c129027300d49ae4129925600d407a837302520c84494832b0662240c0b48807007904a621c8035079a414449285af26ce141c07a83670b7224a4413923b0ada17045128762806b00d401d81390252022c30391470efe1d3c89b876311fa0044490836d12763f442b6906327b104e601a812902d210a4033877d0dfe1b4c09c8155926e0b9447e4139a0c615b42d688fc807700ec094c035127900ee01d8035121900ee01a808b07be0cac8b680110efe24843a784490a320ffc49d80530c3a4f6449b8845257215549e38762806b00d410d8503007603f43b1826511d903f604588f30b82181c15f87a8807700d401d8763209a02a69fc8788807700d42d9821b0a0600ec07e8607226e406c0b4877d06620bcc14b86d3014a02a40ef8fdb124903f6281821b006a00ec045850b0c4e00d43038fcd02be10aa01dc90310b24f0420840358436022c281890b1252142c11080350496186c2dc8155060e0f149039112806b086c11087630b82242c281892901161f243e6803b123e23ec28189290116197c3c586ff0f1a1d3c07e80351fa216b449c836d02d100d628189290116197c3c586ff0ada18d4831893521c200d207ec08702d20db449c88bf029215b483189348077186c32f878d0e9e1e5438f86690a16111c19390ed099a124c1e583c9092a0d0c292839d027203f406d81670d521bdc34e8673070a04a42b9803a8443088410d890b04cb192412581428443017c47d421ba80a0c0410d80332835086e04583010a0623cc285811b062645b410d877708223f0410ed3f520ce23e210dc62505e903661ca80d9266905a60b4864911d2236c10e88dd0116086c47088eb107a14fa10ec16911d2086c47088eb0872022c079851910b2237a0b4c08b04362384475850b02d223a43d4885911be1034475906727ea239a0b4c8e90f12199c475821b11c2142c887902b11ca05a446e421b811623a430388eb0c361e7c3d1821d11be133428691010a46149411091690cb2170410d87628443181c3c587890dfe199c89687a0843b0f5c47584c5167d086e06388d9067a355c46d4037921a23f401b893a842f3cfc7ac826d1ae9085622b836481cb0394684411b81c2046a0fac709164506ae2e481aa830700345d541118c260442052c60b014905263048d9a8113052c044403b8c5200ea046c4d9011905162af933a80eb0f3c8f540038bfa000a004c0750011050628c86e6823f0504198811e8283274c191899e825f0c741b2411f823e266208dc8ed065623ea088c37b076a4f8a070c329066a274a06bc4d708921c341db843704ed0196032832d0569034e0a082168123442c048409f8bde0442023c2b1102d00ce1958ca6805f186c19f8487278900369a8803301ae397c04f803116020b2473f8145059e39941108caf01a60ab401782f90dbe1ac40e3800d00023a52006ce5f169a141c28e81b51d2603fc99c800c805f035c58080310066397c04f82c91cfe0b3c7328221058a32bc0698617005e3a2c0a28b4d05c2381c0d7922901d6052474a84831d1e3a4c023851d1295035e01981a31d16381c06b82e10305035e018809f02a603840d380331d2a068c0c18e0700860ab4657802f0276046c24884891d1e3a4c209872108da3a4410a8e8d01ae1bc208dce071d160ab4177813b025e1a84371900505f2099473b811b043a39aa0c1c3571cfd046e10d82211cd610b473240f7878208dc382403382360d4404f811b01ee48c416282cf19a20524019834f28dd052691880bb245100ce0c180f7013e33440d7811b24620b3c166803305924dfc0a481f5058a185c3408901069e051462e81c70d62165431a8d19168603ac25a427b800224020fac1f506964dfa07bc11b0696046c1a8829f0d460d3c425937f055603da0fac221085a0b3208dcb01034600c415681f50292046c10ec27b043907d61ab8b00829305241ab80310292068c16e82ad06b2046e19981f50236062c5a38f82842f085c79e42dd86a2052210bc1411c820b8c7b841498062027c58082dd05924dfc0a482df0d45052616e809f00622c0416782cd05924dfc11082c519a20ab4174829f05e202ec340814905f21b7435d8217069e) (ReplayFast.packedGroup 6 0xee00180d900260a5c018835706a200ec3b1804703fe485c282821301a623f407e88fa808f1d8c0fc8063194e183c8348777091a3f04486904d11d900ee001829706ae0d441ac81cd204a0adc0638bcd038a06ec9ee80470a0a07b439b4023833e0032009c51906a200ec032819f06ae000c1ac81cb039a025c8f481eb261a17dc77581010c5a09c430b80d70b0a0c0c01182c10842004c0384097889201940cf803b06ae0d4400183590396073409e83bb01b242ac2828071021a0312038c27102fe0c0c45a8099084221ec038818480cb0d5c1a880030376019477585f705460a940564065800606ec1ab83510396073403283bb0242025c056c0c307c9025e1518d4e80cb000c7f481cd03960d6400185f106a20d5c8f48065037644ec01d809703a6088204bd1e90bea17c430b8185012e12fc0a18505152211da04bc4a9083901960dd859b0b4e041408e84bf01ee311201dcfdf00760f74001838a8077000c22881770c8e00ec263838f002d00ee1a8835702e605dc2fb91e91dd6079c015838908e20f52004c2e102760d4a001c3510006068c1ac8009050a00ec0ce8065028207e2032c19d006228c40d1835900120a14001803b10520d5c04b81a5015a01948558fdf0a0a2c3c79a82df1ed102b60188a31050a039419a825c812f000c0d18359001200ec0ce81a506a208f41428763006228c411e8763047a019479b8d6d1d1210cc7a8401f98fe399c1398d3e8007072c09a80030062068c1ac8009050a00ec1a8880703f1000e0e5835106ae000a004c3510011005631e828c8013007c004803b033a06941ac81cb039a025c109820b015a07e401880150bfa469c048812a815b0c6c40382510dfa04d204bd1a7174e04aa00fc009034606940e581cd003e4fc42b0828b0845007e004803b034606740d283590396073400f80ad0cdd007e8d38fdd003e00c414b923104621d8c568916104de084c5d38656803f000c8b0887a8013068c0d2835903960734004807d0cde0814115801f00f704cc1cf8283095612ec1268344803f06740d28359039604d4001801f02164b7c0959199046100260d18359033a415c0d281cb06ae025c14b923101660024118813502164662004c07b10720a0c2d280088167489c0f68800812f02cc0014009a46a0824316838d012e002418e84bc816701eca0790dc80770d5c01d40ada2564cdc26b8449282102161fe8c2b131900ee01d803106a2072c00181a306b202b41a8819d007606940598031050a28c404281271cde31fc1114127806228c410f8085050a049c10b832903160624821828d03f63c845d18dbd0892072412a8efa8317272c4e6850b13a9049e1fe816312a60c444c340859d0235a47b38f4b1e660214136822524e502ce0d18359015a0a141a8819d007600c451880b300424b7c093818b0432078c0328e81298235a2059c351007600c425d84ad033a185c0d180b3057e43c48d88c1481670d4401d80310bee3bac25d8133033a068c0d2847101664ca485883d883173d2c737818b19d1078e0938c7f04da301c0c58d68824f39a4799818b19c102ce25d81a3034a057421240ad807600c41a880b3015a1cd48f440ad81660d4401d8031033a06940e68449024e0b4c2fe82a303c612ac056846902d902b601882bf015a47fc43d41e3834a02cc1a8803b0062112409382d3054617f41ac81a30f22084c91a80890689049e1158ff907ba0024a0840b3807600c41a881cb000500ee1a881a3033a06941ac8357048e00ec059922907f60b32059d02f08a20b342d383930506469c8f4403b80760d5c1a881a503960bac7b98f8501660a5c001c00303c502ce15682b3246237aa01dc24703ee0d440d1819d034a049c0e68359034a06740d18351048e0b247ac82591a2202cc01d8fa4859b0a5c9189227008d096612c8f8485930d245d28792824f049c0a0808b059a243447e8621053a0bb436b86672156329c8968916848f0d5c0458351034606740d2812706b20a143b1821705920bac8218141059a2434495893b11fa1914016852f0b7e07ec14e8e691e56091c3a884df0c621792166c50b17b90b260ce8fdc857f3a2c687818b1f050a7e4fd89fd0c36181c14f89eb11ee0afc7e6850b13e10afe018829f13d6057c0b18a31139d0a7e4fe829f13c2145415f9209139d0afe14f89e11182255c14782b7870620bc0e1429f93f627c44fe88f70a1a189441988370c0e133414f91010a46441437f83e901b618dc31d83ab045200c41568670845f109c14d851f0a3636a210dc5c3016107ae0f5811100f905ee11782a1226e17340bd835720220b4c128821b039e469c31783910ad105ee7f18013045e002c2e385cd05420bf417d83ad202244ec90b850502f601541d982d885630154015423585fa0bec03e422f845e4042062c101018a08d4775422f807e44ec009822f033a06842c3424f980e3014630423d979e35641358d64845f0944127831d0b4e00fc6a9823d062e0fe4117405580aa453211ec2fd02461382117c43f00f9051e2d38251049e0e82077c23d028d0056117822b05a5004e15086170c92404401f85a7002a055c236801303aa4b4a00ac3bd0542185c77582d902b608d403e801501de136c6098324847308e43cb42ab82ae002a097c02b026a03ac097429f8efa1e2c87f42978062)) (q (ReplayFast.packedGroup 6 0x1d8c06393f5107201549a440ef8062146409c40e19c12388c28e8e1e81b30cdc0bd800505de18e4881856d016d01863b1803100c20014881809f016e073c062860728a615b430c8414818b0cdc1509103000a027c05b80ef242e01141ad82d302a607340f581ee80c30abc062897f2402440c04f8997130a1d8c2d3812d00c203f40de838100321072062c2af066e440c518809f242e201c04c80d881870f5c09d406d82d601b201bc647006d00f6900803c813f0cdc0bd4075889a01d203cc3db0429018e2fe818080b70cac18940598a1644cc09387770f121ca41848658806b185c00985150c8e4d241c184eb054603aa019c29b045e37c428e8da6801f0b4c02d812b0a3a062c5e883ea80171ba40708bf903820482002c34f00b2002c1ac8005062e04c4a2c400580b2002c1ac9459001e002c0028359026606bc17f8fe30066485c061403386b2001417f8fe300f2002c132828f052600d40a5400f80b2002c1328005001e0a3c1498359036206dc09884b70a2a0c5c17f8fe30b9e0f0c1b8803f029601c469880331a8501660058265000a0d6402c85190c66058c18b4059851e0d640d481ad266a104c1c7803f027a00d60cd804d006751140a88121023d002e0078359027200d4019800b001e018a019c035006600140078139242e4cf40b480590212018e0bc807080b30a4497540358066003c09c831900c6413c01a805880c7003c09c83190bee17bc0198005242e4cf4324816905220d6497580c5036a042428b807080b3003c09c921706320aa418d8251000a0b1c019904f013e01c402c85d328b900ce0078139006604040814033801e001409c8125021607fc0384005801e0a441aa85cf0b92001409c8649242e28c427082a1020a040415882d2800b00142e485cf06aa0a44324921714620d34270810502020ac48f44005851e003c3b1808b04ca173c2e9835505220a2406d806302223bac09b8689194e00cc2fb8567000a506c0f0893a82230a3c007876304ca0a4c1ac8123062e0444a0784710e4a350c19f93d880c7036c30b90f1006a4ddc03181f900663dfa0e0c32b01c906ae18080328347004c09c40c3818603620acc711085d052e2ad828f022220a40a58fc319560bcc9fd40cd989a181c146802d150620b4a03402380460d5c0ac80310c2e03348df8b1b14560de41a8867a822f25742868950819b0734018802306ae46fc58d83b9019a116c28291990a2e067c1bf40cd822e03320a3c1472021064e7df81a12135062e65c8eb10596096c74c4189865631920b1c43d0e1901ae0b193ff202e01aa0a8d4450622047a09cc1390821052e0428c4d139a23044fb4141952e0164773413d801e022a09cc08b01b6329c01986070c9e1ddc09e8313051e04e209ec011011504e67e086070a1a0c4490d906711e623e4323882f006d03f607e849281b7036c04541299ca643940a440db921a242c09488ff225a1ddc7e080db0a0e142c286890308220b44146904703f20f5c82983ef0b960ada094c1390279036e30d890b0c0e196483385c1051a1d8c9fa841101b6486c09440db899a186c48586070f621eb4896877d22021bfc7dd85250a4618ec1d580db07d208a482e41298252005209ec9030a16242c09e89070c1a443c90d877708223f04833828d072a01c4247413da316014a09dcb3509f904d63098232824f40f4333881c812342bc8714015938e283c50680911412189c424884d002a053450384cd0a1a23fc2d5860d220a06fc0e08203220215d42bb90770a4500560488a09141e283428c8015140a281c3068627047618f42228400802b0b4400a412186820ff2048ca0f012215b42bc8581051a22fc1fe828f1071024650685b3141e181c5038121051a16f40488a0521ee1ea2048c1210122185c98381e90b6e152432383d70162145c125801b1bfe02fc7e441218b6e281c5068607141e45840a6921b140a191c090834107fa00de28b80368243283c0a68a070a1a28342d9860722a502464d18a0d1fb22f143be86d30dfe02942d6807b83be15b49904055976601ea011c1cd26b2008c22f835106b2054c26d84691456083c04584c9037a4e2485784ff007e0bac20885250e723f0400886590b8231ac41787628023004449e402388d24d64018861708da008c201805503564e5c2018ffb00422c6c0f7405586a2008c236840306ae00c416985fd0121008e22f802308d24ada011c4690046049c9ac8351000606ec018812102a6117c138813506ae04f4881803d23d2167458d8a2b00a904d60188351025a000c07981bb04e2048413a817f0132108c99883471439049e1a88056823b2bbc1538c76821b34c4277819a8217054c155410983b62ef2082c5c9029503fe4f3850913dd03b600081b680c3186c22384cd01d9012602480610a3a083207ec71b0e3a40f43c587590b16020a07bc5b5063d036628c81f281af13c41c940c582a2042200fc01f03e102ce29785bd0c8501ae32786510bb2176c2c4806b061d02b60bb8016812f09741f6408981fe0a049144071806a1412030c0611d7101960c98cc2808f1464096403b8a320ffa01bc3d7038613ac044839107c5004e28c803b278e0d640018351002600ec06c80310ec60a5c85b8c41187e0e042b6803f03f2329c01b861b0b8240a48bd878908320a3201bd445006d) (ReplayFast.packedGroup 6 0x4e1c06f403b81ce442a00fc1430a090036006801f1fba161200fc01f007607340018bcc807700c4518800d003e00b40da803b2451014e053845c80773f7c28285850a72042a00fc019003e0324006401f803e064c065401f82a6039c009812d006228c40118359034e152c006815d034a141407783df07ce107c620835106ae0e042b6812b113e4b5c00f80e513c6040c2668053020a0cb403589d0803f033c1e3816500760ea400f80671aba09546a8406781a20562006c06700da054c1ac800d034e004c073835100ae10e407a83cd1882515c20f812b25c900360368003001a06ea036c019001a06da033d38b001a019c0768b0080cf004c065800d245206ea02fc23907f100260048afe80a3130c13c4047940214344f2403b87fa0cb44cb917b132500d67ee8504805f03546638cf119f606fc393402d825a01546268607005a28a44fb832d05ee263401a8c4d0c0e00b451489f7053a232c0c4402d808e00ec196916d0eee3fc4394802f005a1c6404288a50ede00141208fe6808f00ec196802f025a015401a8084807700b400a8607025a015401d89cd080e00d41fe403b8c0e00b400a90690efe16c40968449143600ec1469049016609040028fe7105100b60168a29008e04b44e68005278e310421c914f010a15b445f806e805b3134196812d0a32426c8b687770e523fc4016830b114900b60968519278e20a2003c06700be140c061805f00da140c27a846908ce119400391c7015e2b1c58d91c7241205dc323842703fa0144531802c80a3056c390841c805b0154008873d084e001453c8ac1055a086c9f18137123a014415c851f005a09a45619076805b0ab41cc8edb0746438c7088da50d8e3b02003c05f24120154281846508ce00440bb846909e613d40368647084e0ebc002802d06964d9402d91df055a1cf410d93e30422001c028902716b10146531842714f22b04038851f19821dcc01c8051074648da038c42702820284561867080b712b4255807900b5001e24182b90a3e001c75784ad02fa3092016d20900aa05dc1d78427005a0f541d3402d800a015426b801109920bbc11a936527261ffc072802d0c0e48348bb406d80be140c033806d002211a423284c9006204b41f08719189a16c40388b3502ee0ebc016806f00f615b42b7830d195501ee1018c4c80df3134037832d051901c6008803109ea035c06f84ad283901b602f8b8d084e140c033846509ea01b2037c0cd13e60a74146406d82be0c840088031025a13140bb8719189a0ebc2d8863f0c0e19343be87810d5600149b28a79014e065c0cc813f038e1abc34780e901f603e48ae80cc80cf004c24c406180220fec018405f80220064289849880b7191c27980ac80a728644f3833b130100fe02c803f1462014a01fc05f242e016c1008061007e05e400880310542440ca248005013e4d442678505169e09ac79a82db03223ab202fc05b02ea004402f80190371017e00880312206169c15092170402512430b880700c2016c324800506b601bc04b82fd031e04bc03684710575016e1ab8011018a00c202cc33700a700c4008c011194e004449e808b00a6247c8fe89290a1601c447d80050812409448a876300be1532029c011127a23ec04584cd00a61e2c38e86ff010e05a49009137125201c402f8d2b092624541c0848e80a700140088059127900460298139002223c402d860700ce0cc40b4920114620bac48c815f1f99019e02981390b66001400881ff204a0bac9f2876280b7014c09c80050022022c054805980ce020a029c01100b2036c02981ab2835014e02980590116004402d850b043a004428580db0f1206ac093405b8022016c06d405980a6004430d808b0a1601640b4913714621d8c0af85c10c95016619880530022186c307808b0476142c8a284e3000a0164033c5c10275014e009805323fa23cc03381691fb20cc43be86d30dfe0b9405285ad00f62492033c0110c4e001489b833700be0d6c303909701b1014e008805501b632d401a805a8023181c029893b00ce451c3be86d3002218b41b6816903ea04d40aa40118022022a033c0531276181c002805501b604e4a078bf9228e09143bb8ff111fa0b9c04681f90182081c90f807d017a502a029c61d0aa203f449585b300a624dc9ec828702d2185c04580710172211410182d51241014e02980670efe015400280f7027740943b140f781fa01c43a7861d125600142df80f7122e31047f7848e80a716cc29785510c0e03f4495813b226e1d8c80d85bf04861dfc3218053122d04ee2d9860701fa24ac06d813917f2091429d877f0eee3fc403880130812146448b88fd0e5a1d0c0f2876281fb022c07e80118022248207ec1ff01b623f414e860701f90466053825702320532055c0ab21e904ce11b888e826338dc28f8e30825715f42bd807c824b08fc03e412187ae02c208fc0a10a3e2ada003cd9f000e3832088c61b2765042e88581b2819f38f479c8d6f1ea6033c7b641098202234a082c3fd051a286445f89c88207163c3c382030ee20cb42d5874f10460a32047c50509e6191c04740ef87ee141202ac33903da00c4002808b0062329c01880db00aa0a5c40c860f01de0a6408188f30a1601c47c9410381b604e407ec4512332057c0c44055852e03bc01888fd0346183c06d813905ee))) (q (q (ReplayFast.packedGroup 6 0x2b6c6088ab50e462f2a007c0130032120c0dc80098026001402a82ad0002024c0bf810121662c9c004880a801b002c1de800100aa004c00c8ac709b6058417e9349006a06e2005c0550c2e00040058a0b001a024c0bf8101001e0fc428283f3231d003e02a8005002600b400c800b000209d40068003012605fc080810f06c6282c2218505069616e4130880305ad0036000800b141609d40098019003a026c2108001002600640058a0b04ea007404c809b005a06142b88073188d002e00980190016191c006800f0372102c00ac5c70241003e02a8003002a003c01082bd003500860018b0900a9003e00081a9000a003c91a828302ee00dc69c401b801a004c2e68015000206a4002800f18aa0dac02a8019001617dc00d92d900ee07641c885648037001400081a9001e31541c1400f8002003c27a8015001a01540098019001605dc0b9864700361cf40c2401ba7e60dbc895400f802a000400981a9001a4dbc02a8019005a00148598ae70712352413782a318aa003a00ac001002606a400680550032002c0b986470006001430b82c5059e48a484d836f01d6173400a8187022a0f6c055401598aa2b542388388801b004c0008019001a06a4917400d805a0014009805500320124001834b009e089402682ad03724d4400680330d8e09dc0c68e131c2a146c70c400d800a004c001935114f2015400c802d08860d2c02e804f00920ab4167800d04ce1c9c170827704ae0382006c003064203948b687770f023fc4355801a80170004009802d00060c8400581a926a2031c0068443009a03948b687770f023fc4355801b005a0014009804900060d2c02782250002110c27a81770c8e0c8402a82ad00661cf4363821b04ee310400a401b8002000c190815f022606642818014801b004c001802d001600040d480c700aa0d2c9a881770c8e001430b85c70b9a104c01a843900c64cd400682cf029e09ec08c8d4880170154002828500160a8c917800f000a000c000936f049e0a1419082bb0a06014c8b687771fe200560538058801f004c02a81b9000600049b786470642001430b82ad02be0ff415a916d0eee3fc49c690ab003610f421f805901d608d40538117005d002e1c48001245e13d40bb864704a60612001c001002a4d9400a801300aa001430b800106b600b400c80230006008408088cd001e059c0d48283001634d45ff8088801f0014009835b0002015400a802d0046008446687490032003a010c0190002234c421850509ea191c0c28051000e146c28f822f00ca0432001c0050046004c02a8019005a00040148021004a282c32380030ffe234c0e884f504fe06140728051066a001c0cd40038002282c32380550546008401480230026001400c802d06b60bf41fc80150c2e1d2422581dd002e009c27c859b000634f423693070b9a110a001c019089613e400093190006304c0a280dd2711009e02a82a3000a004c1ad80010e920064007802c8047004c0028055003200b40008099004600a41518a0b03ae074c1d283d1001f11a40074023800202640028013002a015400c835b05fa0fe430b8023004e09d49af802b03722b8402387ff07a601841b38465017e0dd41b78ecb21ba228416c80e50762077c2a2899080c3000430b805b00fd011e00080990b4e16944668471025d00ae0008099018e094a011c00106d600ac2828108802b004c02a8005000216e41ad83f905fa0eb4016801901e600541388275004602640b7801d02024d4403491d310860144232851b0a3e066c03280328047004c02a8005003200b41fc835b05fa0eb40798142802b004c00c909a802700040cf81a1215600049f58013004604b40d0801502362fe4188833500a6285c28684cd1a3d005600081a1002604b49f5819d06ae00548b6805306a2341c6798cfd19260b84023401580aa0d5c00081bd02be1ddc3c08ff10d5606540cb811306a23bac14a80a7222e005202cc0150002057c02c886f271a253a02cc00102be446a02bc61b0b820154156805901ca0cfc02b910f0efe1df43bb90a30dfe3f043d4808313962724168828d0ade1c5c0a490e1108a134c197854280b3186c2e090290f12199c88785c10c3640a43c48fd50002057c88d89d280af1d2c3a686670f16443c0729028807700c4022802d000a000413a836305ae469c66487331966297412f804a806b0004049873d005a06a49a886170b8e103c20980b100c642dc2f885fb0c8e0b5c04784c7234e1ccc60880d313ba03fa00fc00514f20004018804502e600b453182ad05ae180c1518369000e2c4c4fc87270262098c6e8400d897e15a4317400388d2055c0b08a2b2712424a000c00306a20002001c00326a2028a001c00d01c600d400080030b9a433a001c001001a038c00c805915de00b408e800719910006000803100ae0034033803b00060d5c0dd8eeb00c202d42fe801f0305015e006803100ce00ec00280012286015c0d385b9013a0a0c1ab80631dd500ee00680310002019c8ba83571dd617f40a1400180da0004035803b00de4e2c02b406f80da000402b800d00da00c4000806b06ae3bac301816d0076145c0028cc9188209843ce406d80d60034018800314620d5c1a881bb1dd60a8c125406b80ce0d2c00c80311462169c006938701c62cd40db8095278e1cf2033c019001a) (ReplayFast.packedGroup 4 0x119453c8b8516262b0400e801f031a3b0c75d8b82803f33dc5f88c96803b37dc6e88d811bda089c02180408037001400b801b018e241200dc0130016002401680550032001400b93892126001c000846909e6000c006817702e6191c26483210c2e006c20e84ab0952426427680bf0d7a05f49a88ab727c62e1400f829f01ca015c09489fe8037004c005800900aa006400280172712191c30b82a303aa107200bc003001a002400584c900aa004c00c802d06420014000815f0ada0f0400b83890096006c07286070f0e177c0c4811080370a8c124827f18aa4784099935103b2048c60e401780160f040068001002600240bb864700aa006427a846904361cf49a4800f8d4e119402d400d8696000a004c0030696000c007805500260064016800d01e6000450582750016001426b84d900120a948da82c306c60c1404d80990126469410d828301e24f5410981248013003c00584d909ae01540098019090600b400680f3000a185c00080bb037250ec182935100120404282846505ae1d5403487dd183a00ec08f8038801f000c1a5800b00022b1c02a8013003200b400680f3141609d40028b1b28760c141b192cb002e040416b862f240a07ba006c00100164dbc664800300024dbc002800d0696003c08381a902fe026c04c818517ce)) (q (ReplayFast.packedGroup 3 0xd7c0dc850526a20202006c003000e0cdc0008171007a0a8402f809f000a440c05b803f00320d6c0ba9217045a169c004800b05fa12fc0a380750352222c1cb400b870e0a8430b864903aa498c1ba81468013001c09680910099001e003800300620d5c0224007800600049ee83570189000e001801300aa006400580090c8e001c006838905460d2c00782d703a60052007cfe102c100360058007077a002402a8001001e004c000800b08d2002427a8007000605dc3238055003200140c281b9001a0d2c39e400d84fa4f42003c00100260024005805500320014156800d002e4e248498469000e006c5638a630b1a) (ReplayFast.packedGroup 1 0x2200c400182a10c2e001c3248001000a00fc19b809f00320f840ba8171007a485c1ad910300be08b42d380b70012002c00680eb20de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28942 : (runProg 6 (evenMask 217) (s28942,get4 s28942 0) p28942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h22 h46 h60 h64 h78 h79 h86 h91 h95 h96 h103 h106 h120 h124 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u103 Z2835 103) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have good : Claims4 f s28942 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4250 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z941,(R (R (R Z5508 u91 91) u126 126) u127 127),Z941,Z941⟩,⟨Z1971,Z6560,Z1971,Z1971⟩,⟨(R u121 Z2943 121),Z7175,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z176 1),Z4598,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1178 u119 119),(R (R Z5845 u112 112) u126 126),(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨(R u106 Z2188 106),Z6742,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3382,(R Z7353 u95 95),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z418 65),(R Z4817 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,Z6160,Z1447,Z1447⟩,⟨Z2347,Z6842,Z2347,Z2347⟩,⟨Z3642,Z7507,Z3642,Z3642⟩⟩,⟨⟨Z653,(R Z5284 u127 127),Z653,Z653⟩,⟨Z1765,Z6344,Z1765,Z1765⟩,⟨(R u120 Z2705 120),Z7047,(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3878,(R Z7735 u95 95),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4309 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),(R Z5565 u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R u103 Z2027 103) u119 119),(R Z6614 u46 46),(R (R u103 Z2027 103) u119 119),(R (R u103 Z2027 103) u119 119)⟩,⟨(R u60 (R u57 Z3003 57) 60),(R Z7211 u46 46),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R u22 Z242 22),(R Z4654 u112 112),(R u22 Z242 22),(R u22 Z242 22)⟩,⟨(R u121 Z1268 121),Z5986,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2219,Z6766,Z2219,Z2219⟩,⟨Z3428,Z7405,Z3428,Z3428⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4875 u78 78) u127 127),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1500,(R Z6220 u46 46),Z1500,Z1500⟩,⟨Z2472,(R Z6878 u46 46),Z2472,Z2472⟩,⟨Z3725,(R Z7569 u95 95),Z3725,Z3725⟩⟩,⟨⟨(R u79 Z735 79),(R (R Z5326 u91 91) u127 127),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u4 Z1828 4),(R Z6414 u95 95),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2748 117),Z7072,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨(R Z3986 u78 78),(R (R Z7787 u46 46) u95 95),(R Z3986 u78 78),(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4365 u91 91) u127 127),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,(R Z5686 u127 127),Z1023,Z1023⟩,⟨(R u120 Z2068 120),Z6664,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7261 u46 46) u95 95),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4708 u127 127),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1317,Z6046,Z1317,Z1317⟩,⟨Z2238,Z6787,Z2238,Z2238⟩,⟨Z3527,Z7436,Z3527,Z3527⟩⟩,⟨⟨(R u4 Z560 4),Z5194,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1571,Z6266,Z1571,Z1571⟩,⟨Z2581,Z6921,Z2581,Z2581⟩,⟨Z3775,(R Z7619 u46 46),Z3775,Z3775⟩⟩,⟨⟨Z773,(R (R Z5402 u112 112) u127 127),Z773,Z773⟩,⟨(R u68 Z1864 68),Z6470,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2821 53),Z7107,(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4025 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4415 u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u22 Z1100 22),(R (R Z5801 u112 112) u127 127),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u106 Z2169 106),Z6719,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3237,Z7304,Z3237,Z3237⟩⟩,⟨⟨(R u68 Z365 68),(R Z4791 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1347,Z6106,Z1347,Z1347⟩,⟨Z2310,(R Z6809 u95 95),Z2310,Z2310⟩,⟨Z3585,(R (R Z7457 u46 46) u95 95),Z3585,Z3585⟩⟩,⟨⟨Z606,Z5227,Z606,Z606⟩,⟨(R u65 Z1692 65),Z6308,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,Z6976,Z2649,Z2649⟩,⟨Z3837,(R Z7678 u46 46),Z3837,Z3837⟩⟩,⟨⟨(R u22 Z877 22),(R Z5475 u91 91),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1931,Z6514,Z1931,Z1931⟩,⟨(R u57 Z2926 57),(R Z7133 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4266,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z956,Z5526,Z956,Z956⟩,⟨Z1975,(R Z6578 u95 95),Z1975,Z1975⟩,⟨(R u60 (R u57 Z2948 57) 60),Z7188,(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4621 u112 112),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1182,(R (R Z5862 u126 126) u127 127),Z1182,Z1182⟩,⟨Z2196,Z6746,Z2196,Z2196⟩,⟨Z3388,Z7359,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z427 65),(R Z4821 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1469,Z6186,Z1469,Z1469⟩,⟨Z2402,Z6846,Z2402,Z2402⟩,⟨Z3649,(R Z7513 u95 95),Z3649,Z3649⟩⟩,⟨⟨Z658,(R Z5292 u112 112),Z658,Z658⟩,⟨(R Z1790 u39 39),Z6362,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u53 Z2725 53),Z7056,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3882,Z7754,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4322 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),(R (R Z5571 u112 112) u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2045,Z6630,Z2045,Z2045⟩,⟨(R u57 Z3014 57),(R Z7223 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z250,(R (R Z4668 u112 112) u126 126),Z250,Z250⟩,⟨(R u121 Z1280 121),Z5998,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2223,(R Z6770 u95 95),Z2223,Z2223⟩,⟨Z3445,Z7413,Z3445,Z3445⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4881 u78 78) u126 126),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u22 Z1508 22),Z6228,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6888,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3733,Z7578,Z3733,Z3733⟩⟩,⟨⟨(R u79 Z742 79),(R Z5333 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u4 Z1836 4),Z6426,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R u117 Z2752 117) u119 119),Z7077,(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩,⟨(R (R Z3990 u78 78) u91 91),(R Z7819 u46 46),(R (R Z3990 u78 78) u91 91),(R (R Z3990 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4373,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z5692 u112 112) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6678,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7280,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z334,(R (R Z4769 u78 78) u91 91),Z334,Z334⟩,⟨Z1326,Z6060,Z1326,Z1326⟩,⟨Z2242,Z6791,Z2242,Z2242⟩,⟨Z3545,Z7441,Z3545,Z3545⟩⟩,⟨⟨(R u4 Z566 4),(R Z5206 u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1644 96),Z6276,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2607,Z6934,Z2607,Z2607⟩,⟨Z3784,Z7641,Z3784,Z3784⟩⟩,⟨⟨(R Z784 u32 32),(R Z5422 u91 91),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u53 Z1888 53),(R Z6478 u46 46),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u128 (R u120 Z2900 120) 128),(R Z7114 u46 46),(R u128 (R u120 Z2900 120) 128),(R u128 (R u120 Z2900 120) 128)⟩,(R (R Z4041 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4486 u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1131,(R (R Z5816 u126 126) u127 127),Z1131,Z1131⟩,⟨(R u106 Z2175 106),Z6724,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3337,(R Z7323 u95 95),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4797 u78 78) u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1364,Z6122,Z1364,Z1364⟩,⟨(R Z2319 u46 46),(R Z6820 u95 95),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3593,(R Z7464 u46 46),Z3593,Z3593⟩⟩,⟨⟨(R Z621 u15 15),(R Z5233 u126 126),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1724,(R Z6316 u95 95),Z1724,Z1724⟩,⟨(R Z2662 u119 119),(R Z6992 u95 95),(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3858,(R Z7693 u46 46),Z3858,Z3858⟩⟩,⟨⟨Z899,(R (R Z5481 u91 91) u112 112),Z899,Z899⟩,⟨(R Z1949 u46 46),Z6524,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2931 121),(R (R Z7141 u46 46) u95 95),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4221⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4283,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z968 u91 91),Z5551,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u103 Z2008 103),(R (R Z6588 u46 46) u95 95),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u57 Z2955 57),Z7194,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4641 u126 126),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u120 (R u96 Z1226 96) 120),Z5954,(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2207,Z6752,Z2207,Z2207⟩,⟨Z3415,(R Z7384 u46 46),Z3415,Z3415⟩⟩,⟨⟨Z436,(R (R Z4842 u78 78) u112 112),Z436,Z436⟩,⟨Z1473,Z6196,Z1473,Z1473⟩,⟨(R (R Z2423 u15 15) u39 39),(R Z6853 u95 95),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3689,Z7526,Z3689,Z3689⟩⟩,⟨⟨Z666,(R Z5302 u127 127),Z666,Z666⟩,⟨(R u103 Z1803 103),Z6378,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2732 53),Z7062,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3886,Z7760,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4344 u91 91) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5580 u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z2054 u39 39) u56 56),Z6642,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R u60 Z3067 60),Z7242,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4674,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1299,(R Z6013 u46 46),Z1299,Z1299⟩,⟨Z2228,Z6776,Z2228,Z2228⟩,⟨Z3471,Z7424,Z3471,Z3471⟩⟩,⟨⟨(R u79 Z526 79),(R (R (R Z4887 u78 78) u112 112) u126 126),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u22 Z1518 22),Z6242,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6902,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3739,Z7586,Z3739,Z3739⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z5382,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u68 Z1851 68),(R Z6436 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2761 53),Z7083,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨(R Z3995 u78 78),(R Z7837 u46 46),(R Z3995 u78 78),(R Z3995 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4390,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1069 117),(R Z5789 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2121 121),(R Z6692 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7294,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4777 u78 78) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1335,Z6078,Z1335,Z1335⟩,⟨(R u60 Z2259 60),Z6798,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3550,Z7447,Z3550,Z3550⟩⟩,⟨⟨(R u68 Z581 68),(R Z5213 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z6284,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2613,(R Z6950 u95 95),Z2613,Z2613⟩,⟨Z3792,Z7649,Z3792,Z3792⟩⟩,⟨⟨(R u65 Z840 65),(R Z5426 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1905 117),Z6486,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 Z2904 120),Z7122,(R u120 Z2904 120),(R u120 Z2904 120)⟩,(R (R Z4046 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4505 u126 126),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1138,(R (R Z5822 u112 112) u127 127),Z1138,Z1138⟩,⟨(R u106 Z2180 106),Z6733,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3352,Z7335,Z3352,Z3352⟩⟩,⟨⟨Z384,(R (R Z4804 u78 78) u91 91),Z384,Z384⟩,⟨Z1396,Z6138,Z1396,Z1396⟩,⟨Z2326,Z6826,Z2326,Z2326⟩,⟨Z3610,Z7477,Z3610,Z3610⟩⟩,⟨⟨(R u79 Z637 79),(R Z5251 u112 112),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u106 Z1740 106),Z6328,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2669,(R Z7004 u95 95),Z2669,Z2669⟩,⟨Z3862,(R (R Z7701 u46 46) u95 95),Z3862,Z3862⟩⟩,⟨⟨Z914,(R (R Z5488 u91 91) u112 112),Z914,Z914⟩,⟨Z1959,Z6538,Z1959,Z1959⟩,⟨(R u121 Z2935 121),Z7158,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4227 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4294,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),(R Z5558 u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2018 103),Z6602,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2999,Z7199,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z218 65),(R Z4646 u127 127),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1242 57),Z5970,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2214,Z6759,Z2214,Z2214⟩,⟨Z3422,Z7399,Z3422,Z3422⟩⟩,⟨⟨(R Z462 u42 42),(R Z4868 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1496 u95 95),Z6210,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u103 (R u79 Z2445 79) 103),(R Z6865 u46 46),(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨Z3696,(R Z7548 u46 46),Z3696,Z3696⟩⟩,⟨⟨(R Z677 u46 46),(R Z5313 u91 91),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1818,Z6394,Z1818,Z1818⟩,⟨(R u117 Z2739 117),Z7066,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨(R Z3971 u127 127),(R (R Z7778 u46 46) u95 95),(R Z3971 u127 127),(R Z3971 u127 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4350 u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5678 u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u120 (R u103 Z2059 103) 120),Z6656,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7248 u95 95),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4692 u127 127),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1310,Z6022,Z1310,Z1310⟩,⟨Z2234,Z6781,Z2234,Z2234⟩,⟨Z3493,Z7431,Z3493,Z3493⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4896 u78 78) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u126 126),Z6256,(R (R (R Z1551 u78 78) u86 86) u126 126),(R (R (R Z1551 u78 78) u86 86) u126 126)⟩,⟨Z2560,Z6914,Z2560,Z2560⟩,⟨Z3758,(R Z7599 u95 95),Z3758,Z3758⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R Z5390 u112 112),(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R u68 Z1859 68),Z6452,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7095,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨(R Z4020 u78 78),(R Z7849 u46 46),(R Z4020 u78 78),(R Z4020 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4402,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u22 Z1090 22),(R Z5795 u127 127),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R u121 Z2128 121),Z6715,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3232 u64 64),(R Z7298 u95 95),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4784 u78 78) u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1339,(R Z6086 u46 46),Z1339,Z1339⟩,⟨(R u106 Z2272 106),Z6803,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3575,Z7451,Z3575,Z3575⟩⟩,⟨⟨(R u68 Z590 68),(R Z5217 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6298,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2637,Z6968,Z2637,Z2637⟩,⟨Z3809,(R Z7657 u95 95),Z3809,Z3809⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5447 u91 91) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6502,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u57 Z2917 57),(R Z7128 u95 95),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4510 u127 127),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1156,(R Z5830 u126 126),Z1156,Z1156⟩,⟨(R u106 Z2184 106),Z6737,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3359,Z7341,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4808 u78 78) u91 91),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1415 u32 32),Z6150,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2342,(R Z6835 u46 46),Z2342,Z2342⟩,⟨Z3632,Z7491,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z641 79),(R Z5278 u112 112),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1750,(R Z6336 u46 46),Z1750,Z1750⟩,⟨(R u120 Z2693 120),(R Z7027 u46 46),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3874,Z7720,Z3874,Z3874⟩⟩,⟨⟨Z926,(R Z5494 u91 91),Z926,Z926⟩,⟨Z1966,Z6550,Z1966,Z1966⟩,⟨(R u121 Z2939 121),(R Z7163 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4246 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4251 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z942,Z5523,Z942,Z942⟩,⟨Z1972,Z6562,Z1972,Z1972⟩,⟨(R u121 Z2944 121),Z7176,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z180 1),Z4600,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z5846 u112 112) u127 127),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z2189,Z6743,Z2189,Z2189⟩,⟨Z3384,Z7356,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z421 65),(R Z4818 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1450,Z6162,Z1450,Z1450⟩,⟨(R u106 Z2379 106),Z6843,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3644,(R Z7508 u46 46),Z3644,Z3644⟩⟩,⟨⟨Z654,(R Z5285 u112 112),Z654,Z654⟩,⟨(R Z1787 u39 39),Z6350,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2716 u124 124),(R Z7049 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3879,(R (R Z7737 u46 46) u95 95),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4310 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),(R Z5566 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R u103 Z2028 103) u119 119),Z6618,(R (R u103 Z2028 103) u119 119),(R (R u103 Z2028 103) u119 119)⟩,⟨(R u57 Z3010 57),Z7212,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z243,(R (R Z4665 u112 112) u126 126),Z243,Z243⟩,⟨(R u121 Z1270 121),Z5990,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,Z6767,Z2220,Z2220⟩,⟨Z3430,(R Z7407 u46 46),Z3430,Z3430⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4876 u78 78) u112 112),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u22 Z1505 22),Z6222,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6879 u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3727,(R Z7574 u46 46),Z3727,Z3727⟩⟩,⟨⟨(R u79 Z736 79),Z5328,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u4 Z1831 4),(R Z6416 u95 95),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2749 117),(R Z7073 u95 95),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨(R Z3987 u78 78),(R Z7788 u95 95),(R Z3987 u78 78),(R Z3987 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4366 u91 91) u127 127),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 (R u22 Z1027 22) 53),(R Z5687 u112 112),(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨(R u120 Z2072 120),Z6666,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7269,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),(R (R Z4730 u126 126) u127 127),(R u103 (R u79 Z322 79) 103),(R u103 (R u79 Z322 79) 103)⟩,⟨Z1319,Z6050,Z1319,Z1319⟩,⟨Z2239,Z6788,Z2239,Z2239⟩,⟨Z3531,Z7438,Z3531,Z3531⟩⟩,⟨⟨(R u4 Z561 4),Z5199,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1574 u15 15) u32 32),Z6270,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2582,(R Z6923 u95 95),Z2582,Z2582⟩,⟨Z3776,(R Z7623 u46 46),Z3776,Z3776⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z5411 u127 127),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1865,Z6472,Z1865,Z1865⟩,⟨(R u128 (R u120 Z2896 120) 128),Z7108,(R u128 (R u120 Z2896 120) 128),(R u128 (R u120 Z2896 120) 128)⟩,(R Z4027 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4416 u126 126),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u22 Z1101 22),Z5802,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u106 Z2171 106),Z6720,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3317,Z7305,Z3317,Z3317⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4792 u78 78) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1349,Z6110,Z1349,Z1349⟩,⟨Z2313,(R Z6814 u46 46),Z2313,Z2313⟩,⟨Z3586,(R Z7458 u95 95),Z3586,Z3586⟩⟩,⟨⟨Z609,(R Z5228 u112 112),Z609,Z609⟩,⟨(R u65 Z1700 65),Z6310,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,(R Z6978 u46 46),Z2659,Z2659⟩,⟨Z3839,Z7679,Z3839,Z3839⟩⟩,⟨⟨(R u22 Z882 22),(R Z5476 u91 91),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1937,Z6516,Z1937,Z1937⟩,⟨(R u57 Z2928 57),Z7134,(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4278,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z964 u91 91),Z5527,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1976,(R Z6580 u95 95),Z1976,Z1976⟩,⟨(R u60 (R u57 Z2950 57) 60),Z7189,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4622 u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5868 u126 126) u127 127),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2198,Z6748,Z2198,Z2198⟩,⟨Z3390,(R (R Z7366 u46 46) u95 95),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4824 u78 78) u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1470,Z6188,Z1470,Z1470⟩,⟨Z2404,(R Z6850 u95 95),Z2404,Z2404⟩,⟨Z3651,(R Z7518 u46 46),Z3651,Z3651⟩⟩,⟨⟨Z660,(R (R Z5296 u112 112) u126 126),Z660,Z660⟩,⟨(R u103 Z1796 103),(R Z6366 u95 95),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u53 Z2728 53),Z7057,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3883,(R Z7755 u46 46),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4334 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),Z5572,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z2051 u39 39) u56 56),Z6632,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u57 Z3015 57),Z7224,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z258,(R (R Z4670 u112 112) u127 127),Z258,Z258⟩,⟨(R Z1282 u91 91),Z6002,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2224,Z6773,Z2224,Z2224⟩,⟨Z3456,(R Z7414 u95 95),Z3456,Z3456⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4882 u78 78) u127 127),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u22 Z1509 22),Z6234,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2507,Z6889,Z2507,Z2507⟩,⟨Z3735,(R Z7579 u95 95),Z3735,Z3735⟩⟩,⟨⟨(R u79 Z744 79),(R Z5338 u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u4 Z1837 4),Z6428,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2758 53),(R Z7078 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨(R (R Z3992 u78 78) u91 91),(R Z7823 u46 46),(R (R Z3992 u78 78) u91 91),(R (R Z3992 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4374,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5697 u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6680,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7283 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4770 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1328,(R Z6066 u95 95),Z1328,Z1328⟩,⟨Z2247,Z6795,Z2247,Z2247⟩,⟨Z3546,Z7442,Z3546,Z3546⟩⟩,⟨⟨(R u68 Z574 68),(R Z5207 u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z6278 u46 46),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2608,Z6940,Z2608,Z2608⟩,⟨Z3786,(R Z7643 u95 95),Z3786,Z3786⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z5423 u91 91),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u53 Z1891 53),(R Z6480 u46 46),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u120 Z2901 120),Z7115,(R u120 Z2901 120),(R u120 Z2901 120)⟩,(R (R Z4042 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4488 u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1134,(R Z5817 u112 112),Z1134,Z1134⟩,⟨(R u106 Z2176 106),Z6725,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3339,(R Z7328 u46 46),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4798 u78 78) u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1365,Z6126,Z1365,Z1365⟩,⟨(R Z2320 u46 46),Z6823,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3594,Z7466,Z3594,Z3594⟩⟩,⟨⟨(R Z622 u15 15),(R Z5234 u127 127),(R Z622 u15 15),(R Z622 u15 15)⟩,⟨(R Z1734 u42 42),Z6318,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2665 u119 119),(R Z6997 u46 46),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3859,Z7694,Z3859,Z3859⟩⟩,⟨⟨Z905,(R Z5482 u91 91),Z905,Z905⟩,⟨(R Z1950 u46 46),Z6526,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2932 121),(R Z7142 u95 95),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4286 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z969 u91 91),(R Z5552 u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u103 Z2010 103),(R Z6592 u95 95),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7196,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4643 u126 126),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5958,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2210,Z6754,Z2210,Z2210⟩,⟨Z3417,(R Z7388 u46 46),Z3417,Z3417⟩⟩,⟨⟨Z440,(R Z4843 u78 78),Z440,Z440⟩,⟨Z1479,(R Z6200 u95 95),Z1479,Z1479⟩,⟨(R u103 Z2438 103),(R Z6854 u95 95),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3690,(R Z7527 u46 46),Z3690,Z3690⟩⟩,⟨⟨Z669,(R Z5305 u126 126),Z669,Z669⟩,⟨Z1805,Z6382,Z1805,Z1805⟩,⟨(R u53 Z2735 53),Z7063,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3907,(R Z7763 u46 46),Z3907,Z3907⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4345 u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5586 u126 126) u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z2055 u39 39) u56 56),Z6644,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u60 Z3068 60),Z7243,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4676,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1300,(R Z6014 u46 46),Z1300,Z1300⟩,⟨Z2230,Z6777,Z2230,Z2230⟩,⟨Z3472,Z7428,Z3472,Z3472⟩⟩,⟨⟨(R u79 Z532 79),(R (R (R Z4888 u78 78) u112 112) u127 127),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1519,Z6246,Z1519,Z1519⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6904,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3741,(R Z7588 u95 95),Z3741,Z3741⟩⟩,⟨⟨(R u79 Z753 79),(R Z5383 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u68 Z1853 68),Z6438,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 (R u22 Z2762 22) 53),Z7084,(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩,⟨(R Z3996 u78 78),(R Z7838 u46 46),(R Z3996 u78 78),(R Z3996 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4395 u112 112),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R Z1070 u86 86),Z5790,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u121 Z2123 121),(R Z6694 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3183 u46 46),Z7295,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4779 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1336,Z6080,Z1336,Z1336⟩,⟨(R u60 Z2261 60),Z6800,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3566,Z7448,Z3566,Z3566⟩⟩,⟨⟨(R u68 Z583 68),(R Z5214 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1649 96),Z6286,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2623,Z6952,Z2623,Z2623⟩,⟨Z3801,(R Z7654 u95 95),Z3801,Z3801⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5429 u91 91) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1907 117),Z6494,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u128 (R u120 Z2905 120) 128),Z7123,(R u128 (R u120 Z2905 120) 128),(R u128 (R u120 Z2905 120) 128)⟩,(R (R Z4048 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4506 u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1146,Z5823,Z1146,Z1146⟩,⟨(R u106 Z2181 106),Z6734,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3353,Z7337,Z3353,Z3353⟩⟩,⟨⟨Z387,(R (R Z4805 u78 78) u91 91),Z387,Z387⟩,⟨(R u60 Z1398 60),Z6142,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2328,Z6829,Z2328,Z2328⟩,⟨Z3611,(R Z7479 u46 46),Z3611,Z3611⟩⟩,⟨⟨(R u79 Z638 79),(R Z5256 u126 126),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u106 Z1743 106),Z6330,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u60 Z2675 60),(R (R Z7005 u46 46) u95 95),(R u60 Z2675 60),(R u60 Z2675 60)⟩,⟨Z3866,(R Z7702 u95 95),Z3866,Z3866⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z5489 u91 91) u112 112),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1961,Z6542,Z1961,Z1961⟩,⟨(R u121 Z2936 121),(R Z7159 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4228 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4305 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z978 4),(R Z5559 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2021 103),Z6606,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u60 (R u57 Z3000 57) 60),Z7204,(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4647 u127 127),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1245 57),Z5974,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2215,(R Z6760 u46 46),Z2215,Z2215⟩,⟨Z3424,Z7400,Z3424,Z3424⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4869 u78 78) u112 112),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1497 u95 95),Z6212,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2459,(R Z6870 u46 46),Z2459,Z2459⟩,⟨Z3718,(R Z7557 u46 46),Z3718,Z3718⟩⟩,⟨⟨(R Z678 u46 46),(R Z5318 u91 91),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u4 Z1822 4),Z6402,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2740 117),Z7069,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨(R Z3982 u78 78),(R Z7782 u95 95),(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4361 u91 91) u126 126),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5679 u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2060 103),(R Z6658 u46 46),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7253 u46 46),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R Z4702 u126 126),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1313,Z6036,Z1313,Z1313⟩,⟨Z2235,Z6782,Z2235,Z2235⟩,⟨Z3498,Z7432,Z3498,Z3498⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4897 u78 78) u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1564,(R Z6258 u95 95),Z1564,Z1564⟩,⟨Z2572,Z6917,Z2572,Z2572⟩,⟨Z3759,(R Z7600 u95 95),Z3759,Z3759⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5395 u126 126),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u68 Z1860 68),Z6454,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2785 117),Z7097,(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R (R Z4022 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4404,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u22 Z1093 22),(R Z5796 u112 112),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u106 Z2163 106),Z6716,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z3233 u64 64),Z7301,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4785 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1340,(R Z6088 u46 46),Z1340,Z1340⟩,⟨(R (R Z2293 u112 112) u124 124),Z6806,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3579,(R Z7453 u95 95),Z3579,Z3579⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z5220 u91 91) u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z6302,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2639,Z6972,Z2639,Z2639⟩,⟨Z3823,Z7673,Z3823,Z3823⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5452 u91 91) u126 126),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1914 117),Z6506,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2918 57),Z7129,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4197⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4590,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1161,(R (R Z5837 u126 126) u127 127),Z1161,Z1161⟩,⟨(R u106 Z2185 106),Z6738,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3373,Z7343,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4811 u78 78) u91 91) u126 126),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u96 Z1431 96),(R Z6154 u46 46),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2344,Z6836,Z2344,Z2344⟩,⟨Z3633,(R Z7492 u95 95),Z3633,Z3633⟩⟩,⟨⟨Z644,Z5279,Z644,Z644⟩,⟨(R u106 Z1752 106),Z6338,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u120 Z2698 120),(R Z7031 u46 46),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3875,(R Z7723 u46 46),Z3875,Z3875⟩⟩,⟨⟨Z935,(R (R Z5497 u91 91) u126 126),Z935,Z935⟩,⟨Z1968,Z6552,Z1968,Z1968⟩,⟨(R u121 Z2940 121),Z7164,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4247 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4252 u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z944,Z5524,Z944,Z944⟩,⟨Z1973,(R Z6570 u95 95),Z1973,Z1973⟩,⟨(R u121 Z2945 121),(R Z7179 u95 95),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z186 1),Z4604,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R Z5852 u112 112) u126 126) u127 127),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z2194,(R Z6744 u46 46),Z2194,Z2194⟩,⟨Z3385,Z7357,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4819 u78 78) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1453,Z6174,Z1453,Z1453⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),(R Z6844 u46 46),(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3645,Z7509,Z3645,Z3645⟩⟩,⟨⟨Z655,(R Z5290 u126 126),Z655,Z655⟩,⟨(R Z1788 u39 39),Z6354,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u53 Z2721 53),Z7053,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3880,(R Z7738 u95 95),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4311 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R Z5567 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R u103 Z2029 103) u119 119),Z6620,(R (R u103 Z2029 103) u119 119),(R (R u103 Z2029 103) u119 119)⟩,⟨(R u57 Z3011 57),Z7217,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u22 Z244 22),(R (R Z4666 u112 112) u126 126),(R u22 Z244 22),(R u22 Z244 22)⟩,⟨(R u121 Z1271 121),Z5992,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2221,Z6768,Z2221,Z2221⟩,⟨Z3441,Z7411,Z3441,Z3441⟩⟩,⟨⟨(R Z487 u78 78),(R Z4877 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1506,Z6224,Z1506,Z1506⟩,⟨(R (R Z2477 u46 46) u64 64),Z6886,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3729,Z7575,Z3729,Z3729⟩⟩,⟨⟨(R u79 Z738 79),Z5331,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u4 Z1833 4),Z6418,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2750 117),Z7074,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨(R Z3988 u78 78),(R (R Z7791 u46 46) u95 95),(R Z3988 u78 78),(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4367 u91 91) u127 127),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 (R u22 Z1032 22) 53),(R Z5688 u112 112),(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨Z2083,(R Z6674 u46 46),Z2083,Z2083⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7275,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u103 Z323 103),(R (R Z4732 u126 126) u127 127),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1320,Z6054,Z1320,Z1320⟩,⟨Z2240,(R Z6789 u46 46),Z2240,Z2240⟩,⟨Z3540,Z7439,Z3540,Z3540⟩⟩,⟨⟨(R u4 Z563 4),Z5200,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1576 u15 15) u32 32),Z6272,(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2585,(R Z6928 u46 46),Z2585,Z2585⟩,⟨Z3778,Z7633,Z3778,Z3778⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z5417 u126 126) u127 127),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1871,Z6474,Z1871,Z1871⟩,⟨(R u120 Z2898 120),(R Z7109 u95 95),(R u120 Z2898 120),(R u120 Z2898 120)⟩,(R Z4028 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4418 u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u22 Z1102 22),(R Z5805 u126 126),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u106 Z2173 106),Z6721,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3319,(R Z7316 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z367 68),(R Z4793 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1353,Z6114,Z1353,Z1353⟩,⟨(R Z2316 u46 46),Z6818,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3589,(R Z7459 u95 95),Z3589,Z3589⟩⟩,⟨⟨Z619,Z5229,Z619,Z619⟩,⟨Z1706,Z6312,Z1706,Z1706⟩,⟨(R Z2660 u119 119),Z6979,(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3841,(R Z7682 u46 46),Z3841,Z3841⟩⟩,⟨⟨Z888,(R (R Z5479 u91 91) u126 126),Z888,Z888⟩,⟨(R Z1946 u46 46),(R Z6518 u46 46),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2929 57),Z7135,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4217⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4281,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z966,(R Z5530 u126 126),Z966,Z966⟩,⟨(R u103 Z2005 103),(R Z6584 u95 95),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u57 Z2951 57),Z7191,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4623 u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u120 Z1215 120),Z5903,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2200,Z6749,Z2200,Z2200⟩,⟨Z3412,(R Z7373 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4825 u78 78) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1471,Z6190,Z1471,Z1471⟩,⟨Z2407,(R Z6851 u95 95),Z2407,Z2407⟩,⟨Z3671,(R Z7522 u95 95),Z3671,Z3671⟩⟩,⟨⟨Z663,(R (R Z5297 u112 112) u127 127),Z663,Z663⟩,⟨Z1799,Z6370,Z1799,Z1799⟩,⟨(R u53 Z2729 53),Z7058,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3884,Z7756,Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z35,(R Z4338 u91 91),Z35,Z35⟩,⟨(R u68 Z1002 68),(R Z5576 u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2052 u39 39),Z6634,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u121 Z3039 121),Z7235,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z4671 u112 112) u127 127),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1288,Z6006,Z1288,Z1288⟩,⟨Z2225,Z6774,Z2225,Z2225⟩,⟨Z3469,(R Z7419 u46 46),Z3469,Z3469⟩⟩,⟨⟨Z517,(R (R Z4883 u78 78) u112 112),Z517,Z517⟩,⟨Z1510,Z6236,Z1510,Z1510⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6892 u95 95),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3737,Z7582,Z3737,Z3737⟩⟩,⟨⟨(R u79 Z746 79),(R Z5339 u127 127),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u4 Z1838 4),Z6430,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2759 53),Z7079,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨(R Z3993 u78 78),(R Z7827 u46 46),(R Z3993 u78 78),(R Z3993 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4375,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5700 u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6682,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3180 u64 64),(R Z7287 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4775 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1329,Z6070,Z1329,Z1329⟩,⟨(R u60 Z2248 60),Z6796,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3547,(R Z7444 u95 95),Z3547,Z3547⟩⟩,⟨⟨(R u68 Z577 68),(R Z5208 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1646 96),(R Z6280 u46 46),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2610,(R Z6942 u46 46),Z2610,Z2610⟩,⟨Z3787,Z7647,Z3787,Z3787⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z5424 u91 91) u112 112),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6482,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u128 (R u120 Z2902 120) 128),Z7118,(R u128 (R u120 Z2902 120) 128),(R u128 (R u120 Z2902 120) 128)⟩,(R (R Z4043 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4490,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1135,(R Z5818 u112 112),Z1135,Z1135⟩,⟨(R u106 Z2177 106),(R Z6727 u46 46),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3341,Z7332,Z3341,Z3341⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4799 u78 78) u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1367,Z6130,Z1367,Z1367⟩,⟨Z2321,Z6824,Z2321,Z2321⟩,⟨Z3595,Z7472,Z3595,Z3595⟩⟩,⟨⟨(R Z623 u15 15),Z5249,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R Z1736 u42 42),Z6322,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2666,Z6998,Z2666,Z2666⟩,⟨Z3860,(R Z7699 u95 95),Z3860,Z3860⟩⟩,⟨⟨(R Z911 u86 86),(R (R Z5486 u91 91) u126 126),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1954,(R Z6534 u95 95),Z1954,Z1954⟩,⟨(R u121 Z2933 121),Z7146,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4287 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,Z5554,Z970,Z970⟩,⟨(R u103 Z2012 103),(R Z6594 u95 95),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u121 Z2981 121),Z7197,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4644 u126 126),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1235,Z5962,Z1235,Z1235⟩,⟨Z2212,(R Z6755 u95 95),Z2212,Z2212⟩,⟨Z3418,(R Z7392 u46 46),Z3418,Z3418⟩⟩,⟨⟨Z452,(R (R Z4847 u78 78) u126 126),Z452,Z452⟩,⟨Z1481,Z6202,Z1481,Z1481⟩,⟨(R u79 Z2440 79),Z6858,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3691,Z7528,Z3691,Z3691⟩⟩,⟨⟨(R Z675 u46 46),(R Z5306 u127 127),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u103 Z1808 103),(R Z6386 u46 46),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2736 53),(R Z7064 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3950,(R Z7764 u46 46),Z3950,Z3950⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4346 u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),Z5672,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2056 u56 56),Z6646,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u60 Z3072 60),(R Z7244 u46 46),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z281,(R Z4686 u126 126),Z281,Z281⟩,⟨Z1302,(R Z6016 u46 46),Z1302,Z1302⟩,⟨Z2232,Z6779,Z2232,Z2232⟩,⟨Z3475,Z7429,Z3475,Z3475⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4892 u78 78) u126 126),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u22 Z1520 22),Z6250,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6910,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3754,(R Z7593 u46 46),Z3754,Z3754⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R Z5388 u126 126),(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u68 Z1854 68),Z6442,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 (R u22 Z2763 22) 53),(R Z7086 u95 95),(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩,⟨(R Z4004 u78 78),(R Z7843 u46 46),(R Z4004 u78 78),(R Z4004 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4396 u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u22 Z1087 22),Z5791,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R u121 Z2125 121),Z6702,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3230,Z7296,Z3230,Z3230⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4782 u78 78) u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1337,Z6082,Z1337,Z1337⟩,⟨(R Z2264 u42 42),Z6801,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3568,(R Z7449 u46 46),Z3568,Z3568⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z5215 u91 91) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6294,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2634,Z6961,Z2634,Z2634⟩,⟨Z3803,(R Z7655 u95 95),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5430 u91 91) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6496,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u120 (R Z2908 u119 119) 120),(R Z7124 u46 46),(R u120 (R Z2908 u119 119) 120),(R u120 (R Z2908 u119 119) 120)⟩,Z4190⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4507 u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1151,(R Z5826 u126 126),Z1151,Z1151⟩,⟨(R u106 Z2182 106),Z6735,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3355,Z7338,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u60 Z1409 60),Z6146,(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨Z2330,(R Z6830 u95 95),Z2330,Z2330⟩,⟨Z3613,(R Z7483 u46 46),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z639 79),(R Z5257 u127 127),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u106 Z1746 106),Z6332,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u60 Z2680 60),(R Z7006 u95 95),(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3868,Z7718,Z3868,Z3868⟩⟩,⟨⟨(R Z916 u86 86),(R (R (R Z5492 u91 91) u112 112) u126 126),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1963,Z6546,Z1963,Z1963⟩,⟨(R u121 Z2937 121),Z7160,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4306 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z980 4),Z5561,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R u103 Z2024 103) u119 119),Z6608,(R (R u103 Z2024 103) u119 119),(R (R u103 Z2024 103) u119 119)⟩,⟨(R u60 (R u57 Z3001 57) 60),Z7205,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨Z225,(R Z4649 u112 112),Z225,Z225⟩,⟨(R u57 Z1248 57),Z5978,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2216,Z6761,Z2216,Z2216⟩,⟨Z3425,Z7401,Z3425,Z3425⟩⟩,⟨⟨(R Z466 u42 42),(R Z4870 u78 78),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1498,Z6214,Z1498,Z1498⟩,⟨Z2461,(R Z6874 u46 46),Z2461,Z2461⟩,⟨Z3719,Z7567,Z3719,Z3719⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z5320 u91 91) u112 112),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u4 Z1825 4),Z6406,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2741 117),Z7070,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨(R Z3984 u78 78),(R (R Z7783 u46 46) u95 95),(R Z3984 u78 78),(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4362 u91 91) u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5680 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u120 (R u103 Z2062 103) 120),(R Z6660 u46 46),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7259 u95 95),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4704 u126 126),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1315,Z6042,Z1315,Z1315⟩,⟨Z2236,Z6783,Z2236,Z2236⟩,⟨Z3501,Z7434,Z3501,Z3501⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4903 u78 78) u126 126) u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1566,(R Z6260 u95 95),Z1566,Z1566⟩,⟨Z2576,Z6919,Z2576,Z2576⟩,⟨Z3762,(R (R Z7601 u46 46) u95 95),Z3762,Z3762⟩⟩,⟨⟨Z758,(R Z5396 u127 127),Z758,Z758⟩,⟨(R u68 Z1862 68),Z6462,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2817 53),(R Z7098 u95 95),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R Z4023 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4413 u126 126),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u22 Z1097 22),(R Z5797 u112 112),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u106 Z2164 106),Z6717,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3234 u64 64),Z7302,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4787 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1344,Z6094,Z1344,Z1344⟩,⟨Z2295,Z6807,Z2295,Z2295⟩,⟨Z3581,(R Z7455 u95 95),Z3581,Z3581⟩⟩,⟨⟨Z595,(R (R Z5221 u91 91) u127 127),Z595,Z595⟩,⟨(R u1 Z1663 1),Z6304,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2647,(R Z6973 u95 95),Z2647,Z2647⟩,⟨Z3830,(R Z7674 u46 46),Z3830,Z3830⟩⟩,⟨⟨Z859,(R (R Z5453 u91 91) u127 127),Z859,Z859⟩,⟨(R u117 Z1917 117),Z6510,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2921 57),Z7131,(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4198⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4594 u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1167,(R (R Z5841 u112 112) u126 126),Z1167,Z1167⟩,⟨(R u106 Z2186 106),(R Z6739 u95 95),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3375,(R Z7344 u95 95),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4812 u78 78) u91 91) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1432 96),(R Z6156 u46 46),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2345,(R Z6839 u95 95),Z2345,Z2345⟩,⟨Z3637,Z7501,Z3637,Z3637⟩⟩,⟨⟨Z645,Z5280,Z645,Z645⟩,⟨(R u106 Z1755 106),Z6340,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u120 Z2699 120),Z7038,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3876,Z7724,Z3876,Z3876⟩⟩,⟨⟨Z938,(R (R Z5498 u91 91) u127 127),Z938,Z938⟩,⟨Z1969,(R Z6554 u46 46),Z1969,Z1969⟩,⟨(R u121 Z2941 121),(R Z7167 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4248 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4254 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z950,(R Z5525 u112 112),Z950,Z950⟩,⟨Z1974,(R Z6574 u95 95),Z1974,Z1974⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z7184 u46 46),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4616 u126 126),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z5856 u127 127),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z2195,Z6745,Z2195,Z2195⟩,⟨Z3386,(R Z7358 u46 46),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z424 65),(R Z4820 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1459,Z6182,Z1459,Z1459⟩,⟨Z2401,Z6845,Z2401,Z2401⟩,⟨Z3647,Z7512,Z3647,Z3647⟩⟩,⟨⟨Z657,(R Z5291 u127 127),Z657,Z657⟩,⟨Z1789,Z6358,Z1789,Z1789⟩,⟨(R u53 Z2724 53),Z7055,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3881,(R Z7750 u46 46),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4314 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),(R (R Z5570 u112 112) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2030,Z6622,Z2030,Z2030⟩,⟨(R u57 Z3012 57),Z7221,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u22 Z248 22),(R (R Z4667 u112 112) u126 126),(R u22 Z248 22),(R u22 Z248 22)⟩,⟨(R u121 Z1279 121),(R Z5994 u95 95),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,Z6769,Z2222,Z2222⟩,⟨Z3443,Z7412,Z3443,Z3443⟩⟩,⟨⟨Z493,(R Z4878 u78 78),Z493,Z493⟩,⟨Z1507,Z6226,Z1507,Z1507⟩,⟨(R (R Z2478 u46 46) u64 64),Z6887,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3732,Z7576,Z3732,Z3732⟩⟩,⟨⟨(R u79 Z740 79),Z5332,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u4 Z1834 4),Z6422,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2751 117),Z7076,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨(R (R Z3989 u78 78) u91 91),(R (R Z7792 u46 46) u95 95),(R (R Z3989 u78 78) u91 91),(R (R Z3989 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4368 u91 91) u127 127),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5691 u112 112) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u57 Z2095 57),(R Z6676 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7279 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),(R Z4768 u78 78),(R u103 (R u79 Z327 79) 103),(R u103 (R u79 Z327 79) 103)⟩,⟨Z1322,Z6058,Z1322,Z1322⟩,⟨Z2241,Z6790,Z2241,Z2241⟩,⟨Z3543,(R Z7440 u46 46),Z3543,Z3543⟩⟩,⟨⟨(R u4 Z564 4),(R Z5201 u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1643 96),Z6274,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2602,Z6933,Z2602,Z2602⟩,⟨Z3780,(R Z7639 u46 46),Z3780,Z3780⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5419 u91 91),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u53 Z1879 53),Z6476,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u128 (R u120 Z2899 120) 128),Z7112,(R u128 (R u120 Z2899 120) 128),(R u128 (R u120 Z2899 120) 128)⟩,(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4482,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1129,(R Z5806 u127 127),Z1129,Z1129⟩,⟨(R u106 Z2174 106),(R Z6722 u95 95),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3331,Z7320,Z3331,Z3331⟩⟩,⟨⟨(R u68 Z371 68),(R Z4794 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1358,Z6118,Z1358,Z1358⟩,⟨(R Z2318 u46 46),Z6819,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3591,Z7462,Z3591,Z3591⟩⟩,⟨⟨(R Z620 u15 15),Z5230,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1712,(R Z6314 u95 95),Z1712,Z1712⟩,⟨(R Z2661 u119 119),(R Z6988 u46 46),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3854,(R Z7688 u95 95),Z3854,Z3854⟩⟩,⟨⟨Z892,(R (R Z5480 u91 91) u127 127),Z892,Z892⟩,⟨(R Z1948 u46 46),(R Z6520 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2930 121),(R Z7139 u95 95),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4219⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4282,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z967 u91 91),(R Z5531 u127 127),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u103 Z2007 103),(R (R Z6586 u46 46) u95 95),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u57 Z2953 57),(R Z7193 u95 95),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z207 65),Z4630,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z5947,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2204,Z6751,Z2204,Z2204⟩,⟨Z3413,(R Z7379 u46 46),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z431 65),(R Z4840 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1472,Z6194,Z1472,Z1472⟩,⟨Z2413,(R (R Z6852 u46 46) u95 95),Z2413,Z2413⟩,⟨Z3675,Z7525,Z3675,Z3675⟩⟩,⟨⟨Z664,(R Z5301 u126 126),Z664,Z664⟩,⟨(R u103 Z1802 103),Z6374,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2731 53),(R Z7059 u95 95),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3885,(R Z7759 u46 46),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4342 u91 91) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5579 u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z6638 u46 46),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z7238,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4672 u112 112) u127 127),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1291,Z6010,Z1291,Z1291⟩,⟨Z2226,(R Z6775 u46 46),Z2226,Z2226⟩,⟨Z3470,Z7423,Z3470,Z3470⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4884 u78 78) u112 112),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u22 Z1517 22),Z6238,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6897 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3738,(R Z7584 u46 46),Z3738,Z3738⟩⟩,⟨⟨(R u79 Z749 79),(R Z5362 u127 127),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u68 Z1848 68),(R Z6434 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 (R u22 Z2760 22) 53),Z7080,(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩,⟨(R Z3994 u78 78),(R Z7833 u46 46),(R Z3994 u78 78),(R Z3994 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4386,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5707 u126 126) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6690 u46 46),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7290,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4776 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1331,Z6074,Z1331,Z1331⟩,⟨(R u60 Z2250 60),(R Z6797 u95 95),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3548,Z7445,Z3548,Z3548⟩⟩,⟨⟨(R u68 Z580 68),(R Z5210 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z6282,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2611,Z6949,Z2611,Z2611⟩,⟨Z3789,(R Z7648 u46 46),Z3789,Z3789⟩⟩,⟨⟨(R u1 Z814 1),(R Z5425 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1903 117),Z6484,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u128 (R u120 Z2903 120) 128),(R Z7119 u95 95),(R u128 (R u120 Z2903 120) 128),(R u128 (R u120 Z2903 120) 128)⟩,(R (R Z4044 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4491,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1137,(R (R Z5821 u112 112) u126 126),Z1137,Z1137⟩,⟨(R u106 Z2178 106),Z6732,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3351,(R Z7334 u95 95),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4801 u78 78) u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1394,(R Z6136 u95 95),Z1394,Z1394⟩,⟨Z2325,(R Z6825 u46 46),Z2325,Z2325⟩,⟨Z3596,(R Z7475 u46 46),Z3596,Z3596⟩⟩,⟨⟨(R Z625 u15 15),Z5250,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R Z1738 u42 42),Z6326,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u60 Z2668 60),(R Z7003 u95 95),(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3861,(R Z7700 u95 95),Z3861,Z3861⟩⟩,⟨⟨(R Z913 u86 86),(R (R Z5487 u91 91) u127 127),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1957,(R Z6536 u95 95),Z1957,Z1957⟩,⟨(R u121 Z2934 121),Z7149,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4226 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4290,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),(R Z5557 u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2016 103),(R Z6596 u95 95),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7198 u46 46),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4645 u127 127),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1239 57),Z5966,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2213,Z6758,Z2213,Z2213⟩,⟨Z3420,(R Z7393 u46 46),Z3420,Z3420⟩⟩,⟨⟨Z461,(R (R Z4848 u78 78) u127 127),Z461,Z461⟩,⟨(R Z1495 u95 95),Z6206,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u103 (R u79 Z2442 79) 103),Z6860,(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨Z3692,(R Z7536 u95 95),Z3692,Z3692⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z5312 u126 126) u127 127),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1815,Z6390,Z1815,Z1815⟩,⟨(R u117 Z2738 117),Z7065,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3954,(R (R Z7772 u46 46) u95 95),Z3954,Z3954⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4347 u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),(R Z5673 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2057 103),Z6654,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7245,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R Z4690 u127 127),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1305,Z6018,Z1305,Z1305⟩,⟨Z2233,Z6780,Z2233,Z2233⟩,⟨Z3489,(R Z7430 u46 46),Z3489,Z3489⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4893 u78 78) u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1527 96),Z6254,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6913 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3756,Z7594,Z3756,Z3756⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),(R Z5389 u127 127),(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R u68 Z1857 68),Z6450,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7091 u46 46),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨(R Z4016 u78 78),(R Z7844 u46 46),(R Z4016 u78 78),(R Z4016 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4398,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u22 Z1088 22),(R Z5794 u126 126),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u121 Z2126 121),Z6714,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3231,Z7297,Z3231,Z3231⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4783 u78 78) u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1338,Z6084,Z1338,Z1338⟩,⟨(R u106 Z2270 106),(R Z6802 u46 46),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3574,Z7450,Z3574,Z3574⟩⟩,⟨⟨(R u68 Z587 68),(R Z5216 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6296,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2635,(R Z6967 u46 46),Z2635,Z2635⟩,⟨Z3806,(R (R Z7656 u46 46) u95 95),Z3806,Z3806⟩⟩,⟨⟨(R u65 Z849 65),(R Z5445 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6500 u95 95),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u57 Z2914 57),Z7125,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4508 u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1155,(R Z5827 u127 127),Z1155,Z1155⟩,⟨(R u106 Z2183 106),Z6736,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3357,(R Z7339 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4807 u78 78) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u60 Z1410 60),Z6148,(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨Z2336,Z6833,Z2336,Z2336⟩,⟨Z3620,(R Z7484 u46 46),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z640 79),Z5277,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u106 Z1749 106),(R Z6334 u46 46),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u60 Z2681 60),(R Z7023 u46 46),(R u60 Z2681 60),(R u60 Z2681 60)⟩,⟨Z3873,(R Z7719 u46 46),Z3873,Z3873⟩⟩,⟨⟨Z917,(R (R (R Z5493 u91 91) u112 112) u127 127),Z917,Z917⟩,⟨Z1965,Z6548,Z1965,Z1965⟩,⟨(R u121 Z2938 121),Z7161,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4245 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4307 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z982 4),(R Z5564 u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R u103 Z2026 103) u119 119),Z6610,(R (R u103 Z2026 103) u119 119),(R (R u103 Z2026 103) u119 119)⟩,⟨(R u60 (R u57 Z3002 57) 60),Z7210,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨Z228,(R Z4650 u112 112),Z228,Z228⟩,⟨(R u57 Z1254 57),Z5982,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2217,Z6764,Z2217,Z2217⟩,⟨Z3427,(R Z7402 u95 95),Z3427,Z3427⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z4874 u78 78) u126 126),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1499 u95 95),(R Z6218 u46 46),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2463,Z6875,Z2463,Z2463⟩,⟨Z3722,Z7568,Z3722,Z3722⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z5325 u91 91) u126 126),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u4 Z1827 4),Z6410,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2747 117),Z7071,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨(R Z3985 u78 78),(R Z7784 u95 95),(R Z3985 u78 78),(R Z3985 u78 78)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4364 u91 91) u126 126),Z88,Z88⟩,⟨Z1018,(R Z5685 u126 126),Z1018,Z1018⟩,⟨(R u120 (R u103 Z2066 103) 120),Z6662,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7260 u95 95),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),(R Z4706 u127 127),(R u103 (R u79 Z316 79) 103),(R u103 (R u79 Z316 79) 103)⟩,⟨Z1316,Z6044,Z1316,Z1316⟩,⟨Z2237,(R Z6784 u95 95),Z2237,Z2237⟩,⟨Z3505,(R Z7435 u95 95),Z3505,Z3505⟩⟩,⟨⟨(R u4 Z557 4),(R Z5193 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1568,Z6262,Z1568,Z1568⟩,⟨Z2580,Z6920,Z2580,Z2580⟩,⟨Z3763,(R Z7602 u95 95),Z3763,Z3763⟩⟩,⟨⟨Z771,(R (R Z5401 u112 112) u126 126),Z771,Z771⟩,⟨(R u68 Z1863 68),Z6466,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2819 53),(R Z7103 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R (R Z4024 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4414 u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u22 Z1098 22),(R (R Z5800 u112 112) u126 126),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u106 Z2166 106),Z6718,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3235 u64 64),(R Z7303 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4790 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1346,Z6102,Z1346,Z1346⟩,⟨Z2308,Z6808,Z2308,Z2308⟩,⟨Z3583,(R Z7456 u95 95),Z3583,Z3583⟩⟩,⟨⟨Z599,Z5226,Z599,Z599⟩,⟨(R u65 Z1689 65),Z6306,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2648,Z6975,Z2648,Z2648⟩,⟨Z3833,Z7675,Z3833,Z3833⟩⟩,⟨⟨Z864,(R (R Z5474 u91 91) u112 112),Z864,Z864⟩,⟨Z1924,Z6512,Z1924,Z1924⟩,⟨(R u57 Z2922 57),Z7132,(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4199⟩⟩,⟨⟨⟨Z175,(R Z4596 u112 112),Z175,Z175⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z5842 u112 112) u127 127),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u106 Z2187 106),Z6740,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3376,(R Z7349 u46 46),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z415 65),(R Z4814 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1444 u91 91) u124 124),Z6158,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2346,Z6840,Z2346,Z2346⟩,⟨Z3641,Z7502,Z3641,Z3641⟩⟩,⟨⟨(R Z650 u78 78),(R Z5283 u126 126),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1761,Z6342,Z1761,Z1761⟩,⟨(R u120 Z2704 120),Z7042,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3877,(R Z7733 u95 95),Z3877,Z3877⟩⟩,⟨⟨Z940,(R (R Z5502 u91 91) u127 127),Z940,Z940⟩,⟨Z1970,(R Z6556 u46 46),Z1970,Z1970⟩,⟨(R u121 Z2942 121),Z7173,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4249 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28942 ok28942)
