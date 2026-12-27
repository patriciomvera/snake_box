import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s17744 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 117661569302606) (lf 155659) (lf 155659)) (node (lf 1080961228892078224) (lf 846764696245076000) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 119311374549144) (lf 3260685)) (node (node (lf 5435957261) (lf 1022418281220735008) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124558541550665754) (lf 1044936275599802424) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1908841) (lf 3260743)) (node (node (lf 1270064576834265106) (lf 124807723745348) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 13624729795) (lf 7584211023) (lf 3383707)) (node (node (lf 3825606697) (lf 6936768483318561112078) (lf 3825606697) (lf 3825606697)) (lf 51132727140365) (lf 8523800663) (lf 7600869300864496861228))) (node (node (node (lf 335897) (lf 9371981942711529554020) (lf 335897) (lf 335897)) (node (lf 33538930286629) (lf 6936768496512700645414) (lf 33538930286629) (lf 33538930286629)) (lf 52232909938767) (lf 3162395)) (node (node (lf 12013707411) (lf 1044959919126413348) (lf 12013707411) (lf 12013707411)) (node (lf 4094074925) (lf 891820483728162884) (lf 4094074925) (lf 4094074925)) (lf 1080992019110232232) (lf 3277145)) (node (node (lf 12684796045) (lf 1044959922616074328) (lf 12684796045) (lf 12684796045)) (lf 12027736546106405347394) (lf 62129856913489) (lf 131953475846196)) (node (node (lf 3959791659) (lf 140747018469390) (lf 3959791659) (lf 3959791659)) (lf 52232104501263) (lf 2089211) (lf 139649520484396))) (node (node (node (lf 9597722763) (lf 1022424876948422668) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759972) (lf 846773492338098224) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 811043) (lf 3309863)) (node (node (lf 1252047979033059346) (lf 1044959919931719728) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 516155) (lf 1044953867785797712) (lf 516155) (lf 516155)) (lf 1941675) (lf 3506533)) (node (node (lf 55528894308389) (lf 7969660049559096819724) (lf 55528894308389) (lf 55528894308389)) (lf 5973286983) (lf 974947) (lf 119860458373196)) (node (node (lf 103915728511141) (lf 8560117993903508357140) (lf 103915728511141) (lf 103915728511141)) (lf 14698602707) (lf 14093884496544902398014) (lf 139650057355316))) (node (node (node (lf 13758734477) (lf 124804502519828) (lf 13758734477) (lf 13758734477)) (node (lf 135801968320663) (lf 846777890384609336) (lf 135801968320663) (lf 135801968320663)) (lf 9003074083391570215076) (lf 3440955)) (node (node (lf 3825475609) (lf 1022425979681292348) (lf 3825475609) (lf 3825475609)) (lf 4228325409) (lf 8389501005) (lf 3482023)) (node (node (lf 10847144912192706764834) (lf 891789697402585100) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 6107537483) (lf 1859763) (lf 139652339056726)) (node (node (lf 7449485351) (lf 82469680971798) (lf 7449485351) (lf 7449485351)) (lf 48934106488855) (lf 3187075) (lf 9371972912422530613306)))) (node (node (node (node (lf 548899) (lf 126457662455886) (lf 548899) (lf 548899)) (node (lf 3557187619) (lf 140748226428960) (lf 3557187619) (lf 3557187619)) (lf 104576584825608357357961290) (lf 3244303)) (node (node (lf 9731956877) (lf 1022424878290599968) (lf 9731956877) (lf 9731956877)) (node (lf 9224227824150620029098) (lf 882808886426894396) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 62129454227497) (lf 3457357)) (node (node (lf 12550627467) (lf 1044959921273897028) (lf 12550627467) (lf 12550627467)) (lf 1613893) (lf 909415) (lf 3539327)) (node (node (lf 11879653543) (lf 828740403070435342) (lf 11879653543) (lf 11879653543)) (lf 129756131049668) (lf 7986667575) (lf 9371783753541599313964))) (node (node (node (lf 1253521) (lf 9372081021903331885156) (lf 1253521) (lf 1253521)) (node (lf 93091568025198314593337380) (lf 8560136018197622521894) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1576312102422495310) (lf 3178785)) (node (node (lf 14161207443) (lf 1022421580158320678) (lf 14161207443) (lf 14161207443)) (node (lf 103916399665325) (lf 140750642446404) (lf 103916399665325) (lf 103916399665325)) (lf 1007725) (lf 3473755)) (node (node (lf 103364831641740) (lf 17181728860) (lf 103364831641740) (lf 103364831641740)) (lf 118211393151171) (lf 141303419314353) (lf 112162400469046)) (node (node (lf 12550758563) (lf 140747018584078) (lf 12550758563) (lf 12550758563)) (lf 130855776895118) (lf 14020088513050675347548) (lf 9371783757939645825076))) (node (node (node (lf 13624270987) (lf 1044959917515800588) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424645268) (lf 8560136023695180660784) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1859747) (lf 3457325)) (node (node (lf 100065759912082) (lf 1022420481854636088) (lf 100065759912082) (lf 100065759912082)) (node (lf 1040447) (lf 140753058463824) (lf 1040447) (lf 1040447)) (lf 1958059) (lf 3178857)) (node (node (lf 10773348927599102173218) (lf 6493974566855176880140) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 7047028805) (lf 811059) (lf 138552156323916)) (node (node (lf 130304007577741) (lf 891794096388620308) (lf 130304007577741) (lf 130304007577741)) (lf 14698569875) (lf 140204310388927) (lf 113261912113206))) (node (node (node (lf 9664848010) (lf 140752723279892) (lf 9664848010) (lf 9664848010)) (node (lf 31339772813353) (lf 855785089639366712) (lf 31339772813353) (lf 31339772813353)) (lf 108203214782563847118798886) (lf 3375425)) (node (node (lf 10805780631) (lf 1022435875286089788) (lf 10805780631) (lf 10805780631)) (lf 4094042145) (lf 16980517101) (lf 3539315)) (node (node (lf 126455112851618) (lf 76972122832908) (lf 126455112851618) (lf 126455112851618)) (lf 14698520779) (lf 8389566565) (lf 138553095848026)) (node (node (lf 1450033) (lf 1153022670011826202) (lf 1450033) (lf 1450033)) (lf 135804250415303) (lf 3416479) (lf 9372080998813587701818)))) (node (node (node (node (lf 1597579) (lf 9372081009808703979598) (lf 1597579) (lf 1597579)) (node (lf 12148170915) (lf 828752496758816804) (lf 12148170915) (lf 12148170915)) (lf 137453652033690) (lf 3195157)) (node (node (lf 11879456909) (lf 1044959918857977888) (lf 11879456909) (lf 11879456909)) (node (lf 9224227823600260169882) (lf 1153040264479834172) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 132506789404901) (lf 3244369)) (node (node (lf 10805797005) (lf 124807858077766) (lf 10805797005) (lf 10805797005)) (lf 112163609419970) (lf 16175194343) (lf 139649520484396)) (node (node (lf 12416524453) (lf 855761999895183374) (lf 12416524453) (lf 12416524453)) (lf 1062962225558880396) (lf 16577781975) (lf 117659287601196))) (node (node (node (lf 1646745) (lf 138554572243056) (lf 1646745) (lf 1646745)) (node (lf 99517816152213) (lf 6936804530807277813808) (lf 99517816152213) (lf 99517816152213)) (lf 2097368) (lf 3326241)) (node (node (lf 3556941843) (lf 140752723427366) (lf 3556941843) (lf 3556941843)) (node (lf 16980091067) (lf 108857825820742) (lf 16980091067) (lf 16980091067)) (lf 909387) (lf 3277151)) (node (node (lf 1319057) (lf 6124958620587021942796) (lf 1319057) (lf 1319057)) (lf 963883583378350274) (lf 1153054011731837104) (lf 126456051843126)) (node (node (lf 33538393350181) (lf 738671708118220820) (lf 33538393350181) (lf 33538393350181)) (lf 12396576851988690042896) (lf 114852565098911132447113276) (lf 9298086853637220974644))) (node (node (node (lf 1206988890464952330) (lf 1022424877082640398) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 105015777091763) (lf 882802290162434096) (lf 105015777091763) (lf 105015777091763)) (lf 107598678076773038304280612) (lf 3375413)) (node (node (lf 1253401) (lf 124806918537272) (lf 1253401) (lf 1253401)) (lf 140200551866551) (lf 9224444023323630321834) (lf 3359083)) (node (node (lf 125905692598437) (lf 6936768482219049484300) (lf 125905692598437) (lf 125905692598437)) (lf 13490512069) (lf 2007267) (lf 131955220676686)) (node (node (lf 8707709976289488486564) (lf 140747421122580) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6241689621) (lf 1153061709118554302) (lf 9371972910223507357750))) (node (node (node (lf 13825597578) (lf 1044959918186889238) (lf 13825597578) (lf 13825597578)) (node (lf 833265998702641304) (lf 891813886658396216) (lf 833265998702641304) (lf 833265998702641304)) (lf 135805324288199) (lf 3490115)) (node (node (lf 12416393365) (lf 1044938474623098940) (lf 12416393365) (lf 12416393365)) (lf 1441185969645944864) (lf 15906676941) (lf 3219847)) (node (node (lf 1384489) (lf 8560262104693537964044) (lf 1384489) (lf 1384489)) (lf 13893197963) (lf 7852564533) (lf 131956831289446)) (node (node (lf 7583703085) (lf 6936768493214165762080) (lf 7583703085) (lf 7583703085)) (lf 1108004270019068102) (lf 3211529) (lf 8855464088253328293964)))) (node (node (node (node (lf 106663500726410) (lf 126458467762266) (lf 106663500726410) (lf 106663500726410)) (node (lf 12282388627) (lf 8560181053094384680996) (lf 12282388627) (lf 12282388627)) (lf 8389369947) (lf 3211543)) (node (node (lf 1812111379) (lf 1022420480512458788) (lf 1812111379) (lf 1812111379)) (node (lf 8389107771) (lf 1153049060572987452) (lf 8389107771) (lf 8389107771)) (lf 1080992019110461640) (lf 3490133)) (node (node (lf 12684845197) (lf 15234482256) (lf 12684845197) (lf 12684845197)) (lf 125358017413317) (lf 16040911055) (lf 113261777895476)) (node (node (lf 15637881001) (lf 1153030365788028942) (lf 15637881001) (lf 15637881001)) (lf 52232238784583) (lf 1040507) (lf 126455380754476))) (node (node (node (lf 1006739467) (lf 124807724097604) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025317) (lf 1153022671488221232) (lf 134702591025317) (lf 134702591025317)) (lf 17181638816) (lf 3309861)) (node (node (lf 1237015) (lf 1130506872374657072) (lf 1237015) (lf 1237015)) (node (lf 16980091053) (lf 108857960136774) (lf 16980091053) (lf 16980091053)) (lf 109412288176133264657432618) (lf 3375461)) (node (node (lf 11208532131) (lf 8559928838321111941132) (lf 11208532131) (lf 11208532131)) (lf 1035945575865442498) (lf 958563) (lf 113262180548666)) (node (node (lf 90673421238059478307651620) (lf 7231952420594004721684) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1728595) (lf 1139548161054703804) (lf 9371972909123995729972))) (node (node (node (lf 11610988683) (lf 140752723230734) (lf 11610988683) (lf 11610988683)) (node (lf 135802102669479) (lf 1153040263674527792) (lf 135802102669479) (lf 135802102669479)) (lf 128108474179749) (lf 3277113)) (node (node (lf 5972893719) (lf 1022421581634715708) (lf 5972893719) (lf 5972893719)) (lf 17047216314) (lf 7584194605) (lf 3285391)) (node (node (lf 1026919682631049378) (lf 828739303424589836) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 15638012101) (lf 2023635) (lf 119861129461846)) (node (node (lf 8707709976289488437388) (lf 1153022669743390742) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1761367) (lf 17249067249) (lf 8043699252721969889338))) (node (node (node (lf 3288473615) (lf 1022425977399590938) (lf 3288473615) (lf 3288473615)) (node (lf 101717040758936) (lf 101161378644024) (lf 101717040758936) (lf 101717040758936)) (lf 9076870068535266394278) (lf 3293509)) (node (node (lf 14564139161) (lf 140750105829436) (lf 14564139161) (lf 14564139161)) (lf 97322144410151951708749891) (lf 15906480301) (lf 3441021)) (node (node (lf 7046766631) (lf 666610815545278478) (lf 7046766631) (lf 7046766631)) (lf 1679437) (lf 16443547829) (lf 2064508)) (node (node (lf 97318323159184) (lf 828750297735561248) (lf 97318323159184) (lf 97318323159184)) (lf 5973401625) (lf 3326217) (lf 131955086458956))))) (node (node (node (node (node (lf 286731) (lf 119860592590926) (lf 286731) (lf 286731)) (node (lf 1466419) (lf 8560136014899087638560) (lf 1466419) (lf 1466419)) (lf 1794139) (lf 3326221)) (node (node (lf 3288604689) (lf 846764697520144416) (lf 3288604689) (lf 3288604689)) (node (lf 94905178124558541550600218) (lf 140749837156408) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 62129454243941) (lf 3293511)) (node (node (lf 1270064576834265098) (lf 1022435875822960708) (lf 1270064576834265098) (lf 1270064576834265098)) (lf 14161600707) (lf 925807) (lf 3408255)) (node (node (lf 7046832169) (lf 1153018271159943182) (lf 7046832169) (lf 7046832169)) (lf 51132458639373) (lf 8523800631) (lf 9371756731943835041836))) (node (node (node (lf 598041) (lf 9372026978707803340900) (lf 598041) (lf 598041)) (node (lf 33538930286613) (lf 7010555472807673069606) (lf 33538930286613) (lf 33538930286613)) (lf 69825364451415) (lf 3195163)) (node (node (lf 14161191059) (lf 140752723410980) (lf 14161191059) (lf 14161191059)) (node (lf 8389107765) (lf 8560181070686570725444) (lf 8389107765) (lf 8389107765)) (lf 1080992018976014504) (lf 3342681)) (node (node (lf 103364831690900) (lf 140752723837016) (lf 103364831690900) (lf 103364831690900)) (lf 12027736550504451858498) (lf 62129454063665) (lf 1474612)) (node (node (lf 483371) (lf 972855591146553358) (lf 483371) (lf 483371)) (lf 130855776895174) (lf 2056411) (lf 9372080991117006307372))) (node (node (node (lf 10403029131) (lf 124803965648908) (lf 10403029131) (lf 10403029131)) (node (lf 9002857885867424759956) (lf 7969840213335401267248) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1876195) (lf 3326247)) (node (node (lf 100615582834835) (lf 140752723509296) (lf 100615582834835) (lf 100615582834835)) (node (lf 8523341883) (lf 6308986960) (lf 8523341883) (lf 8523341883)) (lf 1958115) (lf 3539301)) (node (node (lf 55528894341157) (lf 666609716973174796) (lf 55528894341157) (lf 55528894341157)) (lf 7047028807) (lf 974931) (lf 126457528238156)) (node (node (lf 97318390243469) (lf 846758099175309332) (lf 97318390243469) (lf 97318390243469)) (lf 14430134467) (lf 14093884496544365527102) (lf 9372080995515052818484))) (node (node (node (lf 918828891648401546) (lf 1022435872601735188) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9076653869361651925158) (lf 8560136028093227171896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1892455) (lf 3473723)) (node (node (lf 5972959257) (lf 103360737443900) (lf 5972959257) (lf 5972959257)) (lf 4228259873) (lf 8389500973) (lf 3359091)) (node (node (lf 127005875314855) (lf 7969885229540465754124) (lf 127005875314855) (lf 127005875314855)) (lf 6107553867) (lf 1728691) (lf 126458467762266)) (node (node (lf 4228177935) (lf 140747555340310) (lf 4228177935) (lf 4228177935)) (lf 52232641372183) (lf 3195139) (lf 126456320278586)))) (node (node (node (node (lf 1161964990027153418) (lf 9298194954321929224270) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 3959873587) (lf 1153049058693939232) (lf 3959873587) (lf 3959873587)) (lf 104576584816600607743361050) (lf 3260687)) (node (node (lf 10805715087) (lf 1022425977802244128) (lf 10805715087) (lf 10805715087)) (node (lf 9224227824150620029082) (lf 1153029269363392572) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 108807456308923179341512744) (lf 3490125)) (node (node (lf 14698111115) (lf 140752723673156) (lf 14698111115) (lf 14698111115)) (lf 6778626117) (lf 8523735119) (lf 119858310889516)) (node (node (lf 12416524455) (lf 1153022669206519822) (lf 12416524455) (lf 12416524455)) (lf 112713499443340) (lf 17114783975) (lf 9371864818334892130348))) (node (node (node (lf 1384593) (lf 138553901154406) (lf 1384593) (lf 1384593)) (node (lf 93091568025196665124454420) (lf 1153024869840420902) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1576329145188302926) (lf 3211553)) (node (node (lf 12013756563) (lf 1022424878693253158) (lf 12013756563) (lf 12013756563)) (node (lf 12685107381) (lf 140750642462788) (lf 12685107381) (lf 12685107381)) (lf 893003) (lf 3195229)) (node (node (lf 1318945) (lf 127558583386206) (lf 1318945) (lf 1318945)) (lf 127007486173379) (lf 1153054011731837160) (lf 113261912113206)) (node (node (lf 12550758539) (lf 6493974571253223391252) (lf 12550758539) (lf 12550758539)) (lf 130855776862350) (lf 14020088513050675347516) (lf 112162266251316))) (node (node (node (lf 13624369291) (lf 1022398488803180558) (lf 13624369291) (lf 13624369291)) (node (lf 1499191) (lf 1153024870511509552) (lf 1499191) (lf 1499191)) (lf 1876069) (lf 3522861)) (node (node (lf 117657945956498) (lf 1022421581366280248) (lf 117657945956498) (lf 117657945956498)) (node (lf 69823216705591) (lf 17180639324) (lf 69823216705591) (lf 69823216705591)) (lf 1859787) (lf 3260777)) (node (node (lf 95119098552483) (lf 720652911562194956) (lf 95119098552483) (lf 95119098552483)) (lf 5973352521) (lf 111830139851395718072385586) (lf 139651667968076)) (node (node (lf 103915460010125) (lf 972858889278717972) (lf 103915460010125) (lf 103915460010125)) (lf 6241853509) (lf 1153061709118619886) (lf 119858981978166))) (node (node (node (lf 113259362508938) (lf 846759199962005526) (lf 113259362508938) (lf 113259362508938)) (node (lf 11511025036863824265240) (lf 855785090444673080) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 108203214782563297027211302) (lf 3408193)) (node (node (lf 12416393367) (lf 103360737542204) (lf 12416393367) (lf 12416393367)) (lf 3825606689) (lf 16175177933) (lf 3252619)) (node (node (lf 1035927981128999074) (lf 1044912086343876620) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 13758980235) (lf 1024117) (lf 139652607492186)) (node (node (lf 401453) (lf 1153024869035114522) (lf 401453) (lf 401453)) (lf 119311441649815) (lf 3547567) (lf 113263388508236)))) (node (node (node (node (lf 1335443) (lf 126458199326806) (lf 1335443) (lf 1335443)) (node (lf 12148170899) (lf 846766895268331556) (lf 12148170899) (lf 12148170899)) (lf 137453651968154) (lf 3277077)) (node (node (lf 11879587985) (lf 140752723378208) (lf 11879587985) (lf 11879587985)) (node (lf 1548349) (lf 103360401997884) (lf 1548349) (lf 1548349)) (lf 128108608659625) (lf 3260753)) (node (node (lf 12684894363) (lf 1044959921408114758) (lf 12684894363) (lf 12684894363)) (lf 1026932878649893058) (lf 17114734831) (lf 100067638165556)) (node (node (lf 15637749925) (lf 855762000834707470) (lf 15637749925) (lf 15637749925)) (lf 129756131000460) (lf 16577781943) (lf 119858310889516))) (node (node (node (lf 1646761) (lf 9372081028500401651824) (lf 1646761) (lf 1646761)) (node (lf 103916265447589) (lf 7010591507102250238000) (lf 103916265447589) (lf 103916265447589)) (lf 1769632) (lf 3178789)) (node (node (lf 1243022086067363858) (lf 1022418282294476848) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 12685058221) (lf 1044943972181082182) (lf 12685058221) (lf 12685058221)) (lf 909355) (lf 3318163)) (node (node (lf 1335331) (lf 7305550241306580729868) (lf 1335331) (lf 1335331)) (lf 1035941177416278210) (lf 1153054011731804336) (lf 131953610063926)) (node (node (lf 26941055082509) (lf 8560027921910960783380) (lf 26941055082509) (lf 26941055082509)) (lf 101553901283135817486237712) (lf 1153060609606975724) (lf 9371873829932193398836))) (node (node (node (lf 1207006482650996746) (lf 124804099866638) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 101717107957911) (lf 1153029268558086192) (lf 101717107957911) (lf 101717107957911)) (lf 107598678076771388835266596) (lf 3424565)) (node (node (lf 1677910037) (lf 1044959920468590648) (lf 1677910037) (lf 1677910037)) (lf 12819316918) (lf 7584194661) (lf 3391851)) (node (node (lf 810742502202319010) (lf 792710505600253964) (lf 810742502202319010) (lf 810742502202319010)) (lf 14564270279) (lf 2007251) (lf 1687630)) (node (node (lf 8707655931444491223180) (lf 1153049057888632852) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 7852498965) (lf 1148555360443678910) (lf 126456051843126))) (node (node (node (lf 1187857) (lf 1022405086678351898) (lf 1187857) (lf 1187857)) (node (lf 101717040857256) (lf 891813887597920312) (lf 101717040857256) (lf 101717040857256)) (lf 135805324288167) (lf 3178821)) (node (node (lf 14563877013) (lf 1044959920737026108) (lf 14563877013) (lf 14563877013)) (lf 1441185969377509408) (lf 15906676909) (lf 3375485)) (node (node (lf 2751782949) (lf 76972122931212) (lf 2751782949) (lf 2751782949)) (lf 14698504387) (lf 958517) (lf 1884262)) (node (node (lf 62125695672337) (lf 792721500716531744) (lf 62125695672337) (lf 62125695672337)) (lf 1108004270019068054) (lf 3227913) (lf 125358016593996)))) (node (node (node (node (lf 204817) (lf 131956025983066) (lf 204817) (lf 204817)) (node (lf 12550824099) (lf 1044925280483409956) (lf 12550824099) (lf 12550824099)) (lf 68725718605901) (lf 3227927)) (node (node (lf 1812127763) (lf 1022424878559035428) (lf 1812127763) (lf 1812127763)) (node (lf 33539064504365) (lf 891817185193279550) (lf 33539064504365) (lf 33539064504365)) (lf 1080992019110461608) (lf 3424599)) (node (node (lf 10805747853) (lf 127558583386192) (lf 10805747853) (lf 10805747853)) (lf 1630279) (lf 17114718415) (lf 117659824472116)) (node (node (lf 1400875) (lf 972855590743834638) (lf 1400875) (lf 1400875)) (lf 44535523106831) (lf 1007707) (lf 9371981911925203976236))) (node (node (node (lf 1812045835) (lf 1022405085738827788) (lf 1812045835) (lf 1812045835)) (node (lf 134702591025301) (lf 7010609521500759752752) (lf 134702591025301) (lf 134702591025301)) (lf 827491) (lf 3326245)) (node (node (lf 1252030384833749010) (lf 1022421580829409328) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 1135011022429913260) (lf 140750776664134) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 1958125) (lf 3391845)) (node (node (lf 12013838499) (lf 6124985642184786214924) (lf 12013838499) (lf 12013838499)) (lf 1646665) (lf 958547) (lf 119859250413626)) (node (node (lf 90673421238059478307651596) (lf 828743700665794580) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 712787) (lf 2089087) (lf 126455917625396))) (node (node (node (lf 13758472331) (lf 1022401787740766228) (lf 13758472331) (lf 13758472331)) (node (lf 135802102669463) (lf 140749300269104) (lf 135802102669463) (lf 135802102669463)) (lf 134705543946405) (lf 3326265)) (node (node (lf 2214797333) (lf 882808887701962812) (lf 2214797333) (lf 2214797333)) (lf 17047216310) (lf 8389501029) (lf 3375473)) (node (node (lf 1026919682631073957) (lf 1153022669072302092) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 15638143177) (lf 2023603) (lf 131955757547606)) (node (node (lf 3288686631) (lf 1153024868766679062) (lf 3288686631) (lf 3288686631)) (lf 52232775721031) (lf 17249050865) (lf 8043708259921224646714))) (node (node (node (lf 5435957263) (lf 1022435873004388378) (lf 5435957263) (lf 5435957263)) (node (lf 101716906541208) (lf 140749837041720) (lf 101716906541208) (lf 101716906541208)) (lf 8781695141208057757862) (lf 3342661)) (node (node (lf 1269787) (lf 1022424880303865918) (lf 1269787) (lf 1269787)) (lf 13356277955) (lf 1957999) (lf 3473789)) (node (node (lf 3288670245) (lf 666610816484802574) (lf 3288670245) (lf 3288670245)) (lf 44535388921869) (lf 138554908639412) (lf 2080894)) (node (node (lf 131953275011240) (lf 828750298540867616) (lf 131953275011240) (lf 131953275011240)) (lf 1549287205854838808) (lf 3178765) (lf 138552156323916))))) (node (node (node (node (node (lf 548875) (lf 125358150811726) (lf 548875) (lf 548875)) (node (lf 3691421747) (lf 1153024869437767712) (lf 3691421747) (lf 3691421747)) (lf 52233044189211) (lf 3162383)) (node (node (lf 5436088337) (lf 1022420480244023328) (lf 5436088337) (lf 5436088337)) (node (lf 94905178124557991190806554) (lf 1153049060304551992) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 62129454243881) (lf 3342663)) (node (node (lf 12550627475) (lf 124807723843652) (lf 12550627475) (lf 12550627475)) (lf 14161633475) (lf 8523735143) (lf 3441023)) (node (node (lf 7046897705) (lf 7305739393590442262542) (lf 7046897705) (lf 7046897705)) (lf 100344827939109294114947140) (lf 7986798679) (lf 100067101294636))) (node (node (node (lf 598057) (lf 138553766936676) (lf 598057) (lf 598057)) (node (lf 31339638464533) (lf 8560081975002093977638) (lf 31339638464533) (lf 31339638464533)) (lf 69825364451407) (lf 3244315)) (node (node (lf 10403111059) (lf 1022418281623388198) (lf 10403111059) (lf 10403111059)) (node (lf 8389107757) (lf 1044942872669454404) (lf 8389107757) (lf 8389107757)) (lf 909421) (lf 3359067)) (node (node (lf 103364831690892) (lf 15234482268) (lf 103364831690892) (lf 103364831690892)) (lf 12027736550504854519879) (lf 13577312605488510992432) (lf 138550545711156)) (node (node (lf 3959775267) (lf 78071634558990) (lf 3959775267) (lf 3959775267)) (lf 113813011087502) (lf 2056379) (lf 100067638165556))) (node (node (node (lf 10403045515) (lf 1022435872064864268) (lf 10403045515) (lf 10403045515)) (node (lf 9002839869819446395028) (lf 846773493143404592) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1892579) (lf 3375405)) (node (node (lf 118209782161559) (lf 140754334122032) (lf 118209782161559) (lf 118209782161559)) (node (lf 516151) (lf 17180622928) (lf 516151) (lf 516151)) (lf 2056431) (lf 3424615)) (node (node (lf 10773132750418941878306) (lf 8559955859918876213260) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 5436416069) (lf 974899) (lf 131955086458956)) (node (node (lf 130304007577765) (lf 8560136008302017871892) (lf 130304007577765) (lf 130304007577765)) (lf 14430134419) (lf 141304358953151) (lf 9371783759039157452854))) (node (node (node (lf 1171471) (lf 124804502618132) (lf 1171471) (lf 1171471)) (node (lf 9076626847213796245654) (lf 1153024871048380472) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 57731273252903) (lf 3522875)) (node (node (lf 5973155865) (lf 124807186874428) (lf 5973155865) (lf 5973155865)) (lf 4094107697) (lf 7315497005) (lf 3391859)) (node (node (lf 127005875298467) (lf 972854491232206860) (lf 127005875298467) (lf 127005875298467)) (lf 13893214411) (lf 9224480056518695862450) (lf 131956025983066)) (node (node (lf 11142328850567661961254) (lf 6936768489915630878746) (lf 11142328850567661961254) (lf 11142328850567661961254)) (lf 103367511432038939215151174) (lf 3227907) (lf 138550948364346)))) (node (node (node (node (lf 1204363) (lf 9372026966613175435342) (lf 1204363) (lf 1204363)) (node (lf 12282405043) (lf 6936768495413189017636) (lf 12282405043) (lf 12282405043)) (lf 104576584825607806998102042) (lf 3326223)) (node (node (lf 11879456911) (lf 124805307826208) (lf 11879456911) (lf 11879456911)) (node (lf 9224227824150619963546) (lf 1153030368875036732) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 13282128667113555558440) (lf 3178833)) (node (node (lf 14698373275) (lf 124807857963078) (lf 14698373275) (lf 14698373275)) (lf 11953940561512800755778) (lf 1040495) (lf 1409068)) (node (node (lf 15637749927) (lf 1153024868229808142) (lf 15637749927) (lf 15637749927)) (lf 1062962225558880396) (lf 17114783959) (lf 8412643133699505373228))) (node (node (node (lf 1646737) (lf 139653412798566) (lf 1646737) (lf 1646737)) (node (lf 101716973740197) (lf 972868785286086694) (lf 101716973740197) (lf 101716973740197)) (lf 1576329145188270158) (lf 3244321)) (node (node (lf 14161240211) (lf 124805710479398) (lf 14161240211) (lf 14161240211)) (node (lf 12685107373) (lf 1153049061109858372) (lf 12685107373) (lf 12685107373)) (lf 892971) (lf 3162463)) (node (node (lf 158331889188880) (lf 140753059471464) (lf 158331889188880) (lf 158331889188880)) (lf 127008023044291) (lf 9445818464107210014896) (lf 117659958689846)) (node (node (lf 1417261) (lf 720657309608706068) (lf 1417261) (lf 1417261)) (lf 62127843434573) (lf 14020088513050675216444) (lf 8486430114392524308532))) (node (node (node (lf 7453250302387237781643) (lf 846754801915494414) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772698647) (lf 855780692398161968) (lf 31339772698647) (lf 31339772698647)) (lf 57731139018789) (lf 3408175)) (node (node (lf 963870386017198226) (lf 1022424879901212728) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8523341883) (lf 140753058463836) (lf 8523341883) (lf 8523341883)) (lf 1859755) (lf 3309929)) (node (node (lf 99517413499043) (lf 1153011673955860492) (lf 99517413499043) (lf 99517413499043)) (lf 7047094345) (lf 2023669) (lf 119860592590926)) (node (node (lf 130303739076749) (lf 81370169344020) (lf 130303739076749) (lf 130303739076749)) (lf 6241853461) (lf 9445881521099734106302) (lf 8855464076158700388406))) (node (node (node (lf 113259362508938) (lf 1022424877619511318) (lf 113259362508938) (lf 113259362508938)) (node (lf 101717107974313) (lf 7969876246530466807864) (lf 101717107974313) (lf 101717107974313)) (lf 131407277777095) (lf 3522881)) (node (node (lf 14563877015) (lf 124807186972732) (lf 14563877015) (lf 14563877015)) (lf 1441185969646010416) (lf 16175177901) (lf 3449251)) (node (node (lf 126456052383911) (lf 140746884251660) (lf 126456052383911) (lf 126456052383911)) (lf 13893198019) (lf 8389566517) (lf 1867876)) (node (node (lf 7583703085) (lf 8560027928508030550048) (lf 7583703085) (lf 7583703085)) (lf 135804250415255) (lf 3383707) (lf 117661435084876)))) (node (node (node (node (lf 1597587) (lf 131955757547606) (lf 1597587) (lf 1597587)) (node (lf 12550856883) (lf 1153024869706203172) (lf 12550856883) (lf 12550856883)) (lf 1126020317460381850) (lf 3293461)) (node (node (lf 1204243) (lf 1022418281489170468) (lf 1204243) (lf 1204243)) (node (lf 4094124085) (lf 140750105575484) (lf 4094124085) (lf 4094124085)) (lf 132506789388489) (lf 3342673)) (node (node (lf 10403094669) (lf 124809065988176) (lf 10403094669) (lf 10403094669)) (lf 125357748953282) (lf 16175194319) (lf 102266661453876)) (node (node (lf 12416589993) (lf 7969885230639977381902) (lf 12416589993) (lf 12416589993)) (lf 1695823) (lf 16577650871) (lf 125355869110316))) (node (node (node (lf 109962438312080) (lf 139654889193596) (lf 109962438312080) (lf 109962438312080)) (node (lf 103916265447573) (lf 828759094633889840) (lf 103916265447573) (lf 103916265447573)) (lf 17181638816) (lf 3195173)) (node (node (lf 12147925139) (lf 846773493613166640) (lf 12147925139) (lf 12147925139)) (node (lf 139100905971885) (lf 140750776565830) (lf 139100905971885) (lf 139100905971885)) (lf 811051) (lf 3342687)) (node (node (lf 2617548835) (lf 7969633027961332547596) (lf 2617548835) (lf 2617548835)) (lf 1035945575462789314) (lf 1153054011597586608) (lf 1490998)) (node (node (lf 33538393350157) (lf 6936768486617095995412) (lf 33538393350157) (lf 33538393350157)) (lf 12396716465226540187664) (lf 1153060609606975676) (lf 119858847760436))) (node (node (node (lf 9887797121270329483274) (lf 1022435872199081998) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 105015777091735) (lf 1153030368069730352) (lf 105015777091735) (lf 105015777091735)) (lf 134705812644037) (lf 3522869)) (node (node (lf 2214797335) (lf 140752723574840) (lf 2214797335) (lf 2214797335)) (lf 139650796044470) (lf 8389533805) (lf 3457387)) (node (node (lf 1026915284316102818) (lf 1153018271025725452) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 15638012103) (lf 2007219) (lf 138552290541646)) (node (node (lf 8707709976289488486540) (lf 6936768487716607623190) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 12544308438262711205956) (lf 141304359002353) (lf 9298239977124063477814))) (node (node (node (lf 1140973581) (lf 846761398985261082) (lf 1140973581) (lf 1140973581)) (node (lf 101717040857240) (lf 1153030368606601272) (lf 101717040857240) (lf 101717040857240)) (lf 128108608413863) (lf 3195205)) (node (node (lf 12416458905) (lf 140750105632828) (lf 12416458905) (lf 12416458905)) (lf 1597507) (lf 16980484301) (lf 3391869)) (node (node (lf 3288670247) (lf 1044912086343974924) (lf 3288670247) (lf 3288670247)) (lf 14698504331) (lf 16980549861) (lf 1966192)) (node (node (lf 132503030833321) (lf 792721501521838112) (lf 132503030833321) (lf 132503030833321)) (lf 1108003719927611542) (lf 3260681) (lf 8855473095452583051340)))) (node (node (node (node (lf 335889) (lf 139652607492186) (lf 335889) (lf 335889)) (node (lf 12550824083) (lf 140748494962724) (lf 12550824083) (lf 12550824083)) (lf 8389369933) (lf 3277079)) (node (node (lf 10134659219) (lf 124805576261668) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860085) (lf 891817186132803646) (lf 68723570860085) (lf 68723570860085)) (lf 8855486620552901755048) (lf 3178841)) (node (node (lf 12684894357) (lf 17181728848) (lf 12684894357) (lf 12684894357)) (lf 56630687948871) (lf 1144046262788341966) (lf 119858847760436)) (node (node (lf 368683) (lf 78071500242958) (lf 368683) (lf 368683)) (lf 61029271347279) (lf 1007675) (lf 9372026947921477763116))) (node (node (node (lf 1812062219) (lf 846753702403866636) (lf 1812062219) (lf 1812062219)) (node (lf 134702322458773) (lf 7231970450385677025328) (lf 134702322458773) (lf 134702322458773)) (lf 843875) (lf 3162407)) (node (node (lf 1252047977019793426) (lf 1022424879364341808) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 1564735) (lf 140750776680518) (lf 1564735) (lf 1564735)) (lf 1941731) (lf 3424613)) (node (node (lf 8338730055520019054755) (lf 6789068428839538032652) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4899528773) (lf 958515) (lf 1523770)) (node (node (lf 97318390292645) (lf 7969822183543728963604) (lf 97318390292645) (lf 97318390292645)) (lf 745555) (lf 14093884496544902529118) (lf 9371981916323250487348))) (node (node (node (lf 11611021453) (lf 846758100450377748) (lf 11611021453) (lf 11611021453)) (node (lf 100617327796375) (lf 140749300285488) (lf 100617327796375) (lf 100617327796375)) (lf 9003074085041039229124) (lf 3359035)) (node (node (lf 3825410069) (lf 1022424880169648188) (lf 3825410069) (lf 3825410069)) (lf 4228358177) (lf 7315693645) (lf 3408241)) (node (node (lf 1368103) (lf 1153024868095590412) (lf 1368103) (lf 1368103)) (lf 1663051) (lf 2056371) (lf 1753174)) (node (node (lf 4228259879) (lf 891795195900248086) (lf 4228259879) (lf 4228259879)) (lf 65427317923927) (lf 141304291885296) (lf 8412643141396086767674))) (node (node (node (lf 2214731789) (lf 124804905271322) (lf 2214731789) (lf 2214731789)) (node (lf 1531963) (lf 972878680756518968) (lf 1531963) (lf 1531963)) (lf 9076843046387410583718) (lf 3162439)) (node (node (lf 1270046982567772170) (lf 1044959920871243838) (lf 1270046982567772170) (lf 1270046982567772170)) (lf 13624713411) (lf 7584211047) (lf 3539325)) (node (node (lf 3825541157) (lf 675618015739559950) (lf 3825541157) (lf 3825541157)) (lf 51132727140421) (lf 2023543) (lf 139654889193596)) (node (node (lf 131953275011216) (lf 8560118000500578123808) (lf 131953275011216) (lf 131953275011216)) (lf 14564384969) (lf 3195149) (lf 139651667968076))))) (node (node (node (node (node (lf 548883) (lf 9298185947122674466894) (lf 548883) (lf 548883)) (node (lf 3959857203) (lf 855771896305139744) (lf 3959857203) (lf 3959857203)) (lf 52232909840411) (lf 3211535)) (node (node (lf 5436219409) (lf 1022421579755667488) (lf 5436219409) (lf 5436219409)) (node (lf 105015911276699) (lf 1153025970828460092) (lf 105015911276699) (lf 105015911276699)) (lf 62129454227529) (lf 3440973)) (node (node (lf 14698111123) (lf 124807723860036) (lf 14698111123) (lf 14698111123)) (lf 8338874188302428700867) (lf 7449927759) (lf 3473791)) (node (node (lf 11342766245) (lf 828740402130911246) (lf 11342766245) (lf 11342766245)) (lf 100344827939107644646129676) (lf 7986798647) (lf 102266124582956))) (node (node (node (lf 1188989886728962064) (lf 139653278580836) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 33538661720085) (lf 8560118003799113007142) (lf 33538661720085) (lf 33538661720085)) (lf 69825364418639) (lf 3277083)) (node (node (lf 12013723795) (lf 846767996055027750) (lf 12013723795) (lf 12013723795)) (node (lf 68723570810925) (lf 140750642348100) (lf 68723570810925) (lf 68723570810925)) (lf 893027) (lf 3391835)) (node (node (lf 103364428988556) (lf 127558583386204) (lf 103364428988556) (lf 103364428988556)) (lf 118211393167559) (lf 13577312605488510795824) (lf 139650057355316)) (node (node (lf 12550774955) (lf 1044913185855619086) (lf 12550774955) (lf 12550774955)) (lf 1071970524325265550) (lf 2072701) (lf 7600896326860307644468))) (node (node (node (lf 11476787339) (lf 124803965747212) (lf 11476787339) (lf 11476787339)) (node (lf 9002857884217955877012) (lf 846773493277622320) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1859779) (lf 3440941)) (node (node (lf 118209782145171) (lf 846777891659677752) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341879) (lf 17180639312) (lf 8523341879) (lf 8523341879)) (lf 1958091) (lf 3457383)) (node (node (lf 10773348923201055662114) (lf 675616916227932172) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 5973286981) (lf 811091) (lf 1671244)) (node (node (lf 103915728511117) (lf 1153024868632461332) (lf 103915728511117) (lf 103915728511117)) (lf 14698569923) (lf 141304358887615) (lf 112162400469046))) (node (node (node (lf 1216014781417381898) (lf 1044959918052671508) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 3825655861) (lf 7231979461982978293816) (lf 3825655861) (lf 3825655861)) (lf 108203214782563847118798918) (lf 3350935)) (node (node (lf 10268893333) (lf 972880880249536572) (lf 10268893333) (lf 10268893333)) (lf 4094107681) (lf 16175177957) (lf 3424627)) (node (node (lf 100066833784994) (lf 76971988615180) (lf 100066833784994) (lf 100066833784994)) (lf 13758980291) (lf 2007157) (lf 1785946)) (node (node (lf 11142328850567661961230) (lf 1153018271965249562) (lf 11142328850567661961230) (lf 11142328850567661961230)) (lf 119311441748119) (lf 3260675) (lf 139650460008506)))) (node (node (node (node (lf 1335435) (lf 138552290541646) (lf 1335435) (lf 1335435)) (node (lf 12550840499) (lf 1153018272636338212) (lf 12550840499) (lf 12550840499)) (lf 137453652033738) (lf 3178773)) (node (node (lf 10805715085) (lf 124805307924512) (lf 10805715085) (lf 10805715085)) (node (lf 9224218816401005428890) (lf 140750105477180) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 13282160193960214593576) (lf 3211601)) (node (node (lf 10805797013) (lf 124807858061382) (lf 10805797013) (lf 10805797013)) (lf 125907571876035) (lf 909391) (lf 138550008840236)) (node (node (lf 11879653541) (lf 7305766415188206534670) (lf 11879653541) (lf 11879653541)) (lf 129756131049612) (lf 17114783927) (lf 8486430109994477797420))) (node (node (node (lf 1384601) (lf 9372081023002843512934) (lf 1384601) (lf 1384601)) (node (lf 101716973740181) (lf 91265774092326) (lf 101716973740181) (lf 101716973740181)) (lf 17248755873) (lf 3277089)) (node (node (lf 1220629) (lf 124805710577702) (lf 1220629) (lf 1220629)) (node (lf 139100906021037) (lf 972886377069412422) (lf 139100906021037) (lf 139100906021037)) (lf 909411) (lf 3244383)) (node (node (lf 1319065) (lf 5460875833932270125068) (lf 1319065) (lf 1319065)) (lf 127008023109831) (lf 1085498367919587504) (lf 119858981978166)) (node (node (lf 24741897609229) (lf 8560009907512451268628) (lf 24741897609229) (lf 24741897609229)) (lf 62127843418129) (lf 14020088513050138345532) (lf 113261777895476))) (node (node (node (lf 1155085) (lf 1022421578547707918) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855654) (lf 1153025970023153712) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 107598678076773038304280644) (lf 3457327)) (node (node (lf 117659959230615) (lf 124806918438968) (lf 117659959230615) (lf 117659959230615)) (lf 8523341879) (lf 1663147) (lf 3342697)) (node (node (lf 125905692565667) (lf 747674509326467084) (lf 125905692565667) (lf 125905692565667)) (lf 7047159881) (lf 2056437) (lf 126457662455886)) (node (node (lf 6936768500368374268044) (lf 1044916484390387732) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 5973254165) (lf 1153061709118619838) (lf 125356540198966))) (node (node (node (lf 13825605775) (lf 124804636835862) (lf 13825605775) (lf 13825605775)) (node (lf 101717107974297) (lf 882806688208945208) (lf 101717107974297) (lf 101717107974297)) (lf 131407277777063) (lf 3547567)) (node (node (lf 10805780629) (lf 103360737558588) (lf 10805780629) (lf 10805780629)) (lf 1441185969646010400) (lf 16980484325) (lf 3187075)) (node (node (lf 126456052375714) (lf 972854491634925580) (lf 126456052375714) (lf 126456052375714)) (lf 14698537163) (lf 958565) (lf 139653278580836)) (node (node (lf 925745) (lf 6789194540624220913696) (lf 925745) (lf 925745)) (lf 118211661586583) (lf 3178761) (lf 119860458373196)))) (node (node (node (node (lf 1597603) (lf 138552827412566) (lf 1597603) (lf 1597603)) (node (lf 12282388643) (lf 882795693092667428) (lf 12282388643) (lf 12282388643)) (lf 6241869901) (lf 3162391)) (node (node (lf 1543675923) (lf 846766896543399972) (lf 1543675923) (lf 1543675923)) (node (lf 4094124077) (lf 140750105591868) (lf 4094124077) (lf 4094124077)) (lf 132506789388457) (lf 3424597)) (node (node (lf 12684845205) (lf 15234465872) (lf 12684845205) (lf 12684845205)) (lf 125358017388738) (lf 17114718439) (lf 112162266251316)) (node (node (lf 15637815465) (lf 891790797719519246) (lf 15637815465) (lf 15637815465)) (lf 44535523139599) (lf 1024123) (lf 8855473077860397006892))) (node (node (node (lf 1138699) (lf 138001326563388) (lf 1138699) (lf 1138699)) (node (lf 101716973625493) (lf 8560118009296671146032) (lf 101716973625493) (lf 101716973625493)) (lf 2097312) (lf 3260709)) (node (node (lf 98966248267922) (lf 1022420481317765168) (lf 98966248267922) (lf 98966248267922)) (node (lf 16980091061) (lf 1153040265150922822) (lf 16980091061) (lf 16980091061)) (lf 614443) (lf 3514795)) (node (node (lf 2885984291) (lf 639588119208902668) (lf 2885984291) (lf 2885984291)) (lf 1035945575865450695) (lf 974965) (lf 139650191573046)) (node (node (lf 33538124849165) (lf 1153018271562596372) (lf 33538124849165) (lf 33538124849165)) (lf 12396716465226405969936) (lf 1153060609606910140) (lf 125356405981236))) (node (node (node (lf 1207006484530069517) (lf 124804099964942) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 101717107859607) (lf 140749300170800) (lf 101717107859607) (lf 101717107859607)) (lf 134705812644005) (lf 3408183)) (node (node (lf 3825410071) (lf 855787289937690684) (lf 3825410071) (lf 3825410071)) (lf 139650796044470) (lf 7584194637) (lf 3539307)) (node (node (lf 1026919682362613922) (lf 7969822179145682452492) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 14564270277) (lf 2023651) (lf 139651802185806)) (node (node (lf 8707709974640019669132) (lf 1153018271696814102) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 12544308438262308438036) (lf 17249067261) (lf 139650191573046))) (node (node (node (lf 2214731791) (lf 1022424877887946778) (lf 2214731791) (lf 2214731791)) (node (lf 833265998702641304) (lf 972878680488017976) (lf 833265998702641304) (lf 833265998702641304)) (lf 9076870068535266394310) (lf 3227973)) (node (node (lf 14563942553) (lf 140752723607612) (lf 14563942553) (lf 14563942553)) (lf 4765294659) (lf 16980484269) (lf 3416479)) (node (node (lf 3825541159) (lf 140746884349964) (lf 3825541159) (lf 3825541159)) (lf 8043708269824413548682) (lf 16980549813) (lf 139654083887216)) (node (node (lf 132503030833297) (lf 1153018272367902752) (lf 132503030833297) (lf 132503030833297)) (lf 1777753) (lf 3293449) (lf 126457528238156)))) (node (node (node (node (lf 598033) (lf 126459138850916) (lf 598033) (lf 598033)) (node (lf 1482805) (lf 6789194543922755797030) (lf 1482805) (lf 1482805)) (lf 1567320846287716428) (lf 3326231)) (node (node (lf 10403094675) (lf 124805576359972) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860077) (lf 104459913527358) (lf 68723570860077) (lf 68723570860077)) (lf 1049465172316979368) (lf 3227993)) (node (node (lf 12684894349) (lf 124809066020952) (lf 12684894349) (lf 12684894349)) (lf 12027664488512367419458) (lf 1974385) (lf 126455917625396)) (node (node (lf 3020251171) (lf 78071634460686) (lf 3020251171) (lf 3020251171)) (lf 52232238784527) (lf 2072827) (lf 138550008840236))) (node (node (node (lf 2885902347) (lf 1022420478901846028) (lf 2885902347) (lf 2885902347)) (node (lf 6936804533563976614036) (lf 7305757426680649449520) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 811075) (lf 3211559)) (node (node (lf 10256777044238889312274) (lf 124806381666352) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 4228341815) (lf 1153049061244076102) (lf 4228341815) (lf 4228341815)) (lf 1941707) (lf 3457381)) (node (node (lf 1351717) (lf 666609716033650700) (lf 1351717) (lf 1351717)) (lf 5436416071) (lf 1007735) (lf 138550948364346)) (node (node (lf 95119232770189) (lf 828743701471100948) (lf 95119232770189) (lf 95119232770189)) (lf 6107619411) (lf 14093884496544902529086) (lf 9372026952319524274228))) (node (node (node (lf 13758505101) (lf 1022424877485293588) (lf 13758505101) (lf 13758505101)) (node (lf 105015642742935) (lf 7010609525898806263864) (lf 105015642742935) (lf 105015642742935)) (lf 8707908163813707907236) (lf 3391803)) (node (node (lf 5972893717) (lf 891816086956720188) (lf 5972893717) (lf 5972893717)) (lf 4228325425) (lf 7315693613) (lf 3457393)) (node (node (lf 6912663591) (lf 1153029266142167052) (lf 6912663591) (lf 6912663591)) (lf 5302231115) (lf 1859795) (lf 138552827412566)) (node (node (lf 3288653839) (lf 1153030366324899862) (lf 3288653839) (lf 3288653839)) (lf 52232775720983) (lf 3162371) (lf 117660227125306))) (node (node (node (lf 3288473613) (lf 1022413883174158368) (lf 3288473613) (lf 3288473613)) (node (lf 94905178124558541550665770) (lf 140749837140024) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 9076870067985174806694) (lf 3227975)) (node (node (lf 1270064574753816586) (lf 1022425980218163268) (lf 1270064574753816586) (lf 1270064574753816586)) (lf 14161584323) (lf 8523751535) (lf 3359103)) (node (node (lf 7046766629) (lf 8560027918612425900046) (lf 7046766629) (lf 7046766629)) (lf 44535388872717) (lf 8523800679) (lf 6862999537914772619308)) (node (node (lf 131953274978448) (lf 1153022670414479392) (lf 131953274978448) (lf 131953274978448)) (lf 14564384921) (lf 3244301) (lf 9372081008709192351820))))))
set_option maxRecDepth 524288 in
private def p17744 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ab22fcc6ef0c79152e374854a8bef1b8c2a544b98dae12e217cc67105f1009e2fc80268be317dc01345ef8be2009a2f3c5ef004d002e2f3800a8bcb179400545e38bc6002a5a6c599169909fe2ce827e850b167414242818b3a0a022d4c5970b5116c62cb85b08b5f165c2d7440d8b361032204c59b0811102e2cd840a88a310ec22844538876114a5cdc44717352d3e27c8b4e95af169456b4b4b8b422d2a5abc5a116ad2d562d08b5488df06242374b63830e059a59bc1a7166d2cae2cf8b2a965f142c59741038b46040a582c5a516092bfe0c38afe95ef063457b45cf8b42173a2e6c5a10b9917462d085d08b9716842e545d38b42174a24dc5a10935104e2d184128823168c20842918b4a0a42207c5a3081d10562d184148b6b167c2da413d889204f2183c447060d11fe222847e88fb111423e447b888a11ea23cc44508f111de222847685131694144428b8b4a0a2a146c5a505190a3e2d2828e88bf110c22f4461888611822dcc59f0b7116de2cf85b68b67167c2d9494d8b462d8a0d8c1b5036225322efc5df00152eae1ca83b49753057c3b94ba780d2011c02484d0974b07bc4184303866a111c1818564835713340d581a90aca2e8e1e183c50031013626684cb009a2cc25d0ca21146209344ea4505940a29941758a4a824704a4091804300c511a62828468973f0c041994b9d89be050c0dc4b9b86a60d5c1834a9f81f209c254ec51506ca0ea24c9c993153a2a7a37fc1a3059a143432ec5970dfd17b62f6865c973315a426d85ab8b2e16aa324c6e10c912b561b18ad48cd314541d542ef8cd20bba2d6c5970b592b760d18adc971714542984b1185a22e2a37fc5ab16221bfa5cbc4230b792e5637e85eb05d92d162cb8b450b552e4e0a185710876137c0f5819d054211440dc8b918d7a1bb43234b8f899214c2330c6610a952e0e5c18026971b009c5c180569717144c2e646bf8dc21afa2f9c6eb0be6009a318c695025a199c3184b73876a2dcc0134b898d7a1bb437c46178dde185a5c3c6c70d512dde07a8b768dcb1bdc372854a96ff04b45bf861a8c231bc43084b85804e01445c1cb7b0be12e0604b80bc961303b406445fd961217f2373c6ed0dce152a34fc6eb0d3d1816377860496ff1bac3164b7d8d1e2dee37885fc96f303dc5bbc09300692dce5b985f296eb0edc34f8b738dd61a420fbc1f700692dc60ca81f896df19a417644ab95aa15ac25585a895af0ab456b4b6d843a086c59c469b8dda1a6a332c66f0cc91b1e37086c6962f16741658b1696d707ac0f34b69865e0e8a37fc6ff0cba16fe2cc85bf0a8a09fa5b3cae90de52d962ce82bf162d11ae21e846a96c7132c2af841496c30dbc3d74467863a119a5afc4830a492d760ca827a96770a940f582f095a30d6401a4acf8b4a2b3c1478ad10436087459d46218dde18822fac5f5004d2b3e2d284cf035206ac5674b5b88ea127a2f6c5ed0c892d66275852a8dab1b5425c4b578a26172a5aac58d0b951bd62d2810d082610442678563052117a62f486f496a70eb42934b518b4e17725a7c1a7055a01840ea46a58e021a922e1c5990b852d3628585c29697144c2e8466b8dea1bdc33541fd832e07e20fdc1fd005607ea167c50d0b32160c16785be96930dc41b68018968f16642d48b4596422d0e2cc857f0a0a16fa5a0c4450a320cbc2c8847e964f0d9459346d18bda1b4425c46d38972079436986f70c992cfe25c86f30e021b4259ec445089205a229dc4250b320c142d486f30bda1a9437f8542860b10941b1850b0b3214dc29d85bd060a1022353c6f70d4d2cee1ba837300312ce61b5836700312b9e2de830595ce1a9a056c56500960c140568018966f0abc27b81d0966b13e41568b18966707c429246c58d8a1c12598c44708920062597c581084e16f2596c6fb0d131b843444b2b89ea16da2f0c5e10c0a019a594cad30db52c9e27c8afa964b0ef420b8408964716642df4b2196221bfa362c6ed0d892c7e0d181e4963b06740f681e488d70c742354b1b812207fa58cc06103ad2c5e105827e87cb0eec1f245bd8b3216f2262c4c7098a103a58ac0f904f52a761cd8a9c96271a94588c7010de5193e370864e961f027405b4b0d804e19642fac6d90be92c2e17d833288df11bc0b44249830e04e40ab423f847e15541244b098de218aa081c3c108210406081800102012c1e05180a10ac92c161078288960703242ca80ca95ef11d41aa8af6960304e40aa81530af2090a57fc13902a92bf6180836506612bee2d281a709a12be61b484d095ef05ac00b833494170d5401a4a099416148c5044af58236047c1234af38a5209e401884a08c6b1bc431a4af1800a009c18f85ef0cfb1bbc33e4aef95d616c4576c6f30bda1974371827f096a152a575c4a7095a152c13f86618dce1bb43304ae18b462b82574c7010cb92b9e2f4870295b710ec2b884df15b519b613382ee88bb110c22e45438b32142c1b185bd0a8610222f5c5eb0cd92b962d784ad04fd2b8e2d183c115c30dbc2074adf8e06197e37b865e95bb081c13f4adb8286114a56cc5990d4a1a9c2f685e90de61c0c2d484a50b792b5e0d3828c84eb085416d427384ea00bc1394ad58b360ef420c84088cd319a4569c7010dfd2b4620a8563051d2b3e20a83c70792006224dc58f0ba5126624c80330935) (ReplayFast.packedGroup 6 0x1c0c32f8280999306440ab4cc79126235417588c2998b06240b44cc380862cc2660c5d516ad32fe15c8cbd8aea16e265dc10b020e00625adc35516b532e6279845c96b706345ad4cb785f60c5265ac0ed19670fac658c353080132be1b783a8995b062c0b54b0f81ce2c3a655c13902a532a60c4819708f92ede23f8bb708ed329e230819308b9329627c81d69947022c5d74ca186d2104a24dc2d10935113e185844e8b7b160c591454b964216f229ac1430a9514ce29a84bb0a65119e21e8466993f03a40654c9d9626102a377c5a916261bba64dc2050b1217da64cc32f17ee32541fa847f161206340098166992f0f041f84c95865e16441f84b978b022e5a649c4f303a91c2633287091645324624184fd1665323e0c781f8991b084c5838246837307c40dc4289842a0a22599c4d91665124624885110a55322e2898b5499131b44322454b987608142a546a98d7e1aa2227c44f070a1a2e34586c0990f0d6418c4c8589fe320e1618c44990308342b24c7f83e20bb263ec1a104fd1b762c985648d6f1adc36e4c7b95a62c8a63cc213016a090a63bc56d053a16aa63ac0a9014e1592306c6850c19003e0078c73811601a2638c0ed07d6032a1c9c393097e0e2a318c0850c620ec20d4c21b03520a3a637c0810bcd11c623883e9066931b611b80b698d70d6c24f84610942139c24f43ab8d0a187a1d2c3a50755145e28b85d28f8b0b2416082c50f8931a60198c1e980f00bc6034c678976131c1c745e1807a1782632c3430be5318e01981fe8cdb19b43358c6189aa15b415185aa98bf12fc26781d098bb13dc62dc5770b71316610c821304ed30de0448c36847b064c0098b07047a315e22b8156800302cc000805098ab096c129856498a7116418a4c518002014a626c1490c7305842fc86328c2b18e430a462580721892303cb7b0c0d30266048052981b02cc60680bc8007089405986130c0218dc0298003029118960338c4d0c0d186e04d80ff017a186c3124c4f88aa0c52626cb7b00a5312e07f86210bf53126020808900d516fe5698ae90b7d311e2b0855704c931162ce8c450d7a198c38385be988b15042a48c4396462b7e56f827e9883063c0ab4c3f8486091c61ec19102a930ee1028267045130e609a814902c2112c231849e800f17d4013861d0d0a02fc003831e986f01040314c3586ca2b62612c3c107e51e1e61287869867129459146618cc21b52618c54504fd30be078823504f530b601e8066985714340d1865c891f01ec2f886ab091d30a60758278984f138c2b585aa8f0f0a643c34c25854a0a5c3f24c238cce187a610c1a303cd307e01882788dc70d443714c1d826a051260dc1c302a9306604681f88eff0a9414c82a30efd0a360d3828c982f15541474c1581d2033a609c08b00dd304628c816508fd303e0598c0d8c221862605c20517bd114e26e8452981318043094c07805207fa602c361070d300e04083b718032df402a4bff89c216ba5fec0a501952fee0d382ad051117362c782d10b992fe6264829097ef14642c8832f08ed2fd61ad84a288a3050c2b8845097e70a7436a4bf18ad616b25f7c5790ac92fb603e805688a70c2c2294bdd85b60aac5ee466d854619b25f5c18f03fd2fa65a484d0835706ac1474bd78b9e17442ad8bd697cf16442b24be586ca2da628c8b68854f15b427182a697c7039c0644be182be0792153c2a70b612f7e21e85870dcd2f76107828a97b7120423c46098be618225ecc4cf03a9195607680ce8a9719542a5416d831605b25ebc4c9051102b62e385c5015a2bea5eac0f504f12f4e1078242975b0ab45d64bd181d203225e7c10d159d2f361b48ad8979713dc5e4c2b90b712f1e0d38288978b083c2b24bc389b615a42d44047808e01c2582c1a7160910261de840897830da42074bbd8b16145c2e54ad989f201841c744ab89c60a942d544098ad610642558ad908121c0c5de4bbf8cde1a425dec4b10b792c8659085aa97770bec1984bb98b562d9c1404bb7831a059a5dac0a516052ece3538408976313bc2ba85b2975f01140344bad834e0a3a5bbc2ab051d2c9602280708dd713743754b1d962616c2255c6a70bd212aa58cc01100d12c462f1860695e701140354aef86ca0e8a575c44f07aa1a643604ae589c216a256ec51b16a91c061df841b06c2102237bc4c70b951bc60c7815a8ddf0d8c20446ed8782103a375c30b089d1ba628d85ca874b131c1d246e385f60cd235dc3610d751b862cb8aee8dbf165c57244ab8b2e12aa254c4a915d5119e2c284668db306545794543884a150a234c43d08d11b5e2d08b108dab167456e46cf832a2dda366c50316391b2e27c8b188d77166c59242838b3a0a0a227c43b089d17062cc85c08d6f1bdc35d45f78e0217da005c6d9001518de36c86368c031b6430046938db21b2a305c6d90c151a0636c86928cff1b6434045e58dd6179233bc6eb0ced186e375861a8cdf1bac33f46558cde1952325c66f0c950be635b82f88d331adc34c468b8d6e1a2a35ec6e10da91ad637086de8ca71bb432946978dda1a5a359c6ed0d79199e33386b48cf7199c33d46ad8cce1b3a351c6670d451a5633386948d0b199c34246ab8d661b32320c6b30c8118e635986388bc71bc42f146758de21aaa338c6f10ce9188e37886228bbf1bbc2ef463d8dde)) (q (ReplayFast.packedGroup 6 0x76452140898006096450689b5014e34ec521835b03b227c40558035080201cc04483d9130229045bf8b8113aa02941f589e5147e00f419f86091a2102ae0ec89f106b6029c04a801301da03e44ea8a31044a02cc30786130c2e17e431b80b9147e02ac11e824b02cd08f604a80b30c1e185c11e80be815728845d08c38800f0f7c523400392a226d40018a3b1485000e4da801506b629141e88a3d189e0c54188844b06f20d6c12c8a0d136a029c04a88b7117211544ea80d3000e03dc07c89f1146201f40014007936a22e445b835b08aa2754069837904b228340068013006a10040398ba31482001c2b280ab18b22794518803b1812341a003c3d9136a27540698259014e004c2ad83e90b2216541238a3f02d6291c54f833f17420e64003445581da0eae63a827b87da10020ecc35b0475073e0e784c103b109664da801518a6086610c8a3c8173025405c8cd101760f641258af7174108fe1ec8400847b0f8c523423987560c8a0b4c593093d029e0538a31030a29240be8a0d02ee28840b888b7117208e4051823d0a9a05a211dc0f71a1d08e600a80a7146205f450681851492314c51e89b504330f4452241698026059c0b482190db9030e22c849e814f029c0b88015047e084c0618239136a09641238c530475096611c89b5018608fc0538171002a15e4614823b947a0f3c6958a428473030c11f8213014e05c400988b71172028c11d82390aca2884239816a847f029c13940c3814e05c40098a4902f208fa053c00d0026005445b88b9018628340b9817f1442292412c80a708ea09ec5d18b5b17de115407c8d22814f28fc0618a0d02e6288412c817f1492086412580a713aa00940108171012a00340098015116e22e422a80f906b630041ec8ba3017e159430e8c4f0cfe28f417b832308c6127c5f78d2288ab290c0618a0d02e6288412c817f1492323422d8015116e22e41ac831508aa2c1c69dca3b136932360618a0d02e6288412c817f1492005445b88b9191a15e411d89b5079e28f4614c3590629030e00a80c304b216545108179149230045218c29046e26d41e78c53147930a60b8801302ae116422dca3d079e26d40788d2284f70d5419a40c3917222dc10c80c3185215940b8822d162a290c009817102ae116c51e827b079e26d213dc17101e209ea614c24b014e27540108171012a004c2a980a3078a26d405d86190c2228ec5218d3b1852054e0a98cb902ad34ee07c8ced86ae1002614c21f016528ee1e68a44818728ec0614c0181f2096a51dc8b7117208f44da8015045a09bc1e28c53147a0f3c521825b86b61002061c8b7117208f44da81710026055c22c8a3d018603e469e40c382e209ea053c171116e22e451d80a71462095c12d8a2102f205cc5248d3b1419029e51d80a7116e22e40bb817d030a28845068a4904c2030a51dc171147628c40758ced04e128ee0b8801302ee08fe0b38a208187340c63a40a782e20274676823f0026029c121857902aa06b400a8c291492314c51e8a3102ee28844da80c304be28ec60082e113e130060bb8a2116b628fc0b88c0106b634f61e78a42980300d42518d0f0116147c4a8898114820e6c6004ced985229246768171116e22e469e82570b26288469d8173141934f6075817104f130a60b88179030a28845188257185133b60b880131a7a29240bc8185144233b45184d3d813a26d40b888b7117234f463a8579093e0d6c1ac8a43079e28f269ec09d014e05c42a6824301d6096c13c4d3b8152004c63a822d18ad2fbe1068bee85eb005417a80cb07b20c7a69cc2fb06a20c42310c11113c903fe04789510116260401c8a41021e34d44f285fb0136188407f4d359a6a291269bc08106fe014a69ac11b021e25444f28081070234ce01d80529a6316346864d218d221a3c3378b7b1a4234be19f831e9a5b03545bf80bc9a5703e413c433186a60cc2694c3e3063d349e2c785ce9a4b10bc5254d23833209ea690c00500a508e60bb8173146208dc506422d847208b42b24d1f867e0e641d8400196f6000268ec38300a5346e17e83129a33066424f4d17816e08bc11d85649a2b146423c4d13873e019a629c35918a532ae0c38caa9a230e6c033405580720dfc02a4d0f811e00d2600c34500f60dfc01c8c010765343628d85d29a170e941b283a319d2319a36ac29505821b5262ec2c3034216fa5b7c583058e099c5b78b22856b0ad462e4d0985fe0c5a683c099044a02ca682c35508ea2e7a681c457049134061a184650be219040b04cff802e004c18a8031016d33f600b815699f7035404d8b7f017533e60528b08805300a4016840099ef0d1c2fa48c98aee15d40ab48b3916622dc17588c891670b9c17488b299eb0114598485380ee214a5e4c4f70aa22f22679c0d3012e02ea3fcc44506161fe4678c4830fed33866708909068a246a60ec227183933be294849899db095c0b54ceb811233a6020806899cf01f4672c03b00a1338e2218449188133861a683491201337e06f8b8299bb01f4042884280031844000406d808201b266dc61d01793366015802904f5335e018803304f5335622184450332127c018827a99a7110c2248cc899a3035405e44b7896e102a667c4430892064c0ab4aeb89ba0c2c575492392160f3c4914ccd8886111c18a4ccb9142219c11288d28503) (ReplayFast.packedGroup 6 0x32260308128960b0aa45824b538a022d4a63ec55b0ba5288e2eb87788b0f057c511424f887a161c0af824e97030ef41b0840a8d872c6c5c0464b8d86192c5e24c7785fa0c5a13cc19504f11496281852498db0bf41884c6b804e1a541d84c5d83d607bc3ce4c5b8f82099c3eb4c59865a006253ec4d316bd29be241882e8d6f134c2418c910d6e11424dfca7d137e0f3c5374c57877a102a627cd3908ba0d54627438b85620e2a627cca709421172621c4d9037531061c0806a8b7b0b1c2de4bb3972e0efc2118bb30e0530e604e80ca983b160c5698ae9164612cc5b2445b8a06116a1e4c3731976104420983c906ea00621e3c16502790dce1e38373081d306e0d3820f0d9605340d384f912a2124a608c12b086530261078bac97e714541d44bef89da07460d381d096c70a5426981b90bda2d8a5b7c4ff054207c45b74bc5854207ac0ce8b9c8b9b1734264828894bf099c1628a5e96cf0a640d18b9916ce2d920dcc143034206e25ddc2990b561bcc57482c30b062d942598b20895b1bcc25984ac96bf07bc5af4ba38a12120c22d4ba187822f025cac4f9194a31040ea4b81980e07fc05b813102512dfe64481ba96432c845914b6d98ee2d9c5f94b63840e0a6c63e41ab8b4a06aa45cc4d5117101ae040806a96b705e46804b1781e2345a384c5830e11116e26a845a96170a5c62e4b07813634b2580c0d502591e1e0cc8c6a8b4f169c3c34187830e2c022dec4ff0b79051e1a0814695fb0374683423d80f608f254fc07b1a25015603d8054948f05cc60e462580ea189217cc43f05f1290e2788cbe8eaf02443ab465781da195a061c1930185055e0c9815694830adc62d4a3f8326315a277c4ef197d139e0788c6c88cf141c233449189ce124251ec593182128ee0c78c1a88d315fc2344a3181a62e0236bc58f0dad28861a88cb6941b0d5c66645178b16145a4f2c3511775275609c8b62936b0d44585470985961c2458b4981854607bc5ca8c6085130b441444211842608424a8cb3916da041414748b9964216f23b5c2b90b6d12b6574827e894b12942568c428ec3164c23f4757831e070c10046dd832e128a32bc3ed0199093e3728657049d030e1ac80c2828f0f6c1cc831e826b04d40a340c980320594064415788b2055a350c08d175d188625d84c903a1179e1bc8d388423084400c454b8a2a0d9427584d08a7f13841b0841b070912e62d28bc489272eb457d8473821204145984471811a2e9a231c35f0709116e0f7852488ab1d843ab84210ed5079e28181e687d3150429f84b88757154c2dc438b89de32f2192c56d0a9509ee1c5838f09e232da10cc08b15e5029e26a8c7680db0d1417b83991a5101ae68f83991a4100ae0758255019100261d286e31a722bf428c83a8800f0c4469c82fd0745000e0018033005e00241ec8007043100260048a43000f001c4ea809d1a7500260048a3f000e32d44ea4009800e2754001802f0066005445b88b900120d0419e8343148628f45248c4f0755002600389d5013a26d4001827b1442062c5188187141a089403680a513ca00cc05380151a0e183c309867d0c6e291c015831f00120bdc19281488057000c015800d072a0e84035898084f7000c015800d04f601a44c04325947a112c18a427b84f60e84523427b80da001c4ea809d136a02944f28003014e0fa419284651492064c0cc8a0d146209ec2fa86131a0d0fa603680a70cfa179c13dc07b148101b600389d5013a26d405289e5000600bc0158033001a008c00d80df01ba290c518818b196606645108a3f1492119420083d9148e01a44c0803d0742019c3068324800f01b4001803307b200bc00382198802290a003c00700d906fe1c080a3807201d4029406d814627c4520806d01b23494521406d80da26d4051821913e103be0df84d081430bdc697406d800600ac07780a1010201ec4a8806d130109661cc8d2e814303bc5c0861d014e02842fa8a3d000600cc00a834d067e292451f8333092630a2077c003014e0054077863704b202842fa8a3d069a29240c68193033228845068a31026a08940a4844b1851096605189f1010225443108395012a02f430f8667148e291407fc405085103be30e8b808147290404a80851a5902861a285f48007000c520408986a600d2001c0a7000602744ea808913e2005405080a301de03fa11ec03d1a2103be19d834d067e29240778a3e81ff021406a816681df22dc45c8345069628f411e8a428113000c077808901fe00d211ecc4f08e2159207fc09f13ca02744ea80ff148a101452340899482000c009833b047a290c1ad835306ae292451f8a3d05ee02d408d8d35148a25442ff83810cee0224186423d9482000c04e89d5000e02744ea80d90433025405e861916f634d2001c0031a76290a0ecc5f50d420fea055c685004d0226225844d02ae2832001c003149229041a68089015627c404280a702cf17d4317812c811302ac0018a49136a029c07b8a41069a059c51f80891a1e00d44a88073011631bc4c08605073600e4033416780062924520834d01ee02ac05383531a1e00d44a88073011631bc4c086050072344c52340b9826200d2055c9b501a2034c06f80dd13aa290c5188219002a22dc45c835704f631d418a84010af2031c13b408986ae0862001c9b50006022406d80df13e2))) (q (q (ReplayFast.packedGroup 6 0x178263fcb8319cd31ee2758530857f0efc15f4451888611424dcc5a313712f9e2d18be688a715bc2294bbb8ad62eea375c56f0dd50f1e10b83c696b3172c2ac840e85e71074179476b89ee1daa1b3c38f0726319c1b38c2916b11a8e15b86a298c7175c5d84c57807a186a61dc5d9191530360698c0c8bab175427485b30a9a3302606c097181930e60d1827e96a7135c5a942cb8b220b2a619c4e90bb616da536c3c114da16e2189c2fb06252fa628a8be8985b13b45c54c218b3a14340d186bc8d4715dc2da463b8d4618ea586c4e90bb62e2a1b5ccb7022610da165c32f07e9071610582cb161906f60de81c509a1016e02d836b071d306e0d38c9281cf039c0664bfb894a2c82253c3bd094d2f9e2228be694db15341f946e597f616ca253c4190dca129c2578a6d0b5122e627f88b886530ca41834be787822f9a5fdc553081d12de07580cc850b12dc1424bdf85622f3a372c5970dca1b9c38186f917bd2e4627f8b9688a3111424c892c83db134c0f6845117222e723c9c5930f252d965b284c70dd9080e1b1820297c313240ea4bdf986616a25edc4ed03a92eee20e8ae497531bb42638b5496db2c2c3224a5f8a16297a272c4e516d92df60ce81eb17c12dde086828f099e10525b6c50b06be31125b2c58d0ba52d860738c38966b0cbc2c88519176d2c161648b048da710f4284815f0da52b9e57386ba961b12945dd440988461022582c50d16452bb627f84d5164129b663d86f294bf138c1528b20949b0d646664a35831207e2519c58d0b9d27d60168c6293030ac42db47d389d626f20a6c2b3041e069c24986cb029a254205dc09701a602ea3e7c2af178d0a260d382888a4b07bc29247c186ae0c62293c1ef0a06149a0ddc2a503751eee1b4838e8377138c25581eb033a06ec37d47ab85b62fea2c4c0eb16b902b605685d90ef512a615187c0857f0a642cb82bf041616242548aed0b551bd657486f485e7082c2b582f28f4b0d3c0ec47938a3211da3c2c56b0b2e0eec5ed46f5896a152413f42f387760bca366c40b1469192620c8c568c131e9402945e1841e2dda2c3c34d0761072607d81c885fb178434640ad85fa2d4405687748407143c35e40ad85fa02b416082028a2f30b40708608840715ac14c84d50b561bec32786b50de62ba437e85eb04050bce2c486e08407135414c81a303de2db42818c2108b607945b282f105da149c03b817901c209ac1a68b0c815b02b43ba41c9877a29b2056c2fd015a1cf20b6c15f0fc502b60b686f502da02b4168873509aa080c37d82670d6a13540f785030a4e04340e48acf08260eb41558b60839304346508acf05561eaa0b6c1c905e61b340b6440b93ea29320b6c76709aa1e1437986a50df61ad43248419077a102c28b850309aa165c2c3816c8d9b07ec16284d50f0a1bec32785170f761e4c36688188f770b140f7841914991b360af86cc8f0b15ac2d484ab08321e4a179c5c50b8e0b4439a82bd0ece13542b584190b521bec327870d0d9a2e045d441c9815a0bcc3c281c88f4b2df41d8478584ce2c1439142f3815a171c168873504ce13542b582ad05e616a437986a50ece1c8c6048c1b1a1d0bce156841d08321fbc60d87b4815b02b437a84d504061bf42f582bd03de04fc17642038ad616ac09fc293179d02b63b384d50ad610641de85a90df61bcc32486b5015a04fc10182f30d4a161c205c58f0936343407d840b0dc70d8c3a9458789aa07bc28185170b2e1e143e982a51922067421e87cf0da2310c278835d06c6013c3e4838d0a3634c437183a285e70af41688c7f0f09080e2b584d5083216a437986a50b2e080c28b82f30fa613f40b642f3877a1e920b6c7850f8e1f4c0ce8361196504fe2b5813f0ad6145c12581ef058a07ec63f8a330f3205b42c342038ad604fe15e8c7f0e1902b62b584d5083216a437e85eb027e080c05681c983921cd2101c56b09aa10642d486f30d4a344410183bd05e61e962c7849b1a1a03ec143840b06c61faa179c7c7050e03ec56b4203857a0b444c087a4827f297c0d3856b09aa10642d486f90ca6080c1518c3b027e2cd2101ca5f0ad6135420c85a90dfa17ac37c83bd0b2e02b458285170f762f7c1018bfa815b171c15e81ef05e60bb40958293183601845a780ad0249297e12584190ad613542d48d1104e61c8c1518d01055a297a688c6f30d4a3024687c0fb050e1d1a683c2ab179d340615e898098ff12ac3358c7e997f04340814c0f81aa18c2503c2df05d6281a05dcc0f017529160fd8a44893708541688bf9093531fe1528c7e8c130d343044cbd94420e8a5edc43d17b532de1b784128a430eb42314385861615bc21d8361082e135c35f86890d7a1bac290838493eb0b844fa42838582068c1414cb3887a1b42345c68b180910b631e842c980b105c6024ca781f6040a652c4f51481323617282eb140506ee32481ba9703140c32786b50d9a2e045994bdb8b0a1b9a5c0c15d17b52be60308c66937f0d5c1884287882e2e02084c287021226fa536c3630815288e1bd8526937b0d941c7470f8e7e0a5c38749b989d62be2361c09100c50bf6511877a850f26fc1e683d114d9072610a8bfa821326e41e589bc815b041460380b7050e042415685c7034e175c2d286c3025206240c7819703922cc409e8afb015a00642bd82fd08bd) (ReplayFast.packedGroup 6 0x4840268463105100b640c84c5104e110c22282ab08e6124c0fc8c19005a0244026809d093e121a249c197161e121e665872683eb111422487df198a07d214dc8f30a5223da131c4430f460a6c3e141f58fbe024c26288270fde155c26184cb0ac212f413181f505b2124c0fc41f5857a04ac2668561088607d40cb82d908e60a3c2f0811d19961e0c3dc87c30ad2121a3efc0ad0fde130c25e853085371fa440a829a898b1fbc2628ce3199e221a262c5570986132c2b08443097a1124262818f02aa2cf43f28262898b15842a888b30486209c2668443097a112446087df0989230646988c105ca23ca459c7ef088611240e082b3098a221e26184bd0a5d07de2218449031e07dc0aa4881888a111c1f5833490ff11142248cc4905b155c2b081f5167a20a616c8262904f1fbc24084bd098602b429547e18886130c2658561097a0a6424987e0903711cc1474819888a11246628c46902f29bc414429b8536226240ac82902861e8a3fdc449088e1fea409c4bd0aa216ca3f7c775015a1fba407c4bd0aa2047c2dc47ef88a211143f747fb997625323fbcccd12111fbe3f7848310591fbe22188268fcb124c16c47df83aa046c459888511020b9443f41c1888611240e087db831e05523e3c4cb088612f4223838f062d1e7e444884110ee01f406d8c7e8f23029467a4761919622ec175888683db06740f646ff81262dc237ac01702ca0cca003c359000d1bbe56189a507362ae2370c9a107422ad2369cac7157a0e6c4d446a786a60e8a343cb1100cd19ae2ca82170ac919761c0839f0c4918ee17482e3150d17b604e8be28b8313dc2dc4579970e11aa2bbc6d50bda2f12283c50d0a0d0abe27b82af034e305c2dc454f88362b922a5c3c708ae11e2234cb430d8a11a2235c58508d515262ac85ca8a8f05943b045458b3a16ac37d86f30dea101a26dc43b09b62cfc5cc45418a8e14e42a085490dc114ee2228443093d14860d0829f0586141e32e85070a7a2b7a283cb230a6e197213bc19904ed13160c98154895b00fc123824303222f52255c19d03d61b4a235c50708d5129616184a517f612b42d54487895619ac59d436986d20e2223fc18903fd118e0468a34881b0b1c52f43d785321f6a1c2c0fb17b90d961b78bf2835f0b0c206416386ca14542758162807f118c39e8487035e0f5c5db803f0aa20e1428a841917861bec379864f0d4a11fc38684c50336133c1d48065059214345b544c5807e15442a7854b1a1e1782165c2cb065e2da451e80c716910e160d78bb709b6159c25983850ea512ce2128752890f1d9c2318b770e790f5e1eb877a88ff13b46048afb01f60d74324446387ae1dec0d78299176e136c2b386fe881b170c2e084b31861101e0d1820287af00fc2a68284875f2b5420c8b1c850b17645ab4163874628841c44137877a0c2c20b83d6807f00fc09b8766828b120c3b94137828a04dc3a941458aa6103c1b48747176e06bc3ba84d3083a0c2c0a28bba826f154c570403f807e2edc2bb85510a9a0ebc09b883109a613fc0b188170b02108c5cb8ae70e0e1fec32786b5050a20ac28c8ba5059214945c084810f3e11e4593815d163e1f92142ca7d176d058e5db8577026e20c4269803f0b7617741d78163050a1fec5f2882b0afe14945948b04850b0ef45db85790ace154c2a6830b082e2bac1fb8c9507e212645108aac82c712042418bf7105504de01f83af176e087c2b3841917861bec37986b515a6102414284070eea04dc2de87c702c62e8c3fb4407850a0ebc01f82c9176e10645f284db0ace2d1c3b94285807e10245db841917861bcc5748ad30d4a1bec35a83bd09b60ebc21d821f0ace15442a68815080e13fc1648b5f050a204c3ef851917022c9c3c844098b021022203c815026e1fb20b1c5190af2154c2a68c95065e0ff451e8162850b0b346108b230b8615142038284875f15dc1d78779176e00fc161856709b611fa1d7c03f0b322edc21d8577077a0ebc418880f0fca134c280842506c6118c38387030d7a1a9c0cd840c88c700fc1648b4c875f136c20c853b0ea5072627f85c2807f1dec01f87530a9a02b4374403f807e154c0e48bc10ecd07260d78419176e136c6158bc3033a068c379870d0e7a1a940e48c08870b0ef420c86ee835f15dc3bc403f8aee00fc3bc4145965a148201fc0ad007e1dec0a2841d098a1fba0a2c77b0a9a1ba40a2803f176e136c0d788030fde0eb418584630d0e1acc3758483177a20620d7c4c50ef5051601f877b103602b4262403f8eea10641de8bb709b6165c2b3874706162c4c5e186fb0df21afc34483850d2e114c375853f180a00fc1eb83d50912121c1d781af19be014209bc6f90d2e1bec34486bf08320ef426d859706160e1422986eb180a0f5c1ea81370912121c0d780df028a18ec1fd4c2b8b2e10ec20c82030df62f0a5dbc5790ed907162c181c488ff0a64615416388fe11dc5db81630945053627c814c9a0303ec5894ce786aa064c2514c998a323262589c28716262eea0a6caf902992dde2aa855305562dda660c06109f20d9a262c5530a9a13142e54cb38a3e177222dc6fb0d6a116a50ec5bb0159209624188248de3296c3788a1c99270e8c648c35306690806049820096a707c45a9468b8dd60c2c3454535854214d2645c00b0c4e03f2206c40d01f6)) (q (ReplayFast.packedGroup 6 0x21c15d88bd10fe22aa0c5c90101f2000446680dd0be903e619d834b067e118c481402d807601fc0284001831622ac00088bd03be2144675802d03f2062c4558001117a05d407c8841038e1e7a016c001117a062c455802d0c6a0aec0ba81f91112036c48080f903be214424985f30d222eac59241f9920a0f3422641c7888611240d681b3187a226a000c02d0c6a062c45582bb16f6000442881c7108200e40fc888900a206b40fb838d113507e60008851038e210401c802d0c6a062c45582bb01f22dec06d8291113605cc0b341c7832a024411981c703f108ce22484431476226c0c588ab005a18d430888dd044e291c0d68233008621dc04c80b301b61bfc4444233899612f41c486c282ab026415b4001805a18d40c588ab05761844000889b0466222406d815500822cc404a82d511ba089c05942d5899612f40e382d482ab062c455802d0c6a0aec000823311122dec4208155035a2fb424ec1f5120905560468b70800306540168b7b0886112466981551476087c0d688410002339406988770f2221b2119c02d0c6a062c455889b046621041c6c38d11ba06dc523438d908200b431a818b11560aec5bd811310ee24140fa8d328467047c1c6823311b90aee48084430892021c03d8081010a22f442888411112047c51d838d11ba226c119c1ad148d062e0c58b3c81f30cec119402d8c3200b424e80f8805b00b443686191462127c483423388861114294402d805a0aec45e402d805a01cc03f807903bb21046748850805b22ac0ba81dd11f600b422184450a5a17bc19d82328a5b133406f890319f20b4c2f082728a53346467041dd81d600b445581dd04f222f2249c443088a147c291849912110aee485819501d600b445584450db20aec48482711a5605e448180df0bde24042b084430892154404280811112210451d8af4805b124c12a88fb0aae130c2e982c900591316042812c846708cc68c89088927092c30c8492893f0f64222844707be0f8c4818c9111fd127612b824b092733cc436448782f217ba15dc443088a0cec11982bb121108ce19d82330686118e44088fe838315842a881c10486338a226c903085e242a1c6c4cb097a0b561c48c368577065c294849c856f036c059429183ee06b4028416f80722a7c480416d897a15442dc40b589061dd2016c02d058a02d2016c02d0e6d02d601680b50fad05ae2228449031205aa04fc449088e011404f801881e31114224818d02d502d60168445089205bc05a82d51152057c0b680f111b20a6414b882f17921e6a078c445089200b40b780b505aa22a40af80f11196099c3de8291056e20ba148c445005a11240b780b505aa22a4221815f10422d9c0b640b5899a15841488473051e070405a815f088a110c4108561099a0a3c07882ab175a1ef43cd82670286225205ac561099a11cc1478293052207a42228449005a05bc0788443114a099c15882ab175a1e0c3de87b90f86067428481e5016a1932148c0f1005a0aec14882db0ec222ec65181df109d0a4601684cd0ac20b6c14842bb888a1124016816f05b622a2137c26f121903c6078802d18d23332137c91b08ca22b2131c379062d08ce1a4834f120503e62228449195903c605680f9046609bc01684c3097a14b413c80f104c503e6119826f005a03e426184bd04f214ba119c44908860aec0c88155179209bc11985dd125908ce2248443057606440aa8bc919a608cc2228775015a0e3447b82990fc2120c02687e2871b110c222881685770e3425e85510b72177415d438d8576177401682b704e50aee15d8445005a11240ca816b04de110c496890b114622c4226882102be1f4215dc26f088624b448588a3118611340f7882284df111401681990886307c24f402d805a1fbc2ed826e85370d6c136426f902600b2136c1970a7507de22184490fb507d64208381120102d62f48b98805b02b40168827125900b605a802d0fde110c22284490332335424f835b03ea28ec67785610aa22bd421c41d3852a1fa205dc2a305321ea205ac02d099a110c25e8445089202d40e9826d053608dc0aa823303aa02ec06181f6817702ec01680b503a60a6c119882711e60a643f341f78886111415d849e817700b405a81d3053608dc10f8827088a1fa416080bb018607da05dc24b10ce23f412a80bb10e107de05a8449088600b40e9826d053605543f78233097a13340ea826f03ee08dc22282bb99de0d6c131429b805a02d40e9826d104e132c22184bd088a0a6c15d8c2f08c6127c1ac838d090e1e8c3f487ff052e20fc46e837f11c9121e26584bd071a110c2228487113220fc46e88e506fe1e2c0d988b719de23da243c299054a1e22231c849114223cc0db87a305321e2215dc02d104e0aec05684450aa2118c3c3892c88c7110c22283571a3224b215dc7c7015a098a14dc0b503a6133425e82b303ad098e491886883a700b441384cd097a334c66a8cd704c6075c0e9819516ba30bc07c886712420f3c3fb42638576098c3bf88f2816b00b405a8cd9099a11cc2f040b5805a1fbc05a81ad16e207d626184bd015a14c205ac04d055a1c42026c561099a206a016c1f5005a02b4663402d83ea209c3f7802d009a22442948892809b0a6c17388d30a522352016c02d055a1fbc416802d898a155c2b08551005a0aec1228117016a) (ReplayFast.packedGroup 6 0x15cc3dc449f8ada0a740e242d185a2349a13fc207052a09fa24ec4ff034207c41618297161611d462286db1445124e2b785730f6d06560ca8191039d121e2bf877284830834120401f8136007a23ac1a109fe07c45b68c4287e3072c68487c107e10e5e25d85ca83cf0b040f342ed953a33ac3e9428386c2153c20d8c9c83cf0a642a241e58a82068c2cb84d50a0607bc2d786fb0de61bf432786b50d7a2ba42f581e703ca149c292828305e20bb403d839702f2145a138c19104e111ce14c82c316461c0c32f85e90b5a14f436f4467858e2d0a231c4670d8a2cba0d9c95d0366285222dc51305b50dde02583768437157410e821b034e2fa2227c07d1601101e2cd8406875f15ac1d741b989be06e2224c4490cd504de2b781368787137434540b381a602ca194c3c30651113601f8bd2882b00fc25c440b807e31e2120c03f0481091e01f8246848700fc12143e5807e15ea1b3c4eb06cd0f5e2b584a683730a540dc43b38b223262101c59b04050e9e503840a87230b1c60e438d8ff200021bdc35b032e2de2059c09701650bfe17f8c28860711d4181431f807e340a016c08500590c6e069809707c6019c66d43138b4e1c3a17ec58109490b5657783a519d6319a15dc6bb0d521baa033c60b0cfe019c002831e856f06442b2822d147e115c2518d190a22151a14fc0810be10a460798cec84df109c3ac426d868a0d345514213807e084c123426381b202f2122c56b08322c74324423d8b1e0a1211cc45b18c106de5258955036e283a0dac1b514c6089c4e041df89be077a0dac221036908ce14c82cd0346141a0fcc2a717122b6a0fbc37f014507d62c68c2483c30c741f241df88761b443228b9c83bb15bc57541db86162b6a0e5c3510625071e30a8afc8383163c37441b5844a27120c5c4dd089d01060208cdc80cb08e4518404180ca01040398068803f0f7c05e401d803e0074355848c82df006c00f80bd0c3a19fc18f402d867e17d2000c001141a00b20b6c19915a105ae0068068805b304401640f1943a1772032c08510a500b6000802d0986132c2218a210f8e0e8c624402d81e20194016800110ae05b4425842f079a2152078c0f10001045e10f8b0e81e328342194065805a000426184cb088632f403240778986110c25e8445093209b4298406590b231243e3402d800211140328395136a00b2032c001088603c40328a21111501960008443088e30a40b580650986132c26685610886111403b83a712261f1c08b83790222018408f880f10f22384147818b02de202c3f1829f0f1d062e403878d053e1f720b7c34d00f6120c17e83b282d7110c510890c81e30004078888d02d605b608d87c682d7293418d88610996130c03283a70ac21114224855102d63314137816d119e070444e8245044a1eb20b6c8610d9e0d5c48a83cd122d05ae26184bd0a5e246c0acc443088a202405a8804823310141f1861a81e303c444780f10002132c18d84c300ca0e9c3e384cb099a158422184490aa20444407811f02360a3c4768865022e2b6461f8443089205640b6889e81e30c6c19f800101e204643e381110236216c0b58ccc82db089c3d387b1053e1e020b5c357079a21ea08cc873023201ec41d80390702182208cc4cb098601941d384bd0aa204642dc87550996130c03283a70892111c65d84190232221423983d6822f110c223831681e3110c2238263067e01ec1d8868d0c0a08f203bc443144100b6016891907362442021c0e917f900b61cf83a112190006000885f01e221dc016810f111100b648380f110ee010c428800110be01dc08b811511ba2104016803902de181c02840f1920a010c4288907080a157c26580fb082a130c48083a9073e1d3204fc39b0c49010e4838901038e03c4436849f0002217c04f8877160e010c44440f19202000442f80f1120a02745988907006e010442081f50102014c30186951a3e23fc07cc353110103c60218432817f02fc20b841d0ed102fe3a484190e81010e482800110be132c2af84cd0ac212f408d810f023a10541c8887711ba05b414781f50e92241c20282990fb100b60d681b7036a226c0fb88bc800300b400088cd015e06040be88bd0382226a016c9010002233406e802d10da025c05f884101e202cc30980430c6e021c15d88bd115620640b540f1800223342218449043e0894111889b11ba072c0ac40bf805a21b404b89010002233406e80af1072130c22184bd0892020402180b3043e0894111889b038209246678159117a22ac623890919c214bc0d68bc9049a148c5c687cd0faa0dec0f081db09b5010e04b89010002233406e8445088e183c30986170bea0cec670833f11fe0cd41ec80bf0496093407888aa805b240400088cd01ba03e40c58613038e00b442885ef16f6010c44d822515fa02cc43b80951986077a021c901038e03e400088cd01ba00b442885ef16f6062c3098449088e077410f80b3012a026400c88770086077e420849d0145077600080af038222f4221824903be22aa016c901038e062c30980f90002233406e84430892077445e81f911361e4443b80990166087c1118249199e056446e88ab121206b40e5848710822dec01641f98316184c00088cd15fa1e4443b41dd8002233405781c111362bf43508876838f01cc03d808103b9062e48086370316)))) (q (q (q (ReplayFast.packedGroup 6 0xdc43f880b50fe9010600083090c360104265855f081e02fa020c433088a111c447891700820a6c493815906a603e4199886f072a035409680d500020d140208443088a18bc1b78681090a0ed20acc9250996249c0008917098612f448783a305ee0e640ac851f0a5e1814232887f115d056648b839902b2249a14dc443088a0a6c1ad88bf1a320bac468463b800218ec48f466186fa2472326c11b0c770f3c432462d80020f2c1e888628c4b070c64745318a621c8a304c7350b061dea302c33f06422efc1da458586962dd42c245f589822e3a2a2c1850a8907be0f787748ba315342a983f28adf15bc133436f8be618b203cc36f00f115be1a4842518b50d261a487ae86df0e641cf8996844718141b782230add164e3ab85928b87069c59b859388fe04f2284cbc90a1116161a583fa8a13069c27b85d30bea1342195c2c10fcd07862c281e0850703ec14141658b261e4c68a832b02c90b16162850916f90e3e275838e84cf1ed413387ca8b6713a42ed85b286bb3214027835d071d16be0d18c828b4316bc41841cb98ee072a2bcc59d040e15cc33045698cc612aa0afc15f0af10c9621383248ac30c041bb41e585820792127c267040a0b14127428185860a042e14559897e131c295453184ce1cd224bc53105320a8c38a4495892e125401a4243897e131c297420d841a090a16ec63b14960b74527455786320c5c0198cfc8a8700fc64045318e7e0a54392452189c614821d3c4bf098e14c2177c2c905de2c12171c3a705c627ea2a0c00107060df44214077898612f403b852a8a530d5c1c943d78b060b1c10283d682cb059400c451188320c12255c2c118710c1618285ad0de61a94569854280cb0cfc032449d8c5218ac30b8b7b18a202f210dc56104350ece16583b2803f038c00f436d89ae127209ac17302690ca61b6832889430b14255445d899e254222ac2b9186d104e26584c3075110461a9833284df1154137842508462002137c26f10050dbe2b489f880df01ec03a8968805b2874037802d01e610041ab851f177a1284374854d0a361a9c25f845d06de32c457785b30d150dc667887f280df28745de8337005201bc1b843978822104c2ac86f6867b16d42db854d072d01e619e8ab0805b01e40168a1d0caa070450e8bbd066e31241b84079943a01e421b437183661d4a03cc51f0c1201e20d9c1b30dc21b4a03cca1d00f22ef41b8431b85ca2a1203cc0f7143a2ef428f84a1005a312450e8bbd066e19ac326807907a210041ab8aad0a46294a03cc54113422ad44f18ac714ae01e418d44f980f6021c4c143718a3609b4045806900220dc4649402d8d1a00b226dc5290f2901f605f8acc805b2874016807d177a00a426d8b191921136e37485570a3616842e883a280fb00b4014806e805b13e403e8a1d177a147c136833709b603b432a8ced1a4e095412f84a10c4a19ac288802c89b728745de851f094228745de826d066e136c0d9875289f3147c30484f88ba312fc5d344f9943a147c5de84a101ee10041ab864d0cd613e432283d10a462ab203fc07f0102295a241c805090620222e7c5cf0ba2156c5fc44db8a82278c4b689d1156a2b1c26d89a0899b0e64266424586c2091227cc9d1158a0f44553433d87422672113c211048d00b606d802d02ce089c19e41d589f20752346c51f0c111a2e05f868a8a4f1a8c3b58527016d15160bb8a288a0b14142a2468b828a2b32335c9b713a6148c4e8464d958a296c2918acc8c8b296c4db83d114a5189650489f68c3712f426583888c0b181450146158422090a073c09d01cd089e016822702cd183e1ab8c6c8c1700cc30544a186b61284305c02f080118264fa8c0708011496076852485c71b341d382e314d5181e0408b8c85d3065c25242e785ce298c1748a368c0b27c42918a008beb12fc5ec45d389762f8219bc353066d0d2613387c881df0734077422786920d0c55042218442089c4e18225142508861138223044226c22d7c8251055089e50889bb044e298203ec07d0b5d0cf6559833d1549020e5a483a280fb020c03e45af80fa021c03f894a84db0e941a9826c828b05143b645a7880a1d9a2bfc753075a1d1a136c51b07520e941b68334805b0214096862d0c5e17cc016826c8af70e84538456f8ade26b2128c25104e515be4d58523135d15a64f7852313f90b9e64682e71491157631a8148891300e454f44858912121440f453b810214ea2a7c96500f624d22a2c9f714960b9c51c45418a822b241a18ab48a830d3419f8abe8a7701d44bc407d8a7601f404289528a77252404089f2817304bc05c450583d2141417482e513fd14b61a880348a53120c3cc4527801a018a292c0a50199145e5188619181a188c14e8100846300fc11885648a23144428b818302ea289a28bc511143e05e451b451182ee06140c08a24896f095425b431b87420c6a283c33f07320c6a26dc3a109b506de0db850712ee0df44af450786fe0e0455441b7954e25b41c18ac483671b4c1cf8399133106c60db81b103650eae1d58ae08a07133c2648b5889b701d418d41d9869e06140ec44cd867e34a2237c18501ba31920dec13908de0d6422c8aff037a2ce468d44b9810a0e0422786290c56185c5bd8c5119a1129e63a8c9e85fb081c14a856d05f9129604680348397072c1d144a38ade) (ReplayFast.packedGroup 6 0x4ee1b28515081e2e2a07cc4d903420a5c1ae80f8827307c408ec1fb0055033e1ba83ed0ca902be2708244814702945e8400188b20bfc00040a1813a033432b80ce813f0cfc0b3407f846e32aa037c0f316c217b404e8b0f16060f9c2214067872a3122015c0a313ae019c03f8a5901be26dc04e80e51472038c4fb806f01a202dc273811b023a1a8c11781cf0056292c145831280ff019c05189d7118a01fc4fb80e101b628e44db809d0272019c03f89f701c228e405189d701b626dc04e84b7161e08d416e407f94b601bc4f38a5d080a295c033802301a2028c4eb807f07b2040c1f58a55073210a43a686af05aa19bc05082f5137e294a037c06f015e27da037c09f0146275c0528067118a038406d806f147226dc09cc3ed019f0f9c1bf40af94b6328c088898312aa297432e8a56813f028c4eb8043086d019e21b813914b2295c52e80a313ae01fc1f58a5507320cfc1fe8a5b00ce10144f380cf0432260c27c809f076231ac347817116f608ec0df895480cf04e452c80a313ae01fc1f583d9015e019c4f340cf99460e92033ca5714ba29541cc833f0146275c07684290d5e1ac4337806701420bd44c18a5301162bcc68589be815f04e452c8a5714ba028c4eb807f07d629541cc833f07fa0f640768a5b01f6040c07f874d0d5e0b5433780a1015d01fe09c8a5914ba028c4eb80ed14b6010c4f38405027626dc04c8c9f019e004c1e480a313ae02a452b8a5b118a01fc4aa811f1496076438e803f0826102a0ecc2a105461c2c3b587688277028c5b089d6813f0e0404f413987ee10c2057c2f50622294a051c437015e26dc52d80a313ce026c52b8a5d080a01fc08d8954815f296c05189e714ae29740578a5507320f8c07f8c23146102be52d80a313ce026c52b83cd14b22974202807f12aa03dc05786451a720de465883d91462186433a841f0a2e047c525413386a209ec69c40a39946043c4db8a5d14ae260c27c850714aa028c529810f136e296c1e68a5906ae0bec09983d900120cc2099c10f136e296c4c18a57146218645bd81bf013d028e08789b707a2296a04fc11112a901fe03f803b00eb0e04625805280df04ac21a406b80d6262453c839b14e501ae03589850732261a035c39f0af5015e22e81a7055a1b2c0a7806100ae322467f839280af0ab40d386cb08ba04ec57c841103522d3c3508139029e04cc00b818f179e0184098812f021e02e41c98c530a5a11ec02b81ff0bb2330202bc131025e0ab40d386cb169e063c03083930a5a14a419d8379020a06b4253851f19ae1eac125806b08a209bc1ec806f0a76015c3018695076e26ec4e589cf01ca0762037c93f128a2504497893b127a01ec0bb80e50f4901ae03783d900d6027c03a807b0a9e0f344b3409f813e028c1db869108ca255c4b8846f12c5119606f83cd0be625d40c28958814725ac4b28961129e037c5ad409f8072028c60185ff0d3e027c53b8aaf08de2b0204fc0df07f501ae04f847108ca01ac040899501be1612232c939126624c42328399101111c64cd83cd1339027e4d18989126e269c4cf80df030a181a037c26f0196027c23c80d308e212140378475126d129e09882ad034e1b2c5f58b4e890b2e344b78b8d079a25ca23cca2f079a28b223ac081133d11c60bb81791501041610e810517591176156845d15b10ebe27183ae88ab0244312409f92fa251c4ee809f13c111464e48943139a027c4bd444783e2136a1f4c51b0a922b821bac375161109d656e802d0869080e5d6827515ad079e14c81a303ce14e429e82030ad101c633283e880930a542ce81a103e2077a023c047009201c2222c4e30b55019e03d839b00cd108e38e872708461c6a1d7c2a5075d0ee6163872e80ef01dc3d543838a322da464a832f0a8e0f145a441ab855606aa1a3cbf70ea50a0e0268776846334045ee41ab807e083c1c181ab07720a0a024c049068d00060008230888700042a140ef800203ba20ac001094d06f600081bc856f000415b441380023152208c001164d103e0008470871b00044dc438380021052116c00104590dfe0008b1686eb000463a436f80022bea1a3c00109a10bde000856485cf1304264852a853702945da8c970195086e3af84230ed107963ae8b2f0ea503262638375019211e20acc5810eb9048628685ae81f30a5c23a407789da086a026c29903c9010609582e68003010400084c3097a056407c807701f205643fd8041000212f42a8829b079618b4422811d070616e402681208537010408d862c824323a43a4829908321f6207cc1210082000448f834701f2010425e85510c7604742dc80f1125103e628f89170536211c1bf8081076e1a3c5bd80f88537000448f864d0081056600083090c3501de21780770a5619841b74121808210bc4944077888a110c24c8041085e0d6c03b40f9879e34dc432803b021e21f2020c0410aa216cc25e85b908660e3407c80010612186c0ac837d0a820f44090886081f31114221849900020c2430d84c30996224448d829b072a0e8c07c82f685371114223841100020df42228443093224ac14d8912871b0004184861b088a110c2a885b3093212f42dc8917124a249c0ac837f108e115442b8413073e0e34221880486df056422842f780020c24670891b10e20df4607429b87321faa0acc4450886)) (q (ReplayFast.packedGroup 6 0x6e005801b088210fc08d88eb107a00ec2f6886b0136177c2fd802280a7110421d80708017006c0108441087a092c00588e701be0364072885d10d6231c087825710ea229c0b0863f16f6014a038c21f046e01c2029c11b11d620f401d802380a60e04471400b804621ac069885d0496006c220843f021e046c4758875107a026c01d85df001617ec30e8d1d0182236c1ec8290813f00ec08d883c80eb043c43a40718292225a011c24b0042110421f843d00e221340118095014a027443a885d007a03742f188c70c7e095c0b088a68047092c011802101a220dc220843f087a327c6388b0307b20f9c46f844306461a0c320816100e901c6011802101a220dc21f843d011605ac64f8c7116060f641f388df08860c8c341864100e201d64538257118e2c3c06e885c80e3110421e8161049601a40068b0880bf17f4262405d880a026402bc03b010201d2027c2c303420a5c27240418896010402b816300ba010402b8071009e02b4275838900be0e9c0fe8558809f112c02b804100ba01c41848a21013e176c595829309d62604027843b0b3602bc3d987830f520d8c26f81a10a1e07ac5bf40af815e1e8204fc09f08321f0c3d180af8c962b6a04fc0ad013e1f0c3d98783075e2b141cc8aba813f1df40fc871080e3010402b844b015a0d9a02ec04100ae112c0568cc080af017402080ad03fe015c3f3405d80ba317402e8071013e1e0c0568138813f01743d08295040e0174038844b0946050c0dc86470d66194c56d822b07a202b437840718f7e15dc3ce405d80ba1064141405d805e20cc26987c304fa02ec020843b040e00bc1de8c3510220d8c28082c1034612ac03885788083027c01788350e4e1ff4020809f035a017204fc7fd013e1e8202ec417061613741b08571054616c405786fb0df21afc344869708a60e1c29f805d028200ec1a680811709027e393864b03b5010604f8727008202c401782390ffd02c65c9878a813f1c9c2b8843b0b360d841de830b082e0f0c15d86eb03ba1ae436086a50d320a1c09b803b0162027c1ed83dd05f217dc10382091915027e3938041077a0aec20b81dd0ae20d840c5834b0dd61b0434c805d075a0fec216869c80a30ab45f740418ffa1c9c37586c10d3204dc05883c30d721a94143803b0616105c1de857100ba0aec0ee836103160d2c04084dd0876166c02080b700a22dcc313809e816f1bac360869907861ae43528287082e0ef42b8805d03ba0d840c5834b01022e0c67240418e4e1bac3608699026e02c41e186b90d4a0a1c01d830b082e0ef415d81dd06c215c40c5834b0102137421d859b00a2189c0208ce50bfe180c34a83b5073a0e6407e86d105f206942f240418b3610ec1de8361061613741e182bb0e4e15c420b818b0dd61ae436081dd06961a643528287007604dc05880510c4e05040b886b30df2112c0d682a702b6027c05b86d109f6010420b8a168083072c64388110082203205bc287034203f204fc6a5050e0d842cd809e80a302043408601076a01441ce83990da20be40cf800a813f0e7407e81a10da101761de8417061604dc06f83d4808302b4274852a80630b0c39e402f856a0494137812100ae04145ef851f057213dc05b805d00b2170427782af0a9a15540888115175e1eac094802f03a2170c4fa8c07163611fc5ae8019063205c413280cb065214741b785610a3e12640188041036a1c8a020c3710e4608841d684828063147c24c814513da25fc4d98a19143601ec06d809e805f04a409082b90b8215543d582af016e01745d78bdf00ae09bc28f84ef00b204142ab802f074a13bc1378129028a0ae427b84ef04de147c094849902422f7c02b80b7055e066c00b811108aa332408a87230082088a017c4f7005e14742b0836e805f09242aa854d0062232400c8cc9005e0ca413d40318aaa005c0a5803082530484137851f020a069c05b805d00b20ae42e0854d0aaa0abc3d58129166e04440e48191162a10ca0e4c4ef024209bc28f8105034e02dc02e8059057217042a68555055e1eac0948b37049204441328433196a08ba094cc070b262c6c23f8b5d1952099462c80ca816f0484082826f0a3e0ae42cf8509180e02dc4fa81a709ee075c0c78035012604a2018c54d039200c466b832704f7032c13241c9806a0cd406283ff0ba1066e28e837706dd04962eb876a82430484056876a82431cf413d87670e4604942128121186a1d4a090c26f0e8e0a541b084d7024104961618723052a0ae4103826f09fe0724140870301f6197c13f819b024a2a4c145c4170e8d09ee13782b909ee2f2c2a685530ace15d41d58bc10eda1cf4391827b07e21c8c3a3857f052a0c2c544427b840e10ec3ae85990b020eec373870503c909be3ba82b9186509362ca8442824b018452182b9172a04940938013025e02da0a6c14d00ad09161c18007865e001a09cc51f027108d627a80f8810728ac1268a6480f301e437740078b2214645a08ae317ee020c0c6835b15de0ffc0038035050a19a4045808d161a34ac16d80bf05c5001e0418bf71682063428c8aef17ea0e8c00384bf076627542a984608107146451e82cb078a020a117c7cf04be11f41ad8bf50dba064c59b41ff83f63174015411d83de04720ecca7515060f8c4ec41d38a260e3205dc7c30176074a0e7c31f05ed) (ReplayFast.packedGroup 6 0x2141a5800d11b60004435800b025a18a433e801d11be34e41bc8631072a27941ec8b07093a008c43a401d887e10f41f08322802b231c04c8896801b238c21d843f001a0054186837d11d5003600a800d1106028405b885d0cf6007c473800b004e05c400e88b5030205ec4638897046e2c5200ec00110d6002c33d802702e2007c47380b710ba03cc339867d11c60074426808d0112008200ec01f11ce02dc42e80f30cee17fc339867d006e237c00e809103ee20f201bc43f087a0e6c190401f803e0f3c42e4023822a20f200fc673001a220c00f8875001a220c338862b000221ac08a844f1079007e30b800110d6007c477400d8ce6008c47383cf001a2172011c0150cee17fc33d8673000221ac0058441087e238c01180730126022c0478027116a213441e8053030205ec02a8039114e231c44b81ad0bbe01fc04b885c8047238c07b80150ce619f4000886b003a008646f806d11dd007633d8679001610f421d8353011205c4013807b010e213445a82e9003a23c200ac34511c50036000886b088210fc08d810f107a21d401d809b0bbd0006000800d0bda2172006c00d016e236a006c0010bda238c01088b5087a10ec02180e9182a2f4401186930c6e00344788183069a148c245400d801a004c00a885d106e01bc4638615030202640ab8896804700040218bd1001a004c00a8c1501d200dc43a85ed10ba20dc309802311e201bc463861502ae2bf444b406f878a09dc109822d0b22030a011c001008630542f6885d004222d44718087030602ac0114043806e21d400085ed10ba008445a88830086184c0aa82eb043e09cc463404391c6000421f867f008619541ec83eb11de096446f4043800217b405488e6806f00042f6885d19f2008e05288e68043008c21980231106008446388e301da0d5c01b88f1032e0ba4568884d012220f4200843f07b20fac47788df0912183412c403781da0214000800b088210fc0c2834d006e225c0c78035094a0244426883d18de00e405585df012a033201bc185000202ac29280e710ea21740e380988047008446380010046239c1ab837b015e23c42a28655087a10ec03780ab003a1a0a011c09301d2008446388e300160d2c011803502e2065c47880430d5a1aac013829f00f620f4674884c804710fc1ac835111e2237c02186c90cfa051c4774021800203ac13c4001806e229c00080eb04aa235c01188db004205c40bc817511e222d4568808d03c62132010c02311b600040758037114e0084473824b0016110421f843d02c2190c2fc86410d0a02740c888e3069631bc2f8883d00e601ec296884d11be02c662483950641027601088e7013a0d2c471409d8496110421e8037114e058431f86350876225c09a800104a6027412386430d5a190401188db01d6002c2f8807302da23c424581f30b1222d204ec001006e229c1258441087a10ec04e8b0f09ce087c44b81731899000601088e70002217405883cf11b502c64638037114e05dc1258441087a058431f86350002217404c8897041a008447386430d5a010c478835908b2055c00b83148133110421d82250291000601088e7118e092c220843d006e229c0bb81610c861ab402188f1106e008c46d8001161d01c60cb8ad080030d641208001032611640b44043887a10ec0c2834f091900de12f88d704ae231c12e802111ce092c005843d087600dc4788185069e123435686ab0cb609ac16f821f116a2c3c42e8225112e061c0e1883d053e238a01bc25f11ae095c46380b10132031c471803707de237c021807b010201c201bc02111ce026406288e306960f6401b818d04be235c12b88c704c2097441b8441087e10f421d824d05ee2c3c18f885d112e08940a486330cfa0c8c46f82e11416024c441409984c2008447388370132110c58780a990ba02961e688ea8133098412e88370aa602a404c804311be0d54181409984c220dc4718085082a220a038c83d19d62132021c02111ce0d0401b8257118e002c41b84410876010c46d81bd0482225c587885d0bde08942ae40438042239c125800b19ee19641e7826b022e217201bc257118e20dc038817d030202a444b88b5037a236c011c02111ce0f2c475402181da008401188a704ae231c038818507ce096c4784023804220dc0bb817302f2008c463889711e216541f383eb04a60d6c15b402382ee05e44638c0111e1008601188830496110421e80a5114e05842fc80208037002c00d40238496110421e80a5114e05843218685087e008c1ec83eb11de237c12c88e28047092c220843d014a229c0b0863f0046217421f804310ea02642f18037007a31cc42640a5814a220c21788f4816f0f4447540b185be22d2057c18916f102ae1f588df001601bc1a180aa814b097c46b825705c2231a050c08511c501c641b8177030a05f445388f1112e097413081ce80df10fc21e83d907d6237c1a1832280a705d40bc88b506f623c2011c83700dd0086005862900371314471400b888210f4010800b1106036c07080d510ba231c435801b0496095c58788a70c72014a00dc00b1106035443580db10ba038446380e311ce034441b80a08017002c00d80a310d6034c087885c8037002c00d88c701ba035c42e85ed10d5006e43a801b10ba034c43580df11ce002c41b8023007e033a011c00b04e5))) (q (q (ReplayFast.packedGroup 6 0xbc3518c630e1a1c8c19e876d00920ac439e40278dd215f401786a318c61c34391876d092614d200ccc0b0e4500060288001187632fc16b4001807e1dec00087750032040c376804b06e600fc08780270c1204ac65f81130c2a30cc298849705dd00fe50e8a32804f2f5413981910226089a00cc019086634ac0cc83ff04f2000437682430ee9006621983fd17421bb4081843700a632fc307804b098e12fc5b2837315c6168c013803f04222f9c02387530ef21d1c20e8018804f0154298802680ab14c43a387c514d20df453340538bb601463ba800197420f0465f86ed15c212fc0008437143a32cc520827305ae15fc29887c514d1000602886ed097e0dcc081810b197e147c087811300a610bc00085b7092e0844256405383ea10c453685dc80a3040c0518cf90865010e65b8433194632ba01ec2ab021e00e610784ac801f0b241954007848a0cbc0038b35074a003c21940378a6209cc53f4035873e0e644c740278f8a29aa00cc395066601e200ac1a700860a3c604803904a200f40e884f30c42317c02880430352069c147821d002a016400c8b4f005e08545e88c090ab6158c56780530b96009c5cd823b0c161f0401a83290ade02fc53f40278ac6156c1f98035004e00dc2114053807a014401780f08083099c1d2806b0e9900f60218c09034e0a3c5678215005e2d3c029803d017e14c453f403d825e069c021828f042a087401e8c090352005402c8019169e00bc08d8563011e10bc02080550aae054418780b880ab0c1c12180f08083014c0c98ad1008100f602181a7051e085400a81a9043a016400c802f0072169418080ef08b600f42e385dc80a703d4138403d969e00540d38043051e085401c85a50352087402c8019060203bc22d855518120bec0e6802f159e014c0a98cb90862182c196803c80a7339c2368c4e8087044400a40418a62042201cc01502220a3201ac005007200aa00ac035034e2f6c00a85dd03de00aa01cc2e5150500de15185dd000900d60d38bdb03aa00542e98c1b051200d401b855b0b8a162c1478039008206545ea4041821a043c2268499007b01f42d0800505461c8a01dc31b005500e601b85d3006a0a242e28039032a34ac21a4039806e174c01a85c50a0900de2e98a1d0b9500d663e8bc6804f086c3be40258bb231ea011cc870a6500862c1840c803f168c09d401d853206ba00dc5d9086d00562d28508801b01043b7400b86f610c2002c01b00022a444e383cd1529000600589db0036271c06988f900020014502800d002a04b4314862b0c2e18445188cf301660f641dd8573040a09a464d8a650ca23004114817f153100560028a05001a002c4ed801b138e034c0b38a8f000a2814006800b13b6006c4e380d3067e0d345468a99025a18a430b8a3119e60f6400a4005952a2a5c54780f70016276c00d89c7012e034c1e8813115160d5c01a8171003a27ac00f8a8d067e04641cc83e3000a05bc578401f8036271c54b8a95151e00744f5805d080a049c1e98d3916563284030876903761c2a00eca95152e2a3c088895d0cba328c4c6401b951e2a5400589db003627ac04d8437152e101408d805712b9006e0878436802b092c00589db18022bdc041400b801610da006c085151d002e2188a95001603a45b089c707a233b4545400b952e2a3c1ec83eb151a002c54a811113d6040c2d3400b952a31044ae4009835a04e2000c8e30042220c042801d11ce003446d800110d6002c21f88ef0012217404b812d0c5218ac317867d0c2e18d434084cd19a2237c1ec80148013238c0108883001220f400688db003a239c1ab800110d603cc475823f0971002647180211106006c00688db00120074473811510ba00044358097010a002c26286290c5618bc30b86350d0233441ec802711be005617d89e51a720e541bc86310b0e00944788c5318020052004c01b109a007c42e800110d6025c0108883109a238c00688db003a239c1ab800b098a18a433e861719a20f6401188df00122792011c33f006d007e010888311c6002c08a883d11d6017c0df401b91c6000443588750136006c426803d003d006e0108883000221ac43a88e3010a003446d800b095e12d4011803b107a006c31188eb160e131467d83d90c5218f401388df13ca23bc1ca840508561c24080402791c60084441800b098a18a433e843f087a0cfc0584023800221ac04d8441087e178c00dc62b0042006c4414021801a236c00e88e706ae238c000886b0016110421f80f7004221d404d8023107a020401d85e30bbe17ec013884d011600d40b885ef067e34cc2f388de804f0004435809b003d008e011811b10b9008e00e88e711d6008443a8023000221ac00588ef080a28c462b861f109a199c03380fe804703dc00688db06ae08fa010c00d11b60004435802107b223bc1f188df144234e44f284f1022226f2010c00110d6003446d810f10ba025c4718441087e28c430c85e30042237c5108d3909e2044441e89bd007208644264021887e10f4032401d803a220c052885d000221ac010809b00e9008600e8883014a21740118021021e027c43a4023800221ac1ef88ee804300044358441087e098c2f18618803f01ec00688db000221ac0058441087e178c00f8619072a0e6c05e88df07b2279200fc441087e1a1a00ec0a911c6) (ReplayFast.packedGroup 6 0x9c1558cbf0e461d740ac8324801700bc0134007804e00bc11e8735050a002c39e801d057a144c5aa875d05e6009a000c00d0002001c007802f0b76106401983050de61cac3528ad307220b1c1eb858316461ce438c84b1070a1922007c02f07721cbc3a685830ad6142c01081c516421c2c01f873a800f0034000802f0b76001c00783b90e5e00f4381856b0bd2071422288b90e761c2c03b8764801f001c008800d005e16ec39882c707ae160c2b5871f15da07143b887e305da08c43a1400d805e0034009824500661bcc569800e8027003401785110ea5004601782c900722d0a007c487160900363b380410b2a168c5d083c107921bb45708449020612fc01a8043018a003c006801308be053c0084013936a183c14d400d899e0f042d18449042e165422b800d027a341464b400f899e004c00b83c708ae0322006c4c70782168c224804307d6151c26782170b76120422b813d05b2003c592815d08d200343a74043898e133c2ca83f507e60ff45cf86f50a95010665f8766807f13840a68740807b1d8c233872e80731c0c2f48032805f00bc152870c805f00e43b3802f007a16ec10180fb029a2c4c3a3403d807200bc01e881d029a12a460480fb16261ff201ec02f00160a1400a4039827e00ba01bc2d3003900b614c850d005a11cc37985370b5900ce20c8bf0805b068c166850d0b7d00a628a8365008600a4034401d943a2d2c00c4015943a2ef401380390ee200cc0058a1d0dd21d4400e8765002a1d6c2108027029a0ab43a285cd0e02057c3994015804e002c50e801d002a07ec0a682ad000a0a8c01c87650ad61d140d587208017163450e800b086a00b43ba801b0017163c2c68c15143a00fc2c5800b194600f4024827308620cdc0d9834903b1002e098801d006e011c2e48a1d0b1e162c2c6855b175a012c2f082730862002c0278c13066e01040d9834900a1013e0248b191925012e2fa81fd05cd012650e826d086100de0248ca30b1e287401e811104e614c44ad80371506262c32e8a7a809328742ad8bad023900960128734808f287421b8a1d0b9e044c5eb4025804a1c3201fc58d0eb9000e00180be8077000c078403580060f92019c1fb002900be14c873c8057140c0e9402580061de41528c270df61bcc3278ad3058a0b3c3b9877b143a2ef200ac01900061de42898025187628743ae874717761be45de8b57002a1dcc2c7873d0f0a082c39a4015804e2874015801503d61d4c616870c802b144c012874709c230ec3ae83bb0ad6287436b87350b2e0d7c5de87730942093c38687230552005421b402780061de200eca1d021a0e5a008c7530e1a1d1c027873c801b264c01a899107422a6a001c0030eea175401f801d16561d1c00e803f008e012461980050b6a15342db84bf09762cac017800d036e04cc3e08319190e155c23b84390066335c10081b1005600ec3ca80b5088e1e5a006c027003a00fc02385b7097e12ec595802f001a30dc025813100c6004418b83a909662b2c563837d1555014654189e9080a29fa025c01d009200fc21c804b19b20244282404b807e2cac017804b0245007601f8437008e00fc08f805106ce0072028c11f008e00fc21887c1036e1d1a006c0270092011c006401d803a1dd2013c0270ecd012e0798526804f00fc01384e90dca002e21b83a700161562013c77517be012c01f8026809700fc3518722809300fc3514047976200fe2ed80198eea00e43bc800380321dec017870d00061cf41b682350e8d000e01c8779007e2f7c3b3828b00721de45ef87670a3e0e2c3b682b1005e1c340f880190ef613fc2cc84f5194a1c8c02d8b6f05421adc39a877303f606740f6800303be12040b286e2807f00e43bc851f00321dec01f874709ea00bc652870d0e4607c407c82a10e7a0ac4522403f80721de400c877b09fe00bc386836d0e7a0e2c5ef876706c22ecc3ae803f0e0e1ad45998b5309020d1c0a2403f80721de400c877b005e1c341b6873d17be1d9c1b084ff17661d7428f838b0eda07c41bc85bd0e6a16540fd830b07e2294201cc51f003a00645a8401d803a1c8c351877900720aac68380050ece0a94386814d181234043a3403980321dec27f801d0e461a8c3bc873d0a420a6438680318566001200ec01d00620ac4017800505421c32018c01d0032009e3bd80310e7a2ec43b68b63005e1c3200ec0270ef2135400c877b003a1d9c39e8207053a15b401882fd1772329c3ae401d8ef21cf405386f315d22b4c00c877b093e1cd414e856d09aa2e443ae8031003a2d1425982450ee5009e3bc851f05460014156811c8033012c3b3859b143a2ef43b9843d0032011c3a983bf038209d439a812b004e1de401c80510e7a15ac15f401980961d9c50e836300a610d40168b55077a132401f877909aa15ac20c80190b5203ec64e403f943a012c3b38363177a1dcc27e803e80330ef45de8773087a166c26a856b083216a437d86f9080e012439e87350bc20062029c04b0ece0d8c50e8bbd0ee613f4095803f0ef2135401c805103ce1cf2028c51f0b9e126c08e82bd0e6a302433687228073044c0878005054a0a64151870d0e7a1c8c1448038809728745de8773072e2ea41f48373020e00b43ae8753067210d418e8ab7157a327c1ef89de80930b44026873c808f1d4c56e875c807f)) (q (ReplayFast.packedGroup 4 0x1cdc17e80010e59004e13e8036800b000c3868013000a000c38680270e6e000439684090e5e006420e8bcd0e51006601680268027009c0178a1d006100160138009005e0714001870d056602b400240098ad6009a001c007143a009c0048003002500260038a1d0011005628f80148017147c005400f801e1dd2001c0030ee9005e11e87748027006c3ba401196ae1dd2003c0070031003650e86e8801700ec00240078016009a001c00708060044006802f000a047c009838f0005004e2638c7b000500360068011000e004c25f84c7171631ec3a98acb084a10843a58c3b0fd9004e006802f000a047c1c78746801b00441bc800d086203dc299811f036e04c424a8022802304ac00381e9005e00443a3841b17fe1bf42f582f1057a00740054011805e0014049812f023e0e3c1c980710ab1002e005877b005e1d7420487670022079438185e91776309c3a38bcd0e1900463ae84090ece0d9465b80450051003e50e86d7005e00141568024801b00bc002400b80021dea003c51f004e1d9c003874709d600ac5d087bb06d2007c3bd800b0eba31244f2875303ca109c38387050e061b1c34d85e917321db4248877308c611ac0f0831d02f20d3c1fc8999091e2ad2003c767000e002c002877b004e13841b58753001a08cc39e400d8a16) (q (ReplayFast.packedGroup 2 0x540074001800e28740018767000e00042c78011004e13540f3800d0ea5000e0138003000a31843798ae90da9000e00180058002005c003400380061c340048005004e2f3420e8716801301340134005804e00bc001870d0566002a000c27d05a600740008027001200bc0e2877a8003001401387130026) (ReplayFast.packedGroup 0 0x439e8027000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17744 : (runProg 6 (evenMask 217) (s17744,get4 s17744 0) p17744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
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
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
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
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h32 h60 h64 h78 h79 h87 h96 h104 h106 h110 h111 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4109 u15 15) u60 60) u79 79) u124 124)
  have u66 := (R (R (R (R Z4110 u15 15) u60 60) u79 79) u124 124)
  have u3 := (R (R (R (R Z4111 u15 15) u60 60) u79 79) u124 124)
  have u67 := (R (R (R (R Z4112 u15 15) u60 60) u79 79) u124 124)
  have u42 := (R (R (R (R (R Z5018 u15 15) u60 60) u79 79) u106 106) u124 124)
  have good : Claims4 f s17744 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5722 u60 60) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1234 u96 96),(R Z7447 u104 104),(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R (R Z2292 u106 106) u124 124),Z3376⟩,⟨⟨(R u4 Z347 4),Z6306,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1470,(R Z7730 u111 111),Z1470,Z1470⟩,Z2666,Z3647⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z6606 u104 104),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,(R u65 Z1698 65),(R u53 Z2809 53),Z3881⟩,⟨⟨(R u4 Z987 4),Z6972,(R u4 Z987 4),(R u4 Z987 4)⟩,Z1939,(R u57 Z3011 57),Z5077⟩⟩,⟨⟨⟨(R u4 Z155 4),Z5856,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1299,Z7568,Z1299,Z1299⟩,Z2412,Z3441⟩,⟨⟨(R u65 Z421 65),Z6394,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1511 32),(R Z7797 u104 104),(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R Z2717 u124 124),Z3729⟩,⟨⟨(R u78 Z695 78),Z6682,(R u78 Z695 78),(R u78 Z695 78)⟩,(R Z1788 u3 3),Z2865,(R (R Z4948 u15 15) u79 79)⟩,⟨⟨(R u53 Z1032 53),(R (R Z7026 u64 64) u104 104),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z1995,(R u121 (R u117 Z3142 117) 121),(R (R Z5191 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5998,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1336,(R Z7646 u104 104),Z1336,Z1336⟩,(R u57 (R u53 Z2525 53) 57),Z3505⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z6486,(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R u32 (R u23 Z1555 23) 32),(R Z7835 u104 104),(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,(R u117 Z2741 117),Z3782⟩,⟨⟨Z879,Z6743,Z879,Z879⟩,(R u4 Z1827 4),(R u57 Z2920 57),(R (R Z4994 u15 15) u79 79)⟩,⟨⟨Z1113,Z7126,Z1113,Z1113⟩,(R u121 Z2121 121),(R Z3234 u64 64),(R (R Z5416 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u78 Z274 78),(R Z6146 u104 104),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1387,(R Z7691 u104 104),Z1387,Z1387⟩,Z2611,Z3593⟩,⟨⟨(R u4 Z563 4),Z6542,(R u4 Z563 4),(R u4 Z563 4)⟩,(R u32 Z1612 32),(R u53 Z2761 53),Z3830⟩,⟨⟨(R Z941 u3 3),(R Z6863 u104 104),(R Z941 u3 3),(R Z941 u3 3)⟩,(R u53 Z1879 53),(R u121 Z2943 121),(R (R Z5028 u15 15) u79 79)⟩,⟨⟨(R u23 Z1136 23),(R (R Z7280 u104 104) u111 111),(R u23 Z1136 23),(R u23 Z1136 23)⟩,Z2198,Z3318,Z5576⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5744 u60 60) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 Z1244 57),(R (R Z7478 u64 64) u104 104),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2316,Z3385⟩,⟨⟨(R u68 Z361 68),Z6318,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1495,(R Z7742 u104 104),Z1495,Z1495⟩,Z2679,Z3675⟩,⟨⟨(R u78 Z633 78),Z6622,(R u78 Z633 78),(R u78 Z633 78)⟩,Z1712,(R u53 (R u23 Z2819 23) 53),Z3886⟩,⟨⟨(R u68 Z1002 68),(R Z6989 u111 111),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R (R Z1971 u104 104) u110 110),(R u57 Z3015 57),Z5114⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5862,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1310,Z7595,Z1310,Z1310⟩,(R (R Z2423 u15 15) u48 48),Z3469⟩,⟨⟨(R u65 Z428 65),Z6414,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1531,(R (R Z7814 u64 64) u110 110),Z1531,Z1531⟩,(R u53 Z2723 53),Z3738⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z6698 u64 64) u110 110),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,Z1802,Z2903,(R (R Z4954 u15 15) u79 79)⟩,⟨⟨(R u117 Z1067 117),(R (R Z7035 u64 64) u111 111),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R (R Z2027 u104 104) u111 111),(R Z3179 u64 64),Z5339⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6022,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1340,Z7650,Z1340,Z1340⟩,(R u121 (R u117 Z2551 117) 121),Z3531⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z6494,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R u32 (R u23 Z1562 23) 32),(R (R Z7842 u64 64) u104 104),(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,(R u117 Z2745 117),Z3793⟩,⟨⟨(R Z888 u2 2),Z6781,(R Z888 u2 2),(R Z888 u2 2)⟩,(R u4 Z1834 4),(R u57 Z2927 57),(R (R Z5000 u15 15) u79 79)⟩,⟨⟨Z1118,(R Z7155 u111 111),Z1118,Z1118⟩,(R u121 Z2128 121),Z3255,(R (R Z5461 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z328 u67 67) u79 79) u87 87),(R Z6166 u64 64),(R (R (R Z328 u67 67) u79 79) u87 87),(R (R (R Z328 u67 67) u79 79) u87 87)⟩,⟨Z1396,(R Z7699 u104 104),Z1396,Z1396⟩,Z2635,Z3614⟩,⟨⟨(R u68 Z577 68),Z6550,(R u68 Z577 68),(R u68 Z577 68)⟩,(R u32 Z1620 32),(R u117 Z2781 117),Z3841⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R (R Z6871 u104 104) u111 111),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,(R u117 Z1905 117),(R u57 Z2951 57),(R (R Z5034 u15 15) u79 79)⟩,⟨⟨Z1182,(R Z7352 u64 64),Z1182,Z1182⟩,Z2223,Z3331,Z5586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5752,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1270 121),(R Z7516 u104 104),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2344 u110 110) u111 111),Z3413⟩,⟨⟨(R u68 Z372 68),Z6342,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1499,(R Z7762 u64 64),Z1499,Z1499⟩,Z2693,Z3691⟩,⟨⟨(R u78 Z680 78),(R Z6642 u111 111),(R u78 Z680 78),(R u78 Z680 78)⟩,(R (R Z1760 u66 66) u106 106),(R u117 Z2833 117),(R (R Z4920 u15 15) u79 79)⟩,⟨⟨(R u68 Z1010 68),(R Z7003 u104 104),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R Z1975 u110 110),(R u121 Z3039 121),(R (R Z5162 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5869 u60 60) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1322,Z7633,Z1322,Z1322⟩,(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),Z3475⟩,⟨⟨(R u42 Z450 42),(R Z6446 u64 64),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u78 Z1536 78),(R (R Z7819 u104 104) u110 110),(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u53 Z2728 53),Z3754⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z6718,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,(R Z1813 u67 67),(R Z2909 u104 104),(R (R Z4961 u15 15) u79 79)⟩,⟨⟨Z1087,(R Z7089 u104 104),Z1087,Z1087⟩,(R Z2052 u48 48),Z3183,Z5371⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),Z6070,(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1368,(R Z7663 u110 110),Z1368,Z1368⟩,Z2582,Z3563⟩,⟨⟨Z546,(R Z6518 u110 110),Z546,Z546⟩,Z1592,(R u117 Z2752 117),Z3801⟩,⟨⟨Z903,Z6819,Z903,Z903⟩,(R u68 Z1848 68),(R u121 Z2932 121),(R (R Z5008 u15 15) u79 79)⟩,⟨⟨Z1124,(R (R Z7162 u64 64) u104 104),Z1124,Z1124⟩,(R u42 Z2154 42),(R Z3261 u111 111),Z5498⟩⟩,⟨⟨⟨(R (R (R Z333 u67 67) u79 79) u87 87),Z6226,(R (R (R Z333 u67 67) u79 79) u87 87),(R (R (R Z333 u67 67) u79 79) u87 87)⟩,⟨(R Z1441 u96 96),(R Z7712 u104 104),(R Z1441 u96 96),(R Z1441 u96 96)⟩,Z2647,Z3629⟩,⟨⟨(R u68 Z586 68),Z6561,(R u68 Z586 68),(R u68 Z586 68)⟩,(R (R u32 Z1630 32) u64 64),(R u117 Z2785 117),Z3868⟩,⟨⟨Z970,Z6876,Z970,Z970⟩,(R u117 Z1913 117),(R u57 Z2955 57),(R (R Z5047 u15 15) u79 79)⟩,⟨⟨(R u32 Z1197 32),Z7424,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R Z2236 u111 111),Z3352,Z5694⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z5829 u60 60) u124 124),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u121 Z1277 121),Z7550,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u42 Z2354 42),Z3424⟩,⟨⟨(R u1 Z392 1),Z6362,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1504 32),(R Z7768 u64 64),(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R Z2713 u124 124),Z3713⟩,⟨⟨(R u78 Z686 78),(R (R Z6662 u104 104) u111 111),(R u78 Z686 78),(R u78 Z686 78)⟩,(R (R Z1764 u66 66) u106 106),(R u117 Z2844 117),(R (R Z4941 u15 15) u79 79)⟩,⟨⟨(R u68 Z1016 68),(R Z7021 u64 64),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z1982,(R u57 (R u53 Z3116 53) 57),(R (R Z5184 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5923,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1329,(R Z7642 u64 64),Z1329,Z1329⟩,(R u112 (R (R Z2506 u104 104) u110 110) 112),Z3495⟩,⟨⟨Z493,Z6456,Z493,Z493⟩,⟨(R u78 Z1546 78),(R (R Z7827 u110 110) u111 111),(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R u53 Z2736 53),Z3775⟩,⟨⟨(R u65 Z840 65),Z6729,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1817 u67 67),(R u57 Z2916 57),(R (R Z4968 u15 15) u79 79)⟩,⟨⟨Z1098,Z7120,Z1098,Z1098⟩,Z2083,(R Z3209 u110 110),Z5407⟩⟩,⟨⟨⟨(R u78 Z262 78),(R Z6098 u64 64),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1376,(R Z7681 u64 64),Z1376,Z1376⟩,Z2602,Z3585⟩,⟨⟨(R u4 Z555 4),Z6534,(R u4 Z555 4),(R u4 Z555 4)⟩,(R (R (R Z1603 u79 79) u87 87) u96 96),(R u53 Z2757 53),Z3823⟩,⟨⟨(R Z915 u66 66),(R Z6835 u110 110),(R Z915 u66 66),(R Z915 u66 66)⟩,(R u68 Z1860 68),(R u121 Z2937 121),(R (R Z5021 u15 15) u79 79)⟩,⟨⟨Z1128,(R Z7247 u64 64),Z1128,Z1128⟩,Z2189,(R u112 Z3298 112),Z5524⟩⟩,⟨⟨⟨(R u4 Z340 4),Z6266,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z7720 u104 104) u111 111),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,Z2661,Z3639⟩,⟨⟨(R u68 Z592 68),(R Z6567 u64 64),(R u68 Z592 68),(R u68 Z592 68)⟩,Z1680,(R u117 Z2789 117),Z3876⟩,⟨⟨(R u4 Z980 4),(R Z6895 u104 104),(R u4 Z980 4),(R u4 Z980 4)⟩,Z1924,(R u121 Z2981 121),(R (R (R (R Z5054 u15 15) u60 60) u79 79) u124 124)⟩,⟨⟨(R (R Z1229 u87 87) u96 96),(R Z7438 u104 104),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,(R u42 Z2246 42),Z3359,(R (R Z5702 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5729 u60 60) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1235,Z7451,Z1235,Z1235⟩,Z2295,Z3380⟩,⟨⟨(R u4 Z351 4),Z6309,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1471,(R (R Z7731 u64 64) u111 111),Z1471,Z1471⟩,Z2667,Z3649⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z6610,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,(R u65 Z1700 65),(R u53 (R u23 Z2810 23) 53),Z3882⟩,⟨⟨(R u4 Z989 4),(R Z6981 u64 64),(R u4 Z989 4),(R u4 Z989 4)⟩,Z1942,(R u57 Z3012 57),Z5087⟩⟩,⟨⟨⟨(R u4 Z156 4),Z5859,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1300,Z7569,Z1300,Z1300⟩,Z2413,Z3443⟩,⟨⟨(R u65 Z422 65),(R Z6398 u64 64),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1513 32),Z7801,(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R Z2718 u124 124),Z3732⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z6686 u64 64),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,(R Z1789 u3 3),Z2878,(R (R (R (R Z4949 u15 15) u60 60) u79 79) u124 124)⟩,⟨⟨(R u53 (R u23 Z1038 23) 53),(R Z7028 u111 111),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,(R (R Z2024 u104 104) u111 111),(R u121 (R u117 Z3148 117) 121),Z5192⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z6006 u104 104),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1337,Z7647,Z1337,Z1337⟩,(R u121 (R u117 Z2538 117) 121),Z3506⟩,⟨⟨Z522,(R Z6490 u64 64),Z522,Z522⟩,⟨(R u32 Z1557 32),(R (R (R Z7837 u104 104) u110 110) u111 111),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u117 Z2742 117),Z3783⟩,⟨⟨Z882,(R Z6745 u111 111),Z882,Z882⟩,(R u4 Z1828 4),(R u57 Z2921 57),(R (R Z4997 u15 15) u79 79)⟩,⟨⟨Z1114,(R Z7131 u104 104),Z1114,Z1114⟩,(R u121 Z2123 121),(R Z3235 u64 64),Z5417⟩⟩,⟨⟨⟨(R Z277 u66 66),Z6150,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1389,Z7695,Z1389,Z1389⟩,Z2613,Z3594⟩,⟨⟨(R u4 Z564 4),(R Z6545 u104 104),(R u4 Z564 4),(R u4 Z564 4)⟩,(R u32 Z1614 32),(R u53 Z2762 53),Z3833⟩,⟨⟨Z952,Z6864,Z952,Z952⟩,(R u53 Z1885 53),(R u121 Z2944 121),(R (R Z5031 u15 15) u79 79)⟩,⟨⟨(R u23 Z1146 23),(R (R Z7282 u64 64) u104 104),(R u23 Z1146 23),(R u23 Z1146 23)⟩,Z2207,Z3319,(R (R Z5578 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z5745,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R u57 Z1248 57),(R Z7488 u64 64),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2320,Z3386⟩,⟨⟨(R u68 Z365 68),Z6322,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1496,(R Z7747 u64 64),Z1496,Z1496⟩,Z2689,Z3677⟩,⟨⟨(R u78 Z634 78),(R Z6626 u64 64),(R u78 Z634 78),(R u78 Z634 78)⟩,(R u42 Z1729 42),(R u53 Z2820 53),(R (R Z4913 u15 15) u79 79)⟩,⟨⟨(R u68 Z1004 68),(R Z6991 u64 64),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R (R Z1972 u104 104) u110 110),(R u121 Z3036 121),Z5137⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5866 u60 60) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1313,(R Z7596 u64 64),Z1313,Z1313⟩,(R (R Z2425 u15 15) u48 48),Z3470⟩,⟨⟨(R u65 Z430 65),Z6418,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u78 Z1532 78),(R (R Z7816 u64 64) u111 111),(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u53 Z2724 53),Z3743⟩,⟨⟨Z758,(R Z6702 u111 111),Z758,Z758⟩,Z1803,(R Z2906 u104 104),(R (R Z4955 u15 15) u79 79)⟩,⟨⟨(R u117 Z1069 117),Z7070,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R (R Z2028 u104 104) u111 111),(R Z3180 u64 64),(R (R Z5360 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z6030,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1341,(R Z7651 u64 64),Z1341,Z1341⟩,Z2560,Z3534⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z6498,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1566,(R (R (R Z7850 u64 64) u110 110) u111 111),Z1566,Z1566⟩,(R u117 Z2747 117),Z3797⟩,⟨⟨Z891,(R Z6787 u104 104),Z891,Z891⟩,(R u4 Z1836 4),(R u57 Z2929 57),(R (R Z5001 u15 15) u79 79)⟩,⟨⟨Z1119,(R Z7158 u104 104),Z1119,Z1119⟩,(R u42 Z2147 42),(R Z3258 u111 111),(R (R Z5485 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),Z6193,(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,⟨(R Z1418 u60 60),(R Z7701 u110 110),(R Z1418 u60 60),(R Z1418 u60 60)⟩,Z2639,Z3615⟩,⟨⟨(R u68 Z580 68),(R Z6553 u110 110),(R u68 Z580 68),(R u68 Z580 68)⟩,(R u32 Z1623 32),(R u117 Z2782 117),Z3854⟩,⟨⟨(R Z967 u67 67),(R Z6872 u104 104),(R Z967 u67 67),(R Z967 u67 67)⟩,(R u117 Z1907 117),(R u57 (R u42 Z2952 42) 57),(R (R Z5035 u15 15) u79 79)⟩,⟨⟨(R u32 (R u23 Z1184 23) 32),(R Z7361 u64 64),(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,Z2224,Z3339,(R (R Z5660 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5808 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1271 121),(R Z7525 u104 104),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2345 u110 110) u111 111),Z3417⟩,⟨⟨(R u68 Z377 68),(R Z6346 u64 64),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1500,(R (R Z7763 u110 110) u111 111),Z1500,Z1500⟩,Z2696,Z3692⟩,⟨⟨(R u78 Z681 78),Z6646,(R u78 Z681 78),(R u78 Z681 78)⟩,(R Z1761 u66 66),(R u117 Z2834 117),(R (R Z4937 u15 15) u79 79)⟩,⟨⟨(R u68 Z1012 68),(R Z7006 u111 111),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R (R Z1976 u104 104) u110 110),(R u121 Z3040 121),(R (R Z5169 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5871,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1325,Z7634,Z1325,Z1325⟩,(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),Z3488⟩,⟨⟨(R (R Z461 u2 2) u14 14),Z6450,(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨(R u78 Z1543 78),(R Z7821 u104 104),(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R u53 Z2729 53),Z3756⟩,⟨⟨Z811,Z6724,Z811,Z811⟩,(R Z1814 u67 67),(R Z2910 u104 104),(R (R Z4962 u15 15) u79 79)⟩,⟨⟨Z1088,Z7093,Z1088,Z1088⟩,Z2053,(R Z3205 u110 110),Z5372⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),(R Z6078 u104 104),(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨Z1370,(R Z7666 u64 64),Z1370,Z1370⟩,Z2585,Z3566⟩,⟨⟨(R u4 Z548 4),Z6526,(R u4 Z548 4),(R u4 Z548 4)⟩,(R (R (R Z1600 u79 79) u87 87) u96 96),(R u53 Z2754 53),Z3803⟩,⟨⟨(R Z911 u66 66),(R Z6823 u104 104),(R Z911 u66 66),(R Z911 u66 66)⟩,(R u68 Z1853 68),(R u121 Z2933 121),(R (R (R (R Z5009 u15 15) u60 60) u79 79) u124 124)⟩,⟨⟨Z1125,(R Z7172 u64 64),Z1125,Z1125⟩,(R u42 Z2155 42),(R Z3263 u111 111),(R (R Z5500 u60 60) u124 124)⟩⟩,⟨⟨⟨Z334,Z6234,Z334,Z334⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z7715 u111 111),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,Z2648,Z3632⟩,⟨⟨(R u68 Z587 68),Z6562,(R u68 Z587 68),(R u68 Z587 68)⟩,(R (R u32 Z1631 32) u64 64),(R u117 Z2786 117),Z3873⟩,⟨⟨(R u4 Z973 4),(R (R Z6878 u110 110) u111 111),(R u4 Z973 4),(R u4 Z973 4)⟩,(R u117 Z1914 117),(R u57 (R u42 Z2956 42) 57),(R (R (R (R Z5048 u15 15) u60 60) u79 79) u124 124)⟩,⟨⟨Z1198,(R Z7428 u104 104),Z1198,Z1198⟩,(R Z2238 u111 111),Z3353,(R (R Z5695 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),(R (R Z5832 u60 60) u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u121 Z1279 121),(R Z7555 u104 104),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2356,Z3425⟩,⟨⟨(R u1 Z398 1),Z6370,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1505,(R Z7776 u104 104),Z1505,Z1505⟩,(R Z2714 u124 124),Z3719⟩,⟨⟨(R u78 Z689 78),(R Z6666 u104 104),(R u78 Z689 78),(R u78 Z689 78)⟩,Z1765,(R u117 Z2846 117),(R (R Z4943 u15 15) u79 79)⟩,⟨⟨Z1023,(R Z7022 u104 104),Z1023,Z1023⟩,Z1984,(R u57 (R u53 Z3122 53) 57),Z5186⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5970,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1330,Z7643,Z1330,Z1330⟩,(R u57 (R u53 Z2512 53) 57),Z3496⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z6458,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R Z1548 u96 96),(R (R Z7829 u64 64) u110 110),(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R u117 Z2737 117),Z3776⟩,⟨⟨(R u65 Z845 65),Z6735,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1818,(R u57 Z2917 57),(R (R Z4971 u15 15) u79 79)⟩,⟨⟨Z1100,(R Z7122 u104 104),Z1100,Z1100⟩,(R u57 (R u42 Z2086 42) 57),Z3211,(R (R Z5409 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u78 Z263 78),Z6106,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1377,(R (R Z7684 u64 64) u110 110),Z1377,Z1377⟩,Z2606,Z3587⟩,⟨⟨(R u4 Z557 4),Z6537,(R u4 Z557 4),(R u4 Z557 4)⟩,(R (R (R Z1604 u79 79) u87 87) u96 96),(R u53 Z2758 53),Z3826⟩,⟨⟨(R Z916 u66 66),(R Z6838 u64 64),(R Z916 u66 66),(R Z916 u66 66)⟩,(R u68 Z1864 68),(R u121 Z2938 121),(R (R Z5025 u15 15) u79 79)⟩,⟨⟨(R u23 Z1130 23),(R Z7256 u64 64),(R u23 Z1130 23),(R u23 Z1130 23)⟩,Z2194,(R u112 Z3304 112),Z5534⟩⟩,⟨⟨⟨(R u4 Z341 4),Z6274,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z7722 u64 64) u104 104),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,Z2662,Z3641⟩,⟨⟨Z599,Z6570,Z599,Z599⟩,(R u65 Z1689 65),Z2806,Z3877⟩,⟨⟨(R u4 Z982 4),(R Z6898 u111 111),(R u4 Z982 4),(R u4 Z982 4)⟩,Z1928,(R (R Z2998 u106 106) u124 124),(R (R (R (R Z5055 u15 15) u60 60) u79 79) u124 124)⟩,⟨⟨(R (R Z1230 u87 87) u96 96),(R Z7440 u110 110),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,(R (R Z2267 u48 48) u60 60),Z3372,(R (R Z5705 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5740 u60 60) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u57 Z1239 57),(R Z7452 u64 64),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2299,Z3382⟩,⟨⟨(R u4 Z352 4),Z6310,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1473,(R Z7732 u64 64),Z1473,Z1473⟩,Z2673,Z3651⟩,⟨⟨(R u78 Z631 78),(R Z6614 u110 110),(R u78 Z631 78),(R u78 Z631 78)⟩,(R u65 Z1703 65),(R u53 Z2817 53),Z3883⟩,⟨⟨(R u4 Z990 4),Z6985,(R u4 Z990 4),(R u4 Z990 4)⟩,Z1945,(R u57 Z3013 57),(R (R Z5099 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5860 u60 60) u124 124),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1302,Z7576,Z1302,Z1302⟩,Z2415,Z3445⟩,⟨⟨(R u65 Z424 65),Z6406,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1515 32),(R Z7806 u104 104),(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u53 Z2721 53),Z3733⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z6690 u110 110) u111 111),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,(R Z1790 u3 3),(R Z2881 u64 64),(R (R Z4950 u15 15) u79 79)⟩,⟨⟨(R u53 Z1041 53),(R (R Z7031 u110 110) u111 111),(R u53 Z1041 53),(R u53 Z1041 53)⟩,(R (R Z2025 u104 104) u111 111),(R u121 (R u117 Z3149 117) 121),(R (R Z5324 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6010,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1338,(R Z7648 u110 110),Z1338,Z1338⟩,(R u121 (R u117 Z2544 117) 121),Z3527⟩,⟨⟨Z529,(R Z6492 u64 64),Z529,Z529⟩,⟨(R u32 (R u23 Z1558 23) 32),(R (R (R Z7839 u64 64) u104 104) u110 110),(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,(R u117 Z2743 117),Z3787⟩,⟨⟨(R Z885 u2 2),Z6746,(R Z885 u2 2),(R Z885 u2 2)⟩,(R u4 Z1831 4),(R u57 Z2922 57),(R (R Z4998 u15 15) u79 79)⟩,⟨⟨Z1115,Z7135,Z1115,Z1115⟩,(R u121 Z2125 121),Z3244,Z5430⟩⟩,⟨⟨⟨Z281,(R Z6154 u110 110),Z281,Z281⟩,⟨Z1391,(R Z7696 u64 64),Z1391,Z1391⟩,Z2623,Z3596⟩,⟨⟨(R u4 Z566 4),(R Z6546 u104 104),(R u4 Z566 4),(R u4 Z566 4)⟩,(R u32 Z1617 32),(R u53 Z2763 53),Z3835⟩,⟨⟨Z958,(R Z6869 u104 104),Z958,Z958⟩,(R u117 Z1900 117),(R u121 Z2945 121),(R (R Z5032 u15 15) u79 79)⟩,⟨⟨(R u23 Z1151 23),Z7333,(R u23 Z1151 23),(R u23 Z1151 23)⟩,Z2210,Z3321,(R (R Z5584 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5749,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1265 121),Z7502,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2321,Z3390⟩,⟨⟨(R u68 Z366 68),(R Z6326 u104 104),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1497,(R Z7753 u64 64),Z1497,Z1497⟩,(R Z2690 u60 60),Z3689⟩,⟨⟨(R u78 Z635 78),(R Z6630 u104 104),(R u78 Z635 78),(R u78 Z635 78)⟩,(R Z1735 u2 2),(R u53 (R u23 Z2821 23) 53),(R (R (R (R Z4918 u15 15) u60 60) u79 79) u124 124)⟩,⟨⟨(R u68 Z1006 68),(R Z7000 u64 64),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R Z1973 u104 104),(R u121 Z3037 121),Z5142⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5867 u60 60) u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1316,(R Z7624 u111 111),Z1316,Z1316⟩,(R (R Z2426 u15 15) u48 48),Z3471⟩,⟨⟨(R u65 Z431 65),(R Z6426 u104 104),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u78 Z1534 78),(R Z7817 u64 64),(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u53 Z2725 53),Z3750⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z6710 u64 64),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,Z1805,Z2907,(R (R Z4957 u15 15) u79 79)⟩,⟨⟨Z1076,(R Z7076 u104 104),Z1076,Z1076⟩,Z2033,(R Z3181 u64 64),Z5368⟩⟩,⟨⟨⟨Z225,Z6061,Z225,Z225⟩,⟨Z1349,(R Z7656 u110 110),Z1349,Z1349⟩,Z2576,Z3538⟩,⟨⟨(R Z543 u67 67),Z6502,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u23 Z1568 23),(R (R Z7851 u64 64) u110 110),(R u23 Z1568 23),(R u23 Z1568 23)⟩,(R u117 Z2748 117),Z3799⟩,⟨⟨Z895,(R Z6805 u64 64),Z895,Z895⟩,(R u4 Z1837 4),(R u121 Z2930 121),(R (R Z5004 u15 15) u79 79)⟩,⟨⟨Z1121,(R (R Z7160 u104 104) u111 111),Z1121,Z1121⟩,(R u42 Z2149 42),Z3259,Z5495⟩⟩,⟨⟨⟨(R (R Z330 u67 67) u87 87),Z6202,(R (R Z330 u67 67) u87 87),(R (R Z330 u67 67) u87 87)⟩,⟨Z1422,Z7707,Z1422,Z1422⟩,Z2645,Z3619⟩,⟨⟨(R u68 Z581 68),(R Z6554 u110 110),(R u68 Z581 68),(R u68 Z581 68)⟩,(R (R u32 Z1628 32) u64 64),(R u117 Z2783 117),Z3861⟩,⟨⟨(R (R Z968 u67 67) u87 87),(R (R Z6873 u64 64) u104 104),(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,(R u117 Z1909 117),(R u57 Z2953 57),(R (R (R (R Z5044 u15 15) u60 60) u79 79) u124 124)⟩,⟨⟨(R u23 Z1186 23),Z7409,(R u23 Z1186 23),(R u23 Z1186 23)⟩,Z2225,Z3341,(R (R Z5677 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5811 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1274 121),(R Z7530 u64 64),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2346 u110 110),Z3418⟩,⟨⟨Z387,Z6358,Z387,Z387⟩,⟨(R u32 Z1501 32),(R (R Z7765 u64 64) u110 110),(R u32 Z1501 32),(R u32 Z1501 32)⟩,Z2704,Z3696⟩,⟨⟨(R u78 Z683 78),(R Z6654 u104 104),(R u78 Z683 78),(R u78 Z683 78)⟩,(R (R Z1762 u66 66) u106 106),(R u117 Z2835 117),(R (R Z4938 u15 15) u79 79)⟩,⟨⟨(R u68 Z1013 68),Z7017,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z1977,(R u121 Z3041 121),(R (R Z5180 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R Z5872 u60 60) u124 124),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1326,(R Z7639 u110 110),Z1326,Z1326⟩,(R u112 (R (R Z2503 u110 110) u111 111) 112),Z3489⟩,⟨⟨(R u78 Z472 78),Z6453,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1544,(R (R Z7822 u64 64) u104 104),Z1544,Z1544⟩,(R u53 Z2732 53),Z3757⟩,⟨⟨(R u1 Z814 1),Z6726,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1815 u67 67),(R Z2911 u104 104),(R (R (R (R Z4963 u15 15) u60 60) u79 79) u124 124)⟩,⟨⟨Z1090,Z7108,Z1090,Z1090⟩,(R Z2055 u48 48),(R Z3207 u110 110),(R (R Z5394 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z251 u2 2),Z6082,(R Z251 u2 2),(R Z251 u2 2)⟩,⟨Z1373,(R Z7672 u64 64),Z1373,Z1373⟩,Z2600,Z3570⟩,⟨⟨(R u4 Z551 4),(R Z6530 u64 64),(R u4 Z551 4),(R u4 Z551 4)⟩,(R (R Z1601 u87 87) u96 96),(R u53 Z2755 53),Z3806⟩,⟨⟨(R Z913 u66 66),(R Z6828 u64 64),(R Z913 u66 66),(R Z913 u66 66)⟩,(R u68 Z1854 68),(R u121 Z2934 121),(R (R Z5010 u15 15) u79 79)⟩,⟨⟨Z1126,Z7228,Z1126,Z1126⟩,(R u42 Z2157 42),Z3292,Z5504⟩⟩,⟨⟨⟨(R u4 Z335 4),Z6253,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z7717 u64 64),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,Z2649,Z3633⟩,⟨⟨(R u68 Z589 68),(R Z6565 u64 64),(R u68 Z589 68),(R u68 Z589 68)⟩,Z1659,(R u117 Z2787 117),Z3874⟩,⟨⟨(R u4 Z976 4),(R Z6879 u110 110),(R u4 Z976 4),(R u4 Z976 4)⟩,(R u117 Z1917 117),(R u121 Z2977 121),(R (R (R (R Z5051 u15 15) u60 60) u79 79) u124 124)⟩,⟨⟨Z1221,(R Z7430 u110 110),Z1221,Z1221⟩,(R Z2241 u111 111),Z3355,Z5698⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R (R Z5836 u60 60) u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u121 Z1280 121),(R (R Z7563 u64 64) u110 110),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u42 Z2365 42),Z3427⟩,⟨⟨(R u65 Z415 65),(R Z6378 u104 104),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1507,(R Z7779 u111 111),Z1507,Z1507⟩,Z2715,Z3725⟩,⟨⟨(R u78 Z690 78),(R (R Z6670 u64 64) u104 104),(R u78 Z690 78),(R u78 Z690 78)⟩,Z1782,(R Z2857 u87 87),(R (R Z4944 u15 15) u79 79)⟩,⟨⟨(R u53 (R u23 Z1027 23) 53),(R (R Z7023 u104 104) u110 110),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,Z1985,(R u57 (R u53 Z3123 53) 57),Z5189⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5989,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1334,Z7644,Z1334,Z1334⟩,(R u57 (R u53 Z2518 53) 57),Z3498⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z6462,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1553,(R (R Z7831 u64 64) u111 111),Z1553,Z1553⟩,(R u117 Z2738 117),Z3778⟩,⟨⟨Z859,Z6737,Z859,Z859⟩,(R u4 Z1822 4),(R u57 Z2918 57),(R (R (R (R Z4976 u15 15) u60 60) u79 79) u124 124)⟩,⟨⟨Z1103,Z7123,Z1103,Z1103⟩,(R u57 (R u42 Z2089 42) 57),(R Z3232 u64 64),Z5411⟩⟩,⟨⟨⟨(R u78 Z268 78),Z6129,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1381,(R (R Z7686 u64 64) u111 111),Z1381,Z1381⟩,Z2607,Z3589⟩,⟨⟨(R u4 Z560 4),Z6538,(R u4 Z560 4),(R u4 Z560 4)⟩,(R u32 Z1609 32),(R u53 Z2759 53),Z3827⟩,⟨⟨Z917,(R Z6847 u64 64),Z917,Z917⟩,Z1871,(R u121 Z2941 121),(R (R (R (R Z5026 u15 15) u60 60) u79 79) u124 124)⟩,⟨⟨(R u23 Z1134 23),(R Z7275 u111 111),(R u23 Z1134 23),(R u23 Z1134 23)⟩,Z2195,(R (R Z3312 u96 96) u124 124),Z5536⟩⟩,⟨⟨⟨(R u4 Z345 4),(R Z6278 u110 110),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1447,(R Z7723 u110 110),Z1447,Z1447⟩,Z2663,Z3642⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z6594,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,(R u65 Z1692 65),(R u53 Z2807 53),Z3879⟩,⟨⟨(R u4 Z984 4),(R Z6914 u111 111),(R u4 Z984 4),(R u4 Z984 4)⟩,Z1935,Z2999,(R (R Z5056 u15 15) u79 79)⟩,⟨⟨(R (R Z1232 u87 87) u96 96),Z7442,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,(R u112 Z2273 112),Z3373,(R (R Z5706 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5741,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 Z1242 57),(R Z7457 u110 110),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2310,Z3384⟩,⟨⟨(R u4 Z353 4),Z6314,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1485,(R Z7740 u64 64),Z1485,Z1485⟩,Z2678,Z3674⟩,⟨⟨(R u78 Z632 78),(R Z6618 u111 111),(R u78 Z632 78),(R u78 Z632 78)⟩,Z1706,(R u53 Z2818 53),Z3884⟩,⟨⟨(R u68 Z999 68),(R Z6986 u104 104),(R u68 Z999 68),(R u68 Z999 68)⟩,Z1949,(R u57 Z3014 57),(R (R Z5112 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R (R Z5861 u60 60) u124 124),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1305,Z7586,Z1305,Z1305⟩,Z2418,Z3446⟩,⟨⟨(R u65 Z427 65),Z6409,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1518,(R (R Z7807 u64 64) u104 104),Z1518,Z1518⟩,(R u53 Z2722 53),Z3735⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z6694 u110 110),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,Z1796,(R Z2883 u64 64),(R (R Z4951 u15 15) u79 79)⟩,⟨⟨(R u117 Z1058 117),(R Z7034 u111 111),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R Z2026 u104 104),Z3158,Z5329⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z6014 u110 110),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1339,(R Z7649 u111 111),Z1339,Z1339⟩,(R u121 (R u117 Z2550 117) 121),Z3530⟩,⟨⟨Z535,Z6493,Z535,Z535⟩,⟨(R u32 Z1560 32),(R (R (R Z7841 u64 64) u104 104) u111 111),(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u117 Z2744 117),Z3789⟩,⟨⟨(R Z887 u2 2),(R Z6761 u111 111),(R Z887 u2 2),(R Z887 u2 2)⟩,(R u4 Z1833 4),(R u57 Z2926 57),(R (R (R (R Z4999 u15 15) u60 60) u79 79) u124 124)⟩,⟨⟨Z1116,(R Z7136 u64 64),Z1116,Z1116⟩,(R u121 Z2126 121),Z3246,(R (R Z5451 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z303 u3 3) u15 15),Z6162,(R (R Z303 u3 3) u15 15),(R (R Z303 u3 3) u15 15)⟩,⟨(R u32 Z1395 32),Z7697,(R u32 Z1395 32),(R u32 Z1395 32)⟩,Z2634,Z3613⟩,⟨⟨(R u68 Z574 68),Z6549,(R u68 Z574 68),(R u68 Z574 68)⟩,(R u32 Z1618 32),(R u117 Z2780 117),Z3837⟩,⟨⟨(R (R Z964 u67 67) u87 87),(R (R Z6870 u104 104) u110 110),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,(R u117 Z1903 117),Z2946,(R (R (R (R Z5033 u15 15) u60 60) u79 79) u124 124)⟩,⟨⟨(R u23 Z1153 23),(R Z7342 u64 64),(R u23 Z1153 23),(R u23 Z1153 23)⟩,Z2219,Z3323,(R (R Z5585 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5750 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1268 121),(R Z7511 u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2342 u110 110) u111 111),Z3412⟩,⟨⟨(R u68 Z371 68),(R Z6334 u110 110),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1498,(R (R Z7758 u64 64) u104 104),Z1498,Z1498⟩,(R Z2692 u60 60),Z3690⟩,⟨⟨(R u78 Z679 78),(R Z6638 u110 110),(R u78 Z679 78),(R u78 Z679 78)⟩,Z1741,(R u53 (R u23 Z2822 23) 53),(R (R Z4919 u15 15) u79 79)⟩,⟨⟨(R u68 Z1008 68),Z7002,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R (R Z1974 u104 104) u110 110),(R u121 Z3038 121),Z5143⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5868,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1317,(R (R Z7627 u110 110) u111 111),Z1317,Z1317⟩,(R u112 Z2499 112),Z3472⟩,⟨⟨Z440,(R Z6434 u110 110),Z440,Z440⟩,⟨Z1535,(R Z7818 u104 104),Z1535,Z1535⟩,(R u53 Z2726 53),Z3753⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z6713,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,Z1808,(R Z2908 u104 104),(R (R Z4958 u15 15) u79 79)⟩,⟨⟨Z1082,Z7080,Z1082,Z1082⟩,Z2046,(R Z3182 u64 64),(R (R Z5370 u60 60) u124 124)⟩⟩,⟨⟨⟨Z228,Z6066,Z228,Z228⟩,⟨Z1363,(R Z7659 u64 64),Z1363,Z1363⟩,Z2581,Z3540⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R Z6510 u104 104),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,(R u23 Z1571 23),(R u117 Z2751 117),Z3800⟩,⟨⟨Z897,(R Z6812 u104 104),Z897,Z897⟩,(R u4 Z1838 4),(R u121 Z2931 121),(R (R Z5007 u15 15) u79 79)⟩,⟨⟨Z1123,(R Z7161 u104 104),Z1123,Z1123⟩,(R u42 Z2151 42),(R Z3260 u111 111),(R (R Z5496 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z332 u67 67) u79 79) u87 87),(R Z6218 u110 110),(R (R (R Z332 u67 67) u79 79) u87 87),(R (R (R Z332 u67 67) u79 79) u87 87)⟩,⟨Z1423,(R Z7708 u110 110),Z1423,Z1423⟩,Z2646,Z3620⟩,⟨⟨(R u68 Z583 68),(R Z6557 u111 111),(R u68 Z583 68),(R u68 Z583 68)⟩,(R (R u32 Z1629 32) u64 64),(R u117 Z2784 117),Z3866⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z6875 u111 111),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,(R u117 Z1911 117),(R u57 (R u42 Z2954 42) 57),(R (R Z5046 u15 15) u79 79)⟩,⟨⟨(R u32 (R u23 Z1191 23) 32),Z7423,(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,Z2230,Z3351,(R (R Z5684 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5814 u60 60) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1276 121),(R Z7542 u110 110),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u42 Z2353 42),Z3422⟩,⟨⟨(R u1 Z389 1),Z6361,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1502 32),(R (R Z7767 u64 64) u111 111),(R u32 Z1502 32),(R u32 Z1502 32)⟩,Z2705,Z3710⟩,⟨⟨(R u78 Z684 78),(R (R Z6658 u104 104) u110 110),(R u78 Z684 78),(R u78 Z684 78)⟩,(R (R Z1763 u66 66) u106 106),(R u117 Z2843 117),(R (R Z4940 u15 15) u79 79)⟩,⟨⟨(R u68 Z1015 68),(R Z7018 u110 110),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z1981,(R u57 (R u53 Z3110 53) 57),Z5183⟩⟩,⟨⟨⟨Z175,Z5914,Z175,Z175⟩,⟨Z1328,Z7641,Z1328,Z1328⟩,(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),Z3493⟩,⟨⟨(R (R Z490 u66 66) u106 106),Z6454,(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨(R u78 Z1545 78),(R Z7826 u64 64),(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u53 Z2735 53),Z3763⟩,⟨⟨(R u1 Z817 1),(R Z6728 u111 111),(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1816 u67 67),(R u57 Z2914 57),(R (R Z4965 u15 15) u79 79)⟩,⟨⟨Z1093,(R Z7117 u64 64),Z1093,Z1093⟩,(R Z2056 u48 48),(R Z3208 u110 110),(R (R Z5405 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),(R Z6086 u110 110),(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨Z1375,(R (R Z7677 u64 64) u104 104),Z1375,Z1375⟩,Z2601,Z3574⟩,⟨⟨(R u4 Z554 4),Z6533,(R u4 Z554 4),(R u4 Z554 4)⟩,(R (R Z1602 u79 79) u96 96),(R u53 Z2756 53),Z3809⟩,⟨⟨(R Z914 u66 66),Z6834,(R Z914 u66 66),(R Z914 u66 66)⟩,(R u68 Z1859 68),(R u121 Z2936 121),(R (R Z5011 u15 15) u79 79)⟩,⟨⟨Z1127,(R Z7237 u64 64),Z1127,Z1127⟩,(R u42 Z2161 42),(R u112 Z3293 112),(R (R Z5507 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z339 4),Z6262,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1444 u124 124),(R Z7718 u104 104),(R Z1444 u124 124),(R Z1444 u124 124)⟩,Z2660,Z3635⟩,⟨⟨(R u68 Z590 68),(R Z6566 u64 64),(R u68 Z590 68),(R u68 Z590 68)⟩,(R u1 Z1663 1),(R u117 Z2788 117),Z3875⟩,⟨⟨(R u4 Z978 4),(R (R Z6880 u64 64) u110 110),(R u4 Z978 4),(R u4 Z978 4)⟩,Z1919,(R u121 Z2979 121),(R (R Z5053 u15 15) u79 79)⟩,⟨⟨Z1224,(R Z7433 u64 64),Z1224,Z1224⟩,Z2242,Z3357,(R (R Z5699 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R (R Z5854 u60 60) u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1288,Z7567,Z1288,Z1288⟩,(R (R Z2372 u14 14) u48 48),Z3430⟩,⟨⟨(R u65 Z418 65),(R Z6386 u110 110),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1509,(R (R Z7784 u104 104) u111 111),Z1509,Z1509⟩,(R Z2716 u124 124),Z3727⟩,⟨⟨(R u78 Z692 78),(R Z6674 u110 110),(R u78 Z692 78),(R u78 Z692 78)⟩,(R Z1787 u3 3),Z2859,(R (R Z4947 u15 15) u79 79)⟩,⟨⟨(R u53 Z1030 53),(R (R Z7024 u104 104) u111 111),(R u53 Z1030 53),(R u53 Z1030 53)⟩,Z1986,(R u121 (R u117 Z3136 117) 121),(R (R Z5190 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z192 1),Z5990,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1335,Z7645,Z1335,Z1335⟩,(R u57 (R u53 Z2524 53) 57),Z3500⟩,⟨⟨(R Z517 u3 3),(R Z6478 u110 110),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R u32 Z1554 32),(R Z7832 u64 64),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u117 Z2740 117),Z3780⟩,⟨⟨Z864,(R Z6742 u104 104),Z864,Z864⟩,(R u4 Z1825 4),(R u57 Z2919 57),(R (R Z4977 u15 15) u79 79)⟩,⟨⟨Z1108,(R Z7124 u110 110),Z1108,Z1108⟩,(R u57 Z2095 57),(R Z3233 u64 64),Z5414⟩⟩,⟨⟨⟨(R u78 Z269 78),Z6138,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1384,Z7688,Z1384,Z1384⟩,Z2609,Z3591⟩,⟨⟨(R u4 Z561 4),Z6541,(R u4 Z561 4),(R u4 Z561 4)⟩,(R u32 Z1611 32),(R u53 Z2760 53),Z3829⟩,⟨⟨(R u23 Z935 23),(R Z6862 u64 64),(R u23 Z935 23),(R u23 Z935 23)⟩,(R u53 Z1874 53),(R u121 Z2942 121),(R (R Z5027 u15 15) u79 79)⟩,⟨⟨(R u23 Z1135 23),(R Z7277 u64 64),(R u23 Z1135 23),(R u23 Z1135 23)⟩,Z2196,Z3317,(R (R Z5556 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z346 4),Z6302,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1469,(R (R Z7729 u64 64) u110 110),Z1469,Z1469⟩,Z2665,Z3645⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z6602,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,(R u65 Z1694 65),(R u53 Z2808 53),Z3880⟩,⟨⟨(R u4 Z986 4),Z6957,(R u4 Z986 4),(R u4 Z986 4)⟩,Z1937,(R u57 Z3010 57),Z5074⟩,⟨⟨(R (R Z1233 u87 87) u96 96),(R Z7443 u64 64),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,(R u112 Z2275 112),Z3375,Z5707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17744 ok17744)
