import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s20493 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080987067414872108) (lf 90117) (lf 90117)) (node (lf 1417261) (lf 6789077437138304417806) (lf 1417261) (lf 1417261)) (lf 16711885015) (lf 3162391)) (node (node (lf 1384601) (lf 14361919542) (lf 1384601) (lf 1384601)) (node (lf 3959857203) (lf 855768601662275606) (lf 3959857203) (lf 3959857203)) (lf 62129454227497) (lf 3408231)) (node (node (lf 1237015) (lf 139653413601382) (lf 1237015) (lf 1237015)) (node (lf 12819308721) (lf 114359947362336) (lf 12819308721) (lf 12819308721)) (lf 1974511) (lf 1026916381478387758)) (node (node (lf 12013854883) (lf 1044959919931719728) (lf 12013854883) (lf 12013854883)) (node (lf 51132727140365) (lf 15570108476) (lf 51132727140365) (lf 51132727140365)) (lf 8121147447) (lf 17046741068))) (node (node (node (lf 1204359) (lf 1008908582789791790) (lf 1204359) (lf 1204359)) (node (lf 1062946280693907620) (lf 87970459942926) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 8389369933) (lf 3244337)) (node (node (lf 1155085) (lf 139650459598906) (lf 1155085) (lf 1155085)) (node (lf 93091568025196665124454420) (lf 828744798835245078) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 136905372803273) (lf 3252619)) (node (node (lf 5973155865) (lf 124803965485068) (lf 5973155865) (lf 5973155865)) (node (lf 11953832472922519257092) (lf 120957285662756) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 132507057856721) (lf 1026919680147488820)) (node (node (lf 125906229469349) (lf 2056382) (lf 125906229469349) (lf 125906229469349)) (node (lf 130855441318030) (lf 120960238452816) (lf 130855441318030) (lf 130855441318030)) (lf 136905775456473) (lf 1117018060839911524))) (node (node (node (lf 1351813) (lf 123157382348852) (lf 1351813) (lf 1351813)) (node (lf 131404458762415) (lf 120955809267726) (lf 131404458762415) (lf 131404458762415)) (lf 1876069) (lf 3440955)) (node (node (lf 2214731791) (lf 9298276008120105762874) (lf 2214731791) (lf 2214731791)) (node (lf 66524279119913) (lf 7674674281662374150170) (lf 66524279119913) (lf 66524279119913)) (lf 1958115) (lf 8925921287)) (node (node (lf 14832377997) (lf 15234203668) (lf 14832377997) (lf 14832377997)) (node (lf 8486466154191170060422) (lf 828759092486406192) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056437) (lf 15033475126)) (node (node (lf 1384489) (lf 720652908340871180) (lf 1384489) (lf 1384489)) (lf 1728659) (lf 1711436585126035516) (lf 1135039056419192944))) (node (node (node (lf 335897) (lf 139653010587700) (lf 335897) (lf 335897)) (node (lf 11216124826914660876304) (lf 11811553300) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 108203214782563847118798886) (lf 3244369)) (node (node (lf 11879587985) (lf 131956429471856) (lf 11879587985) (lf 11879587985)) (node (lf 105015911211163) (lf 7969822190140798730272) (lf 105015911211163) (lf 105015911211163)) (lf 7315693645) (lf 1116987274514333740)) (node (node (lf 188431) (lf 16845635616) (lf 188431) (lf 188431)) (node (lf 14027399365) (lf 12752191544) (lf 14027399365) (lf 14027399365)) (lf 8121131109) (lf 1026922978548154426)) (node (node (lf 12416524453) (lf 96766418878476) (lf 12416524453) (lf 12416524453)) (lf 119311441649815) (lf 3227913) (lf 1135001672419295276)))) (node (node (node (node (lf 155655) (lf 1144046258291081260) (lf 155655) (lf 155655)) (node (lf 33538124849165) (lf 5903651735997144842254) (lf 33538124849165) (lf 33538124849165)) (lf 136903762043033) (lf 3227941)) (node (node (lf 1138699) (lf 131955757547574) (lf 1138699) (lf 1138699)) (node (lf 12148170899) (lf 855771900197208086) (lf 12148170899) (lf 12148170899)) (lf 108807751456828358694338600) (lf 3359083)) (node (node (lf 963853893275631750) (lf 139654889996412) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 104465954111648) (lf 127554087092256) (lf 104465954111648) (lf 104465954111648)) (lf 16040911023) (lf 1080959577141149742)) (node (node (lf 29140078370853) (lf 124806918275128) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027415751) (lf 14497071192) (lf 14027415751) (lf 14027415751)) (lf 16712130775) (lf 17047404677))) (node (node (node (lf 1335435) (lf 1144016571610906670) (lf 1335435) (lf 1335435)) (node (lf 1062946280693858444) (lf 96766553096206) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 123709890961617) (lf 3424565)) (node (node (lf 9731940491) (lf 1117010367815286842) (lf 9731940491) (lf 9731940491)) (node (lf 134152768102578) (lf 12751912982) (lf 134152768102578) (lf 134152768102578)) (lf 8855486620552901755048) (lf 3449251)) (node (node (lf 12416458905) (lf 1044959917515800588) (lf 12416458905) (lf 12416458905)) (node (lf 13490495683) (lf 96768163708966) (lf 13490495683) (lf 13490495683)) (lf 1085498367919587536) (lf 1116991672560844852)) (node (node (lf 8412526037914533249156) (lf 1044959921408114758) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1513271052884049936) (lf 1121531563521933528) (lf 139653278638180))) (node (node (node (lf 319495) (lf 8412553066105004310580) (lf 319495) (lf 319495)) (node (lf 7010555477762724118670) (lf 10334978068) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 107598678076771388835266596) (lf 3350935)) (node (node (lf 3288473613) (lf 131955757547596) (lf 3288473613) (lf 3288473613)) (node (lf 12416622761) (lf 114359544709146) (lf 12416622761) (lf 12416622761)) (lf 1859787) (lf 810742499852582956)) (node (node (lf 120957017735308) (lf 1859604) (lf 120957017735308) (lf 120957017735308)) (node (lf 5973286983) (lf 11811651632) (lf 5973286983) (lf 5973286983)) (lf 2056439) (lf 126452897726518)) (node (node (lf 7046766631) (lf 82472767504396) (lf 7046766631) (lf 7046766631)) (lf 14832787653) (lf 139105000128732) (lf 139654620708871))) (node (node (node (lf 1106053) (lf 9298185932829023305780) (lf 1106053) (lf 1106053)) (node (lf 11879702673) (lf 972878680487821332) (lf 11879702673) (lf 11879702673)) (lf 9076870068535266394310) (lf 3211609)) (node (node (lf 1543675923) (lf 139653279301732) (lf 1543675923) (lf 1543675923)) (node (lf 1126002723126591642) (lf 1044923081459990560) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 7315497005) (lf 139649520541740)) (node (node (lf 15100813465) (lf 1022435873675477028) (lf 15100813465) (lf 15100813465)) (node (lf 15638077641) (lf 108863999754296) (lf 15638077641) (lf 15638077641)) (lf 7852564533) (lf 1080966174076698682)) (node (node (lf 15637881001) (lf 8117396131735627300876) (lf 15637881001) (lf 15637881001)) (lf 1108004270019068102) (lf 3195149) (lf 1008908582655574060)))) (node (node (node (node (lf 548875) (lf 810743594062610478) (lf 548875) (lf 548875)) (node (lf 97318390292645) (lf 84671925010446) (lf 97318390292645) (lf 97318390292645)) (lf 16711885001) (lf 3375405)) (node (node (lf 10403029131) (lf 17047486518) (lf 10403029131) (lf 10403029131)) (node (lf 1482805) (lf 738672806287671318) (lf 1482805) (lf 1482805)) (lf 128108608659625) (lf 3285391)) (node (node (lf 2214797335) (lf 1144050660901060720) (lf 2214797335) (lf 2214797335)) (node (lf 12349472928) (lf 96768029491236) (lf 12349472928) (lf 12349472928)) (lf 1974385) (lf 139649654759470)) (node (node (lf 88255274414891845003001860) (lf 1044959920468590648) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16040730767) (lf 8560226106682844512324) (lf 16040730767) (lf 16040730767)) (lf 1144050661371723990) (lf 138553498501125))) (node (node (node (lf 1597603) (lf 1080987067549089838) (lf 1597603) (lf 1597603)) (node (lf 11142328842871013457934) (lf 101164599672846) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 123709823778976) (lf 3473719)) (node (node (lf 1171471) (lf 1135030263882940474) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 120956346138646) (lf 31339772698647) (lf 31339772698647)) (lf 892971) (lf 3219847)) (node (node (lf 1269787) (lf 1022401787338113038) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 101166210285606) (lf 1630279) (lf 1630279)) (lf 1085498367650955440) (lf 1135006071204577332)) (node (node (lf 30239724216359) (lf 16846028880) (lf 30239724216359) (lf 30239724216359)) (lf 15101206673) (lf 1121531562716496056) (lf 1080990363466727526))) (node (node (node (lf 1368199) (lf 139650056945716) (lf 1368199) (lf 1368199)) (node (lf 8781505959783715618958) (lf 104464610787348) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 130307497435301) (lf 3260741)) (node (node (lf 5436219409) (lf 131956428636236) (lf 5436219409) (lf 5436219409)) (node (lf 16711622809) (lf 90170691190816) (lf 16711622809) (lf 16711622809)) (lf 1663147) (lf 837764097616855084)) (node (node (lf 2214813711) (lf 1022413882503069718) (lf 2214813711) (lf 2214813711)) (node (lf 7047028805) (lf 114361021104176) (lf 7047028805) (lf 7047028805)) (lf 2056419) (lf 136348502523958)) (node (node (lf 3825606697) (lf 7969714092754625363980) (lf 3825606697) (lf 3825606697)) (lf 1098999269854691524) (lf 1148555360443678910) (lf 810742494550982700))) (node (node (node (lf 1646727) (lf 1144050656874528820) (lf 1646727) (lf 1646727)) (node (lf 11879686289) (lf 114361960628244) (lf 11879686289) (lf 11879686289)) (lf 1908841) (lf 3359067)) (node (node (lf 12013723795) (lf 139654084608112) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860077) (lf 7674728328156437577760) (lf 68723570860077) (lf 68723570860077)) (lf 16980484325) (lf 95666437537838)) (node (node (lf 15100813465) (lf 1022413883576811558) (lf 15100813465) (lf 15100813465)) (node (lf 1663115) (lf 120958627840056) (lf 1663115) (lf 1663115)) (lf 16712114357) (lf 1135009369605242938)) (node (node (lf 3959808043) (lf 12751831052) (lf 3959808043) (lf 3959808043)) (lf 1108004270018969750) (lf 3326221) (lf 117659287519276)))) (node (node (node (node (lf 1204357) (lf 837765192095285294) (lf 1204357) (lf 1204357)) (node (lf 130304007577765) (lf 855771899660337166) (lf 130304007577765) (lf 130304007577765)) (lf 9150593986187843141784) (lf 3408175)) (node (node (lf 11476787339) (lf 123157785182266) (lf 11476787339) (lf 11476787339)) (node (lf 33538661720085) (lf 7674593214670058078230) (lf 33538661720085) (lf 33538661720085)) (lf 136905372803301) (lf 3457393)) (node (node (lf 3825410069) (lf 1022401787203895308) (lf 3825410069) (lf 3825410069)) (node (lf 13356277955) (lf 104464610983972) (lf 13356277955) (lf 13356277955)) (lf 13577312605488510795824) (lf 98965106819124)) (node (node (lf 125905692565667) (lf 124808529051708) (lf 125905692565667) (lf 125905692565667)) (node (lf 114362766901390) (lf 127556503011396) (lf 114362766901390) (lf 114362766901390)) (lf 13872496543863466164312) (lf 1035953265466703877))) (node (node (node (lf 172037) (lf 9298276001523035996206) (lf 172037) (lf 172037)) (node (lf 105015240155303) (lf 107761669537806) (lf 105015240155303) (lf 105015240155303)) (lf 1876195) (lf 3277113)) (node (node (lf 11745239183) (lf 1144039662160740410) (lf 11745239183) (lf 11745239183)) (node (lf 1515577) (lf 87971265249306) (lf 1515577) (lf 1515577)) (lf 1941731) (lf 3441021)) (node (node (lf 102264984453258) (lf 16845488142) (lf 102264984453258) (lf 102264984453258)) (node (lf 14430036163) (lf 12752044070) (lf 14430036163) (lf 14430036163)) (lf 811091) (lf 102263507337270)) (node (node (lf 8486285992611741450374) (lf 16846225512) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1080987069898621072) (lf 2056379) (lf 1135033558861054054))) (node (node (node (lf 598023) (lf 139652339499060) (lf 598023) (lf 598023)) (node (lf 62125695688749) (lf 11140382740) (lf 62125695688749) (lf 62125695688749)) (lf 9003056068993060733092) (lf 3342663)) (node (node (lf 14026940559) (lf 139653412601932) (lf 14026940559) (lf 14026940559)) (node (lf 1414163272303001626) (lf 792721499374354464) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 8389533805) (lf 1035922479140667397)) (node (node (lf 270351) (lf 124807321698330) (lf 270351) (lf 270351)) (node (lf 13490512069) (lf 104465953161272) (lf 13490512069) (lf 13490512069)) (lf 1859763) (lf 102263641702458)) (node (node (lf 11879653543) (lf 90169349013516) (lf 11879653543) (lf 11879653543)) (lf 134155184259268) (lf 3162371) (lf 9150395803058917769260))) (node (node (node (lf 1646725) (lf 1080966172666970166) (lf 1646725) (lf 1646725)) (node (lf 16174686353) (lf 14496235540) (lf 16174686353) (lf 16174686353)) (lf 62129454243881) (lf 3424613)) (node (node (lf 1243006692703223812) (lf 1035953273654001764) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 17114325179) (lf 8560181050895361425440) (lf 17114325179) (lf 17114325179)) (lf 7584210991) (lf 95666437718062)) (node (node (lf 11208532131) (lf 1044959919260631078) (lf 11208532131) (lf 11208532131)) (node (lf 42336231399437) (lf 13288128572) (lf 42336231399437) (lf 42336231399437)) (lf 2007269) (lf 139650460082234)) (node (node (lf 11611234443) (lf 127552744914956) (lf 11611234443) (lf 11611234443)) (lf 1549304248486395928) (lf 3227925) (lf 1026938374328188972))))) (node (node (node (node (node (lf 155653) (lf 1135030262943416364) (lf 155653) (lf 155653)) (node (lf 33538393350181) (lf 675618013457858574) (lf 33538393350181) (lf 33538393350181)) (lf 14564384921) (lf 3211543)) (node (node (lf 1646745) (lf 15033008182) (lf 1646745) (lf 1646745)) (node (lf 3959873587) (lf 8559982887014198624278) (lf 3959873587) (lf 3959873587)) (lf 66527500738633) (lf 3424615)) (node (node (lf 3691192343) (lf 1135039062526099568) (lf 3691192343) (lf 3691192343)) (node (lf 12819308705) (lf 8560262115688654241824) (lf 12819308705) (lf 12819308705)) (lf 16175194287) (lf 1035923578652311557)) (node (node (lf 8338730055520019054755) (lf 15235153968) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 51132458639373) (lf 13154893892) (lf 51132458639373) (lf 51132458639373)) (lf 7986798647) (lf 15034138759))) (node (node (node (lf 1335431) (lf 8855274920576303972398) (lf 1335431) (lf 1335431)) (node (lf 8707655931444491223180) (lf 90169483231246) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 16980386013) (lf 3260721)) (node (node (lf 9887652990688889487364) (lf 123159665131578) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101716973740197) (lf 7674674279463350894614) (lf 101716973740197) (lf 101716973740197)) (lf 136905372803241) (lf 3375481)) (node (node (lf 10805780631) (lf 1022425976460066828) (lf 10805780631) (lf 10805780631)) (node (lf 97926681079912863791333380) (lf 127554355527716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 132507057856689) (lf 1035926877187244037)) (node (node (lf 125906229502117) (lf 15235317828) (lf 125906229502117) (lf 125906229502117)) (node (lf 1712209) (lf 127557308317776) (lf 1712209) (lf 1712209)) (lf 136905775325369) (lf 1117018060974129252))) (node (node (node (lf 1613957) (lf 1135006070465806388) (lf 1613957) (lf 1613957)) (node (lf 131403519221903) (lf 127552879132686) (lf 131403519221903) (lf 131403519221903)) (lf 57731139018789) (lf 3473723)) (node (node (lf 3288473615) (lf 1144050657277182010) (lf 3288473615) (lf 3288473615)) (node (lf 11511025036863824265240) (lf 101165404979226) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 2056431) (lf 126452897726469)) (node (node (lf 10738679948) (lf 124807857881108) (lf 10738679948) (lf 10738679948)) (node (lf 1646665) (lf 8560118009296671146032) (lf 1646665) (lf 1646665)) (lf 2007267) (lf 125353251864630)) (node (node (lf 2751782949) (lf 882782497342128140) (lf 2751782949) (lf 2751782949)) (lf 14430134419) (lf 14020088509751603462204) (lf 139654083944560))) (node (node (node (lf 598041) (lf 8486529193584326639668) (lf 598041) (lf 598041)) (node (lf 11879702701) (lf 101159096746004) (lf 11879702701) (lf 11879702701)) (lf 131407277777063) (lf 3260753)) (node (node (lf 14027071633) (lf 136354475982968) (lf 14027071633) (lf 14027071633)) (node (lf 1126004372998078634) (lf 8560118000500578123808) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 7315693613) (lf 1116987274648551468)) (node (node (lf 1318945) (lf 1022408385884373028) (lf 1318945) (lf 1318945)) (node (lf 14564270277) (lf 7674728341350577111096) (lf 14564270277) (lf 14564270277)) (lf 8121131061) (lf 1026922978682372154)) (node (node (lf 15637749925) (lf 828739301277106188) (lf 15637749925) (lf 15637749925)) (lf 135804250415255) (lf 3260681) (lf 139649519894572)))) (node (node (node (node (lf 548871) (lf 9298276000423524368428) (lf 548871) (lf 548871)) (node (lf 90673421238059478307651620) (lf 6493947546356924235790) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15101272265) (lf 3260709)) (node (node (lf 1006739467) (lf 17047404598) (lf 1006739467) (lf 1006739467)) (node (lf 12550824099) (lf 7969714098252183502870) (lf 12550824099) (lf 12550824099)) (lf 132506789404901) (lf 3391851)) (node (node (lf 117657945956486) (lf 9150621013826612281444) (lf 117657945956486) (lf 117657945956486)) (node (lf 12752191664) (lf 747687702123823140) (lf 12752191664) (lf 12752191664)) (lf 2089199) (lf 1116988374025961518)) (node (node (lf 55528894341157) (lf 1022425979412856888) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027415695) (lf 14765506652) (lf 14027415695) (lf 14027415695)) (lf 17114783975) (lf 125359358771205))) (node (node (node (lf 1597579) (lf 117659421737006) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 828740400788733966) (lf 1433647) (lf 1433647)) (lf 123709622460577) (lf 3522869)) (node (node (lf 11610988683) (lf 1135024766324801594) (lf 11610988683) (lf 11610988683)) (node (lf 1098979476296319140) (lf 107762206408726) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 9150634525732254580904) (lf 3473785)) (node (node (lf 14563942553) (lf 15234859020) (lf 14563942553) (lf 14563942553)) (node (lf 15369543875) (lf 828753594928267302) (lf 15369543875) (lf 15369543875)) (lf 1085498367919587504) (lf 1116991671687872519)) (node (node (lf 8412526040113556504708) (lf 16845946950) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15101206729) (lf 1121531563521933496) (lf 139653278654564))) (node (node (node (lf 581639) (lf 1144016572013559860) (lf 581639) (lf 581639)) (node (lf 8781505959783715651750) (lf 828750296124751892) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 130307766132933) (lf 3547567)) (node (node (lf 5435957261) (lf 136353804124236) (lf 5435957261) (lf 5435957261)) (node (lf 12416622745) (lf 120956614574106) (lf 12416622745) (lf 12416622745)) (lf 1859755) (lf 810742499986800684)) (node (node (lf 14765211788) (lf 2056212) (lf 14765211788) (lf 14765211788)) (node (lf 7047028807) (lf 12752126000) (lf 7047028807) (lf 7047028807)) (lf 2023651) (lf 131950321729590)) (node (node (lf 3288670245) (lf 84671790792716) (lf 3288670245) (lf 3288670245)) (lf 14832836805) (lf 139105000063196) (lf 139654889250940))) (node (node (node (lf 1187975) (lf 1144039661758087220) (lf 1187975) (lf 1187975)) (node (lf 16174686383) (lf 12348489748) (lf 16174686383) (lf 16174686383)) (lf 9076870068535266394278) (lf 3227993)) (node (node (lf 1812111379) (lf 139653413519462) (lf 1812111379) (lf 1812111379)) (node (lf 9224227823600260169882) (lf 10737909792) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16175177957) (lf 139649519812615)) (node (node (lf 1319057) (lf 1044959919126413348) (lf 1319057) (lf 1319057)) (node (lf 15638143177) (lf 8117504242315940200504) (lf 15638143177) (lf 15638143177)) (lf 16980582645) (lf 1080966174210916410)) (node (node (lf 1400875) (lf 101164465455116) (lf 1400875) (lf 1400875)) (lf 972895731106496662) (lf 3244301) (lf 8412553061706957799468)))) (node (node (node (node (lf 286739) (lf 1008905284254859310) (lf 286739) (lf 286739)) (node (lf 97318390292621) (lf 6125039686479826386958) (lf 97318390292621) (lf 97318390292621)) (lf 16711884953) (lf 3457325)) (node (node (lf 11476770955) (lf 139654083772470) (lf 11476770955) (lf 11476770955)) (node (lf 33538930286629) (lf 747680005542428694) (lf 33538930286629) (lf 33538930286629)) (lf 136905372803303) (lf 3375473)) (node (node (lf 3825410071) (lf 1144052860461219960) (lf 3825410071) (lf 3825410071)) (node (lf 1597507) (lf 828752495416639524) (lf 1597507) (lf 1597507)) (lf 62129454063665) (lf 98964972421172)) (node (node (lf 88255274414894044227608580) (lf 15235219512) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13624729743) (lf 114362363281476) (lf 13624729743) (lf 13624729743)) (lf 2039929) (lf 138553498574972))) (node (node (node (lf 7158066364012550996100) (lf 1135030263077634094) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328842871013425166) (lf 9529950222) (lf 11142328842871013425166) (lf 11142328842871013425166)) (lf 1013430876934635680) (lf 3522871)) (node (node (lf 3154255887) (lf 139653010636858) (lf 3154255887) (lf 3154255887)) (node (lf 11437512781245968695334) (lf 127553416003606) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 614443) (lf 3375485)) (node (node (lf 483355) (lf 1022405085873045518) (lf 483355) (lf 483355)) (node (lf 1468213065706651654) (lf 104464745201702) (lf 1468213065706651654) (lf 1468213065706651654)) (lf 1085497268139327664) (lf 139650056749061)) (node (node (lf 56628540203047) (lf 1044959922616074328) (lf 56628540203047) (lf 56628540203047)) (lf 16174948497) (lf 1121530463204868280) (lf 1117019160351539302))) (node (node (node (lf 1630343) (lf 123159665082420) (lf 1630343) (lf 1630343)) (node (lf 8781505959233624260750) (lf 11006148628) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 9003074085041039229124) (lf 3342661)) (node (node (lf 9731956877) (lf 17047486540) (lf 9731956877) (lf 9731956877)) (node (lf 1116994424494424216) (lf 6789149504627947126816) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 9224444023323630321834) (lf 94566926090284)) (node (node (lf 270363) (lf 16845553686) (lf 270363) (lf 270363)) (node (lf 5973352521) (lf 118759067680816) (lf 5973352521) (lf 5973352521)) (lf 2056403) (lf 138547391594550)) (node (node (lf 7046832169) (lf 8560009903114404757516) (lf 7046832169) (lf 7046832169)) (lf 120960776290500) (lf 140204511772862) (lf 963869287846936620))) (node (node (node (lf 1187973) (lf 1144052855897817140) (lf 1187973) (lf 1187973)) (node (lf 16174686381) (lf 1556500) (lf 16174686381) (lf 16174686381)) (lf 62129454243941) (lf 3318163)) (node (node (lf 14161207443) (lf 1135043459901522040) (lf 14161207443) (lf 14161207443)) (node (lf 68723570810925) (lf 8560172043696106668064) (lf 68723570810925) (lf 68723570810925)) (lf 15906676909) (lf 95666571755566)) (node (node (lf 15100813457) (lf 1022418281623388198) (lf 15100813457) (lf 15100813457)) (node (lf 44535388921925) (lf 127555697705016) (lf 44535388921925) (lf 44535388921925)) (lf 16980549861) (lf 1135009369739460666)) (node (node (lf 11745468587) (lf 107761535320076) (lf 11745468587) (lf 11745468587)) (lf 1108003719927611542) (lf 3244303) (lf 123156845658156)))) (node (node (node (node (lf 1335429) (lf 123156979695662) (lf 1335429) (lf 1335429)) (node (lf 130304007577741) (lf 7674566188674247294990) (lf 130304007577741) (lf 130304007577741)) (lf 761939) (lf 3440943)) (node (node (lf 13624270987) (lf 1026922976333365306) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337380) (lf 7969741119849947774998) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 132506789388489) (lf 3482023)) (node (node (lf 5972893717) (lf 1022407284762116108) (lf 5972893717) (lf 5972893717)) (node (lf 13624713411) (lf 11006345252) (lf 13624713411) (lf 13624713411)) (lf 13577312604388730732592) (lf 117659824857140)) (node (node (lf 125906229436579) (lf 811068) (lf 125906229436579) (lf 125906229436579)) (node (lf 1071971074081079438) (lf 114362497499206) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 13872496543863466164280) (lf 1035953267547095140))) (node (node (node (lf 303109) (lf 1144050656471875630) (lf 303109) (lf 303109)) (node (lf 97318524477583) (lf 108861181181966) (lf 97318524477583) (lf 97318524477583)) (lf 1892579) (lf 3309881)) (node (node (lf 783705509597364358) (lf 1144040761672384570) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 66524279136309) (lf 90170288537626) (lf 66524279136309) (lf 66524279136309)) (lf 2056429) (lf 3473789)) (node (node (lf 10805797005) (lf 124805575901204) (lf 10805797005) (lf 10805797005)) (node (lf 15503777987) (lf 114360350015526) (lf 15503777987) (lf 15503777987)) (lf 679987) (lf 102258474139655)) (node (node (lf 1035920284480454790) (lf 5903597691702104670220) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1728595) (lf 2072701) (lf 1135033558995271782))) (node (node (node (lf 335877) (lf 1035951071677956148) (lf 335877) (lf 335877)) (node (lf 62125695688721) (lf 936845484885409812) (lf 62125695688721) (lf 62125695688721)) (lf 9003074083391570215076) (lf 3375437)) (node (node (lf 10805715085) (lf 139654083772492) (lf 10805715085) (lf 10805715085)) (node (lf 1414163272302936090) (lf 7674638256163890004000) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 7584194637) (lf 1035922481221517356)) (node (node (lf 1812127759) (lf 1022435873004388378) (lf 1812127759) (lf 1812127759)) (node (lf 14027399367) (lf 882806686598266936) (lf 14027399367) (lf 14027399367)) (lf 1728691) (lf 123157785034757)) (node (node (lf 12416524455) (lf 747674507984289804) (lf 12416524455) (lf 12416524455)) (lf 134155184308420) (lf 3416479) (lf 1144013272941756460))) (node (node (node (lf 1253521) (lf 1116994970222805046) (lf 1253521) (lf 1253521)) (node (lf 8855234388183685070992) (lf 14764703764) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 66527500754985) (lf 3457381)) (node (node (lf 10182836929063844724740) (lf 1080989269927788644) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 17114325167) (lf 108862389141536) (lf 17114325167) (lf 17114325167)) (lf 7449927727) (lf 117659422203950)) (node (node (lf 11476967587) (lf 15235072038) (lf 11476967587) (lf 11476967587)) (node (lf 51132458688525) (lf 13959299132) (lf 51132458688525) (lf 51132458688525)) (lf 16443547829) (lf 14362402892)) (node (node (lf 12550791339) (lf 792711602964168718) (lf 12550791339) (lf 12550791339)) (lf 1549304248486395928) (lf 3277077) (lf 1080981569856733228))))) (node (node (node (node (node (lf 548869) (lf 139653010522156) (lf 548869) (lf 548869)) (node (lf 26941055082509) (lf 855766402102116366) (lf 26941055082509) (lf 26941055082509)) (lf 136904298930391) (lf 3211553)) (node (node (lf 1646761) (lf 17046274102) (lf 1646761) (lf 1646761)) (node (lf 12550840499) (lf 84672461881366) (lf 12550840499) (lf 12550840499)) (lf 66528037642313) (lf 3457383)) (node (node (lf 10256632912558071889926) (lf 139654084690032) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12819243169) (lf 118757993938976) (lf 12819243169) (lf 12819243169)) (lf 17114718439) (lf 1035923580733145134)) (node (node (lf 1351717) (lf 16845766704) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114947140) (lf 13289111622) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 17114800375) (lf 126458199326725))) (node (node (node (lf 1597575) (lf 9150422825756193669166) (lf 1597575) (lf 1597575)) (node (lf 1062946280693907596) (lf 91268994875406) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1843421) (lf 3309873)) (node (node (lf 9887797105876965343236) (lf 1035945574522470458) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 134702591025317) (lf 101165136543766) (lf 134702591025317) (lf 134702591025317)) (lf 9150666052579048063176) (lf 3408249)) (node (node (lf 12416393367) (lf 1022431474018287628) (lf 12416393367) (lf 12416393367)) (node (lf 11953940559313576148996) (lf 6789194543922755797030) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 132507057660081) (lf 1035926879268028468)) (node (node (lf 6641602578041397330052) (lf 16845930564) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 62127843418129) (lf 127557845188696) (lf 62127843418129) (lf 62127843418129)) (lf 136905641107641) (lf 1135032459349426276))) (node (node (node (lf 122887) (lf 139650056765492) (lf 122887) (lf 122887)) (node (lf 105015105904783) (lf 828744798566531092) (lf 105015105904783) (lf 105015105904783)) (lf 107598678076773038304280644) (lf 3522875)) (node (node (lf 5435957263) (lf 1144052856300470330) (lf 5435957263) (lf 5435957263)) (node (lf 11511308765289750265880) (lf 10335256602) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 1958091) (lf 783720902088310828)) (node (node (lf 120957017735308) (lf 124809065988116) (lf 120957017735308) (lf 120957017735308)) (node (lf 4899528773) (lf 101166881374256) (lf 4899528773) (lf 4899528773)) (lf 2007251) (lf 125353386082358)) (node (node (lf 3288670247) (lf 9395404812) (lf 3288670247) (lf 3288670247)) (lf 14832836819) (lf 1139548161054703836) (lf 1135043454465704056))) (node (node (node (lf 598057) (lf 8855464075059188760628) (lf 598057) (lf 598057)) (node (lf 132503030849709) (lf 104465953128468) (lf 132503030849709) (lf 132503030849709)) (lf 128108608413863) (lf 3342673)) (node (node (lf 14027202705) (lf 138553499238524) (lf 14027202705) (lf 14027202705)) (node (lf 1126004372998078618) (lf 101165807632416) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 8389501005) (lf 1135001673023848492)) (node (node (lf 158331889188880) (lf 1022418281489170468) (lf 158331889188880) (lf 158331889188880)) (node (lf 15638012101) (lf 8117450199120411656248) (lf 15638012101) (lf 15638012101)) (lf 8389566565) (lf 1035930177802911802)) (node (node (lf 12416589993) (lf 7231952416195958210572) (lf 12416589993) (lf 12416589993)) (lf 118211661586583) (lf 3293449) (lf 837764093791649836)))) (node (node (node (node (lf 155659) (lf 1144050656337657900) (lf 155659) (lf 155659)) (node (lf 90673421184014633310388236) (lf 855768601125404686) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 16711950553) (lf 3309861)) (node (node (lf 1812045835) (lf 131956428636214) (lf 1812045835) (lf 1812045835)) (node (lf 12550824083) (lf 8560009908611962896406) (lf 12550824083) (lf 12550824083)) (lf 136904835916005) (lf 3457387)) (node (node (lf 117657878806662) (lf 1144052859119042660) (lf 117657878806662) (lf 117657878806662)) (node (lf 12752191648) (lf 855775199671664676) (lf 12752191648) (lf 12752191648)) (lf 17114718383) (lf 1135002772535476270)) (node (node (lf 88253503491431971867082756) (lf 1022431476971077688) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16040730823) (lf 15570813032) (lf 16040730823) (lf 16040730823)) (lf 17114783959) (lf 126458870415365))) (node (node (node (lf 1335443) (lf 123156979875886) (lf 1335443) (lf 1335443)) (node (lf 26941189316623) (lf 855785093800067086) (lf 26941189316623) (lf 26941189316623)) (lf 1013430876934635680) (lf 3408183)) (node (node (lf 11611021453) (lf 139652339548218) (lf 11611021453) (lf 11611021453)) (node (lf 134152566751396) (lf 114359276273686) (lf 134152566751396) (lf 134152566751396)) (lf 9150666052579047833768) (lf 3539321)) (node (node (lf 14564139161) (lf 16845471756) (lf 14564139161) (lf 14564139161)) (node (lf 15369576645) (lf 855785095410679846) (lf 15369576645) (lf 15369576645)) (lf 8892402629997261095088) (lf 1116991672695062580)) (node (node (lf 8412526040113757855876) (lf 1022435876628267088) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 16174948553) (lf 1121531563521802424) (lf 1080990361923141637))) (node (node (node (lf 1171591) (lf 117659824390196) (lf 1171591) (lf 1171591)) (node (lf 8781442908838841073806) (lf 972865486348091412) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 130307766132901) (lf 3195205)) (node (node (lf 3288604689) (lf 138552827412556) (lf 3288604689) (lf 3288604689)) (node (lf 16711622837) (lf 127553684439066) (lf 16711622837) (lf 16711622837)) (lf 2056395) (lf 94566925910060)) (node (node (lf 14765260940) (lf 1022401787874983958) (lf 14765260940) (lf 14765260940)) (node (lf 5436416069) (lf 107763951239216) (lf 5436416069) (lf 5436416069)) (lf 2023635) (lf 131950455947318)) (node (node (lf 3825541157) (lf 6789122472035066576908) (lf 3825541157) (lf 3825541157)) (lf 16443482329) (lf 1139548161054703836) (lf 9150368781461153497132))) (node (node (node (lf 1253511) (lf 1144040761269731380) (lf 1253511) (lf 1253511)) (node (lf 11879686313) (lf 12751175700) (lf 11879686313) (lf 11879686313)) (lf 8781695141208057757862) (lf 3277145)) (node (node (lf 5570207763) (lf 1117024663345496176) (lf 5570207763) (lf 5570207763)) (node (lf 33539064504365) (lf 12751994912) (lf 33539064504365) (lf 33539064504365)) (lf 16980517101) (lf 810743599364210734)) (node (node (lf 15100813457) (lf 15235055652) (lf 15100813457) (lf 15100813457)) (node (lf 630859) (lf 114361557975096) (lf 630859) (lf 630859)) (lf 16712114405) (lf 1116994971095728186)) (node (node (lf 3154485291) (lf 9395732492) (lf 3154485291) (lf 3154485291)) (lf 1108004270019068054) (lf 3260685) (lf 9150422824656682041388)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855247898978539700270) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 6493974567954688507918) (lf 95119232770189) (lf 95119232770189)) (lf 136904298930377) (lf 3522861)) (node (node (lf 13624254603) (lf 139654889177142) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286613) (lf 7231871356900223533078) (lf 33538930286613) (lf 33538930286613)) (lf 136904835915977) (lf 3408241)) (node (node (lf 5972893719) (lf 1022395190134030348) (lf 5972893719) (lf 5972893719)) (node (lf 4765294659) (lf 855785095276462116) (lf 4765294659) (lf 4765294659)) (lf 13577312605488510992464) (lf 98965106638900)) (node (node (lf 95119098552483) (lf 16845832248) (lf 95119098552483) (lf 95119098552483)) (node (lf 16040648847) (lf 8560262135479863541828) (lf 16040648847) (lf 16040648847)) (lf 66528440295481) (lf 17047486597))) (node (node (node (lf 1089541) (lf 139653010538542) (lf 1089541) (lf 1089541)) (node (lf 11142328842320922066958) (lf 936853185627815950) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 827491) (lf 3211577)) (node (node (lf 9961448974183116652550) (lf 8855464078357723643962) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11437512781245968695318) (lf 855771900465643546) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 13355938164704931299370) (lf 3391869)) (node (node (lf 12550627475) (lf 1022431474152505358) (lf 12550627475) (lf 12550627475)) (node (lf 12027736542807803314182) (lf 882796790993616934) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 958547) (lf 139650057412660)) (node (node (lf 88859811084653856798556166) (lf 16846094424) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 132506252353737) (lf 2072827) (lf 1117019160485757030))) (node (node (node (lf 204807) (lf 1080981570393604148) (lf 204807) (lf 204807)) (node (lf 1450033) (lf 91263491948564) (lf 1450033) (lf 1450033)) (lf 9003074085041039229092) (lf 3162439)) (node (node (lf 10805715087) (lf 139653278367820) (lf 10805715087) (lf 10805715087)) (node (lf 1531963) (lf 8560036935707285307424) (lf 1531963) (lf 1531963)) (lf 1941613) (lf 123156846125100)) (node (node (lf 2214780943) (lf 1022405086678351898) (lf 2214780943) (lf 2214780943)) (node (lf 7047094345) (lf 120958090969136) (lf 7047094345) (lf 7047094345)) (lf 2056371) (lf 138547525812278)) (node (node (lf 7046897705) (lf 87970325725196) (lf 7046897705) (lf 7046897705)) (lf 134155184308434) (lf 140204511707326) (lf 1008905284120641580))) (node (node (node (lf 1253509) (lf 102259682132022) (lf 1253509) (lf 1253509)) (node (lf 132503030833297) (lf 13153894420) (lf 132503030833297) (lf 132503030833297)) (lf 66527500755045) (lf 3375461)) (node (node (lf 12013756563) (lf 139654621479032) (lf 12013756563) (lf 12013756563)) (node (lf 1423171021246464044) (lf 107762877497376) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 16980484269) (lf 837765197128482862)) (node (node (lf 1335331) (lf 1022425978204897318) (lf 1335331) (lf 1335331)) (node (lf 44535388921869) (lf 1556540) (lf 44535388921869) (lf 44535388921869)) (lf 2072821) (lf 139650460065850)) (node (node (lf 11611234467) (lf 114358605185036) (lf 11611234467) (lf 11611234467)) (lf 1777753) (lf 3178773) (lf 139649520074796)))) (node (node (node (node (lf 1597573) (lf 139649654112302) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 7969714093854136991758) (lf 130303739076749) (lf 130303739076749)) (lf 1558296054108602394) (lf 3457327)) (node (node (lf 11476885643) (lf 1080966172667117626) (lf 11476885643) (lf 11476885643)) (node (lf 93091568025198314593337364) (lf 91269531746326) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 132506789388457) (lf 3359091)) (node (node (lf 3825475609) (lf 1022408384273760268) (lf 3825475609) (lf 3825475609)) (node (lf 8338874188302428700867) (lf 12752027684) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 132507192074417) (lf 1026919680013271092)) (node (node (lf 99517413531813) (lf 1859644) (lf 99517413531813) (lf 99517413531813)) (node (lf 130855844003982) (lf 127556637229126) (lf 130855844003982) (lf 130855844003982)) (lf 13872496543863466033208) (lf 1080989263820882020))) (node (node (node (lf 565253) (lf 1144052855495163950) (lf 565253) (lf 565253)) (node (lf 131403519221927) (lf 114358739402766) (lf 131403519221927) (lf 131403519221927)) (lf 1859779) (lf 3359035)) (node (node (lf 1187857) (lf 9298239979323086733370) (lf 1187857) (lf 1187857)) (node (lf 66524279136297) (lf 91269800181786) (lf 66524279136297) (lf 66524279136297)) (lf 1941707) (lf 3539325)) (node (node (lf 14832378011) (lf 124805710135316) (lf 14832378011) (lf 14832378011)) (node (lf 127008023044291) (lf 118758396592166) (lf 127008023044291) (lf 127008023044291)) (lf 13651122103079349665842) (lf 102263641554998)) (node (node (lf 1035923583082487942) (lf 7674485122781442850828) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1761491) (lf 1711436585663037532) (lf 139653412601861))) (node (node (node (lf 335889) (lf 1080987067951743028) (lf 335889) (lf 335889)) (node (lf 11215841098488869093392) (lf 972874282441244692) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1892455) (lf 3457357)) (node (node (lf 11879456909) (lf 139654620708940) (lf 11879456909) (lf 11879456909)) (node (lf 1414162721943142426) (lf 96767761055776) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 7584194605) (lf 1035922481355735084)) (node (node (lf 221207) (lf 16845586458) (lf 221207) (lf 221207)) (node (lf 14564270279) (lf 936849882932019256) (lf 14564270279) (lf 14564270279)) (lf 9224480056518695862450) (lf 123157785649210)) (node (node (lf 15637749927) (lf 855775198061051916) (lf 15637749927) (lf 15637749927)) (lf 119311441748167) (lf 3383707) (lf 123156845477932))) (node (node (node (lf 1384593) (lf 1135009369000722486) (lf 1384593) (lf 1384593)) (node (lf 1466419) (lf 15570108436) (lf 1466419) (lf 1466419)) (lf 66528037642341) (lf 3539301)) (node (node (lf 1243022085866012676) (lf 139653279383652) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 140200551866543) (lf 7969930276531855818784) (lf 140200551866543) (lf 140200551866543)) (lf 16175194343) (lf 117659422220334)) (node (node (lf 12013838499) (lf 16845684774) (lf 12013838499) (lf 12013838499)) (node (lf 51132727140421) (lf 14496235580) (lf 51132727140421) (lf 51132727140421)) (lf 2007221) (lf 126450682920965)) (node (node (lf 12550758563) (lf 9529622542) (lf 12550758563) (lf 12550758563)) (lf 15101272279) (lf 3293461) (lf 1117010366875762732))))) (node (node (node (node (node (lf 90119) (lf 1144039661221216300) (lf 90119) (lf 90119)) (node (lf 33538393350157) (lf 82472901722126) (lf 33538393350157) (lf 33538393350157)) (lf 136903762043081) (lf 3244321)) (node (node (lf 7379454317793767374980) (lf 15034138678) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12148170915) (lf 6789122477532624715798) (lf 12148170915) (lf 12148170915)) (lf 66528037642281) (lf 3260777)) (node (node (lf 83573018345606) (lf 139654621560952) (lf 83573018345606) (lf 83573018345606)) (node (lf 12416589985) (lf 120957017227296) (lf 12416589985) (lf 12416589985)) (lf 1958119) (lf 1080959577006932014)) (node (node (lf 29140078338083) (lf 101161714024504) (lf 29140078338083) (lf 29140078338083)) (node (lf 100344827939107644646129676) (lf 13960200272) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16712130791) (lf 131955757719664))) (node (node (node (lf 1204363) (lf 9297996778346138517550) (lf 1204363) (lf 1204363)) (node (lf 1062944631225090188) (lf 7674638246268285353998) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 2072797) (lf 3375413)) (node (node (lf 9887797121270329483268) (lf 1080981570796257338) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 101167217918116) (lf 10066821142) (lf 101167217918116) (lf 101167217918116)) (lf 9150666052579048063144) (lf 3424633)) (node (node (lf 14563877015) (lf 1022435872064864268) (lf 14563877015) (lf 14563877015)) (node (lf 11953940561512800755716) (lf 8560081975002093977638) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 132506789224625) (lf 1035926879402246196)) (node (node (lf 8412490009117514285188) (lf 1022435875957178438) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1513254010118275088) (lf 127558113624156) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 136904835801273) (lf 1135032459483644004))) (node (node (node (lf 188423) (lf 1008908583192444980) (lf 188423) (lf 188423)) (node (lf 105015105872015) (lf 10066509844) (lf 105015105872015) (lf 105015105872015)) (lf 107598678076773038304280612) (lf 3244349)) (node (node (lf 2214731789) (lf 15034138700) (lf 2214731789) (lf 2214731789)) (node (lf 11511308765289616048152) (lf 12751945754) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 1958059) (lf 783720902222528556)) (node (node (lf 14765260954) (lf 127558583386132) (lf 14765260954) (lf 14765260954)) (node (lf 5436416071) (lf 104465416290352) (lf 5436416071) (lf 5436416071)) (lf 2007219) (lf 126452763508790)) (node (node (lf 3825541159) (lf 6124994649384040972300) (lf 3825541159) (lf 3825541159)) (lf 14564352197) (lf 139105000128748) (lf 139654620815480))) (node (node (node (lf 79791760605869320014184452) (lf 9150611980239078457396) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879702697) (lf 936849882931986452) (lf 11879702697) (lf 11879702697)) (lf 135805189808295) (lf 3178841)) (node (node (lf 1204243) (lf 17047486678) (lf 1204243) (lf 1204243)) (node (lf 1126004372998013082) (lf 972865486348320800) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 8389500973) (lf 139649519812613)) (node (node (lf 1319065) (lf 124805576097828) (lf 1319065) (lf 1319065)) (node (lf 14564335817) (lf 107764488110136) (lf 14564335817) (lf 14564335817)) (lf 8389566517) (lf 1035930177937129530)) (node (node (lf 15637815465) (lf 7674674273965792755724) (lf 15637815465) (lf 15637815465)) (lf 135804116066455) (lf 3326217) (lf 963872586381869100)))) (node (node (node (node (lf 286731) (lf 1144052855360946220) (lf 286731) (lf 286731)) (node (lf 90673421238057828838834188) (lf 7674539167076483022862) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 15101272217) (lf 3227943)) (node (node (lf 9597722763) (lf 138553498501174) (lf 9597722763) (lf 9597722763)) (node (lf 837768498751226002) (lf 87970996813846) (lf 837768498751226002) (lf 837768498751226002)) (lf 128108608659657) (lf 3539307)) (node (node (lf 1677910037) (lf 1144052859253260390) (lf 1677910037) (lf 1677910037)) (node (lf 12752126112) (lf 91270471270436) (lf 12752126112) (lf 12752126112)) (lf 1958063) (lf 1135002772669693998)) (node (node (lf 88255274378863047984037892) (lf 1022435875017654328) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027382927) (lf 7969930296323065118788) (lf 14027382927) (lf 14027382927)) (lf 16577781975) (lf 136354475319416))) (node (node (node (lf 1597587) (lf 139649654292526) (lf 1597587) (lf 1597587)) (node (lf 11142328842871013457958) (lf 7674674275065304383502) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 123709823844512) (lf 3424567)) (node (node (lf 774698310208405636) (lf 1080987068354396218) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134152768102564) (lf 118757322850326) (lf 134152768102564) (lf 134152768102564)) (lf 9150666052578913616040) (lf 3187075)) (node (node (lf 972878685320454294) (lf 1022399588314824718) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1026930679425286276) (lf 8560118003799113007142) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1085498367919390896) (lf 1135006071070359604)) (node (node (lf 1368103) (lf 1044959922079203408) (lf 1368103) (lf 1368103)) (lf 16175079633) (lf 9187586568371679461560) (lf 1080990363332509798))) (node (node (node (lf 1237127) (lf 123157382529076) (lf 1237127) (lf 1237127)) (node (lf 8781505959783715651726) (lf 10737680404) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 128108474179749) (lf 3227973)) (node (node (lf 5436088337) (lf 17047404620) (lf 5436088337) (lf 5436088337)) (node (lf 16711622825) (lf 6789140497428692369440) (lf 16711622825) (lf 16711622825)) (lf 2056363) (lf 94567060127788)) (node (node (lf 2214813719) (lf 1022405086409916438) (lf 2214813719) (lf 2214813719)) (node (lf 5973286981) (lf 108863462883376) (lf 5973286981) (lf 5973286981)) (lf 2023603) (lf 136348368306230)) (node (node (lf 7046766629) (lf 7674566187574735667212) (lf 7046766629) (lf 7046766629)) (lf 16443449541) (lf 140204511772910) (lf 1144009974406823980))) (node (node (node (lf 1384583) (lf 1144046258827952180) (lf 1384583) (lf 1384583)) (node (lf 132503030833321) (lf 491540) (lf 132503030833321) (lf 132503030833321)) (lf 9076870067985174806694) (lf 3342681)) (node (node (lf 10403111059) (lf 1135039061855010928) (lf 10403111059) (lf 10403111059)) (node (lf 68723570860085) (lf 7305793446681575456800) (lf 68723570860085) (lf 68723570860085)) (lf 16175177901) (lf 810743599498428462)) (node (node (lf 1843361) (lf 16845668388) (lf 1843361) (lf 1843361)) (node (lf 1663171) (lf 118759604551736) (lf 1663171) (lf 1663171)) (lf 2040053) (lf 1116994971229945914)) (node (node (lf 3959791659) (lf 936853185493598220) (lf 3959791659) (lf 3959791659)) (lf 9076770979996205891734) (lf 3293453) (lf 1144016571476688940)))) (node (node (node (node (lf 1138821) (lf 1144013273075974190) (lf 1138821) (lf 1138821)) (node (lf 97318390243469) (lf 6789122473134578204686) (lf 97318390243469) (lf 97318390243469)) (lf 136904298930329) (lf 3359023)) (node (node (lf 10403045515) (lf 117660227043386) (lf 10403045515) (lf 10403045515)) (node (lf 31339638464533) (lf 7305658333195195957270) (lf 31339638464533) (lf 31339638464533)) (lf 136904835915945) (lf 3441009)) (node (node (lf 2214797333) (lf 1022399588180606988) (lf 2214797333) (lf 2214797333)) (node (lf 5570601027) (lf 101166076067876) (lf 5570601027) (lf 5570601027)) (lf 13577312605488510992432) (lf 837768495663366196)) (node (node (lf 99517413499043) (lf 124807723647036) (lf 99517413499043) (lf 99517413499043)) (node (lf 130855844004038) (lf 120959433146436) (lf 130855844004038) (lf 130855844004038)) (lf 66527500640313) (lf 17047486599))) (node (node (node (lf 106501) (lf 1144046258425298990) (lf 106501) (lf 106501)) (node (lf 97318524510375) (lf 12751847438) (lf 97318524510375) (lf 97318524510375)) (lf 843875) (lf 3227961)) (node (node (lf 96216999387275) (lf 9150611983537613340730) (lf 96216999387275) (lf 96216999387275)) (node (lf 11437512780695877238806) (lf 8560009910810986151962) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1958125) (lf 3416479)) (node (node (lf 12550627467) (lf 15234875406) (lf 12550627467) (lf 12550627467)) (node (lf 1468229558448218118) (lf 11140562982) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 958515) (lf 102258474139653)) (node (node (lf 783718705347707014) (lf 15571116136) (lf 783718705347707014) (lf 783718705347707014)) (lf 132506252353681) (lf 2089211) (lf 1135033558256893957))) (node (node (node (lf 335879) (lf 1117010367412633652) (lf 335879) (lf 335879)) (node (lf 26941189365777) (lf 104464745021460) (lf 26941189365777) (lf 26941189365777)) (lf 8707908163813707907236) (lf 3260743)) (node (node (lf 11879456911) (lf 1080990361923141708) (lf 11879456911) (lf 11879456911)) (node (lf 1414163272303001642) (lf 91270202834976) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 7584194661) (lf 1026915281966759980)) (node (node (lf 270359) (lf 1022413882771505178) (lf 270359) (lf 270359)) (node (lf 7047159881) (lf 127555160834096) (lf 7047159881) (lf 7047159881)) (lf 1859795) (lf 17046741046)) (node (node (lf 11342766245) (lf 855774098549407756) (lf 11342766245) (lf 11342766245)) (lf 134154915823812) (lf 1148555360443678910) (lf 8412526040109193527340))) (node (node (node (lf 1384581) (lf 123157785034806) (lf 1384581) (lf 1384581)) (node (lf 16174686377) (lf 13959299092) (lf 16174686377) (lf 16174686377)) (lf 66528037642343) (lf 3391845)) (node (node (lf 14161240211) (lf 139654889914492) (lf 14161240211) (lf 14161240211)) (node (lf 12819325103) (lf 7674737335355692335136) (lf 12819325103) (lf 12819325103)) (lf 7584211047) (lf 837765197262700590)) (node (node (lf 2617548835) (lf 1022435873809694758) (lf 2617548835) (lf 2617548835)) (node (lf 51132458688581) (lf 13153894460) (lf 51132458688581) (lf 51132458688581)) (lf 16980549813) (lf 139650459451399)) (node (node (lf 12550774955) (lf 120955675049996) (lf 12550774955) (lf 12550774955)) (lf 189121973256216) (lf 3195157) (lf 123159665016876)))) (node (node (node (node (lf 1138823) (lf 963872586516086830) (lf 1138823) (lf 1138823)) (node (lf 792728653582860428) (lf 8560009904213916385294) (lf 792728653582860428) (lf 792728653582860428)) (lf 1810525) (lf 3211569)) (node (node (lf 13624369291) (lf 1116994970222952506) (lf 13624369291) (lf 13624369291)) (node (lf 93091568007182266614972436) (lf 96767089967126) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 136904835899593) (lf 3424627)) (node (node (lf 5972959257) (lf 1022413881831981068) (lf 5972959257) (lf 5972959257)) (node (lf 1613893) (lf 114360215797796) (lf 1613893) (lf 1613893)) (lf 132507191877809) (lf 1026919677798285319)) (node (node (lf 125905692598437) (lf 2056252) (lf 125905692598437) (lf 125905692598437)) (node (lf 130855843971214) (lf 8560262142076933308496) (lf 130855843971214) (lf 130855843971214)) (lf 113643491687329514818043960) (lf 1080989263955099748))) (node (node (node (lf 1155205) (lf 98961147215924) (lf 1155205) (lf 1155205)) (node (lf 105015240155279) (lf 118756785979406) (lf 105015240155279) (lf 105015240155279)) (lf 1859747) (lf 3391803)) (node (node (lf 1140973581) (lf 1144046259230605370) (lf 1140973581) (lf 1140973581)) (node (lf 66524279136281) (lf 96767358402586) (lf 66524279136281) (lf 66524279136281)) (lf 1941675) (lf 3383707)) (node (node (lf 14832328845) (lf 124806918242324) (lf 14832328845) (lf 14832328845)) (node (lf 15503909063) (lf 127554489745446) (lf 15503909063) (lf 15503909063)) (lf 2023669) (lf 8926101558)) (node (node (lf 1035923583015338118) (lf 78074720927756) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1728707) (lf 1711436585663037500) (lf 139653412855910))) (node (node (node (lf 598033) (lf 1135030263480287284) (lf 598033) (lf 598033)) (node (lf 11216124826914795094032) (lf 990888681219162132) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 57731273252903) (lf 3539277)) (node (node (lf 14026940557) (lf 139654889177164) (lf 14026940557) (lf 14026940557)) (node (lf 105015911276699) (lf 828750296393383968) (lf 105015911276699) (lf 105015911276699)) (lf 8389501029) (lf 1080958477495304236)) (node (node (lf 221199) (lf 15235022880) (lf 221199) (lf 221199)) (node (lf 15638012103) (lf 12348522552) (lf 15638012103) (lf 15638012103)) (lf 8389599349) (lf 123157785665594)) (node (node (lf 11879653541) (lf 91268860657676) (lf 11879653541) (lf 11879653541)) (lf 135804250415303) (lf 3211529) (lf 1080958476085542956))) (node (node (node (lf 1646737) (lf 139650459451446) (lf 1646737) (lf 1646737)) (node (lf 3691421747) (lf 5903651740395191353366) (lf 3691421747) (lf 3691421747)) (lf 62129454227529) (lf 3359079)) (node (node (lf 1243022086067363844) (lf 1080990369439416422) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 139650796044462) (lf 8560226086891635212320) (lf 139650796044462) (lf 139650796044462)) (lf 17114734831) (lf 123156980342830)) (node (node (lf 11476983971) (lf 1022431476434206768) (lf 11476983971) (lf 11476983971)) (node (lf 44535388872717) (lf 14764703804) (lf 44535388872717) (lf 44535388872717)) (lf 8121147495) (lf 138547391594572)) (node (node (lf 12550758539) (lf 5903633721598635327502) (lf 12550758539) (lf 12550758539)) (lf 14564384969) (lf 3326229) (lf 1135024765385277484))))))
set_option maxRecDepth 524288 in
private def p20493 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x160c0d98c0904651e9e0e189788ba313fc2e845518ade15423b3c6bf0c7a0b5a3b1c5010a55178627e846a8aa306e43e5858509fe16ac29583010ba1133e281826b0a55114e21c856d0932114a0dcc1b9007e01043eb84cf0aa2149c11185e08de70b3415545e18a4e178233dc40107d117862db86e9007e01042f046618d3619ea2f0c98512de08144964551837216dc3c0803f008626c44d2837f1259150635085e100cd06e62a085490f4e1f5c25184c30de614bc3b18c490ece124c22085550aa2133c28885931362258406786610b4e09e40438409024e252c01c89b513560d1c154827304d606b40dc8bcd0305316e33c86a90d7126d64a58039019e0d040188319134a0d3413581b992a6011c4ca811d037225f415881c717e519864d885410a921d9c4b080cf0b2626d41a9811f07521984335c6a10cd60fea434c125010d1d9e4dc87670b5918063578600882f105c0434767825221a2379c7d70f4e0ecc37946fd8ece0bbc39346f38a92150437985ad0a4e1bf45e445e38bc6019a37ec9850aa6152426784c3009e01340288053127225f412683ef045a1bf262cc6690bef1ac42fb4bdf8842234a2f4c5e917be09823f4c2ef0fd1315e3ed82ef0fdd315630381648de70ecc2d385270946104c04384c3009a133c028824d009e26544c28953127225f4158822d0de5314e093810698a30d041d04c4f876e021a317c6a90c5d3136354869f0a79312e61786429893133426187ea98871ac42f449b9825621a607080868fd70134029839a8faf1d8c3d385510a92130c2a0852b0a5216ac62481e501ca1f5c434808717c6014c23587eb0f751f5e3eb88698082010c4dc896f08862692424c2f105de1b223ebc0e50a8215242d581e51892154426185b9010e2f8c011805308d60b3413983010fae1fac3b387270dba062c1778b188fd726e44be845f13551d8e3d385510a92130c2a08c4b0ec61264295852908a616ac22a81e501ca010c04380230faf0794166827303491d8e3d384c310d21d8c0f284a30a551e9e2a484c30a82128429483670b511d8e4348c4b0f4e310c2dc899f04f21d8a3d3c8691896133c26185b90a5e1e9c4cf876301be089416687d70fd621223ebc2ef0fad1d8e166876317921d84177871c8ec71d8c17787208f4f1e943d383b3010d21a662585490a8216ac25184a110d1310e3d287a7187521a64ca899f10d2313414a894a90d3130c2dc87630ec2310c4348086989b1554267854105521f5a434c52f01c60c423ebc72110d21c74178808718761f5c0568224989715542a485b90a82312424c899f05a216b44ca812b0552252c14a886910920c4417882730fad31262a485410b5204b42d547eb85e61faa623c4130b5931161d9852e98871d8c3b08c3a8bc7178c07c86910bf5118e03384630cd9310633586a10cc1182635086088f571ea43d58086987f03640434c3d825a021a61dc27904ee021a61cc1ef05e20b6a61bc26507b7140c12743d387a615141ed4c358b6e162c28285d0894f16d42534c2198421742619c0e5010d19163258644986318c4617c69b0d0930b65e286b29857143c26945c789da171a614c365010d309e23180668c6f1a8431b4c2583c612b231dc6730c75308e1fe842e9843153c171468d8d1a12d260fc4ff0b9d1ad62c685ce8bb7176c35a45dd8bba1acc2df4c1d8b7207ec17b82e69837151c2ad83d48ce31afc33845c98aea172260cc0ef02190fc61df83c100650fae1f8854d07d5305e28084d2982b0dc41b78032982710ec283833f0b1e11ba216c3fd0859304621d843f03711a262ee868909691a2e25a822f0d161adc30c4c0f881e021a606c43d087e00ca605c6bb0cbb1a6c32e4c038a2e185e35a86b70d29137626e8c030a2e185c35f869297d310e42798be898131184603c61b0d071aa43414c0583e208ba601c1ed04b208ba600c4c709860b8a5ffc28305ad2ff60f8828305b9129e21184a697f719c435f86b297f31a6c30e4bf7836e14240dd4bf580a206dc2848bd097e70b14033863908c71a442f1423d80a2118c11e81b8855f01040eb817903510a9e1538547055d2fc602881d9047206da5f7c5f70d62181202dc05d00b602340514b03850a0b8a57fc54f0ab60fa257ecaff16060d5457e4aff86ae0d4c57f4bed88ca0d7c5ee4beb82f2069a57cc57d05512bce0ec81d704412bc65788af3069a2bfa577caef15f20d145794aef86960d445774af186aa0d445784be98b7207dc2694be7825a0dac5f14001802200041904be5838a074c56a4bdd80a22f725f1c05103b6021a5f0c1d105852f7e358861e97bb06ec018834097b7014c1af808697b32c242898b0097af0c0456e4bd586060c1c5a54bd183ae2f425e9c30316712f46028817903752f3e11c8bcd80a207640de46558d5e19525e5c5b70b0a15ce28682fb0ba113c62da84f10ae6171a5e4c2cf05a2021a5e3c369010d2f1635f863c975b16e45d64bb3886a15a42718bb297870a141564bc18872114a2e4c4270b9115ae213856a977f0a14154456b8ad62ef62da85c8896312c416b4bbb82660b725dcc56709ce0bcc2df463f8d6e18fa5dbc28105ad2ed62da85c69767062c2244bb18b720b8a5d7c36509592eb60fb82e69757157c27285be97530a2c0dd45cd859a0aa2253c5750b9912962528085094d) (ReplayFast.packedGroup 6 0x6b235bc1e709511ac6138826d010d1abe077810684c31794312826087870fac1f483c3020d1aa60f882dc8d4f079c25646a18b0a1a6a1ccc4c507311a7618c83408d37142c2e7469986da19e204dc04d013516c600f85b089bb096426e4691886e1f5a347c5b718411a362778c608d0f0c0c5eb4445886a11120c7c03b031d064601d8190831b00ec0c64323807a0c8a190c03d06410c9601e8324814700dc05140a5806e0292053c037014d0416023810481f700e407d40b5808a02d20dac049036903fe01c80fe864f00f419341938076064a07ec03901f903e601c80f8866b012c19a433380960cca19bc04b066d118621b84608cef1adc33b453d8d7e14f233fc6bf0cfd194634886508c171a4430545ed8d2217b2331c6910d0d188e34886228caf1a44331464f8d22195a325c6a10c9d183e350860e8bf31a842fc46338c9618ca315c64b0c55185632586148cf31a6c34646738d361a62337c6a90d4d18a635486288ca71aa433c46498c92194a332c6490cdd196632486648c9b192432c46258ce61892306c6730c19179e358864c802b1abc00a453d8d3a14f225ac68f0969019e2f380668bcb179403345df8bbe019a223c435088d112621a844884eb13bc13a4493887a124a379c04f18a517462db85d08b6b15c437941b98b6a06e25d4c1f3186d171e2da85c6966716dc60f46b58b6e1ad211ec1d904792c3e0eb8bf4960701445fb45c98b6a172252bc04f183127762dc8b028ecf075c5f5476583ba2fb22b9c5b70ae506de02881b6837701440dd41bf80a206fa1a0c0530681174e2db85d28bab16dc2ea45cf8b6e173a2ebc5b70bad06f602881bc834f01040d342eb8b720baa0c1c43f03050c7621e831c88df10ec2374109809e0422086c04f0219042e027810a8177013405d40af807e02ba083c04f020d115621c845488b310e422c446d887611b2235c43b08d511a621d8468834b01040d241ad808206b20d4c041035106ae02081aa865f010c19742e58b720b92173c5b905cd0ba62dc82e888af10e422b445b8872116a2e5c5b50b9517162da85c485c70104171445389d6114a2a8c4ef0aa11c960288c108bb3081c10189d8802b176400a471d8ade16aa376c1511451026e05d80990136134a360cb3f0a262cea34fc14d028e024405746858a86152c2d444e389c6062c105463d8ade311a13ac27504ad189e51b822d167118762c483ed0a8a16b22d9c5890ade10042d645b180560dc462844e18b6214fc2d944cf882e10ca249c35d06c60c7220bc415082d0b8e037802303510a862b784110b51095e2808c4480d306e403b804100d2138412b84cf09260b8c30e8c5d054118760208c5d0372095c5e584e10086114c30e87a900ee133c249806905c61594273850317961dd439a81ef03160a043b38c768c3b095c2a88bcb0dd10b8e135850303f60bdc1258ba905c5095e0208c5d04ad184621b84fb0b0618422eec6db0d9a1b14368843709f6160c0d981f11891095e27081b913ba0a84021845300d2006c03b8257036e17842ee86ed0e3a1c5c392843503e20a0c30e82d68bbb01a403b801b037213844ee82a104ae06dc2f0804308a6177431387010ec21e6c0f68bb7086e18760d9858309f6190c34d861d0d0a14041178c7508c1189e27081b913ba0a8412b85dd09ce09fc2b3806900ee006c0db85e1008610d431386f50e0a07bc16b85830c7a190435f86a90d661a7c6424627837213844ee82a104ae17740c5801b09ce159c0348077036e07b43138bb70c7a1afc2808c768c4f062c2f08041161e1d92308c1b308c10a8601f804118c2212438b82f30da1095e4ee8a570e26139c0218453006a164c2b387390e861b0437881f105022edc21a818b0c7a1afc33a86110c4e111c224820b05360a840e9835104ae04645f94b0d808631ca52bc03f0082177463086c88bbb277401f804118c2159c02184530d8a1b4436b8bb709be17724eecc6f00d201dc00d81b70bc2010401f8c7b0086114c63f8c7919062ccc52b82f30dda1c940d98b0d0412277252bc0410d8a1b2436d81b3161a0a6452b4b3380d201dc00d81b718fa2cca643cc07045d32162e1853d083e0eec2b783d898fb010438887350f5231f43df4b338d8a1b6c0d98b329907010401f8c7b0e861c4c366818b00822c7263fc06900ee006c0db85e1008200fc63d804308a60be463f4c818aca137c2df4c7f80d201dc00d81b700821c4439a87a90eae1ba43df82f318fb062c0d98b0a8bc310ec2f04c7b84e607dc1114c798b0a174263bc4350cea1844223820b18eb11c412a852a95232c4c54882b11615184e34d861298e710341e94c7185720a9a637c0410ae22f0a636c501075e0e7a5dbc1f1176d178624985870bc131ae12a822e98d3062c58d4c678a020ebc2974c65807e006400b8139028517762ee863c87bb0f742ae44e198ca1382379c0410de531965e587ca851f0a3c2ae4c6383e20b5a630c2730451317e0208c5c981301045e14551807e010413281f304451386020870d1812317c2a884930f7213ec238804308a61e9421a85690ea6160c0d984610cfe1afc33a844709c21dfa587c1b3161d30260208c0918bf1cbc62ec2cd054d302602184530f4a062c3728273181131262308c4b05ad3026020803f045126d6263852e92df2fe432147d789f6)) (q (ReplayFast.packedGroup 6 0x11f447f472b88ea11dc47d471f86c20cba137c26f03d214aa331c3610913037c1dc4467855e092a231c1e103510fe6041808109510f962bd8cac80ab011c02a8a0680af118c1fb4055927224dc0258049147628941f2846508ce1c7c02a85a90b560f846914055926e24e40248a25009628ec1f284670e3e03cc02a87c9147d0156395844100aa01245128d15146224dc49c804b14760f94233871f01e61194521845d00b2015c2cb84890cc619b46b183f902111cae02a8049144a3454518804b14760f942328a43055e288c5ee872b147d2f760248a25126e24e40258a3b07ca119c38f80f30f911c7e0258a3b009228941f284651486119c02a8939126e151c2b785791a2a0abc5188a2319e228fc1e78a390e3e27f23b2c4f317810f960248a25009628ec49c89370eca06ec01681811ab60f945ee81089ab7012c51d8049144a1d940dd802d0f9228fc5e88a2300aa15bc2bc8d15146233c4521835f095533c62b7872b8b2e1caa3e4c12719e11d960248a2517a2288c0258a3b010a02043b28a3f07c20d0401781088ecb012451281db14620774521805507ea165c270872b8e560a5c4fe4055809228940258a3b127224dc2be876500aa0f841f28a3f0302356c0dd81bf03ba076c5eb8a431462165c3e44d5b809628ec19f8055809228940258a3b00aa3574092812717ba28c451f84650b2e290a02ac291001201546ae83f913fa356c3344d5d9ac215f40248a25009628ec49c89371ab90fe602a8059024e0fe23b2cd610afa0a440248a25009628ec0048055127224dc2c989fd01f617fc3328d630eca3574092812709c1358e0258a3b00aa01641f083f987f228fa6b0c04b14760d741ac80830afa0f5c6afc3bd0782042238fc29708861c7a6aec109005e03cc233834087cb0f941f3855c9ab717dc07d4bdd810602045ee4d5983b606ea6abc179034932361458c8c9aab11bc6238468888b15842224d478b0a351a6a9c0d518413546292851f09a5353e298830709c135365e48087094613826a5c2730a55332e21d858f077a332a299cc3b0a6314cc25b85309a93048c0844bfb97f610726a3c2f90bad35162de8c190b31350e19f8cc71a760fcc23786f303ba00b40db4d41824a042a69fc67f0d6534f635d86730a2934ee19f858f07d131562a08c5499cb13cc11241f983ea07e4672461f819209740518c430c3d34e614482ac9a6f166c69ac66f0d2d34ce2c784688d6b13fc35a453d84fe14f2698c365065d34be0f782d69a5b05e40db4d2b88fa111c695859a888b11f42224d2b8cee1a92694c56705de16fa656c4f31959349e1dc80d90741349614b818c9a4704942d285a3021203ce07980f10ab9348607480fa996b12a465a84ae83fb0a2c0fe82e89a3f03ec1618d1d8c7617f268dc345062a03e468283209a33066468bc4f308a9345609281db05a5344e0638037008e03a42f14d1182520354614439f8af6116a1ccc399073d192632485f09a1f12b4686c0810831342e07283b89a1301ec20c4d078a7e15341ea4d058c9217fa681c12b083134062d384ac980713646014cff8696150267ec4bd09a2088267dc1e906d6169c25743cf878e0f3c2ae4cf988960cba66fc0d319bd33de227832e81eb03d42ae4cf581d203e22d0c5a1095e12ac2c78419076e0cbc0128c2899e705f40d4460d889e12ba2f7c06300be01940c6860d0bfa17bc676c0fb001a028a009c06300be003c0098cec99e30f840844cef8b4e0b4a676c0a3199e03e2675c0f30219339e67383b899d318342fe4ce789160cba672c2890065338e0ef81a89807300c2de4ce18afa0aa415681e1034d30a60218c2899bf023c0574cdd8afa0fc41eb4adb8186030456d4a15819e031450a4cdb86a626ba4bbc9a712ee117c4d9469d86b21a7266cc1770319335e10b81a699ab151c1744cd38246042a301c0fb0bee180a50cc15b14313346314829c999f17b42fd4ccd81de0422665c57d0ab9332627a8bb4998f141c2c7833f08d130061b584ae976f0bbc5db468f98021a3c5da45778aee2ed2662c1f11775330e0f982249983062c14d4cbf83460ab265ec50b0ba932ee60a84d2997315ec5e04cab8ace139c6554cb78c8a1af42de4cb58b0e11ba651c2f7194532ce18f83869963068c1534caf8b0a15c62b882cd0b5932b60d18454986330c41594cab85e6170a654c571059a2efa653c57d07ad32960ff82e6994707ec4ee4ca183de0bc45ff4c9f83e6098c11245398a7219e22e6c5710b99327626882249937049c085468f896e12fc3474c018a7e151c60085d6993315f41ea4c978af232561ac832e992715e41974c9187fa323e1de83d4991b07f45d84c8b80f60ee2644c123020d32162fb85de9907068c63fc4f308b531f60fb8bb098f70a142ae4c7989be15942de4c7783ee277263ac58f067e0ef41fe83e898e7162c28285ce98df0bdc5fa4c618b7e30b416c4c538a0a162c1ae836b08d131460ee84ae989305b421943d1877a0f42623c1dd036d3116190864900cd30de33f86a29843025c05d4c1f8ade10442d64c198bb61a92608c0ef17ef0494083489383d212a2444c1f705d118960f484ac8bcb22243eb889284bf1794312825e97eb07ec5d84bf38af22f025f6c26904ce021a286c2fb0a1a17525f5c4e50b792f5e2c685728faf163434d46bf83be) (q (ReplayFast.packedGroup 6 0x387e0d984b29c3b0cfc1f54e1b887612944db4e19900a0bcc4304e17898e08925e0c4eb17813856277822491f311f447c44d789ae19e2709c0eb1a3d38462738bb69c1f051c0a680910271383604e81429c1703646104e0980820ab26aac33f0b1e141c6aa4e07867e3552345c54f0bad10de21b84fb03661a2a6ecc5031bb138161af83ea9c0728cc0b08aa68a7b160429e4e018086010422d4dff88e2331a6feccdf028537ee12a82248c5718ac35e433b867637e62c384688467012402282329bef0144029846e9bdf13dc6f744b389ee11dc2bf8460851f11dc2bf859a806300bc018828e85b7107425982da93cb279c1be89e49303135c23e89811bad060e14381829beb14142c5846a829302ac0a441f5943e0584546418383ea060a6f9c041007e087a65fc02f02712dae07a81388af715ec65f49e996d60dfc4f44a1781ba02ba501c157140528065008a8702c2285a500c15702b228026f8c1b3186d37be23b85169a57135c6954ded8b0e11aa349c14d01ba1a7a32cc65900cd0cf6029833d006519fe33f86929bd7049c0844de995fe1bcc1f94c378afe13dc23b8461186e166a6f3c2731bcb13bc297463183e20a0c0d982b3045e2fe43184de3963a08244f84dcb88e2145a223c4df0aca111a330c03300a6372a0c1c197030514561428888888b135c23e86610ce611141be85149bc316fc5ffcc2d17fd377e2778dd183ee0882643c1b3190e37426eec1e9095d30c60d98c311bb711d43084dd983e613bc2694dd78ad211f46e74d379a6e145a33bc4d708e619dc6e84dd58c2a1af2627c3b5189d374e2c181b3186237425dbcd29185a2eda6e8c4730c2134be14082ed1a5d373e15d85810b3535d608b8d74813f133404f4c97877a325a002c04b0009347e08c8d1e99cf0d8467345a186c61682193c34d064d344e0888d129a1f0dac68744dd89f213726e5c5051b950c8e0f383229b6f04646db4db586c236d2276c1e509d935760e18d5c84df13bc1374dcd822e03e2688c1e91a2134960e68d249a0307a46804dc1824e37020d4c1e3035133e61b48cf89b5b0da46d64d7f825635fa6bcc1e11af118360f1860c99df07a46774d9783ba365a66cc1c319b1111626b8444931312e44c44cd783be335a56dc0c515b528560688a149a47034c6914d2d83ae34b202ac04500a9320e2bd8c82837312ec0dc4b0f82f22c3a3b3c0410ecd372e2c58d54813f03d404f81389b570a246d54cc384ca330a599c585166530f60f28c3c9b9314242364dc7865e00ac0574dc583be06926e1c3690a4e079c2574dc187c60422324c57908b10c9e065837f064e19240534dbf810a01fc10b8cd7005202ba65cc1a51972069a191c523043209ea032c06500ba029c3248322816b004405a4dbd897a0e72325c50f073506a622781a8864300f4325854100160c826ddc0d7184136e62938d0a9b6f0a5c07f4063896e131c110401380c6017c0094db58086037c0438db3804a0cba6d8c0df015d250e0f38942813b027c04e84d287130e242694daf81c60ee26d6c5270d4d280e0ac8a029b570a1c0194da98062069a64bcd0707aa0f4c64b83ee870b13941b68421070931ee2dc8c7a9b4f0a1c1448c14981b04dc09a8c0c9a1315142a685ac89db078410f44a789da129a128c07f1a11092612884c7049108c627c823088931aec330844887b709ac1ed4da589b234a26d1c54d0a8a16a267ac10f19e91156275845481ef08040d540f581ee03d26d0c381011602fc0524d9f86ba021a395c72b11fd36760258c548be317c432cc659074d366e2fe8cdd8c760b1a114c36b1add087e10f84bf045100860138021003200b466e4cf786ca33da6b7c12b1add36661448af899df04b46774d9788ca06ea6cac31506651d960d287650351364e065837f0149364604680a49b1f16342e94d8d83d2021a6c5c4bd0741362624c84eb0a55361e30281649b0b0df41904d8383c62f6a6c0c5f901fd35fe1b3842b083133fe0258cfe9afb006401080869af7005c00f8086854b0a94151855c995b310c6564be182320a545f08d1d9a3a03fa18dc31b065d004e03282050026063c304860b0bd617ec051800d01f135e615181a89aef1a74283846a8127024c04a84d29aeb00e40b286050c0e17dc2a0800901f1355e0eb8d568bc700e42f14d738072046c1a985e2977b108c2ba8bbc9ae30ef41f94d6f807e036c0434d6d87160e442694d238a1e348a1cac55f0b7d0e4e1c9839509a535ae06f8095015d18361b2860c9ad303ac62cc11b01f231641fb4d6781de1bca6b2c02901752f1e0e181770321193e1de84010ade0f5a002c64f184e0014199494381ca2f1a340c93d08be250a33bc4470cee1a026b1c097181926262658d62927724ec4b28989053224fa49ac0c11269358e1138967044935861bf80cb014d25ae14a811901f5258e1b38d0a90cf218c433847710c91e9e4b187a712d5357614c8cd89ab7047c08b894495e72bcc0dd4d3581a6348e04780ba9a2b010401f822699e3309c2cb8639058d338e04680a292cf10e421f8ce29277259c4a082931275259e14a829712cd258e0e781c912c52f765ee85de924b031c067892499db15042ef85eb195b17dc6764bdd8bee03fa4c0cd350a2d25c64b88981038a25e24b8c1d3039225c2231c439087e118a3e4c72b11f2) (ReplayFast.packedGroup 6 0x249c067813f0bc603ac4ad49738b2e238a4b4c9a3087210f42a18eb1065e0d642a585af009625a44d34965899610e425c843b087e07044bc81d5039e07244b2897315e6069a4bcc1c1087610fc4c881c7037625e207bc685018e268c74b8cdb01ee35d44a340f793463a5c07b8685018e00dc75a8cdb1d5a36744c540f78a96150c2d78eb101ee25a44a240f78d0a152c2a185af1d6a268c7588e9719b63ab407b89698b2e109447140f7934e075434280c7006e10e421f804b19fe177c2f585f71b9a03fc6db800d052225a407b80a2988307a461443a786a60e9c62083f6923f0334063891e92eb012c02489749d6b047c08e898e926b033c49a4eb3811e025c0a54eb18aae150c1ea468592be268c3428d3d879634f2342c9a31d563ac40b784b9098214a434287c9136d3ac674b89a28c3f0714103822d0c3d3abe2f680a29d5b10e421e8c949cbb048c35746b7821e3972293c4390876149c35b4eab887210f46984ea985e2170a69ec557087210f42a18d3d065d3a9e0918ccc9bff013c0778dfe9d4b1324260839c8f931f244714ea386ce10623e4c43908761f22738c43b087a39c26ffc43f087a00fc6ff472583b208ec392408d811a03240514ea18116028a74fc23f18411dbe0f485a70edd3a7602481c90bbd3a6e2ac85430552259a74cc20919b124ce23a847311d924be499814f02a224ba30bc5170c2e25ba61fc54b087210ec2a18c3f0b5539662358734929f012c1a58c849267253c0ad8932932f07bc662497781ce041a340c997118a396443943fb85fe0c2a07dc97707f619a42fb80fb0d02251a66dccdb06ae0d544d64cdb99b626ca74bc439087a1c7a224c4df0aca112463c4d59887610fc6ac4e95936e268c221896c981b132c2ac8c0c9d27225442282ef10fd1fae26084c90fd53a46212843298af18541074bdf86d62f7a60cc1e90edd2f7e0f38e82933310e421f8d3e932f315c17982f110952486490899706fe26624aacbdf121115462a886e8929b30642cd4931929a24c40aa89549d1f149c1884e8d87ea0f5a606cc0d05d13a2e68e82c29bd30a5c68f4dbd8ab2150c1544d9f8076073462a45f383c617cc1b58cb49b17047c62a4d8392da260c102892a9ac701fc03e84a89a7f077c0d34d3d86c60f5261fc5ad06d61ada5f5c0ef1ac524462d6877986d612a23b9c27f05651dbe1b48e828ed70d9c61f475f896e36f23acc4010b511716272855f08ee34f45f544a38942128c04344238eb21d7c029804d084615d42e284b71b151d663bc8773114e2294488876b0eb20fd435084210ede31b62af8d3e922301340298c6d0ebd229e282858b1bed19361ae8367072d17ce0208d8287e7013c02983f2871b153c6f443898fae229a19ac38d071102d60298d9e80cf019c2a0864d0be602d419a48ed92221f5c4764e8985f232f2117c4fb045d3a1e0f2827a9d0b10845f54ca5817630846524e7186b60d02483c4e71ce1238e48387d711c5135e21a84d69d0710ec21c84aa92df13642df422f9ca206cc4b7822e9d03078c0d34e7f945605545504e7d86560f6273dcc7d0a9e174a6ffc091006513760d78dff09b911ae2be804105550d7e237835f08d5351633c8d44985b30b46404cc389de330a6a5c4ef1a9539e60db82c91c61306660c83949cef14041cb4e7582de0bfc18746238c460972721c4ef04e6390a739c2f90ba1180e074810f0c05096e12d83a50a3139c60f782f11bc1351635d8c7886bf0d7c0f184ae9a87141c6a145238a46134a69fc57f09b211dc6a244b389b212cc69f85bc9cdf035405d4e6d8ade16b2735c50b072d39a61cb8e6786ba0d02732c2731c292dae04e8b6a9cc7333c67a4e61812e04e245dc40d195d229645288ba9b1b0da46c648a58fae229272fc40d086508de1de840107d905fe0ec817f046e06da713c10b020e162407942eb851a0baa62dc6b90b7d0ab62be82ac985732ac179818b1c4e1ae25dfc57d177d111e0fd8c2a83f3111c62d8c788347320c0d1857b065607e272ec0e90bc5386e21c8e1a9a2301346884d0186d634026bcc17d1af1396e1648e5a834713cc64181a3044e15ec19580ab1b5538fe1318e3e89eb109c27a4c4b8506312c7284e43862214bc1648e428b9712dc25f825289eb13d42e54e5b83c60a9a650c4e7194109be139826e9cb30bb44074e5789fe379a432c47708ea219216ec283029e0b72245c48b08ad39560cc8cfc846b06cc11a8dda9ca731e469f8dda9ca30a0c6314e3b8b1e38ea727c319065d32fe0158cbe996702846594cbb8a0232ea607c57907b20f541968c0e9c9b0f541ec840b065d392e0b78e49884a051a5ddc28303de2eea723c56105060aec0c58d2f05da389c3204dcf8ac6373a722c36307b1308e2128c229c870b2c627457789ea15da720c5750b8d38fe0f982209c7b10941de83fd193138ee19f83f29c7301f403d82d29c6f05bc1874e35842208642694e3382de0c42718c31117e20c32717c2731c5d13f627e846c9c5f13bc6334e2d859604ba672c1f719c938ae23b81b309b938a60f88cc49a6714246994e078b1e381a662ccc505ad32861788ca1198b30b42e14cb7996e3312713c6290535389626c85bc9c4701ec13d4e2186720c72668ccd10d7109be0f0806304dd312e0d986410c5e0aca603cbfd1896184211acc070469)))) (q (q (ReplayFast.packedGroup 6 0x172403484b7007e01043468019006a1f2c3728d4705da1dc201ac79305e61b446a386e8803317240218453007e010434682fd003601dc0db85e100321d4c37886cd0e861cfc3a381ed09f6083a00cc27f00ee0bf400d81b70bc2172403484b70086114c01f80410d1a144400c86e90d8a154436b8d470366177458584431669006603b82fd003606dc2e48069096e010c229807500e600fc020807900321eac3c787011a8e06cc3b089db161608141174019808231a200ac03f00821a342e482fd00ea006400d8077002a1ca437087c505e606dc169874f0f121e840c581071521005601f80410d1a01d403b801505a61c4c36485c90e5e1cd401f8041006a212438b82f91bc500d603b82fd003606dc03a801916be2cdc1588107154d005601f80410d1a172417e80750032006c03b8563006a06dc1698789030e1b547398015020e1d843b886d10e720bcc0c58a90830f01dc03a803505a600fc00c801702de0c340a182f9027100d601f80410d1a1ba42e487cb05e60bf4388807500e6006c020807700f206dc3ab82d305762c4c595818b03661eac24587be802b0bf400d803f00821a342e880750032041c03b81b70b9200543a986f11c221b3200ac01705fa01cc05d85c90576160400a86e50d8a0bbc73f8b2b14562514116830516810056140803f006a010402182ed1a5e2a444f18b5b14c6261c5958a2b154219040c38205189a012404580e916820c5c00a83050bea373456f437b860631921bcc37b06f124fe1dc839c845f07c411744a7927e129a2b4c5691981253617e81f103de1b1249fc47d08ea1eba33ecb110cfa2782492c0411622298414c8b488d13095433c467d84122d2233cc2590ceb37cc37246538af212d602080431c02116426a8dca86f70104149829514a50de60208b17053229aa1bbc41f1249083e17984e5086a062c1078bb306ee32ac35d861306f219e21bbc3770706315c25a420f85e6139433a867d0ca61a2430a86b9041e0dec655491b8bb63a121bcc379041d122e275848a8f27010462e884889170104021848a8f0f0bf400d87871aaa1eba3c7c04308a617843cd475d8afa30223a0c03f008223b434686e08dbf0d1435bc0470d6d154636f85e10db50a6e15d827f0535129e23b879a884f157c14c829712990bf617e8781084e0bf45de8794884f129c17e84270f861d743e387cb0abe154474286b90cde1d042c087568e831cd42be80430b32166c1fa82b907ae156c72c44a785fa109c3e1875d0f8e1f2c2af85511d0a1ae433784a68aa301d40398041008601dc03c847108fa19243d544a785fa1d743e38dcf0ead109e17e84270afa15d439a87cb0f1e10843c0442785fa1e0417e85510f96129c3ae8075008601e421383bd0e81109e02184268aa30bf43c487a908421e3c39a85510eba1f1c2b08757194632843ba478f85fa1d743e387890f5215842a8875704fe0aec61547898082010c2bc84eb08b51d7617e80430c9e1e2236ac075008601e429f86d4884f109c1ec47418832109c1e946d58a9a163420c83d685fb0bf449f857285fb00fc00c80170086109436a814302720bf45fa85470ab60f5c03a807917962f5c20c46d5884e10943c9841f084a2f2c48d813d183a1e3c2af875d0daa32843a0494782ba27fa4a2c04114962b3c14c8ade88d7010c2be846b1283156c1ec493f808624f629f854d07b124de55a8a19151124d608e8a689253137c27386d6924f1d4c39782bb0f8924960b7814c9247139c4cb491f883e1f1c2c080410f96157c2de86b90cde31c42ce491d884a2c3248dc2631be52466028804d09a21314129491786b2393a12ec22d04b9097e289835504bd24562128d068f1b000c18f85570a860f623adcc2102851c96063878d0e4a055c48b4725818e1e343ad89250a4e24a406089150e4a24741c7892308be246c0268beb1231246e00184390876010448d879a92331e3406381531231246e221891a8f4f000c18f85570a860f5a3c6c0c1126e1e342a1813f0f23000c18f855707b11e363ad808f017a054c03089588a4f0da4293475b819a247c0ab89511bfe054c4ab4685819a0592001c9a31a7a000a2d7cccf1b2103ee1a38c2681ef0d2c6134061847e02ea02ec0ff0bee361a001c9a31d56000c07b85af000603ec0e480f70d0a018402e81c1087210fc6ac893d123a1e9c23181a7052208043c640fb8006018402e81c101ee1a1421c843f128e03ec23181a7052208043ad89290f1b32b46c3478b81ae3a7a3adc0f7000616be07d8439087e335c6ac897081f735643d340038006249c4d3868513463a5c4d680cf1366356c4a2803919fe256a001ceb113463a5c66d8927126a10e421e832f00e203dc2d78685023e010c21d8425084e30346ba8941127e000c3c8875b0f161e3417784751ab203ea49fc93f1b1524d64d18e970d0a033c0668935124a25fc69a826319bd256e30381650d0924fe6ac8974924f3ab44d145af934610e421e8c951352012c34289a31d2e26bc067811f19b6251c01c805681ef268c74b8cdb0d0a10e421e8eb512ca03dc4d989af019e251c197803906b216bc4d440f7934625943428eb51d2e336c21c843d01ee263c4c6893f019e00e41978359131616be025805681ef3ac44d1896501ee152c2a185af0d0a3ad474b8cdb084a25a44b989ad128a) (q (ReplayFast.packedGroup 6 0xa1466541878ade0f520bec039006e270203cc5890ade1d6203bc27f057615a203ac0150a9e156c1f98e21006501a62be8d38808707ec1254041802a021c61e81e70b5500fe00a804f10d100d62be8301054e0aa40ef817d034d006e00a8693061d006601e837f069a311200ac0150afa006413e8e088033062c034856509be0bf4107831700321bc40f88cc500321d5c107818703160bc401f86cc8033005401a818b00d2137c2be85c90086006470482d70ab6329c1fa891e8033083c0c5801b05e2006200dc0770b02061c15c8015006a01a42be82fd00ea006c02180791c120b5c2ad803f0d8a0f5c61884250832355436d403f802a15f4704854f007e01046f983010bae12dc263822680ef0c5c1078187057200d40c580690aca137c17e87c70e161d3c0f88cc505e21b843a08df31ba60c0461a87b28033083c034818b19021acc5e283730d7219bc0c382b900ee0bf400d81b70aca39442c080190b350dce01a82fd0e1639443a7420f841e0c5e20f82d7802a15f402189411c11083e107818b18f201a2107c015041e1ce401a876d0b020bf437a8775030e0ae403b801b036e062c0348565086a15f402186bb0d7230bc3378c4d1bb60eec4528df508e23a342cf4187802a01041534073985a0b5a034c20f002a01a40398c5f0ed901ce10782fd00d21bd402180150ec2320c3688041073e13ac3b4825909f215f422c847109aa1ce40c5855f0b02300c69b841f057211aa034c01505fa01d4039803f00360104021807700f20dd40348c830f5637cc0db8743054e1a3412a82b9059a37743ce8df509f2061c3cd406986ea062c00a804100860dcc18b839f0dae0bc43a18e510c86191433986bd06f21e84034879d09f209641bb4379872a062a18bc18b002a15f40208043062e1b5c22c86cd0da611c41bc86e10abe160415382b90b36246c3524379802a1b341418041008615f422c8471041e062c17e8793091a177218bc373002a317c18b4377802a16d42a782cd0afa145c23885aa862f062c178837505fa006c03b81b706ee1a541bc837b1ca2191435e85bf0abe0c5c3d0437b8e8613ac3a54379802a15f403a807300ee01e428884f904b2145c25a84710f561e846fa84a686ef062c31f85db1ca216fc2af874e86eb005417e80430e02320c37c86c5129a062c17882fd0de22ffc0c582f105fa1c4400a8bab0e1622ec37f437383160054020804309aa0e7c49443178082010c00a857d08b211c41cf84eb031614dc2af8c6311da190c2468c2f0e9618443d7420f8eba00520c5c0150afa01045e1818b002a01041078317054e0dec5a343178b92062c6f986e505fa1c343b88753041e39443218c2f0f9609643e087890f4a0c5c2c585850f72376c3e243178b92062c6f986e50b920bf438687cb04b21f042e8801500820dec153420f8b92062c00a803f0082087c15386e5041e081c101837b13ad083e2e4877f008600542be8e090ab61dc402082a7059a0f640c5803f043e1b941b6842500ea01e41eb841909d20bf4386875303e21f2c00d84370f721414703418b8316172417e87cb002a15f4039804100ee09ec1538e090602153c2e8418b8b9200540218c83031609cc3e040698b9201a20c5c5c905fa1c3434485c90f4a144403b8079006a12bc2e482fd0e1a13e43e58015003601dc3ae8771036e1d4c0f88df5190e1ee201acc5f002900762b382ef1c51005e2b38e24802b00d400a85c9002e1f2c3e1801d0eea369400b8035002a1f0c17e871103161ba412c801d0eea07c42e487cb05de13e435d86130ce6138c32987a88317062c12a8df283170bf400b8711003a1dd40f885c90f9600d417780150f86136427c807500e601dc03c87950f02083c35d818b09e61eac1b684d6831717243e584d905de1e540c5820f8b921f2c2b3803f06ee170a0c5c78105fa1c440f886bb0ce617243e584d905fa1c4427c807500e600fc020804300ee01e428c851708e2115c3d584d706ea0dcc4f9401d802a005c3e1818b003a1e520c5c2fd0e22095412c8df30dd1007600a80170f860bf438884f9006a01d4039807700f224743e3892504f607dc68a875709e626043d5401785fa005c00e86a10e15007600b820f003a095401a85c904b219d435084d90a16062c5db876c8317351c6f986e0802f0c5c17e801705f2363c37d4017841e005c17e807301760c5c00e825504b20be46f98593006a0bf403a801b00ee06dc16986cd0576062a18bc20f003a09542e482fd062e19e43864317841e136401a8563003a095417e831706f21bd41778de11be625321bcc4d904aa00fc0208259176e087c368431785fa1bc45db8738845f13645db420f802a1a8447685c90f820bf4383801d006a01d40398017003601dc05d81b70e960b4c15d858103160be43b482ef18961e1a0c5ca2d045a2cb200ec035002a0bf40c58cbd003a1c1c17c874b0ed20bbc1178c730f5d0076350869b0082010c29f8079002a01dc2c584ad08b201d4169801d0b1a0d040c584d9006a159c17e8073002e0de42df86bb0ce6083c1d180bb0731083e17e85190a3613e4253870a8317062c2e486a1124d062e2e480150f82172417e870d09f2142c2ea82f90ea61dc40c38c730f71061e2c18630806b1c6c3eb873480330bf4388847108ea37d43824015802a006459987348033) (ReplayFast.packedGroup 6 0x144c12a89f516f6023437a479b884a15f43d0878f8ab62be23c4c3510d6d198e06c8738864b15f457c82a7028e156c0488c9907b236c4207819d07ca36d2005caf90ab61e92003c46903a6144c12a857d0522144457c855b0f5e1e3c0038425001602f4188879903ae1e74331400b8522046407f85fd0c760b1c242859708fa17ec32885f700721ea46138e9d00160c94188879903ae2a6c1e58a94800f11a414881d30f5e1e3c57c855b0a2609542be851107b21ecc00380bd0e720c443cc81d70cc72ab41588b3a800f11a43cd87af15f2156c3d9857d07b20a440e9811901fe17f431d82c7090a17ec2f685f70072144c28887a9184e3a7402580070f121e94331879903ae271c549820701451e2657c87890f32075c54c47898f122bda3d9c2551c651ebe234851304aa14447198af90ab615f41888a770f5b05ac3cec3b90e721e723d5c35719e11ea607f86b70bfa121466e479b82c61e6a3d2c57d029a198c1ec40898146022409c47a18912198c3cec36707ad1e26029878888d311a43cd4789829a1e240a3479b84aa0c423c4c55b0afa04fc04883d9063219e2234c78903af01440b5816715f20a9c5e8854f0ab62c3c0eb8469010e02d41ac8ca68f132dcc3c482550efa0a4453e878f05622cfa3ccc1230f2b366408347938bd617e407e478f82323a2a3c4c1671b32041c559478786ba0f8409384188f0b05ac043453b859214ea3c0c217142d1dfe024804514251df63be877f03a60714597477f8efa2c940e48b428efb071c0ea81d1164d1dd659881c516891dc60e481d515a51db656a81c715c51dae0bc8bf08ed30a5414c8b148ecf0a5417a47619a0a0bf23aec11d1b3d1d6609380b48eaf14fc2a683d68ea7085c6e2459d83b206da28ac28d0719045615f82b5022a1672223c2f718de111c64685148e9f2a0455a815514191d2e49b8151029e28123a3c74702be251a3a3ca0902c229fa3a1ce6301451d063a0874313ee0df44f9474386fe0e045cb4741972627d41c18ba08cfb0d3400845d98cfa08162ec82048e7f27f4524815b148d1ce61b083b88e6b0374743472f8252038c18b472983e610e427984d28e470ef41ff83d6802b013400a471b86c2342a38bc11b023e04845254713804e02ea388c12703b602d40dd8b031b8211a2386c03919d90c6e2278da919ed08f60bc823d06ca113c3b3831b1c691c2e0798d488e0f179415d88ec810302047114181830206ea382cd0907ad1c0e06b80868e0312dc2374031863e34c400180308c6301440ee80868c3b18c430e46ff87620eac04346fb8c9e245c10746318b120fac31885a9067e224a126c4bf096e093418082528887082422185328df301fc042827a846f162411b46f5957e2b242898acc8c63162470285a8848b09141c584d28a671bd4403441596322d6414b8a6c82e70a1c0d3417182e605c431884a3082a10ac299463182e605c431884a3076a353a0c7c1770386063c6748cf48deb1f5c3fc46f1863e000a374c2bb0b021672372c5850ba230d448885aa8dc3020c64546db83c607a415546d9877a109447346d78ab6173236ace4507a91b4e20083fd11c51b460758de88d9b0aac14381b68d9303a44b546c5806e032461346c385d207f42ac828d0d25114e177845284bf074c12f453b8616077c155424f83f60bdc12742d98a760b6232fc36d1d0a10845fd465b812602ba30ac2850af517060b5816709450e1e27283868a6b0edc6244515851a167a224c0dd04f50e1e01b803d06da10841c3420d8b4e0c420f5c1eb0b921eda0f5c1eb0f5a1e1435a87bc83d71df42888449114a136401b803b007a10841b683870cb6197c32e86710c2a1aec74285350ace10743918131050a145417486d903d607ec10682590e0511262e086c3007600f417782f10e461b643be84210892068c3cc45c18f5a136401b803d0efa10841b685c118160e1a358cd5d0532182c2fd84e88d470a5468f4015802a1daa251c015094502d600a80b48a670054299469f802a390a0d1c01503451a5600a8c0e8d27005465d433d802a0cf2346c0150d25198600a86608d130054627467b802a369a33cc0151b5519d600a8c3c8ca700544a14631802a3532309c01517d9178600a869e8bbb005435844cf802a133a20bc015082d175600a89b88b6b005461d459f802a30521f8c01507e115a600a8be28ac300545f34551802a2f6a019c0150065021e00a80868a7b00dc130c20704c108164f68205163511ae6e7846b0d4514de00a8367186508d627d823481f7012c07d425d8186097200ec28100390e362ad838c888f16e4223451b89ce3aa2259c55f096513a60878d2089c703ac4b544d7868a3652030c0d700c112d62be8c7a896309cc6ef44a789ee321a246c5831861122e2c78d4288d7158c29e43218ac234aa04fc4c9013d02961b48db8803300541b581e7137100461bf83210bd602940038011003103ee06780fa88af2bb40ac8a3688a7176c31f8281096234a221bc0150a2a15f409b8bc3032e0fc21f9c04d00a60e621d1c5071bed0e7e5588a4102aa2c1a1cac58f1bed0dee1de8401030d0de61de83ee86ef03a40878d1a86eb047c08e859c855715f4155408d840e02321b9c01517910c5e00a8d8c85fb0c541a2832485af0c546c242a9818e033c4fa420f877a162433d418b8b72))) (q (ReplayFast.packedGroup 6 0x1c09484a50ab60ab422683fb0c4a01c40cd83f10a16024a094c1290015024e2ab855301263832094cc730db102de00385110025002e00383fb03d215f428880b70252002c2a782a302de05ac2a88327067a33ec68083cb0ac21c0422d433d87f6002c05b8511000e04a40f4816b0a9e329c5d783a318510c9e0f4857d19320f6467d8d010656339c1f98c28801702dc1fd80070afa1444005842502821eb4156860d07ae0dac67d8d011a06110466589a5125a267c4d88207064d02de00383fb03d2095428880b7067a0dac67d8d01025a0e5414382a3049a10946aa8418849b15f41ec814d065609321cac33d07f6001c005842507961e3a005c511000e15f400583d8867b02dc00383fb04aa1444653860d055a0a141b28ddd065607a45d7860d061e0b2c12681430cca0bfa126c54f049a01ac23f424d86ca30a46bd8df700c602ba05bc00707f607a42be85110cc20dac67d8d01025a14243c28425079610641ca80870f1e0a2414382a308b612f419e80b7049a365c1c6433d850e0a2433c833d06391e3e096836b0832144467d84411a020a4466589a51296258408b80ff0bf6194417e833f13551e1600383fb03d219841b58e830a2233ec2be83d908961e1435b814c8cc3001c1fd81e90a22329c7558365175e3774284844b0f1e155433086b71c191e3e6538785800e144400543fb8f1e0fea0a2c5570a9a154c284878507e2024c04e81448eb301ac33c46618eb212943308bae8eb3142423746b78a9e155425784ad065614243c280930cf10fee35b8759177e095435083fa8f7b299c4f38a2f0f7a2a8a3dcca6b154a27ac3de8a308f67044c523471183a217fa35bc7590b661adc2888007054e1c445e588e68f3b0ac45f047858a1237da3acc511000e1adc15381e306d62efc12a84ad0eb21d0c45383fa8eb30a9c288800703c61adc1b584ad15f2153c12a85091bee1d0a342cac90d0a2c023a1c31102561e12388c57d084a1034360c60d07b11ade2be86b70b5a153c57c46b78f1e14440038ca70c1a0a9a330c06f065619e2237c54f06ca37dc33c83190656314423745058b6e141404e86608ccb16dc0f48eab06ca18345d78ddd055a229c282844b0656027433c45ff8232347416340a980fe01ac0548ddd03360fc223fc0a90cf107d603585e0802732641e9855b00171834156400784aa0a4400580130dea001c0fa851314ee03ac07e85fb0bda1e720fac29113f229f407580fd0bf617b40468b80800f11fc289800b03ea001c1818b8688ff07d406d81410016004c12a86f5000e04a41488a7d01d603f42fd860b0ca211fc2ff8ba301a22e9c55986c103c202d45ce834705ae1adc5cc81c506c61992360cb8114fa15f41568b230ab6080c6ae86d50ccb15a436045ff88fe0a440058a7d0026095437a80eb01fa17ec328860b03ea036c0a080070252013c2ff8ba70cca1c440f08d6f0eb20d8c5ce82d717311c465c08a7d055a01a459182870406357438886c08ccb0d0c1a3834d007e15a45ce8b9903c20f846bb80691b8117fe0058ba288ff0a440058a7d0026095437a80eb01fa17fc3328ba3174a046c1a983f6814f014c1ac80868027001c0fa8129001604f409d80a70a26074c53b89f516f6032410386af155a1adc3a18343069611fc0458b9b002628f40298b1f01aa078404340a7852227e453e80c917462e9c5c08381040e029c2f585f909d203f44bb8ab28d0b053c55641f580160a445ec81f50a261a1453b478983022f4415646f18afa008437880f28baf1a1453e41f594fa1a145ec410580a21ee2061c0e9020902f61a586b6808b2bbc0fa400b800e15f4288800b084a01143d6854d0db2022628583030bad011600584250a22001c14887b3028601141b383cb077202f406c8c1101121efc06181d3151e1e2457a47bf8072045c3db80ff03a617ec02a8c2706a22ddc4f98aab0f7e28e20fac6b7151d01163d9800b084a144414887c10f52329c39c80bd01b21f0c0be8a4f008a07d23e1c68502b227f23e0c7b30286304400340c3951a2ba450f89d301861efa3dbcab302aa290a022c1d3008a28744ff83570d6d01160e980450f6e0d5c4e88ae715161efe10387bd81161d0a3dcc679006605e415647b78f6e03fc2fd8c270d8a030c4dd47b78236043c54547b380161094288857d0f421ea62a6869b0db11e6e523815513f911a60c180ab07e1002e288800b01c611a4385879386ce0ee2385c0e30e720f4a234c16f00150c961b3842b0771002e288814d01be002c1b383b9000e002c096814d01be051c71e8ccd064a04b41b3856905220b243428015016a2f945848afb151e28841a580c30d6d0c960038147001604b471e8ccd0113293c0ab8a46801705340a3809119320f4c2ad83bf06c236c42bd832e800f15f4148851108d2144c003800b084a022409e814115f2156c3d68a671582279c5ae80eb0f260232044c00708d2144c5b680070a22002c3cd87a9177e0a446cc814315ca29ac4f58b5f022e081c07f85fb0bda0222005c4690a26001c0058b6c81ef012c07b400b864a1444005857d15f2156c3d6400b8a220c940054685822e03fc5f78684864b001c234851316da38f42be8791000e11a4192842b132a29ac48a8b6f0e160d5c55287af81d2316202ec11700b91ea606680c913990c96192814c8f3b) (q (ReplayFast.packedGroup 6 0x34d43ad4045867a00441808c350f120b2c22b808906d6035c05a830700160f2c148826319be050c2d782a9008a01745394045949e2c2456b81c900890aa615480cb13a9116e2be84b709860a9422d445780220c1c1808456872b0e544714465805211360168138864f19e41b7849283af027c325417d850e0ab206dc74b0e9d004619e800b07960f14212851115f2153c008804d01b60c142ea83ff02db174c47340db81ae0a9c6de833d061a08fc3c585f904f602ac0a14011867a002c1e585110022059c0b58305016a036c1b580190c6205f413d8c83064e12a206dc0db00221e64182800b027a05040b58af9050e0a9c19e83cb052214440eb816d04f608044f78a71089a1ef408c80ff0bf617b467180a30116283a226c0bf1469036e0088167067a05ac05a830500160f2c212857d0a22036c1b5801902fa09ec64184af0dca1004473417d9232192a06dc01102ce0cf40b580b50f320c14005813d02822be414382a7079614440eb816d04f6080439f829102fa00e406d846482fb032c4f8416d84c6172c65c401195f20a1c2a7855500162efc6cc8dbd07960a441868605028600440b6836b054e0cf4288813905fe00ac00f817d05fe0a9c2be863d0bba00d4226850b16d505f625784ad089a14120b6c2a71b7a15f413182410bd600d2008c6f3049a38c4148817d0af627140b68e3114ee29ac53e8a7514b2071c008457b849a01720bec24d02fa293c2bd80ff0bee17c2302c13f0de61d1c39f805d0337033c0cd45f9809a19e406b855504f60864108867b07260c722f8caf10efe15842ef45eb889a2daa2d7c04f024e33341ff80868af7046408b810f150d15863b8876c8aa726144c1855c8a1329844f080018dea03ac07e85fb0bda19440008b5089032d245a88b45169a29844f08abf09c6032c1bf85ae88cb01543dc811901fe17ec2f68c2703aa119223fc487090211e4485446f93ea3a8451e446593f235845cc444b9ac2028c0458a3881130134381406794c22b7408b80ff0bf619442f689e100032d5c5a6835506fe00046c940138dea1bb456e401186a20042005c0070a22002c00983e500ce3264232855b077a05340a582ad15f23a9c0b78197060e11fc385844a80cf004c0ce800b07ca15f4033816702de05ac03f855b0a9a0ef457c808911cd0c966bd813880cf004c00583e5029a02b40ce8325032e11bc2be850908fe1b54033812d06211426009800b07ca0534056819d08de051c00380d3062106760ce82c9054d11fe0268eb307e111be10b832488cb02ac64c83d3077e0f04082832f00e211a2192c57d055a0a9c2ad812d00ff0f6436a8db3010d004e009807f01aa3acc05d8ca302ce01342be8cdf02960c9404386d5078204e2192c2c91b3204e206dc0db17460d2c5cd40db86aa0d1c5ce407f802614440b7807f0e1605ac192407f802601fc003846f0a1232641de8ceb08fe036c23245098296001c6b3847f01b6298223fc00713c111be2be8307067a2be42ad8c990daa0fcc2ea446587f6297452d8a5f13f60d4c1c085f11b41112e53080db13c10fee05f80cb144d036e06d85eb0bf233d454f433d83be079415340db94522d446d08b5480ff004c0b380db00fe0cf40038bd4867b15f457c855b0daa06866bd80ae80ff15f4042807f0592156c15383d90342371a126c24d067a032c06289ba867b273c05f8a1a849b031c06780c11379004e009807d0bc1004e009814c83eb28f40aa8aac82db04740888a4481a7304405b4067809a034c043401399be004c1268147012205b4003833d016e051c048824d0026002c0b6833d05960b3414885110e6a0374180822b016a07d4033419b818228f2033c05511c60f1c01c819b151e28845848b0115f6043c242848708ee031403343c78f36293a0fac1f50a6d0e8e56d8a15144d0e5623b88f8867b0b2c16681470a221e1c66683bd0f4a0e62126c1470026001c71e840b081e33340fa808701ba034c05b419b822e03fc2fb860502ca033c5c3416d8afa0a9c57c855b050e0f640d3832b0eb2178203fc2c915f1004e64c855b07a605340a382ad012207d4009807f0bc1004e1df83f103360cba005c5110016004c0b6814d049a169c1b5841319620a9c0f184a902d618c42a883278a0e32d2126c6d7193105b62be80ad02da169c1b5841319620a9c57c81e30ab6021c1ec80251a6105b664c83d30ab60efc67b82ac8027004c005409382d205b404340138afa0b342e682a70ab60a1c1ec844f1d01002e28880930026002c67d8d010af6068c2a783a2828b0dac20c40a995ba2984588811701fe17ec3058651169a2f1c17e8b2908ca2d3a049c1450126001c28882cb00260dac126855b07820ef41568109083205bc724814d0e6a02a461080b6849b004c6808cfb059607a42be83d90c1a09340b7816b064d0936156868d04990516288800a825313642af8616816f28a456e8155153d024e288801306d615f472d84af095a002c096809307b2156c1de82ad083211340cd816f0289024e009836b1cb612b428484af0afa1e44306844b055a1adc2aa846f013a052a005c57d15f20a9c2ad86c0800f0fec166800707f6002c1de809306d604b420c816f0016024c1e38511000e0fec67d8c83078a156c156814d01521782049c00b0a9a0fec05b86d90112002c05b86d90a22) (ReplayFast.packedGroup 6 0xac28485110d4202dc2828c730a22075c09f8cdf012e0f2c1e641d7827e0fba05bc5090ac2144435080b708321a6c2a6853f0a1632f41b385090056144c63985b1015e15c40eb831105f204b465f85550485075e0eb8cfd064e0e822b8c02b07dd02de28486a1005631cc28884311a1e158405b40218a0a00842b0c50d1a69155672681e104810f360eb84a5079a31fa289c25101be10c2015c50d0d4231cc015450998e61a84286802b0a121444282814c8a1331cc350850d00561a6c2a58511042a0dc62128430842b094410a402b8a1635fc01080d5017600ac1b88e6886832a3c0b08a20848b091404d417d82fa0d0220cc367083114161b38429083112b60ab8a84878b280c57541f58f6e2c2205bc3c50f6e02dc28981f4892f030406389be892720cc210882c83eb07d45804481860616aa23fcae5151e0ac456b4469821e0464552445b925e24c222bc513171911461588b60812f0f1437a814f0d0a025c2898ab2889b113453044198dc21062226ca7d0a2629da1fdc13318c10fbe3a383ef1422055454243ef82a2053c503404181ae010204bc097157d0f2624b8086878b2f6456e42158a1616dc010809b017612f4015864d1cce08521d1c091015d06065e88181055505ce57c8173054d0e5e33c8af886832a340ae8ab685a704b41694329810a3432193c69d127908562858214844f12e42658226864b084c10d84d2855312e42658224851312f464e4287896e385a126c3f10af239f401942439afa0c92120c5791a2d0876288886508fa218a10acd271cd5075e1b58c24832b00e401e8037138505f60a98157150500861cc835d004105b61e5814c827304b420c811b810a0b4a07ecd3501b5034e2a38940813b0f04707406999fa0e72025c21d042a06542cf84d28043142c1ce839906de0d02009c0cf06aa3152003c047000d004604e80328017073414b85fe800f012c0248a9680031444148857d000e002c0008011004201a406981390db2329c009814101aa048c3cc816d19a6041c1648d1101ce0a246be80a714c22d5c4f08b53130a2d4407e8ccb065a2d3c01c847f0196046c4a7413980d200042db81390246042c083858d0de104e600080210a2215f400580d30022001c009c29114c2004c5a84069801614442be8001004201a4069c42501b21ce43d483d680d30044000800716a6298454f8b5106a61eba010c00b084a15f428880690272048c0108d5f0f59008603481390246002c09e814100220004003829102d61e6408382c9005a039c14480211afa0cb453089e119c203f41fd82010bf617b4069416d8b9a153c2b84139801601a409e8011000e28a455f815b153d034e67180a30116282a034c011001610942be851100d2034c1888c1102861e841de8cea81a7004400380b6812f2b740a78a9e80d30044003829107462b7402e8a6080230004288801103ca0b2c183809701ea01a406b808904f61d6c026808f08d2085c65380d3055901a600883010002002c2be806907ae15342e986d880d300441838301059601a40a186af015103d6696817d1cf102a651b8aed02aa2aa2034c00b0792025c00883010596079400084250a22037439a80a7042e0ab4034854f0ba602a2069c3290cf102a608383ef11cd025e008830705960794000800b084a14441318ca301a6329c38d80a9009a337c044814306520cb404b8679089a3382069c54d0ae61b62054c26900220b2c0f280010152153465380a7073102a600883070152050c1348ca305960794000800b0afa15cc36c8ca7014e075a054c26904c6004416581e50002068450b80290152153c2a68ce1065a329a054c2630016285c04a801103ca0b2c13480010ae61b6465380a70c950046000800b084a0044070833d15f2153c2ad8ca702ce0c143cc80a707de05b204fc11902362dba033c0cb017e28f2008cbbf0002002c212857d052214446de833d15f23664153854f0ab60a1c653871b00ce050c730824d0b5a183404f89c5149e00dc008805514fa29e40228a6a813f38c4148805d013e1dfc2b08afd00f9027e38b811915c101f601c8bdc80cf155406e821719ae09ec228865b04820c32022c1d50f55004638b89348003002c21280070afa14441e2801100021e841b387ad0772050c06c80d30a22002c212800106ce0ee4035807d00221d0a000c011000e2d44000804d0022002c1e580070522011404f82c90596019c0b5813d010e0dac2844067813e0b2c16682c9008a0004008800b084a001c2be85110286025c033836b1a023a0c0a2818b0b1e04e44c280f480cf0114008800b0796001c1488066813f002c0088001008a2efc6cc809f027a0f2c0038480813f39840a140458022002c003829102822984009cadd019e0172000c011000e2d44008800b07960f1421280070522144402282c9059a0b2c000836b19f6340474181450882163c22d8df7010e05ac4c282a501510006008800b0796001c148801313c2019c530813d0001004e008800b000e050409f8012808b027c005813d000e004402283cb0901027e0088310808b0504188401180161094288896300220c045c3833d08ae035c008830700160f1416580890552050c1ff836b016a0b340228c210afa328c121823b1b92164404f83968553013466f808f042e0c9c15640458022115c06b8307008a))))) (q (q (q (ReplayFast.packedGroup 6 0xc262401180060042122c0030489012e001804a888f000c223423d800608f2231c0030cb50cd6001833488b7000c5b5443f80061a4a21dc0031bb110e600184b48727000c1c94423800635b2152c003054910660018d5081e7000c07943cf80060f3a04dc003013508de001855c824b000c2dc856f0b6608dc0928e2688070b24165868887bf0b2416586fe86ef06cc0aa420d89de07dc1064121896209cc0fb85f9062101262af8e250d7219bc35d867309b231b425984191bde0a3c02481c5074a04820c1c36d09b2389432f85390d75048609085ea820b04140c143518a8e172a116c36704590aa615c86048143028424e4227824212520bdc21102f504562c0811484470f7c30e420d8b721b0a06fc56f0e0902360e686d080830324046400380061e3201ec37d06ed000e0208003007a037c183842281bf118c020c4cb097200f4112804101be130425c852b041901062ac84cb097200f4112843f08723a041568041087612942918222807b0504001c4030552118c2118463000600f44af8949136e24ac392811706a2089c4b38999052208046568e9d1ab225ea211ce9b044d100e154813f0846132406e87a719be285c0138277080637ac22d44c988c610e421f8cd70419108e1548273084a1322154c4250982155c25c8543099a108c295820d01be1e841544423808210e421d84230949088e26584b9044613042a585cf1276360c3ed44cd898212e429784c980821332106c9b70082000c18f8559087210ec74a82ad041a219a231c04117be1e9a221c0e506ce19d221ec12d0029108e60c8e8e844304642b940df8ab210e421f81ab0c4a2be2020c78d01be1e9c221841f0996156421c84b90a862ed409e814105d2108c0208af905c6262449d87210e2a1cc436582830aca0bc4491404181be050402087a70ede0c1c25c844300de132c21c843f044a069c11040418972150c5da87a70996156406f813d05d210f422184230282000c18f804115f23a6c4c4893b0e321cc436582f11241110e3c680df0f4e152c2a1843d003201042d5443d81be050421e843f099612e411284390ab22be40d58552887b132c25c82250b4e189411040df81be152c2a1843d0b56149c3f587a70826037c2a58543087a16ac3d3836b0b6a30fa113c227044110f606f80418f4e04b4001831f0a961304264843b087a150c32784111cce01041d04221800610e44ce89b71256110c4b6420d933a252414c896c81bf12e43d384c108c60d9c106852b0a66142429987a70a96150c10685ab025a12e423184c9099610140a3814d01be08842d881e1002914ce10687a70a96150c2d5846306ce12e4260852b099610a4244853288c708342a585430b5612e426584630a670894312853288c708342a585430b56192c16684628c9712e4265822119be3a92106c20d0f4d189e64d80b68aa7164c2a585570ab2150c2a98949132624ec3884533899612e41118003063e10e4299462580060c7c25c843f03c232e2310c1e30ef114ce74a8d830a65148e26084b90a563064297451d8a3a148a30fc4eb1a7d14a613c84c7097e16d424d852906c22f0230bc3f107a915c62b887748c1f038413d445196721144554411b8106046a07bc1c901ed181623487b286b700e401e8a7484bb125c24e89d4845b0ef41ad836107d214fc39141b5838a08b412e81b50c1e18822a2c6271695102625f89b487db0dfc1d343df8a7e15141f643dd87be0f721a6c34d08122e7c1a88b8e869b0d4c1a6406980c601a224ac119023a29321a6c34d06aa2e521e4c3c91bd910261a783571721101e2048407010d0f2624a83c88bff1da4528829314c917e66bc82e88be3078c0d245eb86a6015a2f4c35b1b5d17562b186e88ba7157c4388567122516662af859885b719fc6f742d985b20b6a2e5c54f0b5917166b184a90aa20da41cc42658a0609946f245b1898239c41d045af8afa2be42bdc54f0b550e5647183950e550f661ec8b4a8117022c30f4573807232142714571838e0744594449d892e02fc51044678e5207cc233426183a2098224dc49d0936021a0bdc17b1a7d023610385e90119158611f82fe8a3f09ac6dd44d38a3e134a192c0dd064a196a2aac1f71cc914b61b484888a4b14046f345138a4a144c17987e88a4b217c42382f10fa9144e40182ed1161134e292827309a5142e1398310808b048402240df81be0e8a284c48902990f6e0fd82f707b51416698871f0a59134e06f865a898b13bc60b44bd897a131429744cd8f92386a008c465197e03bc00844c3940e08b454e44b786d60d9c2984041809a0102256c3390065100e1ff84031af50d0651b8aa902b62b1a05bc0b70681032e065867c88af2f5c64d42d7868a0b5a12ec1c504b9030e08780c28637078c18d425f81a2097a20cc4f70b89055656b8a9d02aa28921ecc457170d0f3626184cd07410f2e402825910690e0e029803307e20c641ec438193ca0e041c18b62864f12dc25f824a8487067c120421583be075e0b981ac812f025c0a984ac812f2ae40ae8a8e80570b341884021993600ac2848c730a221a84010402b8d3615342a5853f0a161a84284809701ba00ac63985b70a22075c2188dad042a02441d187810436084c68b84d306de393210ac02b028d075e34d854b18e610642868214816f05640ab8a06812f) (ReplayFast.packedGroup 6 0x28f41a28db514710286028804f140e054405180a113f9028e4fe82951465028630180c2801b070400681c5146203bc1b480e5007e0c04054400d8692071c02a80a11442045c01b85df0bce310c61385fb1b6e178c03e8a23001a0a440f180a304020c6c0d68a3905bb110417e40ef81de2b7416e844b153e057455f444b81de2b7416e8a9f02c228a453080e916960c0c5a28d53048e2ca4158811301f217d430080c287d30a546cd86c8872f0fa42bc891685bb013c5a5812314c2058c3438b451692397455f8107005e009c1cb8cd3052a0b740af8a2901aa02ec5eb88608817087c143828908cd0b0630382c10cd50b760b78add01df03bc0ab8a9e81df05640a98a29157e058c0778bf7099108c65fb831080cf019c2378067089507ae1468135111105e65e88179160637e20bec36b1cb6021a0a8ca250562281a008c6a10fae05442e4801111ca0c141bb848711dd054621285c90022239201ac40f081616d2008c15b026616ec0be828302a20c0417c83050b6e07ac27f823111c6157c01a8ac50992004201ac2730602144c57c854f006908c618284608023318456283c509aa00420f5c15b026605f4141830105f60be418281eb046220c416e8ac50992116a16ec2ef102a10946cc8e0e846304cc26c848711c6157c63082ef0a4d07ae0ad813302fa0a0c182825503e21aa432186410c8a2fe4339862f0cde1af416e84d909f208c41198c050a2e146405981af036206cc23883551bea07ac239848711c511ce2af81151d0a196216ec15b02fa0a0c09986a90c8a1af4476855f1d0a0b7222dc3e51846189a16ec17d06020c146398bcf05ba06cc46b41f580021f620bec17d03ea056c182845b04e6118447187dd0266157c61c86450d7a146c210888288b707d40ad82fb0bca1364239881b176e116a239c5e5060a121a15bc0f30de505f60a8830102fa0adc2f2445b800221020fac47304f20bec18281f508e63904447403584f209cc182857d006a13ac22d846302850ade2c282b688e717941828473090f1f5c25344738b92223a0adc30105f60be4182815b10ee118423986a110f511ce43c8bbd10fa206439d873704aa1094239855f09f2300c5838b71028e121c242811d18aa13240598a40894f00841f24473884221d2230c42506ef0ebc218415b8d42056a15bc7d7004239b20bec58509cd056e17c82b702fa09e417d830502b607d635a84b919360f920adc2f90fae22a43eb845d179e05f4139830105f60be41828821036613ec56b8b310fce07b4295861b0d0618442cb8b3d1936055454e878b02b505f60be830105f60be4182825518e62f3c452837703e90f96212842e86ef160c16e81b3104a208c2af847709b213dc6018517083e1a5c217866f09950b7656b815302b22af42648a2483eb095445788e3104213640fa42db83b214220fac2db1c3d05f617c869b0b1a14fc0be85c7115505f617c869b0b1622945e7830105f60c1416e837709e212940be893307ca22d20bec17d099207d21bbc2551182209c45e837708ee02c434842dd8d36163429f82fb05f20c1452b810b0102332416e43e588ee11cc45b42dd828e109445842b798e622920adc14f1579054617d82f9060a013c0268051114e054445286f706ee1cf20a8c30105f60be4182852f02a2056c2b5875505de0bc438a86cf195e142c291874c82b7229c0a88749009a013c03780710ea2056c3aa84f109561d1423a81f482b71d443a4804d009e01c417886cf0a161d34353847703e90546453807104aa0b740ad82ef05e214cc0f881510f6a1cb4371850b11da1a9c25383e50f45054615b827302a10ade028804d009e0ddc36e415180d60144026804f00de01c413d86a702a20ddc393415183e201441f280010f621e7c0d98475046a2b540a88c0682b701ac037846102b60adc387446180d601bc3dd82b78aea171c664827a82b707c41418583036613ec295861b0c3218bc31f82b70d520144026815a85bb0a0c4538051009a15ac23087bb0e1e160c0d984fb03e214ac30d86190c5e18fc15b86a902b70b740ad8a1288c30bbc17884610a671bbc363850b00021c22230c2f10b0a07c42998583036613ec295861b0d061184238871c8a67229c37e86dd195e142c29187b08a5f013c182804d0789139e31e8c1f0b6912062e0848089970fd42cc420b89ce132c6ea820a8a5731ac18845278002204a291c7d70041099613285c911990996463877b119e148c44b852b04ca0bc43f8816f0a66232427f869e84cb148c44b888104ca14bc29388cb0abe3782132c5331192233c29188970b6e07bc0f882650fe114ce000852a8a5f14ac46788c70ef6136427388c90fe213fc0b7869e8a5714ac46484d90a46225c42688cf176e1434415452b8a46225c42682ef0ace14ac3f884e703de3784440452b919e231c1d78e5684cb20ac17d82648a4f1a8446745239d12233a28ec5890ade0ef411b45099a5a1b32269c307015113362b38bb905e63342265c4e70b7d1326186878b062112e625c809688772bb40ab8aa885b304cc16c426584ca10ec1c58ba88243155409f8120895b0bdc60e8c6f191a04d409b84ad0a2913162388cc711b11306609886c8973308405b44b59c1602da259c3011761010e28780428007000c28e43dd80060f72192c0030649127600184d2892b)) (q (ReplayFast.packedGroup 6 0x3e40d984c119a508b661a8bcd167206cc42d421b860e0c14116420f83820c1c182820f019a086c116c2db0f3203e210dc29502de204a107c307060a2d820e8c817107a0bcc3e741cb84c60c1c5e5868118de0d442a3854f003216aa0e0c30514e5059669682631aad03e607c8aa882af2d845c485971719048e2bc832d0eca192208fc2e5051a3222084c5ff082903e61588b3881e7127c27040e587220912067c36b0c610336067800982de00160028aa7019a0014553800901ca354c286813d16fe03c62e4895481cb001470140cf95d600140ab8aa6819b0574562400982ae2baa002c0f115d6054c5628a5700122ddc0728b7b01e22bac0848b7d023e033c1d3837d16fe001409f8153158900160788aeb02122df408f800916ee00145bc89ed018e0fb40668b7a801300145bc83e701e22bac0848b7d023e267c48b857901e603945bd835307ee19a42fb835301e22bac0678a6f1b9a00245fb816481cb00145bc80cd81e22bac1c781591465001607c8331000a083c471400582462dec0848b7d069203c4575811f07ee199c32a83330626135c5bb83370cda0394066800481cb070423d81d101ca2e040778cf703962c6a091c10916fa0d240788aeb023e0fdc3338655066e117426b8b770cda195c1988aff133e033c14b83a9038211e42888b810a3a2eba084c0f115d6054c6b38ac481f303c461140cd819a031c0608b4913da086c51940f181e203e40848e5d158904265be8a6f16f60d4c6b440f999a63974562816f01e22df40918a6f045a03ac0718c59069e0d5c1ea8daf16ee2e040e2871e81e305bc4cf810907c20f8c5bc8c8901ce03c41e78a6f16ee08f45af811901f217d432a84d68213048c0848ea7158a0b0406a871308ae239a160c15f146508f61818b7483a32d7c0e681d082cb2bac01c811f18aa2d7c575811f02ca0b0402e41d183a22c6a10dccdf133e084e109821b084507465af899f038e07440ea8b37169208f45c043d586920d3c5bc831916ed01b61de806c879b10940a643c9811e0182072c36101ca00fa07bc1e701ed0e7627b8d36852f033c002400f808e073414b870d09d217bc2fd800f1d5d0e5e21280b881db03b4075841c86ff07fc09b82e686e70004476410b993604340858ceb07aa0f4c01780831925056e65e815b18cd0d1e1a3881e8697109421643478fae20a218bc2cd062217342a78316868b352c1b48de6848b03641224015867e005218dc279032105f621a84df1a890036006817c862f00342734035801a00d218ac00d09010bf6006840285c700341ef42dd801a12b2106c00d04190ade006844285470034294424f801a1cba126c00d0c2d08a600683c88393003420341c5801a126a0e1c00d0499012e006804a835b00342234093801a024a0b8c00d02e1069e0068c40834b003421b41a3801a14da00cc00d003106860068316832300342514163801a1a7a0a8c00d034504960068694822f003421f4111801a08a207dc00d0ca503de0068c288187003430940bd801a177205cc00d099d02960068416814700342cf4087801a0fc2019c00d0065013e0068086809b0dcc006c0a5001a013402780b6801b013400680a307e6013c2158161155d0296051842507ea05bc21740a38f2e1f5c3c140a184b203ba038c4251cbd01be17b83051aa60a1c144839c80db341c647839707a50056663836b182607742c785071bee0ef471d8127010e00541cc80b9091500561de8e3b024e331c200858f0a0e37dc1b58c1303ba021c1d9801518020f34035c5790045019e15d8b4080cb1af46d2405391c605bc1f286d310ad0146287824e804b2b940a98ac280470adc1f18c9a803f0494473400d94660034510801f02760284518804f06060d0200fc9bf001a28840508a3100a228940278a0713fa008c511801f004a0b8c032806a804b00940388053065d01960648bd480a727f40278a07052213a42fd8051144a008c51180a11462043c0068a2100a628ec02a844f148607241a586c517a9007e4df801f0522019200fc04f140e014451280231446007c17140659472013c50384e90bea195402984d71475008e10486b0803f28e40278a07021e03a40298a3b08821d8407c400d80a628ec0288a25004601bc0b1801f00ce288c0d282e30402110403689bf092e27f40a6806b14720c5405181c9038a019452180ef06fe28f400680a5085228fa051c053147628e41a2804f1a26281a035c051144a113c52181c900d501b600f806714460b8c0378023034a0144512821701de071406689fd009e281c0298a3b00d61b7c51c406b80a628ec0278a07089e02f4521406780a228940278a0700ce26fc10486b113f9019e4fe8051144a013c503806d00d601bc03880a2803f0144512804f140e01b4035806f00e227f40338497019a03bc00f8a2301471ac410081a0803f007c3c040678522013c50389fd09d217ec32885ed0bee00e40888163014228c40298a3b00a22894012805501ee290c0518a230546030c2ef8cf714720b740288a25038a03bc0508a3100a628ec011806f034e335c10089bf00ce00346e185a7147d030e0298a3b00da01bc49c8345068e0d2451c8a3d147e113c2d083ce81470a440278a0713fa13a42fd860b007204440298a3b00a22894036806f00aa070c0bb8e99032203ec61389bf0882) (q (ReplayFast.packedGroup 6 0x48c0a54125810e04920c0cca70db20f4a0bdc36901c6013a085c4f904b501b6036810a82f318d4163408f811e084c50b4173991208c20b8c10f04bd05b6000805282cb0bc4066413582de121a088c12f02da04d40ab8409022238b209ac12f02da3a440b8828502ae14c436d8173026a062c4734135825e05b4748831702ae14c42be84ab06ca04d40b24173825e055c29884eb04ae07120b8c12f02ae102417c89dc82db055c25b8317050a04bc29884bd0afa16e457c86db025a013c0b8816d04a105c6097837082db0f7473b416587a2239a0abc2850afa2be415684b305960a8c0bd41358db2329a097c3b3075a2efc08fc2cb0592013a088c28505d230445df40f38232138206fc7d710a901be1248d23049501a60f982250976102a017c069005e07dc09d814118360ba2034c02f00d207dc0f5816f027602ac0a081fd05d2156c2a386d507060e346814069805e07dc034813b05d101a60178069060604ec5d6406982de151c017854f03ee04ec60e82e71a6a0c542d581110a5a078c034402f83ee087c67282871c2a047c06f80f3025e0abc017806f0256059409e816b05d208a42a786210e3901be672821f00de04d40ab8d7906120b7c0a141578b721b6411b41358b4a0c42017c02f029901be2d18310805f07dc10f8ce502ca03cc095812f055e3854143802f02d617ca017c0eb01e6037c09a816b03ee38543c9802f00de0ba209ac0f3081a037a079c1f719ca087c09a8d7902ae03cc06f811f1d22007a09ac31101be07dc1a882e91a1204f40c340f381be03cc270821f19ca07dc09a81659af2055e1818bb0826b037c07984e101be047c0fb8e1519ca087c6bc81f705d230441f2822311cd03ce672821f03c60da40fb8e150952047c144812f19e62ec407980931b5d03ce1f280f311cd04be65480df83ee04bc2a78bb118de0ba406f8e1505120a1c1888d5302de01bc2f483a0825f07dc70a8ce5043e0a1c06f8bbf055e0d7c252812f03d604d464480cd156603bc5b98b3f0f3a29f209ac21f19ca0a1c0fb8e1501be2efc157835f025e05bc1ca412f8622037e08f81f71c2a0a241438ce5043e16e42768d7917620ba41818c6f01be053409782d3034a0a92097c3e50db210e471c811b184224fa06fc21f19ca0a1c0fb8e15023e13b46bc8bb105d204bc1818c110b22037c48b816d07d5037e08f821f19ca0a1c14481f71c2a13b46bc82e9025e16442a6853f0b7207ac09b875705a60f740cb80de825f35e46378d2d06be04bc2c78757025a300423680b5127a1094128412f8c1a245c236411f850e0be408f41239cba053208fc68b18f904660b88e91076e0ed4026411385de033204dc5010135037e18e803280b703a4351401984f209dc02d80190636029c270402f8a8e15ea00cc0830032003c13c827700b6029c06f84e1025e1264197802f0219042618084d2819715e40654085810a048a07fc563053503e627f8d4a81ef005469d40f3998e304c0ee833f002a141c1d08247036e163c1e1807b1ac903ae185800f0619039e064826081c30fe42e24075814601d205ec13505fd029e2088413009d016e13c804d094210446d1856f00b60b4413b83d7014e0236139800f0732147c6fe405b84f20eb4026401984f216cc02684a100f1003e183805b00320234007816f111d023602d816701c20234066800f02de21dc17887dc80b70234066800f02de016c3ee82f31081016e02d800f02de0c1405e868f111d02f604680cd001e17243f0887d05da210a046c16700b60334007816f060e0c1413184f5011a039c05e884316c20a5453940e780b60c1473d40bd986a2f3443b82ef16c203cc59c8107038e039c68f8a72811b003c13980f880b7172402d8305011a31f45d685470ab6059c09e86d50179023602d80eb060a3234066800f060e37142ff87d11bc604ec04640eb860e2efa02dc05b001e0c1c18280eb01ee09ac07cc0010bc903de14880cd05b603ce5b08aa91672044c0e382c30c6a17dc3648a7281d7003c74980cc81c315f41838305191a328c63b89dd050a14ec155860f054634fa065c32d038a2f0202dc3070f32016c72e80cd001e0c1c182808d958e2d84539808d01d60a5468f8d57038e2ce202dce5d019a003c183830500b6107c0a582170119016e1008b6117162b1c0a08a7313e2138c14a8e130bf617b402d40bf94f60a545b8408d94e62d8458e808d158d006619e84f10aee05ca007c1c1060e0c1400c8bbf191a027c0668b6108d22aa4228817f0b3a08ec0b282e7146e2c7409d89f11bc602fc007409f9cba047a00cc019041e059c0618267038203841838305019a2d8408c8295013e032c0298799155203e436481810bfa123c31d8b8d03aa0b1a065cb611342127c2b680f300460d8c05a80f902f2116204fc307060a0334107826704c6006404f81730396042204fc307060a13c42b581088033083c0b380c304ce07040708307060a00640ab8363016a068c0668b61170e2e0c5c28119019500660b3820f04ce07040708307060a006407d80f70aa203345b0809f170e2e0c5c280cb857a0a5406580ff13e217ec0a0865105ae2e2a084c21502e60424029420f8b920c1c1828b61019a070414a820f02de0c1410d822d047a34b42ce8b1d005a05d46448aa90d9217ec3058d2504021a0211ec2951672) (ReplayFast.packedGroup 6 0x3c100826d04e600dc16a804700aa009403c811d018200f452982950ece3604323403d819a00ec14981cd05ea191c31b86090a820b1c01e819319b20d0c2c9848302ea11042578e31167d01e60668a2305260bd43238609007a33640ba8e31144900960668ad105260bd43238609004a00f2023c00f0f16010e1e4814280832b4406389d8807b0a4c0e6818c806f098c00882fe804b33640ba8e3115ad0086180800f15ca00940ac878b1461005626884c7097e0c92004c8e7002a3872003cae5160a01145844005800a010c0754005800a1a84067400582de239c0b78d0306c600dc0a08195001201e4007800d11da0d741a183290086008466985e5000e0afc077800501ce034201bc00902de0034681836300f2010c0698af90e0e2152004c16f0652340c00488e700430bec62981bc801305bc004800d8042239a004c00d001e010c0b7812b028a1df40048b710282001407789eb00822b0a006c16f1a060d741b1812b1d46010c6698aa516da2d9c5b4803d14d500260b7800f008604ac09d813d001a340c751814500f20d8c0698af9001200dc0c58264806f011c01b8741107d011e14a844d0e0d00de47182bb10c2008442e400d8b26029c753816f025604ec0b5800f008615c4077800501c603440648207001a0a1c1148037148e2a942348295195a05e201bc287051203bc00280d1006e15c402380d5132a29ac598810f011628c4610822b19861ca4310879316e6097c5b640d5840e032415483e914b2022c15889fd058a308431c822b0c4503464ef89c513921e744f5400d82d600340b7800501a20352071c16f000a003c0b5800d0276034410f85d901ab07743f382ef0fa5029e05382fb019f05bc47340a782d604ac067816f01a2010c23280a681a305bc17c88e6814f06dc0df83290b0e1c72006c043025600342d7404382de029c0718367009a340c3eb812b014e0adc07183670ad20c0c0278043009a047c00280d1071e15143c3819f09da0742021c00506ce047c0f082b7064e010c0b440d181de078412780e3171a2e145e98b1d08be080c0bb81b5032e28da053c103014e001406a812d060604e42be80d0814f0b3c05340d5801e03bc081812d06060354681836306b608ac15c812e81ab08ac095800f01de040c09683030572058c12480d5059e013c1b1835b025d058e0ed80a782d6029a097c241170e2e34539804702e1040e0b1857d025e04b4181800501a3003c077853113422e1c5c683d9004603441aa81d30bca2aa4023800f01de040c0cf853d13e1067e09d8d350681058e097812d001e0c0c0b58163000a067c3eb853107b220da0cfc1db0a8a065e69a8ca509da065a097c16b025e2f5c007830302c607840ed8327008603340b4ce3f052d058e0e482d2825f04ac164812f01aa0ffc027412f859204ac007812d060609240b580b51a661e22049c093039504b60f4816b025904460978111001e10244ee8303177d05260a482d50476000406688ed05e2058c4064149854a08ea09bc26303e613cc71f82250332067c092c425015a02ac0924119881a0462049c4210fe50216279861503d610945f98243010a0cac0498033026e0522082c421109d021e2128169081e0f3464c80ab077e0f04082808680270dd4009416583ea05947448421047507d674488dc82cb059412a800111c607ac725816f02e61094188839f1c7230820b2c1650f9a07d43f68e89101907d6130822f03e905b618080ee82cb0594066816d0475059665e801105f203bc12c823d02ca0d1a12dc29f1152096c0b2829f1152096c14c82a58226014a14fce8911e90a661b987fd04e60a6447182fd1c650a6629287fc852330441758bf6812f12d404b40af91120ba40a581ff015d09065b08d41155108d60568e64816302c4450415b80323622058c24110ea2264350889f02b631cc28683af09d613bc3af88a5068e226c3f280b103da08d2120c89d026a226203ccd03001e12da018c07900620f5a076c8c3117e03b443f4161950a058450841cf852a01720e0c16f1d2103b6000884b01da109445940ed845a159c07688a103821ae40e741c185760a4413f81c1045a159c314866f053e373c6eb818508e2090445c41cf9d0a08b2076c22d0ace03b41fa85d50d4a176c74288a081db22841168567039e25bc31580ec839f160415d8299064222e42bc8c8f115903b61e9831f045a13642c085670eee25bc07f86bb0d721acc21381cf0cba19bc33885d506da10841c280ed074a35ca096c36b025a013a0e8c5c903a10a8e2e485d28537172424942978b921a0213ac5c9121909862e4880a84b7172447942578b92240a128c5c910bd092e2e48908848f172444a42458b92239211ec5c9107108ee2e48912846f172441e42318b9223da116c5c91189088e2e4890e8437172447742138b92237a107c5c9101d078e2e4887283bb17243ff41cb8b92200a0e2c28d006507062e488c50fde133442541a583b60b4a0d1cacb02be29020cbc5c90a25058e0b7827302c6140c73a417b8fc61f740b7817b08c21f7a0bdc1350fb9059e09b888881f313fc6f380f9068a059c2858275023d059e0b38e5b02f5064626e8c1281e715fc079418b870227a45b240f388ee0e72038c40d075e03cc29a807102d206420b6c2f302d900be1f2800f005d061e0b783e48247)))) (q (q (ReplayFast.packedGroup 6 0x239a035c06b01c9029e1e580ee808f05bc003403f859a15f40008af9014e153c07585b3007d00960f980248043011c01040c38222008200cc0190041030628880ec817b08d401040bb81f2008205cc763004101c60388020816b046401040b39c5e008204dc09b004102b61bb8020814f0c5c010409d841a008204cc15b0041025628886628123352c010408d87b60082045ce650041022624a8020810f141401040838a221c6a040c511010101fe258802080fb045c010407984de0082037c5111a4d01b60dc802080d7148401040698a020082030c4ef0041017e275802080bb14441dc405b8766008202cc3ad004101561d78020809f157c2b38052808f006471b40458ade04f41bd80050499010614581c4807f0c0c00285ac807b0414128403989b6042a013c42103050086066803f004e00e417882ef00421f5c06f82d5007a1fea010c02700720bbc42e803f007204cc013804102a223ec46885650842197c47083bb01ee2f5c37d802111d9010601c802705e2200201fc02700720bc417782d510de2024482803d833a05442be842502de021c0a6809d015a01fa01cc027007a108401c88da807b00e448288f107fa10940b7802d869601b401640399d120e2201bc40d006b05bc0e083b107560134014402d87d60e3c1cf40298622000c075402784ae061c1fe821a804b01bc0344023827e0f4a010c83111fe095c47d8e531119006e16881e50006003c1348bf5018602e405285470a9e0da42d44019800603ac010801b0032046a010c27704f2000c010803f01d50086010800304d6003c07e81428043003c001827904ee147c01081090619008601080830d5d008601f830c803709e400180eb023e006c15b83610045006e00180eb059609e400d8277016a023200dc00f000609cc00d802100471d5c2e881808043006400180eb0042238c007826b01ea107c1658279023e032c15c815704e6069c1ac84fd004609f42a785d1100a224447e8835049612342b28ca11149008e00180eb001e055c1658279023e032c13982ad19c236fc23281428043003c01a82fd1d2100565df82fe80230f145008295078d001e20283e48007005400180110602001c3c580610052009c04c8561021a16e45df82e91b8a08641c98514800f000c00a80110602003c012803d0082001c17f802d0046359c1088cd4800f003c001803d00220c0402282ff177e001c0fe87530285001e00a86af00f6004417f8a5700061dac6098007042e0e8a003c0cd0042003c00a8a4f052a0c045df8039160a0154001876b03be09740918037000e1afc09080e0808b0564012404182b2258201ec003002a0c04131803d005b049c3798795005900f6012800f007a0564527403d801e0054010802504d6098c01e800303be0c040eb876b008205645824041819a0a5402a81cf006f00e41138ad7000e071c227803715e900f606080c504ba2c046d880270d1a041c21286e0804b000c00a876b03be00840668301001e288449c8025144a04740e381d713fa0a540358a3f007a0974020819a805b00b46e2403d807201540228a43089e28e401bc34f00f90096010800f1442000c066821704ba073c4fe4015801e005413882630971005600181df004a00544a98037001e02da01bc0d704f602ec04d80290c3d005601280031a5a008400a81c7001e05540108015038e00940ea8b3f0006077c00780d704f60c8c01b4015800600541808214802b009400780210006077c066801501021be4044803d00b60f1a01ec2b11a5a055200ac025001e0084001827909d600541588d2d006f25f404d8154802b0054012800f0042033402d83c704f21e2c0a7895d01350056012800f00060c0400a800f0006008401b81c71a5a2b5a01bc00f0042033402d8a4e804b003c11f80b6802b1dac23f4003804203340088301001e00dc0018ad10526073401289d5149e00540238a8f01d2347c23f82390b3a00a450b4015801e000c1808011004200dc01e805f004a275402c80cd15a20a4c01d8961160a001c1a9834f06922c0457a8afb002a0c6467c8334808f008400780030602004401b803d004a275406e834312c2049c6b380c3009e011c0f38b0106aa2c22012cad1019a082401282d5054e0a5a01ec09100420334007800315a20a4c01b80110fb60084007800315a20334149801103c600f4066800f00062b4410489d500420a4c4b0803700220c041e48a21018a2c0414b82f700f2029c23f80b3102100f6007800315a2033410489d500420a4c0e680110792015401e8b070842214201ec13f157208845274003806e024400180110129000e01e80cd00061e2c01082930122022c01b801105ee02f4430805d006a061a02ec00f0102041c02e83c6812b0a5c0664003819a00dc008800305ee024414b4043850a0aaa001c00f0286000c01b8a168007003c0a180dd004200f4007808b00220bfc0a1809503fe0ba42a38027008601542dc803707de01e408386f30106020400184551b8e0d343ae4043801e010a045c0c701161e2c1e481531395029e6b581d902fe1064224409186020a9a045c00f04ba00dc0cd80c1008101e617b8d6b008e0b8435784190101011e0078147093a109437c8488808336c40488153142100f6007803d004203340e78a52807b030402083c9144500de01080cd0602) (q (ReplayFast.packedGroup 6 0x170c3598bc50ce20b6201bc00d007e238c020800100c203c447383bd0496007401b8e3f030a07e423a8084806f003400e824b09be159401b8283196e20d2020c00d100a003412582f103de007401b828300e500de0068890803b003447e8033003a00dc00080c3001a054402088e2806f0034019801d11c6157c4488861006e22cc17780430402006c2728c5b008b09fc15d85810c5218bc07f829d056a063c1594043806e238c00680418abe015201bc009019a00860068e18803b00cc01f8037001a239c00688610ace010c279802109b2010400d836d008a22cc177801d0b8620d435d8c9f0cba32cc32740458b261b4c2c4856d0b7207ac28e828b001e028c00185a917d2018c67281a9015601d2021c00d00421364430880505e6010c00c8835133613e40f6804119561aec34c801a808700344308805004222cc697864500c9010600680f0806f003447e403384960036006802d00661a8447140338fae00cc006802d048a214c2af800d005a091474480371146221c48387f680671f5c006802d00663a244514033822600340168032806f02ec006c0cd00023a2401181350fae3a2442982ef1145001664d8037000a10ec0068425009a10c201bc0050051008e01b824b0086011c01b822d048e0a0c12580430476109400083fd0b02078c15d8041056a040401140418002078c099862d0c6618fc3568bfd1776375c0208236808700dc118404184ea04dc107403d82de00a201bc13500671f5c122401b84ca006c3eb8212803700cc01b816f0036121c016401b8036214471e88ce803700f421280b10036237402080b30fe901064428e4711aa15e464888ce807b02c426c82810ace0bbc1fd403791a61f5c132403380323a2400a800f11a600cc2128029018602d471c80090bc100ce74488d300062214019803d0fea096401b88dd02da2efc42882f300cd00f601b8008805700ac00440339d1220ba010c0690131007e00180a080371094038401985ee003a00ac16f001e000c00a80190012007c18180431d1204f400d401f801e033400180ef002a006400482f71d1205bc00f8d350042080c55d815f1445008600c80091d12003c00a816f003e050417b8d350126068a00fc00301de0814402401582de003c17b83031d12005400c80090006008409e81fd0be2029c00f4021801e000c07782f706063a2400a8d2d003200240b580cd0042052c0578d35051a068c644829b098605740b040219cba04ec06882070fb6024c05f401f818602e402f81aa8037033400d80930fb62dc41498b208037033407782031642294c01e8b16803305bc00bce89003d003e00b800f00a20dfc6468044802f0c3c0198021003201440548d670036005c63e403380420044646800f18de099c2ad828d06fe01040fd850f0146094c0198d9700960c72010c0511b76004474482dd11cd003e0288021001e03ac608843a807b0a5401e402180220144004830f027627c407780cd040e04f40498b8a802338dc0b78011001209b413880a500920e5a008c051002236ec010816f003602a2008c0111c6d014660e837f00a239bc04f834080a30b9c26384bf05ca0a3460e8bad0b72050c69a80db020e01ec231401b98221abc04083088023003c0148011084a006a008c00f0052099c65181fb0b720b4c21284330022023c0a6404b8a1e02340288083073500ce019833b037501260018c7d0052151c2a782d101f616a2017c83b176e230a016c16f084a02b2012c04f0b79008e68383d306f20c6464b401794ae323457f837f051a0ce401940119c6e01ac075400980120004061400983ee0024045801900c207ac2dc801100d2022404e807d06de008c72a808680230024008816f0052061c03c82d2802307ac37985b903ee002405e8061002e026c045807f00d20274025813b027e0b4c1cf80110079005e03081ac801300240988025009e0174744802f012200b402c80170d7219bc037402d9d123a14210865f0d761ae41dd865d0cde0e1c024802d01ee222c6e78dd708e2016c474402d82de23ac1fe84250059024674480f1002e1aec35c865d0cde01bc32f83870776239c024808581ee2402037c88504ca0aec6e7828f09890026012804f1d1200bc0f58bad000601bc74284210d76392c32e838702e60024024890080df3a2472588d2805f096c369802f11c50096744805d0476084c2b184db00de088c12382bb1be203cc61b823704aa06bc17b802480df01bc7448c75046101be744824a80bb3a240f180531d1201bc02e885080df3a24430406b8522042202ece890e661084024885918ea21b202dc5791a32021202cc41f1d1207dc078885104260a8c26c88850b020aec02d88d5026e13cc02c882f051613e46f8808511b211c42488d37024a37ea02dce8910a2221421a847d083611aa02ccc7d0006059c0f584f31ba206640e14055916622444838804809b0154001830300b2109417183ab076210bc0268cef05a606940f080b7012e03bc1c782f71b92033424385e11c7e13cc61180c100b60bbc118405b80a608742eb8b0880b30154181800100b202dc06c811b00b9016616882cf016e0e3c1c8838b01b210f404a806f03421d5c150405580b6016408f830300aa1524062806b019a01a4048809705ee0bec14b40c5860602da02ac303016e1a6c02a838f1ae2) (ReplayFast.packedGroup 4 0x2d0401d818917f219cc33785950466004c28c401582f60054742801a802b09fc15d8581002a014435d86b90ce618bc33787731b9e175408a81b1090a015c01c801a804f016c006c023009e136416a800d005e010c013801a805f008c26c8bb705de34a4229804b0d721a94483802e801b003402940278abe13e40f88133004d00ae02c8046804700ac00c8022805700fc01b80330082008c004802b032238ac018402f9bae158c022400d801a00ba02dc00d01810166006814880ab00340e84051801a1b9a026c00d1089012e006881c8093003442c4047801a230a021c00d102d01060068246807f003411d4037801a08da019c00d046100c60068222805700341074021801a21b200ec00d1095005e00687da802b0034375400f801a21aa005c01b003a00cc2b28e850d7218a400680150016003c00480c311c600cc00e889110c220140108076802b003401b88b2801f007400580370882164c01f856f00da005c45183bd0b121b4c018400b801a00dc459800d049600340078003002a00642dc801d0aca224441a84f9003603c402085930086201401588610ade09fc47386d30b1214742d4828b188e355448086771ba606cc149800b14a9010e1b6801d03da05f2020c019001200340534037801a007412584df0aca03c401b886105de))) (q (ReplayFast.packedGroup 2 0x11142ed80248023000c00c80230226016a006c03d0015002627b802118ea0122001c00b02de0034001804702ca00440b680288007000c00580270012005c008801f0085000e005802700220024011804f0006015406640038006008c26c800b02de13e400a81ed04b22ee4179816d041604a456c86bb0d72) (q (ReplayFast.packedGroup 1 0x2c000816f000e000400280348003000401184d90016013c00180190056003415c8011003a013400489070b02005c09b801b001e11f42cd86ab0d4a) (ReplayFast.packedGroup 0 0x4016800a8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20493 : (runProg 6 (evenMask 217) (s20493,get4 s20493 0) p20493).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h45 h47 h64 h74 h78 h91 h94 h96 h102 h103 h106 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u48 := (R u47 (R u45 (R u15 Z2405 15) 45) 47)
  have u43 := (R u47 (R u45 (R u15 Z2414 15) 45) 47)
  have u63 := (R u47 (R u45 (R u15 Z2417 15) 45) 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s20493 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5174 u48 48),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1076,Z6906,Z1076,Z1076⟩,(R u106 Z2271 106),Z3422⟩,⟨⟨(R u68 Z171 68),(R (R (R Z5445 u43 43) u91 91) u102 102),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1242 57),(R Z7179 u31 31),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2679,Z3786⟩,⟨⟨Z493,(R (R Z5846 u48 48) u63 63),Z493,Z493⟩,⟨(R u96 Z1637 96),(R (R Z7478 u64 64) u128 128),(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u117 (R u103 Z2835 103) 117),Z4230⟩,⟨⟨(R u65 Z851 65),Z6486,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1939,(R (R (R Z7768 u64 64) u94 94) u128 128),Z1939,Z1939⟩,(R u57 Z3003 57),(R (R Z4510 u63 63) u102 102)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5228 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1124 u94 94),(R (R Z6945 u64 64) u128 128),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u45 Z2356 45),Z3547⟩,⟨⟨Z228,(R (R Z5531 u63 63) u102 102),Z228,Z228⟩,⟨Z1313,(R Z7238 u94 94),Z1313,Z1313⟩,Z2709,Z3854⟩,⟨⟨(R u4 Z566 4),(R Z5990 u94 94),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1734 u42 42),(R (R Z7563 u64 64) u128 128),(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2897,Z4292⟩,⟨⟨Z905,(R (R (R Z6600 u31 31) u64 64) u128 128),Z905,Z905⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z7839 u64 64) u128 128),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,Z3086,Z4682⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5320 u48 48) u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1164,(R (R Z7033 u64 64) u128 128),Z1164,Z1164⟩,Z2560,Z3593⟩,⟨⟨(R u4 Z339 4),Z5584,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1409,Z7347,Z1409,Z1409⟩,(R u117 Z2742 117),(R Z3915 u91 91)⟩,⟨⟨(R u78 Z693 78),(R (R Z6130 u74 74) u94 94),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1815,(R Z7633 u94 94),Z1815,Z1815⟩,(R u121 Z2931 121),(R (R Z4342 u48 48) u91 91)⟩,⟨⟨Z970,(R Z6733 u74 74),Z970,Z970⟩,(R u121 (R u106 Z2119 106) 121),(R (R Z3182 u61 61) u64 64),Z4714⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z5402 u48 48) u63 63),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1208 u32 32),(R (R (R Z7117 u64 64) u74 74) u128 128),(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2635,Z3691⟩,⟨⟨(R u68 Z377 68),(R (R Z5798 u43 43) u48 48),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1487,Z7439,Z1487,Z1487⟩,(R u53 Z2759 53),Z4178⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R (R Z6348 u64 64) u128 128),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u68 Z1857 68),(R (R (R Z7704 u31 31) u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z2948 57),Z4398⟩,⟨⟨(R u68 Z1010 68),(R (R Z6828 u64 64) u128 128),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2224,Z3353,(R Z5100 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5189 u63 63),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1093,Z6917,Z1093,Z1093⟩,Z2278,Z3491⟩,⟨⟨Z175,(R (R Z5477 u43 43) u91 91),Z175,Z175⟩,⟨(R u121 Z1271 121),(R Z7193 u31 31),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2690,Z3801⟩,⟨⟨(R Z543 u91 91),(R (R Z5852 u48 48) u63 63),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z7488 u64 64) u128 128),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,(R u117 Z2845 117),Z4240⟩,⟨⟨Z875,(R Z6494 u94 94),Z875,Z875⟩,⟨(R u103 Z2004 103),(R (R (R Z7790 u31 31) u64 64) u128 128),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u121 Z3028 121),(R (R Z4618 u43 43) u63 63)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5234 u63 63),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1128 u94 94),(R (R Z6981 u64 64) u128 128),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2491,Z3566⟩,⟨⟨(R u78 Z256 78),(R Z5556 u43 43),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R (R Z7264 u31 31) u64 64) u128 128),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,Z2715,Z3861⟩,⟨⟨(R u68 Z589 68),Z6022,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u106 Z1740 106),(R (R Z7577 u64 64) u128 128),(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R Z2906 u128 128),Z4302⟩,⟨⟨Z914,Z6646,Z914,Z914⟩,(R (R Z2055 u39 39) u48 48),(R Z3099 u128 128),(R Z4690 u63 63)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5334,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1176,(R (R (R Z7067 u64 64) u74 74) u128 128),Z1176,Z1176⟩,Z2585,Z3613⟩,⟨⟨(R u4 Z346 4),(R (R Z5676 u43 43) u102 102),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1431 96),(R (R Z7387 u64 64) u128 128),(R u96 Z1431 96),(R u96 Z1431 96)⟩,(R u117 Z2747 117),Z4126⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R (R Z6166 u64 64) u74 74) u128 128),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u4 Z1827 4),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u121 Z2935 121),(R Z4352 u91 91)⟩,⟨⟨(R u4 Z980 4),(R (R Z6763 u64 64) u128 128),(R u4 Z980 4),(R u4 Z980 4)⟩,(R u106 Z2167 106),(R (R Z3207 u94 94) u128 128),(R Z4727 u63 63)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z5406,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u96 Z1216 96),(R Z7123 u74 74),(R u96 Z1216 96),(R u96 Z1216 96)⟩,Z2660,Z3726⟩,⟨⟨(R u1 Z389 1),(R (R Z5806 u43 43) u63 63),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1498 u94 94),(R Z7451 u94 94),(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u53 Z2763 53),(R Z4186 u63 63)⟩,⟨⟨(R u78 Z797 78),Z6382,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u68 Z1863 68),(R (R Z7717 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z2955 57),Z4406⟩,⟨⟨(R u68 Z1016 68),Z6835,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R Z2236 u111 111),Z3373,(R Z5108 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5193 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1103,(R (R Z6931 u64 64) u128 128),Z1103,Z1103⟩,(R u106 Z2282 106),Z3527⟩,⟨⟨(R u65 Z206 65),(R (R (R Z5493 u48 48) u63 63) u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1288,(R Z7205 u94 94),Z1288,Z1288⟩,Z2696,Z3823⟩,⟨⟨(R u4 Z551 4),(R Z5870 u63 63),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R Z7511 u64 64) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,Z2859,(R Z4250 u63 63)⟩,⟨⟨Z888,Z6526,Z888,Z888⟩,⟨(R u103 Z2013 103),Z7806,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R Z3050 u91 91),(R Z4665 u48 48)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5294 u48 48),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1153 u31 31),(R (R Z6991 u64 64) u128 128),(R Z1153 u31 31),(R Z1153 u31 31)⟩,(R (R Z2504 u111 111) u128 128),Z3577⟩,⟨⟨Z281,(R Z5570 u48 48),Z281,Z281⟩,⟨Z1349,(R (R Z7289 u64 64) u128 128),Z1349,Z1349⟩,(R u53 Z2725 53),Z3868⟩,⟨⟨Z599,Z6038,Z599,Z599⟩,⟨Z1765,(R (R Z7587 u64 64) u128 128),Z1765,Z1765⟩,(R Z2910 u128 128),Z4308⟩,⟨⟨Z922,(R (R Z6672 u64 64) u128 128),Z922,Z922⟩,(R u103 Z2065 103),(R Z3103 u128 128),Z4696⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5362 u63 63) u102 102),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1180,(R (R Z7086 u31 31) u74 74),Z1180,Z1180⟩,Z2605,Z3637⟩,⟨⟨(R u4 Z353 4),(R (R Z5689 u48 48) u102 102),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1439 96),(R (R Z7410 u64 64) u128 128),(R u96 Z1439 96),(R u96 Z1439 96)⟩,(R u117 Z2751 117),Z4134⟩,⟨⟨(R u15 Z707 15),Z6186,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1834 4),(R (R Z7677 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u121 Z2939 121),(R Z4360 u91 91)⟩,⟨⟨(R u4 Z987 4),Z6788,(R u4 Z987 4),(R u4 Z987 4)⟩,(R u106 Z2183 106),(R Z3259 u128 128),(R Z5073 u91 91)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5416 u63 63),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1222 96),(R (R Z7139 u31 31) u74 74),(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2666,Z3733⟩,⟨⟨(R u65 Z427 65),(R (R Z5813 u43 43) u63 63),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1509,Z7462,Z1509,Z1509⟩,(R u117 Z2784 117),(R Z4194 u91 91)⟩,⟨⟨(R u96 Z803 96),Z6402,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R (R Z7729 u64 64) u128 128),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u121 Z2976 121),Z4414⟩,⟨⟨(R u53 Z1038 53),(R (R (R Z6855 u31 31) u64 64) u128 128),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R Z2240 u111 111),Z3380,(R (R Z5129 u43 43) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5208 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1115,(R Z6937 u31 31),Z1115,Z1115⟩,Z2293,Z3538⟩,⟨⟨(R u65 Z213 65),(R (R Z5525 u48 48) u102 102),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1305,Z7221,Z1305,Z1305⟩,Z2703,Z3829⟩,⟨⟨(R u4 Z560 4),Z5966,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u65 Z1689 65),(R (R Z7522 u31 31) u94 94),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2883 u64 64),(R Z4268 u102 102)⟩,⟨⟨Z897,(R Z6546 u94 94),Z897,Z897⟩,⟨(R (R u103 Z2025 103) u111 111),(R (R Z7817 u64 64) u128 128),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R Z3073 u64 64),Z4673⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5310,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1160,(R (R Z7015 u64 64) u128 128),Z1160,Z1160⟩,(R u121 (R u117 Z2538 117) 121),Z3585⟩,⟨⟨(R u103 Z317 103),(R Z5576 u63 63),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1394,(R (R Z7306 u64 64) u128 128),Z1394,Z1394⟩,(R u117 Z2738 117),Z3876⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z6100 u64 64) u128 128),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u103 Z1802 103),(R (R (R Z7604 u31 31) u64 64) u128 128),(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u57 Z2926 57),(R Z4314 u91 91)⟩,⟨⟨Z966,(R (R Z6712 u64 64) u128 128),Z966,Z966⟩,(R Z2082 u102 102),(R u121 (R u117 Z3149 117) 121),Z4702⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z5389 u43 43) u63 63),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1186,(R (R (R Z7106 u64 64) u74 74) u128 128),Z1186,Z1186⟩,Z2610,Z3651⟩,⟨⟨(R u68 Z367 68),(R (R Z5701 u63 63) u102 102),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z7424 u94 94),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,(R u53 Z2755 53),Z4169⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R Z6258 u31 31),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u68 Z1848 68),(R (R Z7688 u31 31) u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u121 Z2943 121),(R Z4376 u102 102)⟩,⟨⟨(R u68 Z1002 68),(R (R Z6805 u64 64) u128 128),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u106 (R Z2187 u74 74) 106),Z3317,Z5085⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5427 u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 Z1228 96),(R (R (R Z7166 u64 64) u74 74) u128 128),(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2673,Z3778⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z5838 u48 48),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u96 Z1583 96),Z7472,(R u96 Z1583 96),(R u96 Z1583 96)⟩,(R u53 Z2810 53),(R Z4206 u102 102)⟩,⟨⟨(R u65 Z840 65),Z6442,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1931,(R (R (R Z7753 u64 64) u94 94) u128 128),Z1931,Z1931⟩,(R u121 (R u106 Z2980 106) 121),(R Z4420 u63 63)⟩,⟨⟨(R u117 Z1059 117),(R (R Z6883 u64 64) u128 128),(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R (R Z2266 u42 42) u43 43),Z3415,(R Z5159 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5176 u48 48),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1087,(R Z6907 u94 94),Z1087,Z1087⟩,(R u106 Z2272 106),Z3424⟩,⟨⟨(R u68 Z172 68),(R (R (R Z5447 u48 48) u91 91) u102 102),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1248 57),Z7186,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2680,Z3787⟩,⟨⟨(R u15 Z499 15),(R Z5848 u48 48),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R u96 Z1638 96),Z7481,(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u117 Z2836 117),Z4233⟩,⟨⟨Z859,(R (R Z6490 u64 64) u128 128),Z859,Z859⟩,⟨Z1942,(R (R (R Z7775 u31 31) u64 64) u128 128),Z1942,Z1942⟩,(R u57 Z3014 57),(R (R Z4596 u43 43) u48 48)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5231,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1125,(R (R Z6958 u64 64) u128 128),Z1125,Z1125⟩,(R u106 Z2386 106),Z3548⟩,⟨⟨(R Z249 u14 14),(R (R Z5552 u43 43) u48 48),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1316,Z7242,Z1316,Z1316⟩,Z2710,Z3858⟩,⟨⟨(R u68 Z577 68),Z6002,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1735,(R (R Z7566 u64 64) u128 128),Z1735,Z1735⟩,Z2898,Z4293⟩,⟨⟨Z908,(R (R Z6626 u64 64) u128 128),Z908,Z908⟩,⟨Z2030,(R (R Z7842 u64 64) u128 128),Z2030,Z2030⟩,Z3088,Z4684⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5325 u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1165,(R (R Z7036 u64 64) u128 128),Z1165,Z1165⟩,Z2576,Z3594⟩,⟨⟨(R u4 Z340 4),(R Z5585 u63 63),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1415 u32 32),(R (R Z7352 u64 64) u128 128),(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u117 Z2743 117),Z3954⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u94 94),(R Z6142 u74 74),(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨Z1818,Z7641,Z1818,Z1818⟩,(R u121 Z2932 121),(R Z4346 u91 91)⟩,⟨⟨(R u4 Z973 4),(R Z6740 u74 74),(R u4 Z973 4),(R u4 Z973 4)⟩,(R u121 Z2125 121),(R Z3183 u61 61),(R Z4718 u63 63)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z5403,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u96 Z1210 96),(R (R Z7118 u74 74) u94 94),(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2646,Z3692⟩,⟨⟨(R u68 Z378 68),(R (R Z5799 u43 43) u48 48),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1495 u94 94),Z7442,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u53 Z2760 53),Z4180⟩,⟨⟨Z758,Z6350,Z758,Z758⟩,⟨(R u68 Z1859 68),Z7706,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z2950 57),Z4400⟩,⟨⟨(R u68 Z1012 68),(R Z6829 u94 94),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2225,Z3355,(R (R Z5101 u63 63) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5190,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1098,Z6920,Z1098,Z1098⟩,(R u106 Z2279 106),Z3493⟩,⟨⟨(R u1 Z176 1),(R (R (R Z5480 u43 43) u63 63) u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1279 121),Z7197,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2693,Z3803⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z5854,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z7491 u94 94),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,(R u117 (R u103 Z2846 103) 117),Z4242⟩,⟨⟨Z882,Z6506,Z882,Z882⟩,⟨(R u103 Z2007 103),(R (R (R Z7793 u31 31) u64 64) u128 128),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u121 Z3036 121),(R Z4649 u48 48)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5249 u43 43) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,(R Z6982 u94 94),Z1129,Z1129⟩,Z2498,Z3570⟩,⟨⟨(R u78 Z262 78),(R Z5557 u43 43),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1338 u74 74),(R (R Z7271 u64 64) u128 128),(R Z1338 u74 74),(R Z1338 u74 74)⟩,Z2716,Z3862⟩,⟨⟨(R u68 Z590 68),(R (R Z6026 u64 64) u128 128),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u106 Z1746 106),(R Z7578 u94 94),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R Z2907 u128 128),Z4303⟩,⟨⟨Z915,(R (R Z6652 u64 64) u128 128),Z915,Z915⟩,(R u103 Z2061 103),(R Z3100 u128 128),(R Z4692 u63 63)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5339 u63 63),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1177,(R Z7071 u74 74),Z1177,Z1177⟩,Z2598,Z3620⟩,⟨⟨(R u4 Z347 4),(R (R Z5677 u43 43) u102 102),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1432 96),(R (R Z7394 u64 64) u128 128),(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R u117 Z2748 117),Z4128⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u94 94),(R (R (R Z6168 u64 64) u74 74) u128 128),(R (R u78 (R Z703 u74 74) 78) u94 94),(R (R u78 (R Z703 u74 74) 78) u94 94)⟩,⟨(R u4 Z1828 4),(R (R (R Z7659 u31 31) u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u121 Z2936 121),(R Z4354 u91 91)⟩,⟨⟨(R u4 Z982 4),(R (R Z6778 u64 64) u128 128),(R u4 Z982 4),(R u4 Z982 4)⟩,(R u106 Z2173 106),(R (R Z3208 u94 94) u128 128),(R Z4730 u63 63)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5407 u63 63),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 Z1217 96),(R (R (R Z7127 u64 64) u74 74) u128 128),(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2661,Z3727⟩,⟨⟨(R u1 Z392 1),(R (R Z5810 u43 43) u63 63),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1499,(R (R (R Z7452 u64 64) u94 94) u128 128),Z1499,Z1499⟩,(R u117 Z2780 117),(R Z4187 u63 63)⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z6394,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u68 Z1864 68),Z7719,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2973 121),Z4408⟩,⟨⟨Z1023,(R (R Z6838 u64 64) u128 128),Z1023,Z1023⟩,(R Z2237 u111 111),Z3375,Z5109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5201 u48 48),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1105,Z6933,Z1105,Z1105⟩,(R u106 Z2284 106),Z3531⟩,⟨⟨(R u65 Z207 65),(R (R Z5505 u63 63) u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1299,(R Z7217 u94 94),Z1299,Z1299⟩,Z2697,Z3826⟩,⟨⟨(R u4 Z554 4),(R Z5872 u63 63),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1659,(R Z7512 u94 94),Z1659,Z1659⟩,Z2878,(R Z4254 u91 91)⟩,⟨⟨Z890,(R (R Z6530 u64 64) u128 128),Z890,Z890⟩,⟨(R u103 Z2016 103),(R (R Z7807 u64 64) u128 128),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z3052,(R Z4666 u48 48)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5296 u48 48),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1154 u31 31),(R (R (R Z7000 u64 64) u94 94) u128 128),(R Z1154 u31 31),(R Z1154 u31 31)⟩,(R Z2506 u128 128),Z3579⟩,⟨⟨(R u15 Z289 15),(R (R Z5571 u48 48) u63 63),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R Z1363 u31 31),(R (R Z7292 u64 64) u128 128),(R Z1363 u31 31),(R Z1363 u31 31)⟩,(R u53 Z2735 53),Z3873⟩,⟨⟨(R u45 (R u15 Z615 15) 45),Z6042,(R u45 (R u15 Z615 15) 45),(R u45 (R u15 Z615 15) 45)⟩,⟨(R (R Z1787 u39 39) u43 43),(R (R Z7588 u31 31) u94 94),(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,(R Z2911 u128 128),(R Z4309 u63 63)⟩,⟨⟨Z935,Z6682,Z935,Z935⟩,(R u103 Z2066 103),(R Z3104 u128 128),Z4698⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5383 u43 43) u48 48),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1181,(R (R (R Z7094 u64 64) u74 74) u128 128),Z1181,Z1181⟩,Z2607,Z3641⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5692 u48 48) u63 63) u102 102),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1444 u91 91),Z7412,(R Z1444 u91 91),(R Z1444 u91 91)⟩,(R u117 Z2752 117),(R Z4142 u102 102)⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R (R Z6232 u64 64) u128 128),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u4 Z1836 4),(R (R Z7681 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u121 Z2940 121),(R Z4362 u91 91)⟩,⟨⟨(R u4 Z989 4),Z6791,(R u4 Z989 4),(R u4 Z989 4)⟩,(R u106 (R Z2184 u74 74) 106),(R (R Z3260 u111 111) u128 128),(R Z5079 u43 43)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5417 u63 63),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 Z1223 96),(R (R (R (R Z7144 u31 31) u64 64) u74 74) u128 128),(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2667,Z3756⟩,⟨⟨(R u65 Z428 65),(R Z5814 u43 43),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1518,Z7466,Z1518,Z1518⟩,(R u117 Z2786 117),(R Z4196 u91 91)⟩,⟨⟨(R u96 Z804 96),Z6406,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1925,(R (R Z7732 u64 64) u128 128),Z1925,Z1925⟩,(R u121 Z2977 121),Z4416⟩,⟨⟨(R u117 Z1053 117),(R (R Z6862 u64 64) u128 128),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R Z2241 u111 111),Z3385,(R (R Z5131 u48 48) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5215 u48 48) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1118,Z6940,Z1118,Z1118⟩,(R u47 (R u45 Z2296 45) 47),Z3539⟩,⟨⟨(R u65 Z214 65),(R Z5526 u102 102),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1310,Z7222,Z1310,Z1310⟩,Z2704,Z3830⟩,⟨⟨(R u4 Z561 4),Z5974,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1692 65),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2885 u64 64),(R Z4278 u43 43)⟩,⟨⟨Z899,(R (R (R Z6565 u64 64) u94 94) u128 128),Z899,Z899⟩,⟨(R u103 Z2026 103),(R (R Z7822 u64 64) u128 128),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R Z3074 u64 64),Z4674⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5311 u63 63),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1161,(R (R Z7021 u64 64) u128 128),Z1161,Z1161⟩,(R u121 (R u117 Z2544 117) 121),Z3586⟩,⟨⟨(R Z328 u79 79),(R Z5580 u63 63),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1398,(R (R Z7319 u64 64) u128 128),Z1398,Z1398⟩,(R u117 Z2739 117),Z3877⟩,⟨⟨(R u78 Z680 78),(R Z6114 u74 74),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u103 Z1803 103),(R (R Z7622 u64 64) u128 128),(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u57 Z2928 57),(R Z4315 u91 91)⟩,⟨⟨(R Z967 u91 91),Z6716,(R Z967 u91 91),(R Z967 u91 91)⟩,Z2083,Z3158,Z4704⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z5398 u48 48),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1192,(R Z7112 u74 74),Z1192,Z1192⟩,Z2611,Z3671⟩,⟨⟨(R u68 Z371 68),(R (R Z5704 u63 63) u102 102),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1471 u31 31) u61 61),Z7428,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,(R u53 Z2756 53),Z4170⟩,⟨⟨(R u15 Z716 15),Z6274,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1851 68),(R Z7689 u94 94),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u121 Z2944 121),(R Z4393 u48 48)⟩,⟨⟨(R u68 Z1004 68),(R Z6808 u94 94),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u106 (R Z2188 u74 74) 106),Z3331,(R Z5087 u63 63)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5428 u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1231,(R (R (R Z7169 u64 64) u74 74) u128 128),Z1231,Z1231⟩,Z2675,Z3780⟩,⟨⟨(R Z464 u42 42),(R Z5839 u48 48),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u96 Z1588 96),(R (R Z7473 u64 64) u128 128),(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R u53 Z2819 53),(R Z4218 u43 43)⟩,⟨⟨(R u65 Z843 65),(R (R Z6446 u64 64) u128 128),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1933,(R (R (R Z7758 u64 64) u94 94) u128 128),Z1933,Z1933⟩,(R u121 Z2981 121),(R (R Z4480 u43 43) u102 102)⟩,⟨⟨(R u117 Z1064 117),(R Z6889 u74 74),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R (R Z2268 u42 42) u48 48),Z3417,(R Z5161 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5177 u48 48) u63 63),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1088,(R Z6908 u31 31),Z1088,Z1088⟩,Z2274,Z3470⟩,⟨⟨(R u68 Z173 68),(R (R (R Z5453 u63 63) u91 91) u102 102),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1268 121),(R (R Z7187 u64 64) u128 128),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2683,Z3789⟩,⟨⟨(R Z517 u43 43),(R (R Z5849 u48 48) u63 63),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u96 Z1640 96),(R (R Z7482 u64 64) u128 128),(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u117 Z2843 117),Z4234⟩,⟨⟨Z864,(R (R Z6492 u64 64) u128 128),Z864,Z864⟩,⟨Z1945,(R (R (R Z7781 u31 31) u64 64) u128 128),Z1945,Z1945⟩,(R u121 Z3026 121),(R Z4601 u43 43)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5232,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1126 u94 94),(R (R Z6970 u64 64) u128 128),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u106 (R u78 Z2387 78) 106),Z3550⟩,⟨⟨(R Z250 u14 14),(R Z5554 u43 43),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1329,(R (R Z7247 u64 64) u128 128),Z1329,Z1329⟩,Z2713,Z3859⟩,⟨⟨(R u68 Z580 68),Z6006,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1736 u42 42),Z7567,(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2901,Z4294⟩,⟨⟨Z911,(R (R Z6628 u64 64) u128 128),Z911,Z911⟩,⟨Z2046,(R (R Z7848 u64 64) u128 128),Z2046,Z2046⟩,Z3094,Z4686⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5326 u63 63) u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1169,(R Z7042 u74 74),Z1169,Z1169⟩,Z2581,Z3596⟩,⟨⟨(R u4 Z341 4),(R Z5586 u63 63),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1419 u32 32),(R (R (R Z7361 u64 64) u94 94) u128 128),(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R u117 Z2744 117),Z4122⟩,⟨⟨(R u78 (R Z700 u74 74) 78),(R Z6150 u74 74),(R u78 (R Z700 u74 74) 78),(R u78 (R Z700 u74 74) 78)⟩,⟨(R u4 Z1822 4),(R (R Z7642 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u121 Z2933 121),(R Z4348 u91 91)⟩,⟨⟨(R u4 Z976 4),(R (R (R Z6747 u64 64) u74 74) u128 128),(R u4 Z976 4),(R u4 Z976 4)⟩,(R u106 Z2163 106),(R Z3205 u128 128),Z4722⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5404,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1212,(R (R Z7119 u31 31) u74 74),Z1212,Z1212⟩,Z2649,Z3696⟩,⟨⟨(R u68 Z379 68),(R (R Z5800 u43 43) u48 48),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1496 u94 94),(R (R Z7443 u64 64) u128 128),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u53 Z2761 53),Z4182⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z6358,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u68 Z1860 68),Z7708,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2951 57),Z4402⟩,⟨⟨(R u68 Z1013 68),Z6831,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2230,Z3357,(R Z5103 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5191 u63 63),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1099,(R Z6923 u31 31),Z1099,Z1099⟩,(R u106 Z2280 106),Z3495⟩,⟨⟨(R u1 Z180 1),(R (R Z5490 u48 48) u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1280 121),Z7200,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2694,Z3806⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z5862 u63 63),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z7492 u31 31),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,(R u117 Z2847 117),Z4246⟩,⟨⟨Z885,Z6510,Z885,Z885⟩,⟨(R u103 Z2009 103),(R (R (R Z7796 u31 31) u64 64) u128 128),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u121 Z3037 121),(R Z4653 u48 48)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5251 u48 48) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1135,(R Z6983 u31 31),Z1135,Z1135⟩,(R Z2502 u111 111),Z3574⟩,⟨⟨(R u78 Z268 78),(R (R Z5558 u43 43) u63 63),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R Z7282 u64 64) u128 128),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,Z2717,Z3864⟩,⟨⟨(R u68 Z592 68),(R (R Z6028 u64 64) u128 128),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u106 Z1752 106),(R Z7579 u31 31),(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2908,Z4304⟩,⟨⟨Z916,Z6654,Z916,Z916⟩,(R u103 Z2062 103),(R Z3101 u128 128),Z4693⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5354 u43 43) u102 102),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1178,(R Z7077 u74 74),Z1178,Z1178⟩,Z2599,Z3633⟩,⟨⟨(R u4 Z351 4),(R (R Z5678 u43 43) u102 102),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1433 96),(R (R Z7397 u64 64) u128 128),(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R u117 Z2749 117),(R Z4130 u91 91)⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u94 94),Z6170,(R (R u78 (R Z704 u74 74) 78) u94 94),(R (R u78 (R Z704 u74 74) 78) u94 94)⟩,⟨(R u4 Z1831 4),(R (R Z7666 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u121 Z2937 121),(R Z4356 u91 91)⟩,⟨⟨(R u4 Z984 4),Z6782,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u106 Z2174 106),(R Z3209 u94 94),Z5070⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5411 u63 63),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 Z1219 96),(R (R (R Z7128 u31 31) u74 74) u94 94),(R u96 Z1219 96),(R u96 Z1219 96)⟩,Z2662,Z3729⟩,⟨⟨(R u1 Z396 1),(R Z5811 u43 43),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1505,(R (R (R Z7460 u31 31) u64 64) u128 128),Z1505,Z1505⟩,(R u117 Z2781 117),Z4190⟩,⟨⟨(R u78 Z799 78),(R (R Z6398 u64 64) u128 128),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R (R Z7722 u64 64) u128 128),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,(R u121 Z2974 121),Z4410⟩,⟨⟨(R u53 Z1027 53),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R Z2238 u111 111),Z3376,Z5112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5204,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,Z6934,Z1108,Z1108⟩,Z2285,Z3534⟩,⟨⟨(R u65 Z208 65),(R (R Z5508 u63 63) u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1300,Z7219,Z1300,Z1300⟩,Z2700,Z3827⟩,⟨⟨(R u4 Z555 4),Z5954,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u1 Z1663 1),(R Z7513 u31 31),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2880 u64 64),(R Z4256 u91 91)⟩,⟨⟨Z891,(R (R Z6532 u64 64) u128 128),Z891,Z891⟩,⟨(R u103 Z2022 103),Z7810,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3061,(R (R Z4670 u48 48) u63 63)⟩⟩,⟨⟨⟨Z35,(R (R Z5297 u48 48) u63 63),Z35,Z35⟩,⟨(R Z1155 u31 31),(R Z7003 u31 31),(R Z1155 u31 31),(R Z1155 u31 31)⟩,(R u57 (R u53 Z2512 53) 57),Z3582⟩,⟨⟨(R Z304 u39 39),Z5573,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R Z1364 u31 31),(R Z7298 u31 31),(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R (R u53 Z2736 53) u61 61),Z3874⟩,⟨⟨(R u78 Z631 78),Z6078,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1789 u43 43),(R Z7589 u94 94),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u57 Z2917 57),(R Z4310 u63 63)⟩,⟨⟨Z940,(R (R Z6688 u64 64) u128 128),Z940,Z940⟩,Z2073,(R u121 (R u117 Z3136 117) 121),Z4700⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z5386 u43 43),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1182,(R (R Z7097 u74 74) u94 94),Z1182,Z1182⟩,Z2608,Z3642⟩,⟨⟨(R u68 Z365 68),(R (R Z5697 u63 63) u102 102),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1447,Z7421,Z1447,Z1447⟩,Z2753,(R Z4162 u48 48)⟩,⟨⟨(R u15 Z710 15),Z6234,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1837 4),(R (R Z7684 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u121 Z2941 121),(R Z4364 u91 91)⟩,⟨⟨(R u4 Z990 4),(R (R Z6792 u64 64) u128 128),(R u4 Z990 4),(R u4 Z990 4)⟩,(R u106 (R Z2185 u74 74) 106),(R (R Z3261 u111 111) u128 128),(R Z5081 u48 48)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5419 u91 91) u102 102),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1224,(R (R (R Z7151 u64 64) u74 74) u128 128),Z1224,Z1224⟩,Z2668,Z3775⟩,⟨⟨(R u65 Z430 65),(R (R Z5815 u43 43) u63 63),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z7467 u64 64) u128 128),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,(R u117 Z2788 117),Z4198⟩,⟨⟨Z811,Z6422,Z811,Z811⟩,⟨Z1928,(R (R (R (R Z7740 u31 31) u64 64) u94 94) u128 128),Z1928,Z1928⟩,(R u121 (R u106 Z2978 106) 121),(R Z4418 u63 63)⟩,⟨⟨(R u117 Z1056 117),(R (R Z6873 u64 64) u128 128),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2242,Z3412,(R (R Z5137 u63 63) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5221 u63 63) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1121,Z6941,Z1121,Z1121⟩,(R (R u45 Z2320 45) u61 61),Z3540⟩,⟨⟨(R u65 Z218 65),(R Z5528 u102 102),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1311,(R (R Z7226 u64 64) u128 128),Z1311,Z1311⟩,Z2705,Z3833⟩,⟨⟨(R u4 Z563 4),Z5978,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1706,(R (R (R Z7538 u31 31) u64 64) u128 128),Z1706,Z1706⟩,Z2892,Z4290⟩,⟨⟨Z901,(R (R (R Z6566 u64 64) u94 94) u128 128),Z901,Z901⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R Z7832 u64 64) u128 128),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,(R Z3075 u64 64),Z4678⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5312 u63 63),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1162,(R (R Z7026 u64 64) u128 128),Z1162,Z1162⟩,(R u121 (R u117 Z2550 117) 121),Z3589⟩,⟨⟨Z334,Z5582,Z334,Z334⟩,⟨Z1403,(R (R Z7331 u64 64) u128 128),Z1403,Z1403⟩,(R u117 Z2740 117),Z3879⟩,⟨⟨(R u78 Z682 78),(R Z6118 u74 74),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1805,(R (R Z7626 u64 64) u128 128),Z1805,Z1805⟩,(R (R u57 Z2929 57) u61 61),(R Z4316 u91 91)⟩,⟨⟨(R Z968 u91 91),Z6725,(R Z968 u91 91),(R Z968 u91 91)⟩,(R u121 (R u106 Z2112 106) 121),(R (R Z3179 u61 61) u64 64),(R Z4705 u63 63)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5399 u48 48),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1203 u32 32),(R Z7113 u74 74),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2613,Z3675⟩,⟨⟨(R u68 Z372 68),(R (R Z5706 u63 63) u102 102),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z7433 u64 64) u128 128),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,(R u53 Z2757 53),Z4172⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R (R Z6292 u64 64) u128 128),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u68 Z1853 68),(R Z7691 u94 94),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u121 Z2945 121),(R Z4394 u48 48)⟩,⟨⟨(R u68 Z1006 68),(R Z6809 u31 31),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2217,Z3341,(R (R Z5095 u48 48) u91 91)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5429 u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1235,(R (R (R Z7172 u64 64) u74 74) u128 128),Z1235,Z1235⟩,Z2677,Z3783⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R Z5842 u48 48) u63 63),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1594,Z7474,Z1594,Z1594⟩,(R u117 Z2833 117),(R Z4220 u43 43)⟩,⟨⟨(R u65 Z845 65),(R (R Z6448 u64 64) u128 128),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1935,(R (R (R Z7762 u64 64) u94 94) u128 128),Z1935,Z1935⟩,(R u121 (R u106 Z2982 106) 121),(R Z4493 u102 102)⟩,⟨⟨(R u117 Z1067 117),(R (R (R Z6900 u64 64) u74 74) u128 128),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u106 Z2269 106),Z3418,(R Z5162 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5182 u63 63),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1090,(R (R Z6916 u64 64) u128 128),Z1090,Z1090⟩,Z2276,Z3471⟩,⟨⟨(R u68 Z174 68),(R (R (R Z5474 u43 43) u48 48) u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1270 121),Z7191,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2684,Z3797⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z5851 u48 48) u63 63),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 Z1649 96),(R (R Z7485 u64 64) u128 128),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u117 (R u103 Z2844 103) 117),Z4238⟩,⟨⟨Z869,(R Z6493 u94 94),Z869,Z869⟩,⟨Z1949,(R (R (R Z7786 u31 31) u64 64) u128 128),Z1949,Z1949⟩,(R u121 Z3027 121),(R Z4606 u43 43)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5233,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1127 u94 94),Z6976,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u106 (R u78 Z2393 78) 106),Z3563⟩,⟨⟨(R Z254 u14 14),(R Z5555 u43 43),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R (R Z1335 u74 74) u94 94),(R (R (R Z7256 u64 64) u94 94) u128 128),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,Z2714,Z3860⟩,⟨⟨(R u68 Z581 68),Z6010,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1738 u42 42),Z7576,(R Z1738 u42 42),(R Z1738 u42 42)⟩,Z2904,Z4296⟩,⟨⟨Z913,Z6634,Z913,Z913⟩,⟨(R (R Z2052 u39 39) u48 48),(R (R Z7851 u64 64) u128 128),(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,Z3098,Z4688⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5333 u48 48),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1172,(R (R (R Z7052 u64 64) u74 74) u128 128),Z1172,Z1172⟩,Z2582,Z3601⟩,⟨⟨(R u4 Z345 4),(R (R (R Z5673 u43 43) u48 48) u102 102),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1420 u32 32),(R (R (R Z7369 u31 31) u64 64) u128 128),(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u117 Z2745 117),Z4124⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u94 94),(R Z6162 u74 74),(R (R u78 (R Z701 u74 74) 78) u94 94),(R (R u78 (R Z701 u74 74) 78) u94 94)⟩,⟨(R u4 Z1825 4),(R (R Z7643 u31 31) u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u121 Z2934 121),(R Z4350 u91 91)⟩,⟨⟨(R u4 Z978 4),Z6751,(R u4 Z978 4),(R u4 Z978 4)⟩,(R u106 Z2164 106),(R (R Z3206 u94 94) u128 128),(R Z4726 u63 63)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5405,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 Z1213 96),(R Z7122 u74 74),(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2659,Z3725⟩,⟨⟨Z387,(R (R (R Z5801 u43 43) u48 48) u63 63),Z387,Z387⟩,⟨(R Z1497 u94 94),(R Z7448 u94 94),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u53 Z2762 53),(R Z4185 u63 63)⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z6362 u94 94),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u68 Z1862 68),(R (R Z7711 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u57 Z2953 57),Z4404⟩,⟨⟨(R u68 Z1015 68),Z6833,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2235,Z3359,(R Z5106 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5192 u63 63),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1101,Z6926,Z1101,Z1101⟩,(R u106 Z2281 106),Z3501⟩,⟨⟨(R u65 Z202 65),(R (R Z5492 u48 48) u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1282 u91 91),(R (R Z7201 u64 64) u128 128),(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2695,Z3809⟩,⟨⟨(R u4 Z548 4),(R Z5868 u63 63),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R Z7500 u64 64) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,(R u117 (R u103 Z2848 103) 117),Z4248⟩,⟨⟨Z887,Z6514,Z887,Z887⟩,⟨(R u103 Z2010 103),Z7803,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u121 Z3039 121),(R Z4662 u48 48)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5257 u63 63) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1151 u31 31),Z6986,(R Z1151 u31 31),(R Z1151 u31 31)⟩,(R (R Z2503 u111 111) u128 128),Z3575⟩,⟨⟨(R Z277 u102 102),(R Z5568 u48 48),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R (R Z1340 u74 74) u94 94),(R (R Z7286 u64 64) u128 128),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,Z2718,Z3866⟩,⟨⟨(R Z595 u74 74),Z6034,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R Z1761 u102 102),Z7586,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R Z2909 u128 128),Z4306⟩,⟨⟨Z917,Z6666,Z917,Z917⟩,(R u103 Z2064 103),Z3102,Z4694⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5356 u48 48) u102 102),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1179,(R (R (R Z7081 u64 64) u74 74) u128 128),Z1179,Z1179⟩,Z2602,Z3635⟩,⟨⟨(R u4 Z352 4),(R (R (R Z5679 u43 43) u63 63) u102 102),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1438 96),Z7400,(R u96 Z1438 96),(R u96 Z1438 96)⟩,(R u117 Z2750 117),(R Z4132 u91 91)⟩,⟨⟨(R u15 Z706 15),Z6174,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1833 4),(R (R Z7672 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u121 Z2938 121),(R Z4358 u91 91)⟩,⟨⟨(R u4 Z986 4),Z6787,(R u4 Z986 4),(R u4 Z986 4)⟩,(R u106 Z2176 106),(R (R Z3258 u111 111) u128 128),(R Z5072 u63 63)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5414 u63 63),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1221,(R (R (R (R Z7136 u64 64) u74 74) u94 94) u128 128),Z1221,Z1221⟩,Z2665,Z3732⟩,⟨⟨(R u65 Z424 65),(R Z5812 u43 43),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1507,Z7461,Z1507,Z1507⟩,(R u117 Z2783 117),Z4192⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z6400 u64 64) u128 128),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z7726 u64 64) u128 128),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u121 (R u106 Z2975 106) 121),Z4412⟩,⟨⟨(R u53 Z1032 53),(R Z6850 u31 31),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2239,Z3378,(R Z5114 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5207 u63 63),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,Z6935,Z1114,Z1114⟩,Z2287,Z3536⟩,⟨⟨(R u65 Z212 65),(R (R Z5523 u43 43) u102 102),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1302,Z7220,Z1302,Z1302⟩,Z2701,Z3828⟩,⟨⟨(R u4 Z557 4),Z5962,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u1 Z1668 1),(R (R Z7521 u64 64) u128 128),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R Z2881 u64 64),Z4258⟩,⟨⟨Z895,(R Z6538 u94 94),Z895,Z895⟩,⟨(R (R u103 Z2024 103) u111 111),(R (R Z7814 u64 64) u128 128),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,Z3072,(R (R Z4672 u48 48) u63 63)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5309 u63 63),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1156,(R (R (R Z7008 u31 31) u64 64) u128 128),Z1156,Z1156⟩,(R u57 (R u53 Z2518 53) 57),Z3583⟩,⟨⟨Z310,Z5574,Z310,Z310⟩,⟨(R Z1367 u31 31),Z7305,(R Z1367 u31 31),(R Z1367 u31 31)⟩,(R u117 Z2737 117),Z3875⟩,⟨⟨(R u78 Z633 78),(R (R Z6098 u64 64) u128 128),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1790 u39 39) u43 43),(R (R (R Z7596 u64 64) u94 94) u128 128),(R (R Z1790 u39 39) u43 43),(R (R Z1790 u39 39) u43 43)⟩,(R u57 Z2918 57),(R Z4313 u91 91)⟩,⟨⟨(R Z964 u91 91),(R (R Z6710 u64 64) u128 128),(R Z964 u91 91),(R Z964 u91 91)⟩,Z2076,(R u121 (R u117 Z3142 117) 121),Z4701⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z5387 u43 43),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1185,(R (R Z7098 u31 31) u74 74),Z1185,Z1185⟩,Z2609,Z3647⟩,⟨⟨(R u68 Z366 68),(R Z5698 u102 102),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z7422 u64 64) u128 128),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,(R u53 Z2754 53),Z4166⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z6246,(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u4 Z1838 4),(R (R Z7687 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u121 Z2942 121),(R (R Z4366 u63 63) u91 91)⟩,⟨⟨(R u68 Z999 68),(R Z6797 u31 31),(R u68 Z999 68),(R u68 Z999 68)⟩,(R u106 (R Z2186 u74 74) 106),(R Z3263 u111 111),Z5082⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5424 u48 48) u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 Z1226 96),(R (R (R Z7162 u64 64) u74 74) u128 128),(R u96 Z1226 96),(R u96 Z1226 96)⟩,Z2671,Z3776⟩,⟨⟨(R u65 Z431 65),(R (R Z5816 u43 43) u63 63),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1581 96),Z7468,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u53 Z2807 53),Z4200⟩,⟨⟨(R u1 Z814 1),Z6430,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1929,(R (R (R Z7747 u64 64) u94 94) u128 128),Z1929,Z1929⟩,(R u121 Z2979 121),(R Z4419 u63 63)⟩,⟨⟨(R u117 Z1058 117),(R (R Z6880 u64 64) u128 128),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R (R (R Z2264 u42 42) u43 43) u48 48),Z3413,(R (R Z5158 u43 43) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5226 u43 43),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1123 u94 94),Z6944,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2348,Z3546⟩,⟨⟨(R u65 Z219 65),(R Z5529 u102 102),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1312,(R (R Z7237 u64 64) u128 128),Z1312,Z1312⟩,Z2706,Z3837⟩,⟨⟨(R u4 Z564 4),Z5982,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1712,(R (R Z7556 u64 64) u128 128),Z1712,Z1712⟩,Z2895,Z4291⟩,⟨⟨Z903,(R (R (R Z6568 u64 64) u94 94) u128 128),Z903,Z903⟩,⟨(R (R u103 Z2028 103) u111 111),Z7835,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,Z3076,Z4680⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5315 u91 91) u102 102),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1163,(R (R Z7030 u64 64) u128 128),Z1163,Z1163⟩,(R u121 (R u117 Z2551 117) 121),Z3591⟩,⟨⟨(R u4 Z335 4),(R Z5583 u63 63),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1404,(R (R Z7342 u64 64) u128 128),Z1404,Z1404⟩,(R u117 Z2741 117),Z3881⟩,⟨⟨(R u78 Z687 78),(R Z6126 u74 74),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u103 Z1808 103),(R (R Z7632 u64 64) u128 128),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u121 Z2930 121),(R (R Z4322 u91 91) u102 102)⟩,⟨⟨(R Z969 u91 91),(R (R Z6730 u64 64) u128 128),(R Z969 u91 91),(R Z969 u91 91)⟩,(R u121 (R u106 Z2117 106) 121),(R (R Z3180 u61 61) u64 64),(R Z4706 u63 63)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5401 u48 48),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1207 u32 32),(R Z7114 u74 74),(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2623,Z3679⟩,⟨⟨(R u68 Z373 68),(R (R Z5707 u63 63) u102 102),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1485,(R Z7434 u94 94),Z1485,Z1485⟩,(R u53 Z2758 53),Z4174⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R (R Z6346 u64 64) u128 128),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u68 Z1854 68),(R (R (R Z7696 u64 64) u94 94) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z2947 57),(R Z4396 u48 48)⟩,⟨⟨(R u68 Z1008 68),(R (R Z6817 u64 64) u128 128),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2223,Z3352,(R Z5098 u91 91)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5430 u63 63) u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1239 57),Z7173,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2678,Z3784⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z5843 u48 48),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R (R Z1605 u79 79) u91 91),Z7477,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,(R u117 Z2834 117),(R Z4226 u48 48)⟩,⟨⟨(R u65 Z849 65),Z6470,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1937,(R (R (R Z7765 u64 64) u94 94) u128 128),Z1937,Z1937⟩,(R u57 Z3001 57),(R Z4506 u102 102)⟩,⟨⟨(R u117 Z1069 117),Z6902,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u106 Z2270 106),Z3420,(R Z5163 u43 43)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20493 ok20493)
