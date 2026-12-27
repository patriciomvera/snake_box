import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s29641 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3391859) (lf 7231952427191074488352) (lf 155655)) (node (lf 56628540153895) (lf 98962086723612) (lf 56628540153895) (lf 56628540153895)) (node (lf 97926090784102505085681668) (lf 1035940071327039564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908841) (lf 1022435875822960708) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 139646903238684) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 1144037459110920220) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939107644646129676) (lf 1135030259721961562) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958547) (lf 8117414146134136815628) (lf 958547) (lf 958547))) (node (node (lf 12013723795) (lf 102263507599418) (lf 12013723795) (lf 12013723795)) (node (lf 846777897163571348) (lf 819754093865517108) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 117661905731730) (lf 1022421578950361108) (lf 117661905731730) (lf 117661905731730)) (node (lf 3178761) (lf 8117540248023215046670) (lf 3178761) (lf 3178761))) (node (node (lf 33537051025429) (lf 1008923973335646294) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094074909) (lf 963870381587464246) (lf 4094074909) (lf 4094074909)) (node (lf 16913268957) (lf 1022420480512458788) (lf 16913268957) (lf 16913268957)) (node (lf 3195205) (lf 7305631311597431685142) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 3359103) (lf 7674728328156437577760) (lf 1597579)) (node (lf 3825541159) (lf 1144014369366392860) (lf 3825541159) (lf 3825541159)) (node (lf 127008023109831) (lf 9298185946023162839116) (lf 127008023109831) (lf 127008023109831)) (node (lf 893003) (lf 7674485122781442850828) (lf 893003) (lf 893003))) (node (node (lf 9731940491) (lf 1135002772669693998) (lf 9731940491) (lf 9731940491)) (node (lf 8781442908838841073806) (lf 9371756733043346669614) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322920481182758551622) (lf 9372081023002843512934) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8389566549) (lf 5682272792713718054926) (lf 8389566549) (lf 8389566549))) (node (node (lf 98966248267908) (lf 112159112200268) (lf 98966248267908) (lf 98966248267908)) (node (lf 105015777091751) (lf 918833286070501428) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384967) (lf 1130506870629826582) (lf 14564384967) (lf 14564384967)) (node (lf 3211543) (lf 8559982885914686996500) (lf 3211543) (lf 3211543))) (node (node (lf 85837127663781805736280076) (lf 139646433181701) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341879) (lf 8486529194683838267446) (lf 8523341879) (lf 8523341879)) (node (lf 6510321753) (lf 1130512369261789222) (lf 6510321753) (lf 6510321753)) (node (lf 3211601) (lf 8117423158830949711894) (lf 3211601) (lf 3211601)))) (node (node (node (lf 188423) (lf 95666571690012) (lf 7231970444888118886438) (lf 188423)) (node (lf 15637881001) (lf 1026932871938015260) (lf 15637881001) (lf 15637881001)) (node (lf 7047159881) (lf 1135020364117262414) (lf 7047159881) (lf 7047159881)) (node (lf 1663147) (lf 7010438364923710062604) (lf 1663147) (lf 1663147))) (node (node (lf 927837190347636870) (lf 1026919680013271092) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 3691421747) (lf 7600977388355065577518) (lf 3691421747) (lf 3691421747)) (node (lf 16040714383) (lf 1022435872064864268) (lf 16040714383) (lf 16040714383)) (node (lf 15571026104) (lf 7010456380421731205134) (lf 15571026104) (lf 15571026104))) (node (node (lf 2214797333) (lf 113258623828046) (lf 2214797333) (lf 2214797333)) (node (lf 12416639129) (lf 963869282344288308) (lf 12416639129) (lf 12416639129)) (node (lf 15101272265) (lf 1022420479841370138) (lf 15101272265) (lf 15101272265)) (node (lf 3260709) (lf 7231871355800711905300) (lf 3260709) (lf 3260709))) (node (node (lf 1288063580033433614) (lf 1135032459483644004) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 140200551833775) (lf 9298086856935755857978) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709622460577) (lf 1022435874480783408) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277145) (lf 6936714446720102334490) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1384583) (lf 9060384796) (lf 8117423179721670639676) (lf 1384583)) (node (lf 12685025445) (lf 138546787287068) (lf 12685025445) (lf 12685025445)) (node (lf 13758980291) (lf 1135030259721961556) (lf 13758980291) (lf 13758980291)) (node (lf 17114718439) (lf 7010483400919983849484) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805715085) (lf 1008906381149601846) (lf 10805715085) (lf 10805715085)) (node (lf 33538930286629) (lf 963865983809404974) (lf 33538930286629) (lf 33538930286629)) (node (lf 14027448465) (lf 1022424877082640398) (lf 14027448465) (lf 14027448465)) (node (lf 2089087) (lf 6936714440123032567822) (lf 2089087) (lf 2089087))) (node (node (lf 1269787) (lf 9060434004) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 8264979114614571089974) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718605901) (lf 1022420480244023328) (lf 68725718605901) (lf 68725718605901)) (node (lf 3424567) (lf 6125012669280108625942) (lf 3424567) (lf 3424567))) (node (node (lf 11476967587) (lf 918829986595848220) (lf 11476967587) (lf 11476967587)) (node (lf 3825606689) (lf 9298167921729048674362) (lf 3825606689) (lf 3825606689)) (node (lf 107598678076771388835266596) (lf 1130512370738184252) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359079) (lf 6789140497428692369440) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548899) (lf 3539315) (lf 7010609512704666730528) (lf 548899)) (node (lf 88859811084653856798556166) (lf 1135006070465789980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026930679425286276) (lf 8265105227498765598796) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1621353596925313064) (lf 1130517868967493702) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 10403045515) (lf 837765197128482862) (lf 10403045515) (lf 10403045515)) (node (lf 97318524510375) (lf 1135033558256893980) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793849541) (lf 1144039658134208602) (lf 121509793849541) (lf 121509793849541)) (node (lf 811091) (lf 8560145011103226118156) (lf 811091) (lf 811091))) (node (node (lf 7748434236364146507923) (lf 1026922976333217797) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 9371765743541136310324) (lf 1499191) (lf 1499191)) (node (lf 51132995510293) (lf 1022435872601735188) (lf 51132995510293) (lf 51132995510293)) (node (lf 3293449) (lf 7969669061156398088212) (lf 3293449) (lf 3293449))) (node (node (lf 51131384569883) (lf 1135024762768031830) (lf 51131384569883) (lf 51131384569883)) (node (lf 12685107381) (lf 1144014369366638646) (lf 12685107381) (lf 12685107381)) (node (lf 15101255887) (lf 1022431475628900388) (lf 15101255887) (lf 15101255887)) (node (lf 3211591) (lf 8560009908611962896406) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 3473791) (lf 7969930276531855818784) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 963872580610506780) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489772093574) (lf 9372081008709192351820) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811083) (lf 6124985642184786214924) (lf 811083) (lf 811083))) (node (node (lf 1171471) (lf 819754097153851444) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 8412535048407959912494) (lf 1450033) (lf 1450033)) (node (lf 114912858300615) (lf 1022399588180606988) (lf 114912858300615) (lf 114912858300615)) (node (lf 7852433461) (lf 6936651389728249266190) (lf 7852433461) (lf 7852433461))) (node (node (lf 84023517546404981246148614) (lf 112159112249420) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642841239) (lf 9298077846437966217268) (lf 105015642841239) (lf 105015642841239)) (node (lf 14430134423) (lf 1130512368188047382) (lf 14430134423) (lf 14430134423)) (node (lf 3375389) (lf 6789122476433113088020) (lf 3375389) (lf 3375389))) (node (node (lf 2214813711) (lf 1026943869403299936) (lf 2214813711) (lf 2214813711)) (node (lf 34638576148527) (lf 7600977394952135344186) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510288929) (lf 1130524463889874982) (lf 6510288929) (lf 6510288929)) (node (lf 3391829) (lf 6051252716781923729434) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1237127) (lf 100064484048924) (lf 7010591507102250238000) (lf 1237127)) (node (lf 1400995) (lf 963883575726948380) (lf 1400995) (lf 1400995)) (node (lf 15638012103) (lf 9372081009808703979598) (lf 15638012103) (lf 15638012103)) (node (lf 8389501005) (lf 6493947545257412608012) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288473615) (lf 1135006071070359604) (lf 3288473615) (lf 3288473615)) (node (lf 3691405331) (lf 9371864819434403758126) (lf 3691405331) (lf 3691405331)) (node (lf 12396644407632502292552) (lf 1022399588314824718) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1007707) (lf 8117261024846317568014) (lf 1007707) (lf 1007707))) (node (node (lf 5972959257) (lf 1008919575289135182) (lf 5972959257) (lf 5972959257)) (node (lf 1531963) (lf 1035926877187555380) (lf 1531963) (lf 1531963)) (node (lf 12765696388745191374874) (lf 1022424877887946778) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3359023) (lf 7010609506107596963860) (lf 3359023) (lf 3359023))) (node (node (lf 270353) (lf 1135033558256893957) (lf 270353) (lf 270353)) (node (lf 139650796044462) (lf 1035930175722389562) (lf 139650796044462) (lf 139650796044462)) (node (lf 843875) (lf 1022421581366280248) (lf 843875) (lf 843875)) (node (lf 3440987) (lf 8117315074638915878938) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1384581) (lf 9060433948) (lf 8560262131081817030716) (lf 1384581)) (node (lf 103365905563812) (lf 1026938369496236060) (lf 103365905563812) (lf 103365905563812)) (node (lf 927853687049044106) (lf 1135033558256894036) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17114718383) (lf 8117288045344570212364) (lf 17114718383) (lf 17114718383))) (node (node (lf 14027071633) (lf 1135007170716205110) (lf 14027071633) (lf 14027071633)) (node (lf 64324987297813) (lf 1008901980485795886) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101206729) (lf 1022438071222370318) (lf 15101206729) (lf 15101206729)) (node (lf 8523849825) (lf 7010555459613533536270) (lf 8523849825) (lf 8523849825))) (node (node (lf 6107389979) (lf 125353251864660) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 7600977392753112088630) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057749) (lf 1022424878290599968) (lf 68725987057749) (lf 68725987057749)) (node (lf 3309881) (lf 7010456384819777716246) (lf 3309881) (lf 3309881))) (node (node (lf 8338730055520019054755) (lf 95663551791132) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11806195463340117327904) (lf 9371972912422530613306) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 125909249589412) (lf 1130522266342981692) (lf 125909249589412) (lf 125909249589412)) (node (lf 3506535) (lf 6789149504627947126816) (lf 3506535) (lf 3506535))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 8560136014899087638560) (lf 1335429)) (node (lf 127005875364007) (lf 927841584031383580) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630151028807) (lf 9371909871923351961676) (lf 56630151028807) (lf 56630151028807)) (node (lf 15638257865) (lf 1022438075651555408) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624369291) (lf 963865986829303854) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155279) (lf 7527082325669036064814) (lf 105015240155279) (lf 105015240155279)) (node (lf 121510062301325) (lf 9298185957018279116896) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056419) (lf 8117540246923703418892) (lf 2056419) (lf 2056419))) (node (node (lf 83418980732527781374738436) (lf 1035930177937129530) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 30239992635415) (lf 8264979113515059462196) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 1022401787874983958) (lf 1761367) (lf 1761367)) (node (lf 3211535) (lf 6493947549655459119124) (lf 3211535) (lf 3211535))) (node (node (lf 33537319477261) (lf 123154362794074) (lf 33537319477261) (lf 33537319477261)) (node (lf 138551150198964) (lf 1008906378532306998) (lf 138551150198964) (lf 138551150198964)) (node (lf 139653010866382) (lf 1022413883576811558) (lf 139653010866382) (lf 139653010866382)) (node (lf 3375437) (lf 7305739397988488773654) (lf 3375437) (lf 3375437)))) (node (node (node (lf 303109) (lf 3309953) (lf 6789149506826970382372) (lf 303109)) (node (lf 11879653543) (lf 1035930175722176540) (lf 11879653543) (lf 11879653543)) (node (lf 5436416071) (lf 1135020364117213262) (lf 5436416071) (lf 5436416071)) (node (lf 1958115) (lf 7231790286609372577804) (lf 1958115) (lf 1958115))) (node (node (lf 5301985295) (lf 918833288956182580) (lf 5301985295) (lf 5301985295)) (node (lf 11879702697) (lf 7600896323561772761134) (lf 11879702697) (lf 11879702697)) (node (lf 114912858267791) (lf 1022408384273760268) (lf 114912858267791) (lf 114912858267791)) (node (lf 7986798679) (lf 7674521152677973508110) (lf 7986798679) (lf 7986798679))) (node (node (lf 7896026202252887867526) (lf 1026932874152804428) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 828762948696850582) (lf 8486430114392524308532) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332287348821) (lf 1022438071759241238) (lf 53332287348821) (lf 53332287348821)) (node (lf 3522845) (lf 7674566191972782178324) (lf 3522845) (lf 3522845))) (node (node (lf 4228128783) (lf 1135030260460388448) (lf 4228128783) (lf 4228128783)) (node (lf 69823216705583) (lf 8265060181606887161914) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101305041) (lf 1022420481317765168) (lf 15101305041) (lf 15101305041)) (node (lf 3539285) (lf 6936696432321592819738) (lf 3539285) (lf 3539285)))) (node (node (node (lf 335889) (lf 102263641554972) (lf 7674728336952530599984) (lf 335889)) (node (lf 11745452171) (lf 1035941170838618140) (lf 11745452171) (lf 11745452171)) (node (lf 14564335817) (lf 1144031961552699476) (lf 14564335817) (lf 14564335817)) (node (lf 7449927727) (lf 7674539165976971395084) (lf 7449927727) (lf 7449927727))) (node (node (lf 5435957261) (lf 1144013270459334708) (lf 5435957261) (lf 5435957261)) (node (lf 12550856883) (lf 8265069182209072152622) (lf 12550856883) (lf 12550856883)) (node (lf 12396644407632502259728) (lf 720654013959503886) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056379) (lf 6789122473134578204686) (lf 2056379) (lf 2056379))) (node (node (lf 12416393367) (lf 1135020364721520718) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550665754) (lf 9298167918430513791028) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 1044959918455324698) (lf 1810525) (lf 1810525)) (node (lf 3522863) (lf 7231979442191768993812) (lf 3522863) (lf 3522863))) (node (node (lf 10805772432) (lf 1144040758115811430) (lf 10805772432) (lf 10805772432)) (node (lf 516145) (lf 9298122885732774887482) (lf 516145) (lf 516145)) (node (lf 1859747) (lf 1022431476971077688) (lf 1859747) (lf 1859747)) (node (lf 3318163) (lf 7010609509406131847194) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1646737) (lf 125353251864604) (lf 8117459212916736180292) (lf 1646737)) (node (lf 103365905514636) (lf 123151745499164) (lf 103365905514636) (lf 103365905514636)) (node (lf 42336231399437) (lf 1035945568885227606) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040730801) (lf 7010510422517748121612) (lf 16040730801) (lf 16040730801))) (node (node (lf 1812111379) (lf 918836587491065914) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593222676) (lf 1144009971320176686) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5839167571) (lf 1022401787740766228) (lf 5839167571) (lf 5839167571)) (node (lf 211114689265760) (lf 7010609502809062080526) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 12483518602) (lf 138546787287045) (lf 12483518602) (lf 12483518602)) (node (lf 9224227823600260169882) (lf 8412634131997808754742) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057693) (lf 1022431475360464928) (lf 68725987057693) (lf 68725987057693)) (node (lf 3473723) (lf 8117261029244364079126) (lf 3473723) (lf 3473723))) (node (node (lf 10773132748219717271556) (lf 1135002771930857500) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14161584323) (lf 927853679062138956) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 1130531062436134972) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359083) (lf 6936768493214165762080) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 7969849211738563002400) (lf 1335431)) (node (lf 8486322024707362447494) (lf 1008906378532012060) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 98531217821732469624815622) (lf 1135019264605634636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241449) (lf 5460875833932270125068) (lf 15638241449) (lf 15638241449))) (node (node (lf 42333143965709) (lf 1008901983103090734) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015105872015) (lf 8264952088618760306734) (lf 105015105872015) (lf 105015105872015)) (node (lf 990904631520952460) (lf 9372081019704308629600) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1859763) (lf 6124985643284297842702) (lf 1859763) (lf 1859763))) (node (node (lf 810731505810817156) (lf 1144016568860000314) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407757334) (lf 9371783757939645825076) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104419557713788950) (lf 1022408384944848918) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3195157) (lf 7231817312605183361044) (lf 3195157) (lf 3195157))) (node (node (lf 51129237020685) (lf 126452897726554) (lf 51129237020685) (lf 51129237020685)) (node (lf 516155) (lf 1144014369366687798) (lf 516155) (lf 516155)) (node (lf 139653010866382) (lf 1022421580158320678) (lf 139653010866382) (lf 139653010866382)) (node (lf 3359055) (lf 8117414151631694954518) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1351813) (lf 138547525812229) (lf 8117360117232259432486) (lf 1351813)) (node (lf 12416524453) (lf 112155823800348) (lf 12416524453) (lf 12416524453)) (node (lf 5973286981) (lf 9298122896727891165262) (lf 5973286981) (lf 5973286981)) (node (lf 1859787) (lf 8559955859918876213260) (lf 1859787) (lf 1859787))) (node (node (lf 783705509597364358) (lf 98962086723589) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11879702673) (lf 8264979110216524578862) (lf 11879702673) (lf 11879702673)) (node (lf 113813078204559) (lf 1022421578413490188) (lf 113813078204559) (lf 113813078204559)) (node (lf 1900760) (lf 6125012664882062114830) (lf 1900760) (lf 1900760))) (node (node (lf 1677910037) (lf 1135019265209892940) (lf 1677910037) (lf 1677910037)) (node (lf 3825655861) (lf 1008905279020630068) (lf 3825655861) (lf 3825655861)) (node (lf 12691792317210304249880) (lf 1022407285701640218) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3490079) (lf 7010501419716539875348) (lf 3490079) (lf 3490079))) (node (node (lf 4228046863) (lf 1035953267547095140) (lf 4228046863) (lf 4228046863)) (node (lf 8523341871) (lf 9371864826031473524794) (lf 8523341871) (lf 8523341871)) (node (lf 15101206689) (lf 1022424879364341808) (lf 15101206689) (lf 15101206689)) (node (lf 3490135) (lf 7674566195271317061658) (lf 3490135) (lf 3490135)))) (node (node (node (lf 79791760605869320014184452) (lf 113258757996572) (lf 8560280138883256778800) (lf 79791760605869320014184452)) (node (lf 12685025451) (lf 6040485916) (lf 12685025451) (lf 12685025451)) (node (lf 5302231115) (lf 138546787336276) (lf 5302231115) (lf 5302231115)) (node (lf 1958119) (lf 6125039685380314759180) (lf 1958119) (lf 1958119))) (node (node (lf 9731956877) (lf 100064618512438) (lf 9731956877) (lf 9731956877)) (node (lf 12550824083) (lf 1008901980485746734) (lf 12550824083) (lf 12550824083)) (node (lf 14027448525) (lf 1022413881966198798) (lf 14027448525) (lf 14027448525)) (node (lf 114852565098911132447113276) (lf 7305631307199385174030) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14563877013) (lf 117653516222469) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559987) (lf 9298194940028278063156) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332555816989) (lf 1022413883174158368) (lf 53332555816989) (lf 53332555816989)) (node (lf 3506485) (lf 8117459186528457113620) (lf 3506485) (lf 3506485))) (node (node (lf 123156108083344) (lf 1144052852877934716) (lf 123156108083344) (lf 123156108083344)) (node (lf 499769) (lf 1135009369000984634) (lf 499769) (lf 499769)) (node (lf 64328208785445) (lf 1044959920468590648) (lf 64328208785445) (lf 64328208785445)) (node (lf 3391845) (lf 8117459189826991996954) (lf 3391845) (lf 3391845)))) (node (node (node (lf 7379454317793767374980) (lf 126452897726492) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 139646433181724) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132458639373) (lf 9371954913417183887446) (lf 51132458639373) (lf 51132458639373)) (node (lf 130857454665904) (lf 7674638245168773726220) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 10403094675) (lf 102263507550266) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447589) (lf 9371972905825460846638) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107619411) (lf 1022413882368851988) (lf 6107619411) (lf 6107619411)) (node (lf 3449251) (lf 7969849201842958352398) (lf 3449251) (lf 3449251))) (node (node (lf 18143888236557) (lf 139646903238740) (lf 18143888236557) (lf 18143888236557)) (node (lf 8389107771) (lf 927841584836886582) (lf 8389107771) (lf 8389107771)) (node (lf 68725718491165) (lf 1044959918857977888) (lf 68725718491165) (lf 68725718491165)) (node (lf 3375425) (lf 6789122477532624715798) (lf 3375425) (lf 3375425))) (node (node (lf 15369314469) (lf 918833285130780700) (lf 15369314469) (lf 15369314469)) (node (lf 1613893) (lf 9371873843126332932172) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 1130524465500487742) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539307) (lf 7969786161343779700768) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 155659) (lf 3424627) (lf 7969822190140798730272) (lf 155659)) (node (lf 56628003266595) (lf 1008905279020367900) (lf 56628003266595) (lf 56628003266595)) (node (lf 97926681115941660810297348) (lf 1135019264605585484) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273498697) (lf 1022438074846249028) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10403029131) (lf 139647037456412) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169870) (lf 1035953265466703900) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114897932) (lf 1144037459110920282) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 958515) (lf 8560136003903971360780) (lf 958515) (lf 958515))) (node (node (lf 14161207443) (lf 102263641817146) (lf 14161207443) (lf 14161207443)) (node (lf 828761849185206420) (lf 819754094268170292) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 51133264076869) (lf 1022424877485293588) (lf 51133264076869) (lf 51133264076869)) (node (lf 3211529) (lf 5682272796012252938260) (lf 3211529) (lf 3211529))) (node (node (lf 51129237069845) (lf 1026938371710943318) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389107765) (lf 100061598613558) (lf 8389107765) (lf 8389107765)) (node (lf 138553499295948) (lf 1022421580024102948) (lf 138553499295948) (lf 138553499295948)) (node (lf 3260741) (lf 7674566193072293806102) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335443) (lf 3383707) (lf 7969876233336327274528) (lf 1335443)) (node (lf 7046766631) (lf 918836583665713180) (lf 7046766631) (lf 7046766631)) (node (lf 7896134315035445444742) (lf 9371972922318135263308) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 892971) (lf 8117206980551277395980) (lf 892971) (lf 892971))) (node (node (lf 13758472331) (lf 1144009971790233646) (lf 13758472331) (lf 13758472331)) (node (lf 8781505959783715651726) (lf 6863008546213539004462) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920481182758551566) (lf 124807858315334) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8389566517) (lf 5903633721598635327502) (lf 8389566517) (lf 8389566517))) (node (node (lf 1237015) (lf 112159246417996) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 8265060178308352278580) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564384919) (lf 1022421579084578838) (lf 14564384919) (lf 14564384919)) (node (lf 3277079) (lf 6051252713483388846100) (lf 3277079) (lf 3277079))) (node (node (lf 85837127663780156267462668) (lf 139646903238746) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516143) (lf 9298185933928534933558) (lf 516143) (lf 516143)) (node (lf 6510321697) (lf 1022431475763118118) (lf 6510321697) (lf 6510321697)) (node (lf 3244369) (lf 8117450180428713984022) (lf 3244369) (lf 3244369)))) (node (node (node (lf 319495) (lf 98959536390149) (lf 7231979452087373643814) (lf 319495)) (node (lf 1400875) (lf 1135019264605519900) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 1144027563506221134) (lf 13490512069) (lf 13490512069)) (node (lf 1126030763894587562) (lf 8117243009348296425484) (lf 1126030763894587562) (lf 1126030763894587562))) (node (node (lf 1187857) (lf 1035926877187244037) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 918829987132964910) (lf 3959857203) (lf 3959857203)) (node (lf 8781587041621250719886) (lf 1022438071088152588) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056315) (lf 7231817309306648477710) (lf 2056315) (lf 2056315))) (node (node (lf 3825410069) (lf 113258758045774) (lf 3825410069) (lf 3825410069)) (node (lf 12416622761) (lf 8486466143189543338036) (lf 12416622761) (lf 12416622761)) (node (lf 15101272217) (lf 1130506870898262042) (lf 15101272217) (lf 15101272217)) (node (lf 3162407) (lf 8117315071340380995604) (lf 3162407) (lf 3162407))) (node (node (lf 1318945) (lf 1144039658134208517) (lf 1318945) (lf 1318945)) (node (lf 105015844192430) (lf 102260621869114) (lf 105015844192430) (lf 105015844192430)) (node (lf 1013430876934635680) (lf 1130524464560963632) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3342681) (lf 8117306067439661121562) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1646727) (lf 117656804573212) (lf 7305793462074738245692) (lf 1646727)) (node (lf 11879620749) (lf 139646433132572) (lf 11879620749) (lf 11879620749)) (node (lf 13758980235) (lf 1144037459110920276) (lf 13758980235) (lf 13758980235)) (node (lf 16040911055) (lf 7231844329804901122060) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456909) (lf 1035927978913873974) (lf 11879456909) (lf 11879456909)) (node (lf 33538930286613) (lf 8412679163596036030510) (lf 33538930286613) (lf 33538930286613)) (node (lf 14027432137) (lf 1022425976594284558) (lf 14027432137) (lf 14027432137)) (node (lf 14093884496544902529086) (lf 6789149494732342476814) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3959660571) (lf 123154228576340) (lf 3959660571) (lf 3959660571)) (node (lf 103916399583387) (lf 8412553067204515938358) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398229021) (lf 1130506871300915232) (lf 51133398229021) (lf 51133398229021)) (node (lf 3473719) (lf 6493947550754970746902) (lf 3473719) (lf 3473719))) (node (node (lf 12013838499) (lf 927837185984806940) (lf 12013838499) (lf 12013838499)) (node (lf 466993) (lf 9371954898024021098554) (lf 466993) (lf 466993)) (node (lf 128108474179749) (lf 1022431477239513148) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408231) (lf 6936714450018637217824) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 7231970441589584003104) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 1144013269854748700) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026932878448541828) (lf 8412679180088710447180) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257893) (lf 1022435875957178438) (lf 15638257893) (lf 15638257893))) (node (node (lf 11476787339) (lf 918829990421299246) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510351) (lf 1144040757645852700) (lf 97318524510351) (lf 97318524510351)) (node (lf 112713566560397) (lf 1135033558256894042) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 8117450174931155845132) (lf 811059) (lf 811059))) (node (node (lf 1220629) (lf 1026922978548154426) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 7527109350565335220276) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632900) (lf 1022438071625023508) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3326217) (lf 8117243013746342936596) (lf 3326217) (lf 3326217))) (node (node (lf 18143888187405) (lf 1135024762902249558) (lf 18143888187405) (lf 18143888187405)) (node (lf 139100906021045) (lf 963870381855916086) (lf 139100906021045) (lf 139100906021045)) (node (lf 17114603735) (lf 1022435873675477028) (lf 17114603735) (lf 17114603735)) (node (lf 3227975) (lf 8117315072439892623382) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 3506559) (lf 8117504229121800667168) (lf 1089541)) (node (lf 3825606697) (lf 102260621656092) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489704943750) (lf 963883575726997582) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811051) (lf 6789068428839538032652) (lf 811051) (lf 811051))) (node (node (lf 3154255887) (lf 837768490630152197) (lf 3154255887) (lf 3154255887)) (node (lf 3288719401) (lf 9297978763947629002798) (lf 3288719401) (lf 3288719401)) (node (lf 14027448523) (lf 1022401787203895308) (lf 14027448523) (lf 14027448523)) (node (lf 8523800679) (lf 7010438366023221690382) (lf 8523800679) (lf 8523800679))) (node (node (lf 118209782145171) (lf 112159246467148) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 9371864822732938641460) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430036119) (lf 1022431474689376278) (lf 14430036119) (lf 14430036119)) (node (lf 3391773) (lf 6936696429023057936404) (lf 3391773) (lf 3391773))) (node (node (lf 4228128795) (lf 1035951068523839584) (lf 4228128795) (lf 4228128795)) (node (lf 4228341815) (lf 918836584202731578) (lf 4228341815) (lf 4228341815)) (node (lf 6510223393) (lf 1044959919260631078) (lf 6510223393) (lf 6510223393)) (node (lf 3424597) (lf 6125039693076896153626) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1368199) (lf 100064618266652) (lf 7969849220534656024624) (lf 1368199)) (node (lf 1532075) (lf 113255738097692) (lf 1532075) (lf 1532075)) (node (lf 14027399365) (lf 117653784674388) (lf 14027399365) (lf 14027399365)) (node (lf 1957999) (lf 6789095450437302304780) (lf 1957999) (lf 1957999))) (node (node (lf 5435957263) (lf 1135006071204577332) (lf 5435957263) (lf 5435957263)) (node (lf 12282405043) (lf 927837186387722286) (lf 12282405043) (lf 12282405043)) (node (lf 101553310987325458780586000) (lf 1130485979371716622) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007675) (lf 6051252710184853962766) (lf 1007675) (lf 1007675))) (node (node (lf 5973155865) (lf 1026933971449659397) (lf 5973155865) (lf 5973155865)) (node (lf 34638710399003) (lf 1135006070466101300) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696388745191309338) (lf 1022435873004388378) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3408175) (lf 7231970434992514236436) (lf 3408175) (lf 3408175))) (node (node (lf 794657) (lf 1135033558861054054) (lf 794657) (lf 794657)) (node (lf 139650796011694) (lf 1135009369000935482) (lf 139650796011694) (lf 139650796011694)) (node (lf 1876195) (lf 1130507972423172152) (lf 1876195) (lf 1876195)) (node (lf 3473755) (lf 7010555466210603302938) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1646725) (lf 123151744991237) (lf 8117450202418946539582) (lf 1646725)) (node (lf 96768433094796) (lf 1035945568885194780) (lf 96768433094796) (lf 96768433094796)) (node (lf 1679437) (lf 1144040757645852756) (lf 1679437) (lf 1679437)) (node (lf 16040714415) (lf 8560009903114404757516) (lf 16040714415) (lf 16040714415))) (node (node (lf 14027202705) (lf 1144014369836744758) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025198314593337380) (lf 1026916379263713326) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101206673) (lf 1130524462279262222) (lf 15101206673) (lf 15101206673)) (node (lf 1040509) (lf 8117360104038119899150) (lf 1040509) (lf 1040509))) (node (node (lf 102264984453258) (lf 126450682986501) (lf 102264984453258) (lf 102264984453258)) (node (lf 9224227824150620029082) (lf 918834385179476022) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555767837) (lf 882793496149786656) (lf 53332555767837) (lf 53332555767837)) (node (lf 3359035) (lf 7231817313704694988822) (lf 3359035) (lf 3359035))) (node (node (lf 1351717) (lf 1008901980485435420) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 9298194943326812946490) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 1022438074309378108) (lf 1892455) (lf 1892455)) (node (lf 3539303) (lf 7010510433512864399392) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 7231979448788838760480) (lf 1597573)) (node (lf 6715398561535624495238) (lf 100061195714588) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 56630687899719) (lf 1008918473160212556) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638257833) (lf 1044959922079203408) (lf 15638257833) (lf 15638257833))) (node (node (lf 7453250302387237781643) (lf 95666437832750) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131404458762415) (lf 7600869301964008489006) (lf 131404458762415) (lf 131404458762415)) (node (lf 990906280989769924) (lf 9371972933313251541088) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2056403) (lf 5534689832924518449166) (lf 2056403) (lf 2056403))) (node (node (lf 83418980840614172431630340) (lf 1135009369000722437) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638307581975) (lf 8412553066105004310580) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106587159) (lf 1022405086409916438) (lf 48934106587159) (lf 48934106587159)) (node (lf 3244303) (lf 6789095454835348815892) (lf 3244303) (lf 3244303))) (node (node (lf 51129505521677) (lf 125353251864666) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564735) (lf 1026920777310224438) (lf 1564735) (lf 1564735)) (node (lf 15034138830) (lf 1022418281623388198) (lf 15034138830) (lf 15034138830)) (node (lf 3440973) (lf 7969822184643240591382) (lf 3440973) (lf 3440973)))) (node (node (node (lf 565253) (lf 9059926021) (lf 7010510435711887654948) (lf 565253)) (node (lf 12416524455) (lf 1135009369000722460) (lf 12416524455) (lf 12416524455)) (node (lf 5973286983) (lf 1144027563506171982) (lf 5973286983) (lf 5973286983)) (node (lf 2056431) (lf 7674512144379207122956) (lf 2056431) (lf 2056431))) (node (node (lf 81605370723237347941498886) (lf 927840488210939956) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11879702673) (lf 837765193840148526) (lf 11879702673) (lf 11879702673)) (node (lf 14027448463) (lf 1022413881831981068) (lf 14027448463) (lf 14027448463)) (node (lf 7986798647) (lf 7969669057857863204878) (lf 7986798647) (lf 7986798647))) (node (node (lf 963870386017198214) (lf 1026932874287022156) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 855785096552431766) (lf 9298086853637220974644) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 103971162662587912732344344) (lf 1044959918186889238) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3359007) (lf 7969714097152671875092) (lf 3359007) (lf 3359007))) (node (node (lf 1812127759) (lf 1144037459580928096) (lf 1812127759) (lf 1812127759)) (node (lf 8523341883) (lf 8412634134196832010298) (lf 8523341883) (lf 8523341883)) (node (lf 15101304993) (lf 1130506872374657072) (lf 15101304993) (lf 15101304993)) (node (lf 3408215) (lf 7010483408616565243930) (lf 3408215) (lf 3408215)))) (node (node (node (lf 598033) (lf 112159112134684) (lf 8117450194722365145136) (lf 598033)) (node (lf 12550758563) (lf 1135020364117164060) (lf 12550758563) (lf 12550758563)) (node (lf 15638077641) (lf 123151745499220) (lf 15638077641) (lf 15638077641)) (node (lf 8523735119) (lf 7969687071156861091852) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288604689) (lf 918834388602028086) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 8412643134799017001006) (lf 12282388643) (lf 12282388643)) (node (lf 12396644407632368042000) (lf 1130491476929937422) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2072701) (lf 6936696425724523053070) (lf 2072701) (lf 2072701))) (node (node (lf 14563877015) (lf 1135020364855738446) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550600218) (lf 9371954894725486215220) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555817045) (lf 1022407286104293408) (lf 53332555817045) (lf 53332555817045)) (node (lf 3309873) (lf 8117423157731438084116) (lf 3309873) (lf 3309873))) (node (node (lf 123156108083344) (lf 1144040758250029158) (lf 123156108083344) (lf 123156108083344)) (node (lf 516129) (lf 1008908577555562554) (lf 516129) (lf 516129)) (node (lf 1876069) (lf 1130517868027969592) (lf 1876069) (lf 1876069)) (node (lf 3375457) (lf 8117414153830718210074) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1384601) (lf 125353386082332) (lf 8117540277710028996676) (lf 1384601)) (node (lf 1433647) (lf 125351037190172) (lf 1433647) (lf 1433647)) (node (lf 51132727140421) (lf 1135024762163773526) (lf 51132727140421) (lf 51132727140421)) (node (lf 15638077617) (lf 7231871351402665394188) (lf 15638077617) (lf 15638077617))) (node (node (lf 5570207763) (lf 918836587625283642) (lf 5570207763) (lf 5570207763)) (node (lf 103916265447603) (lf 8412724199592309817390) (lf 103916265447603) (lf 103916265447603)) (node (lf 6107603027) (lf 1022405086275698708) (lf 6107603027) (lf 6107603027)) (node (lf 3162371) (lf 7231970431693979353102) (lf 3162371) (lf 3162371))) (node (node (lf 102264984453258) (lf 138547391594580) (lf 102264984453258) (lf 102264984453258)) (node (lf 1548349) (lf 9298077847537477845046) (lf 1548349) (lf 1548349)) (node (lf 68725718556749) (lf 1022435873407041568) (lf 68725718556749) (lf 68725718556749)) (node (lf 3506491) (lf 6051252714582900473878) (lf 3506491) (lf 3506491))) (node (node (lf 88255274414891845003001860) (lf 1144009971319816220) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624729795) (lf 7896134317226884448332) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 1022424880303865918) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391851) (lf 7010555469509138186272) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1597575) (lf 3473789) (lf 8117423164328507850784) (lf 1597575)) (node (lf 8486322024707295297670) (lf 1026920777309929500) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768226848774) (lf 1144026463994593356) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1908937) (lf 5682236762817187397644) (lf 1908937) (lf 1908937))) (node (node (lf 9887580933094851559428) (lf 1026916381478387758) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 131404458745999) (lf 8412526041208705155118) (lf 131404458745999) (lf 131404458745999)) (node (lf 990906280989720716) (lf 9298194966416557129828) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1728691) (lf 6936642382528994508814) (lf 1728691) (lf 1728691))) (node (node (lf 83572884127876) (lf 1144016568994218042) (lf 83572884127876) (lf 83572884127876)) (node (lf 105015777091763) (lf 7600977391653600460852) (lf 105015777091763) (lf 105015777091763)) (node (lf 12618104419007622332438) (lf 1022413882503069718) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227925) (lf 7674539170375017906196) (lf 3227925) (lf 3227925))) (node (node (lf 51131384569877) (lf 138546787336197) (lf 51131384569877) (lf 51131384569877)) (node (lf 8523341883) (lf 8412724203990356328502) (lf 8523341883) (lf 8523341883)) (node (lf 17047404750) (lf 1130507971215212582) (lf 17047404750) (lf 17047404750)) (node (lf 3440975) (lf 8560136009401529499670) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1613957) (lf 138547391594503) (lf 7010591501604692099110) (lf 1613957)) (node (lf 15637749925) (lf 963882476215304220) (lf 15637749925) (lf 15637749925)) (node (lf 7047028805) (lf 1008919572671840334) (lf 7047028805) (lf 7047028805)) (node (lf 1859755) (lf 5682272791614206427148) (lf 1859755) (lf 1859755))) (node (node (lf 927820697673220230) (lf 98964972716084) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1450153) (lf 8412553062806469427246) (lf 1450153) (lf 1450153)) (node (lf 13893197967) (lf 1022424876948422668) (lf 13893197967) (lf 13893197967)) (node (lf 1900728) (lf 6493947546356924235790) (lf 1900728) (lf 1900728))) (node (node (lf 2214797335) (lf 1135019265344110668) (lf 2214797335) (lf 2214797335)) (node (lf 11511025036863824265240) (lf 1026919677798547508) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101272279) (lf 1022408385213284378) (lf 15101272279) (lf 15101272279)) (node (lf 3522847) (lf 7231862348601457147924) (lf 3522847) (lf 3522847))) (node (node (lf 1288063580436119574) (lf 1035953267681312868) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 105015911309487) (lf 927843783860142138) (lf 105015911309487) (lf 105015911309487)) (node (lf 123709890961617) (lf 1130511270421233712) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178841) (lf 7969714100451206758426) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1106053) (lf 5637373957) (lf 7231970454783723536440) (lf 1106053)) (node (lf 11879669901) (lf 123151745450012) (lf 11879669901) (lf 11879669901)) (node (lf 6107537483) (lf 139646433181780) (lf 6107537483) (lf 6107537483)) (node (lf 2089199) (lf 6493974566855176880140) (lf 2089199) (lf 2089199))) (node (node (lf 10805715087) (lf 963870384875814966) (lf 10805715087) (lf 10805715087)) (node (lf 1482805) (lf 1026916379263664174) (lf 1482805) (lf 1482805)) (node (lf 114912858316945) (lf 1130504671069667342) (lf 114912858316945) (lf 114912858316945)) (node (lf 16980590812) (lf 7674566188674247294990) (lf 16980590812) (lf 16980590812))) (node (node (lf 12416458905) (lf 117656670355540) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559979) (lf 9372080995515052818484) (lf 105016045559979) (lf 105016045559979)) (node (lf 51133398294605) (lf 1130500274231050272) (lf 51133398294605) (lf 51133398294605)) (node (lf 3522869) (lf 8117504222524730900500) (lf 3522869) (lf 3522869))) (node (node (lf 123156108083344) (lf 810743593928343580) (lf 123156108083344) (lf 123156108083344)) (node (lf 4094042145) (lf 1144016568389943354) (lf 4094042145) (lf 4094042145)) (node (lf 107598678076773038304280644) (lf 1022421581634715708) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3424613) (lf 7969930273233320935450) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1006739467) (lf 138547391594524) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994319) (lf 1026943867054456860) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939109294114947140) (lf 8486529212276024311894) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15973613744) (lf 8117360102938608271372) (lf 15973613744) (lf 15973613744))) (node (node (lf 12013707411) (lf 102263641767994) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 9372080992216517935150) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107586579) (lf 1022418280415428628) (lf 6107586579) (lf 6107586579)) (node (lf 3514795) (lf 8117423154432903200782) (lf 3514795) (lf 3514795))) (node (node (lf 33537319477275) (lf 139647037456468) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064504349) (lf 8412643139197063512118) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103322218701) (lf 1022408385884373028) (lf 139103322218701) (lf 139103322218701)) (node (lf 3440961) (lf 6936696430122569564182) (lf 3440961) (lf 3440961))) (node (node (lf 15369412773) (lf 927840484519739420) (lf 15369412773) (lf 15369412773)) (node (lf 55530505150531) (lf 963882476215369804) (lf 55530505150531) (lf 55530505150531)) (node (lf 1071984270166999238) (lf 1044959920871243838) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3285391) (lf 8117360113933724549152) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286739) (lf 3473779) (lf 8117396142730743578656) (lf 286739)) (node (lf 56628540203047) (lf 1026919677798285340) (lf 56628540203047) (lf 56628540203047)) (node (lf 918844288368394372) (lf 1144026463994544204) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731273498665) (lf 1044959921273897028) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11476770955) (lf 810743599364210734) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122137102) (lf 1135032458745249820) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510062301387) (lf 1035953265466703962) (lf 121510062301387) (lf 121510062301387)) (node (lf 974931) (lf 7231979437793722482700) (lf 974931) (lf 974931))) (node (node (lf 12013756563) (lf 1008908580038639674) (lf 12013756563) (lf 12013756563)) (node (lf 846776247694688404) (lf 8264961099116549947444) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 51133264076821) (lf 1022425976996937748) (lf 51133264076821) (lf 51133264076821)) (node (lf 3227913) (lf 5903633724897170210836) (lf 3227913) (lf 3227913))) (node (node (lf 33537051025421) (lf 1035945571099918422) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107741) (lf 1008906378532257846) (lf 8389107741) (lf 8389107741)) (node (lf 16913244364) (lf 1022424878559035428) (lf 16913244364) (lf 16913244364)) (node (lf 3342661) (lf 7969714098252183502870) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597587) (lf 3408255) (lf 8117450185926272122912) (lf 1597587)) (node (lf 3288670245) (lf 927843783054671900) (lf 3288670245) (lf 3288670245)) (node (lf 8486430125394151096454) (lf 9298194953222417596492) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909387) (lf 5682263784414951669772) (lf 909387) (lf 909387))) (node (node (lf 13758505101) (lf 1144009971319816199) (lf 13758505101) (lf 13758505101)) (node (lf 8781505959783715618958) (lf 7600878309163263246382) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920481182758518798) (lf 1022395190134030348) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7852564565) (lf 6493929531958414721038) (lf 7852564565) (lf 7852564565))) (node (node (lf 3691192343) (lf 963882476215304197) (lf 3691192343) (lf 3691192343)) (node (lf 101717107859607) (lf 8412634130898297126964) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 1022424877619511318) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293463) (lf 6125039689778361270292) (lf 3293463) (lf 3293463))) (node (node (lf 85837127663781805736230924) (lf 139647037456474) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8523341871) (lf 9371972910223507357750) (lf 8523341871) (lf 8523341871)) (node (lf 6510288977) (lf 1130517866820010022) (lf 6510288977) (lf 6510288977)) (node (lf 3293521) (lf 8117459187627968741398) (lf 3293521) (lf 3293521)))) (node (node (node (lf 581639) (lf 98964972404764) (lf 8117423167627042734118) (lf 581639)) (node (lf 3959808043) (lf 1144026463994478620) (lf 3959808043) (lf 3959808043)) (node (lf 14027399367) (lf 9298167932724164952142) (lf 14027399367) (lf 14027399367)) (node (lf 8389501029) (lf 5903651734897633214476) (lf 8389501029) (lf 8389501029))) (node (node (lf 1140973581) (lf 1035926879268028468) (lf 1140973581) (lf 1140973581)) (node (lf 3959873587) (lf 7896125293534955274286) (lf 3959873587) (lf 3959873587)) (node (lf 1712209) (lf 1130524462145044492) (lf 1712209) (lf 1712209)) (node (lf 1024123) (lf 7305604285601620901902) (lf 1024123) (lf 1024123))) (node (node (lf 5972893717) (lf 963883579015348302) (lf 5972893717) (lf 5972893717)) (node (lf 12416622745) (lf 9371909858729212428340) (lf 12416622745) (lf 12416622745)) (node (lf 1008925627905540248) (lf 1022421579353014298) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3211559) (lf 8117360107336654782484) (lf 3211559) (lf 3211559))) (node (node (lf 270365) (lf 1144039658604183652) (lf 270365) (lf 270365)) (node (lf 1144019321196298414) (lf 1008908577555513402) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1859683) (lf 1022420481854636088) (lf 1859683) (lf 1859683)) (node (lf 3359067) (lf 6789149501329412243482) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1187973) (lf 6040027141) (lf 8560172059089269456956) (lf 1187973)) (node (lf 12685025421) (lf 117653784674332) (lf 12685025421) (lf 12685025421)) (node (lf 13893198019) (lf 1135032458745249876) (lf 13893198019) (lf 13893198019)) (node (lf 16040911023) (lf 7674566187574735667212) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940557) (lf 1135007169977434117) (lf 14026940557) (lf 14026940557)) (node (lf 31339638464533) (lf 9298122879135705120814) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206733) (lf 1022431474152505358) (lf 15101206733) (lf 15101206733)) (node (lf 17114718399) (lf 7305658328797149446158) (lf 17114718399) (lf 17114718399))) (node (node (lf 6107144219) (lf 123154362794068) (lf 6107144219) (lf 6107144219)) (node (lf 105015911276699) (lf 9297996782744185028662) (lf 105015911276699) (lf 105015911276699)) (node (lf 68725718605853) (lf 1022421579755667488) (lf 68725718605853) (lf 68725718605853)) (node (lf 3522871) (lf 6789095455934860443670) (lf 3522871) (lf 3522871))) (node (node (lf 11476983971) (lf 95663149137948) (lf 11476983971) (lf 11476983971)) (node (lf 466977) (lf 8486529196882861523002) (lf 466977) (lf 466977)) (node (lf 127558718603460) (lf 1130517868296405052) (lf 127558718603460) (lf 127558718603460)) (node (lf 3424615) (lf 7010501426313609642016) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 7969840204539308245024) (lf 1138821)) (node (lf 88859811120685952419553286) (lf 837769590141796380) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1026932878649892996) (lf 8486466156383682871372) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15638257893) (lf 1130522267014070342) (lf 15638257893) (lf 15638257893))) (node (node (lf 13624270987) (lf 95666437783598) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155303) (lf 1144052852273938460) (lf 105015240155303) (lf 105015240155303)) (node (lf 121509793849485) (lf 1144040757645852762) (lf 121509793849485) (lf 121509793849485)) (node (lf 679987) (lf 8117459182130410602508) (lf 679987) (lf 679987))) (node (node (lf 46732801187861) (lf 1026922978682372154) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638441930775) (lf 837768492375031860) (lf 34638441930775) (lf 34638441930775)) (node (lf 102762974726246480931749908) (lf 1130524462681915412) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3195149) (lf 5903651739295679725588) (lf 3195149) (lf 3195149))) (node (node (lf 33537319477269) (lf 1144031962157006934) (lf 33537319477269) (lf 33537319477269)) (node (lf 16980091067) (lf 8412679167994082541622) (lf 16980091067) (lf 16980091067)) (node (lf 17114603727) (lf 1022438072698765348) (lf 17114603727) (lf 17114603727)) (node (lf 3293511) (lf 8117360108436166410262) (lf 3293511) (lf 3293511)))) (node (node (node (lf 106501) (lf 3539327) (lf 8117540257918819696672) (lf 106501)) (node (lf 7046832169) (lf 1008908577555300380) (lf 7046832169) (lf 7046832169)) (node (lf 1646665) (lf 113255738146894) (lf 1646665) (lf 1646665)) (node (lf 614443) (lf 6936642381429482881036) (lf 614443) (lf 614443))) (node (node (lf 5301739535) (lf 837768495663366196) (lf 5301739535) (lf 5301739535)) (node (lf 3288719377) (lf 9371765740242601426990) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300559) (lf 1022405085738827788) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523800663) (lf 7231799294908138962958) (lf 8523800663) (lf 8523800663))) (node (node (lf 819738705199775878) (lf 1008918475777507404) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 855785096552530086) (lf 7896134304032744914996) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 972895731106496662) (lf 1130517865746268182) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3440925) (lf 7010483405318030360596) (lf 3440925) (lf 3440925))) (node (node (lf 2214780943) (lf 1035951068658057312) (lf 2214780943) (lf 2214780943)) (node (lf 69823216705591) (lf 7896125300132025040954) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944727638820388896) (lf 1022418282294476848) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3473749) (lf 6493974574551758274586) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1630343) (lf 102258473926661) (lf 8117423173124600873008) (lf 1630343)) (node (lf 1400971) (lf 1008919572671741980) (lf 1400971) (lf 1400971)) (node (lf 14564270277) (lf 1008923970718318676) (lf 14564270277) (lf 14564270277)) (node (lf 8523735143) (lf 6936669403027247153164) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214731789) (lf 1144013269854748677) (lf 2214731789) (lf 2214731789)) (node (lf 12550840499) (lf 7896134300734210031662) (lf 12550840499) (lf 12550840499)) (node (lf 12396576851988690042896) (lf 1022401787338113038) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2072827) (lf 6125039686479826386958) (lf 2072827) (lf 2072827))) (node (node (lf 10268893333) (lf 1026933973664432206) (lf 10268893333) (lf 10268893333)) (node (lf 32439015923739) (lf 1144013269855060020) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584816600607743361050) (lf 1022438072027676698) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3440943) (lf 8117414150532183326740) (lf 3440943) (lf 3440943))) (node (node (lf 6509830173) (lf 1135033558995271782) (lf 6509830173) (lf 6509830173)) (node (lf 1144019321196298414) (lf 1144016568389894202) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1892579) (lf 1022424879901212728) (lf 1892579) (lf 1892579)) (node (lf 3490139) (lf 8117360110635189665818) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1253521) (lf 123154228576284) (lf 7969930293024530235454) (lf 1253521)) (node (lf 103365905563788) (lf 1135024762163740700) (lf 103365905563788) (lf 103365905563788)) (node (lf 44535388921925) (lf 1144052852273938516) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040927441) (lf 7010501415318493364236) (lf 16040927441) (lf 16040927441))) (node (node (lf 1204243) (lf 1144014369970962486) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 1035923578652672046) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8265082710607389065360) (lf 1044959917650018318) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1040481) (lf 7010591488410552565774) (lf 1040481) (lf 1040481))) (node (node (lf 10403070090) (lf 126452763508820) (lf 10403070090) (lf 10403070090)) (node (lf 9224227824150619963546) (lf 7896125297933001785398) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057741) (lf 1022425977802244128) (lf 68725987057741) (lf 68725987057741)) (node (lf 3391803) (lf 7305604289999667413014) (lf 3391803) (lf 3391803))) (node (node (lf 55528894275619) (lf 1026916379263352860) (lf 55528894275619) (lf 55528894275619)) (node (lf 5570650179) (lf 9371981919621785370682) (lf 5570650179) (lf 5570650179)) (node (lf 65427989127207) (lf 1130524465366270012) (lf 65427989127207) (lf 65427989127207)) (node (lf 3211625) (lf 7231871362397781671968) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 7305766425083811184672) (lf 1138823)) (node (lf 8486285992611741450374) (lf 963870381587218460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687948871) (lf 1026932871938129996) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908965) (lf 1022438076188426328) (lf 1908965) (lf 1908965))) (node (node (lf 1155085) (lf 95666572050478) (lf 1155085) (lf 1155085)) (node (lf 131403519221903) (lf 7896017207143898185774) (lf 131403519221903) (lf 131403519221903)) (node (lf 936861435992506508) (lf 9298194964217533874272) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056371) (lf 5682263785514463297550) (lf 2056371) (lf 2056371))) (node (node (lf 83418980840616371656237060) (lf 1135009369605242938) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93696104730989123407855654) (lf 8486340042399976734772) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106488855) (lf 1130491477466808342) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260687) (lf 6936669407425293664276) (lf 3260687) (lf 3260687))) (node (node (lf 51131384602653) (lf 125353386082394) (lf 51131384602653) (lf 51131384602653)) (node (lf 4228341815) (lf 1035927976699183158) (lf 4228341815) (lf 4228341815)) (node (lf 17047486678) (lf 1022420480646676518) (lf 17047486678) (lf 17047486678)) (node (lf 3457357) (lf 8117396137233185439766) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1155205) (lf 112159246352389) (lf 8117360116132747804708) (lf 1155205)) (node (lf 15637749927) (lf 1144016568389681180) (lf 15637749927) (lf 15637749927)) (node (lf 7047028807) (lf 963883575995449422) (lf 7047028807) (lf 7047028807)) (node (lf 1958091) (lf 7969660049559096819724) (lf 1958091) (lf 1958091))) (node (node (lf 113811198713999) (lf 98961684070405) (lf 113811198713999) (lf 113811198713999)) (node (lf 1450159) (lf 7896044228741662457902) (lf 1450159) (lf 1450159)) (node (lf 131405666967695) (lf 1022418279878557708) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986667575) (lf 8117243010447808053262) (lf 7986667575) (lf 7986667575))) (node (node (lf 963870385950048390) (lf 1035940073541779532) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 855784546461073558) (lf 963869282075836468) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12691760790363645214744) (lf 1022405086678351898) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3408159) (lf 8117288049742616723476) (lf 3408159) (lf 3408159))) (node (node (lf 4228079639) (lf 1144037459715145824) (lf 4228079639) (lf 4228079639)) (node (lf 69823216672815) (lf 8486421110491804434490) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101272273) (lf 1022421580829409328) (lf 15101272273) (lf 15101272273)) (node (lf 3424599) (lf 7231844337501482516506) (lf 3424599) (lf 3424599)))) (node (node (node (lf 335897) (lf 112159246352412) (lf 8117504237917893689392) (lf 335897)) (node (lf 12550758539) (lf 1144027563506122780) (lf 12550758539) (lf 12550758539)) (node (lf 15638143177) (lf 125351037190228) (lf 15638143177) (lf 15638143177)) (node (lf 8523735087) (lf 8117261023746805940236) (lf 8523735087) (lf 8523735087))) (node (node (lf 5436088337) (lf 927841587722567734) (lf 5436088337) (lf 5436088337)) (node (lf 12282388627) (lf 9371873826633658515502) (lf 12282388627) (lf 12282388627)) (node (lf 114912858317001) (lf 1022408384407977998) (lf 114912858317001) (lf 114912858317001)) (node (lf 8389501021) (lf 7010483402019495477262) (lf 8389501021) (lf 8389501021))) (node (node (lf 10805780629) (lf 1144027563976278094) (lf 10805780629) (lf 10805780629)) (node (lf 94905178115550791936065562) (lf 9298185932829023305780) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332555817037) (lf 1022408385615937568) (lf 53332555817037) (lf 53332555817037)) (node (lf 3375413) (lf 8560145015501272629268) (lf 3375413) (lf 3375413))) (node (node (lf 15033704600) (lf 1144052852273938437) (lf 15033704600) (lf 15033704600)) (node (lf 4094107697) (lf 1026922976333479994) (lf 4094107697) (lf 4094107697)) (node (lf 59930430971941) (lf 1022438074040942648) (lf 59930430971941) (lf 59930430971941)) (node (lf 3514795) (lf 8117423161029972967450) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646745) (lf 126450682527749) (lf 8117540278809540624454) (lf 1646745)) (node (lf 26941189349415) (lf 126450683035676) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388872717) (lf 1144031961552732246) (lf 44535388872717) (lf 44535388872717)) (node (lf 15973810384) (lf 8117315066942334484492) (lf 15973810384) (lf 15973810384))) (node (node (lf 1812127763) (lf 927843786880041018) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740197) (lf 9298167915131978907694) (lf 101716973740197) (lf 101716973740197)) (node (lf 5704933443) (lf 1022407285298987028) (lf 5704933443) (lf 5704933443)) (node (lf 3195139) (lf 8117414147233648443406) (lf 3195139) (lf 3195139))) (node (node (lf 102264984453258) (lf 138547525812308) (lf 102264984453258) (lf 102264984453258)) (node (lf 4094124085) (lf 9371864823832450269238) (lf 4094124085) (lf 4094124085)) (node (lf 51132995575837) (lf 1022438072430329888) (lf 51132995575837) (lf 51132995575837)) (node (lf 3522875) (lf 6125039690877872898070) (lf 3522875) (lf 3522875))) (node (node (lf 12148056227) (lf 819754091852234780) (lf 12148056227) (lf 12148056227)) (node (lf 14161600707) (lf 927853679464792140) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563297027211302) (lf 1022431477373730878) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457387) (lf 7305703374689027883040) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1204363) (lf 3506557) (lf 8560145022098342395936) (lf 1204363)) (node (lf 2751782949) (lf 1035927976698888220) (lf 2751782949) (lf 2751782949)) (node (lf 118211393151171) (lf 9298167931624653324364) (lf 118211393151171) (lf 118211393151171)) (node (lf 1908905) (lf 5903597691702104670220) (lf 1908905) (lf 1908905))) (node (node (lf 9887797105876965343236) (lf 1035923580867362862) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7010555477762724118670) (lf 8486313017503677579310) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1695823) (lf 9371981942711529554020) (lf 1695823) (lf 1695823)) (node (lf 137454121795762) (lf 7010429358823966933006) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 810731505810817156) (lf 927853682484691020) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107957927) (lf 918833285667848244) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384979) (lf 846759199962005526) (lf 14564384979) (lf 14564384979)) (node (lf 3277077) (lf 7969687075554907602964) (lf 3277077) (lf 3277077))) (node (node (lf 51131384569869) (lf 138547391594586) (lf 51131384569869) (lf 51131384569869)) (node (lf 4228309039) (lf 9298167919530025418806) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 1022424878693253158) (lf 1843297) (lf 1843297)) (node (lf 3457359) (lf 7231979443291280621590) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1105927) (lf 139647037456389) (lf 7231952430489609371686) (lf 1105927)) (node (lf 12416589993) (lf 112156226453532) (lf 12416589993) (lf 12416589993)) (node (lf 5973352521) (lf 1026933971449757774) (lf 5973352521) (lf 5973352521)) (node (lf 2056395) (lf 5903633720499123699724) (lf 2056395) (lf 2056395))) (node (node (lf 7600842263877932630150) (lf 1008905281503756340) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1450129) (lf 9297996778346138517550) (lf 1450129) (lf 1450129)) (node (lf 13893165199) (lf 1022425976460066828) (lf 13893165199) (lf 13893165199)) (node (lf 1769656) (lf 6789095451536813932558) (lf 1769656) (lf 1769656))) (node (node (lf 3825410071) (lf 1144026464464650316) (lf 3825410071) (lf 3825410071)) (node (lf 12416639157) (lf 1135006070466052148) (lf 12416639157) (lf 12416639157)) (node (lf 14564384969) (lf 1022413882771505178) (lf 14564384969) (lf 14564384969)) (node (lf 3178789) (lf 6789149498030877360148) (lf 3178789) (lf 3178789))) (node (node (lf 1288063580436119566) (lf 1135032458745249797) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 140200551866551) (lf 8265069188806141919290) (lf 140200551866551) (lf 140200551866551)) (node (lf 123709890961569) (lf 1022425978875985968) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211609) (lf 8117288053041151606810) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1187975) (lf 8926167068) (lf 8560136028093227171896) (lf 1187975)) (node (lf 11476967565) (lf 125351037141020) (lf 11476967565) (lf 11476967565)) (node (lf 6107553867) (lf 1026943867054456916) (lf 6107553867) (lf 6107553867)) (node (lf 1958095) (lf 6789122472035066576908) (lf 1958095) (lf 1958095))) (node (node (lf 11879456911) (lf 100064618561590) (lf 11879456911) (lf 11879456911)) (node (lf 31339638579237) (lf 1135002771931168814) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448521) (lf 1130506870092955662) (lf 14027448521) (lf 14027448521)) (node (lf 16980590780) (lf 7969714093854136991758) (lf 16980590780) (lf 16980590780))) (node (node (lf 14563942553) (lf 6040485893) (lf 14563942553) (lf 14563942553)) (node (lf 105016045559963) (lf 837769591886659638) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725718605909) (lf 1022418281220735008) (lf 68725718605909) (lf 68725718605909)) (node (lf 3359031) (lf 8117540251321749930004) (lf 3359031) (lf 3359031))) (node (node (lf 2617548835) (lf 819750793317302300) (lf 2617548835) (lf 2617548835)) (node (lf 499761) (lf 8412724206189379584058) (lf 499761) (lf 499761)) (node (lf 107598678076773038304280612) (lf 1130507972691607612) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457381) (lf 8117504225823265783834) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1812045835) (lf 138547525812252) (lf 1812045835) (lf 1812045835)) (node (lf 34637770711055) (lf 1035951066443415580) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344237589254090412032012) (lf 9371981935014948159574) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15570960560) (lf 8117396131735627300876) (lf 15570960560) (lf 15570960560))) (node (node (lf 14161191059) (lf 963872583899070522) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 6863008549512073887796) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134467) (lf 1130504671472320532) (lf 14430134467) (lf 14430134467)) (node (lf 3547567) (lf 8117450176030667472910) (lf 3547567) (lf 3547567))) (node (node (lf 51129505521691) (lf 117653784674309) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723570860085) (lf 9298086854736732602422) (lf 68723570860085) (lf 68723570860085)) (node (lf 138553499295948) (lf 1022418281489170468) (lf 138553499295948) (lf 138553499295948)) (node (lf 3522881) (lf 7010483406417541988374) (lf 3522881) (lf 3522881))) (node (node (lf 8412526037914533249156) (lf 98961684070428) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55531042054213) (lf 112156226519116) (lf 55531042054213) (lf 55531042054213)) (node (lf 1071984270166999206) (lf 1022425980218163268) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3482023) (lf 6936804522011184791584) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548883) (lf 3506547) (lf 8560118000500578123808) (lf 548883)) (node (lf 88858040197222780681601030) (lf 1035926877187244060) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412634141899923931268) (lf 963882476483821644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1621353597059530792) (lf 1022431477910601798) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 13624254603) (lf 819750798618968110) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 1144039658134208540) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912724082829) (lf 1135032458745249882) (lf 114912724082829) (lf 114912724082829)) (node (lf 974899) (lf 8117423153333391573004) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 1008908580172857402) (lf 14161240211) (lf 14161240211)) (node (lf 846777897163456660) (lf 8412535051706494795828) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 48933972254741) (lf 1022431474555158548) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260681) (lf 7010438369321756573716) (lf 3260681) (lf 3260681))) (node (node (lf 51129237069837) (lf 1135024762163740677) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570810909) (lf 1135007169977679926) (lf 68723570810909) (lf 68723570810909)) (node (lf 138553499295948) (lf 1022425978070679588) (lf 138553499295948) (lf 138553499295948)) (node (lf 3162439) (lf 8117288050842128351254) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 3441023) (lf 8117459193125526880288) (lf 1597603)) (node (lf 3825541157) (lf 102260219002908) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 9371981929517390020684) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909355) (lf 5903624713299868942348) (lf 909355) (lf 909355))) (node (node (lf 918813498284261508) (lf 1144009971924451374) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959233624260750) (lf 819750795733286958) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920480632667160590) (lf 1022398488668962828) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7852564533) (lf 6789077437138304417806) (lf 7852564533) (lf 7852564533))) (node (node (lf 5838921751) (lf 963882479503720524) (lf 5838921751) (lf 5838921751)) (node (lf 105015642841255) (lf 8486421107193269551156) (lf 105015642841255) (lf 105015642841255)) (node (lf 14430134471) (lf 1022425977131155478) (lf 14430134471) (lf 14430134471)) (node (lf 3326231) (lf 6493974571253223391252) (lf 3326231) (lf 3326231))) (node (node (lf 2214813719) (lf 1026943869269082208) (lf 2214813719) (lf 2214813719)) (node (lf 1040447) (lf 9372080996614564446262) (lf 1040447) (lf 1040447)) (node (lf 53332287299617) (lf 1022435873809694758) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375445) (lf 8117504223624242528278) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1171591) (lf 98965106622492) (lf 6936804530807277813808) (lf 1171591)) (node (lf 1433771) (lf 113255335444508) (lf 1433771) (lf 1433771)) (node (lf 14564270279) (lf 9371954909019137376334) (lf 14564270279) (lf 14564270279)) (node (lf 7315693645) (lf 6125012663782550487052) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731791) (lf 1135006070465789957) (lf 2214731791) (lf 2214731791)) (node (lf 3691405347) (lf 918829987535618094) (lf 3691405347) (lf 3691405347)) (node (lf 53331750412365) (lf 1044959917515800588) (lf 53331750412365) (lf 53331750412365)) (node (lf 1040507) (lf 7674539167076483022862) (lf 1040507) (lf 1040507))) (node (node (lf 3825475609) (lf 113258758094926) (lf 3825475609) (lf 3825475609)) (node (lf 833265998702641304) (lf 1008905279020679220) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12765696388745191374922) (lf 1130507970409906202) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3309863) (lf 8117396136133673811988) (lf 3309863) (lf 3309863))) (node (node (lf 6509830173) (lf 1144039658738401380) (lf 6509830173) (lf 6509830173)) (node (lf 139650796044470) (lf 1026922976333430842) (lf 139650796044470) (lf 139650796044470)) (node (lf 827491) (lf 1130506872911527992) (lf 827491) (lf 827491)) (node (lf 3391835) (lf 7010510430214329516058) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1253509) (lf 8926216220) (lf 8117540273311982485564) (lf 1253509)) (node (lf 12684927117) (lf 1008923970718318620) (lf 12684927117) (lf 12684927117)) (node (lf 13893197963) (lf 1144039658134208596) (lf 13893197963) (lf 13893197963)) (node (lf 17114718415) (lf 7969714092754625363980) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879587985) (lf 1135007170581987382) (lf 11879587985) (lf 11879587985)) (node (lf 33538661720085) (lf 9371909855430677545006) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027432081) (lf 1022435872199081998) (lf 14027432081) (lf 14027432081)) (node (lf 140204511707326) (lf 8117315068041846112270) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 50031738724379) (lf 125351037140997) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911211163) (lf 9371783759039157452854) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332555767885) (lf 1130507970812559392) (lf 53332555767885) (lf 53332555767885)) (node (lf 3277113) (lf 6936669408524805292054) (lf 3277113) (lf 3277113))) (node (node (lf 12013854883) (lf 963865983540641820) (lf 12013854883) (lf 12013854883)) (node (lf 401441) (lf 9298185936127558189114) (lf 401441) (lf 401441)) (node (lf 127558718603428) (lf 1022435875286089788) (lf 127558718603428) (lf 127558718603428)) (node (lf 3457383) (lf 7231862355198526914592) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 8117414157129253093408) (lf 1204357)) (node (lf 127005338427555) (lf 918834384642424860) (lf 127005338427555) (lf 127005338427555)) (node (lf 1630279) (lf 9298122895628379537484) (lf 1630279) (lf 1630279)) (node (lf 1908967) (lf 1022435876628267088) (lf 1908967) (lf 1908967))) (node (node (lf 11476885643) (lf 95666572001326) (lf 11476885643) (lf 11476885643)) (node (lf 97318524477583) (lf 6862999539014284247086) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510062301381) (lf 1144052852273938522) (lf 121510062301381) (lf 121510062301381)) (node (lf 111830139851395718072385586) (lf 8117504218126684389388) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 83417800140907063963435012) (lf 1035930177802911802) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772698647) (lf 837768492777685044) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400518164) (lf 1044959918052671508) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3260685) (lf 6125012668180596998164) (lf 3260685) (lf 3260685))) (node (node (lf 51129505521685) (lf 123154228576346) (lf 51129505521685) (lf 51129505521685)) (node (lf 16980091061) (lf 9371909859828724056118) (lf 16980091061) (lf 16980091061)) (node (lf 17114521807) (lf 1044959919126413348) (lf 17114521807) (lf 17114521807)) (node (lf 3342663) (lf 7010591492808599076886) (lf 3342663) (lf 3342663)))) (node (node (node (lf 172037) (lf 3244417) (lf 8560280130087163756576) (lf 172037)) (node (lf 11342766245) (lf 1026922976333217820) (lf 11342766245) (lf 11342766245)) (node (lf 4899528773) (lf 1008919572671791182) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133264657432618) (lf 7010429357724455305228) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5301723147) (lf 837768495797583924) (lf 5301723147) (lf 5301723147)) (node (lf 1369121227842846736) (lf 7527109347266800336942) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14027448519) (lf 1022407284762116108) (lf 14027448519) (lf 14027448519)) (node (lf 8523800631) (lf 7305586271203111387150) (lf 8523800631) (lf 8523800631))) (node (node (lf 963853893275631750) (lf 1026932871938015237) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 855785096552530070) (lf 927840485325258804) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1777753) (lf 1022435872735952918) (lf 1777753) (lf 1777753)) (node (lf 3490077) (lf 7231844334202947633172) (lf 3490077) (lf 3490077))) (node (node (lf 4228128791) (lf 1135030260326170720) (lf 4228128791) (lf 4228128791)) (node (lf 4228341807) (lf 918836584605384762) (lf 4228341807) (lf 4228341807)) (node (lf 15101305049) (lf 1130504673351368752) (lf 15101305049) (lf 15101305049)) (node (lf 3490133) (lf 6789122479731647971354) (lf 3490133) (lf 3490133)))) (node (node (node (lf 204817) (lf 102263507337244) (lf 7305793455477668479024) (lf 204817)) (node (lf 12550791339) (lf 1026933971449659420) (lf 12550791339) (lf 12550791339)) (node (lf 15638012101) (lf 1135024762163740756) (lf 15638012101) (lf 15638012101)) (node (lf 7449927759) (lf 7010456379322219577356) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288473613) (lf 1144013270325116980) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 927837186790375470) (lf 12148170915) (lf 12148170915)) (node (lf 12396644407632502292496) (lf 1022405085873045518) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2089211) (lf 6493974567954688507918) (lf 2089211) (lf 2089211))) (node (node (lf 10805780631) (lf 1135020364117164037) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550665770) (lf 8412724202890844700724) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696388194831515674) (lf 1130524463084568602) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3457327) (lf 8560136008302017871892) (lf 3457327) (lf 3457327))) (node (node (lf 6509830161) (lf 1144040757645852677) (lf 6509830161) (lf 6509830161)) (node (lf 516153) (lf 963872580879171642) (lf 516153) (lf 516153)) (node (lf 1859779) (lf 1130512370469748792) (lf 1859779) (lf 1859779)) (node (lf 3539291) (lf 8117396139432208695322) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1384593) (lf 123154362794012) (lf 8117504245614475083838) (lf 1384593)) (node (lf 103365502861452) (lf 1144031961552699420) (lf 103365502861452) (lf 103365502861452)) (node (lf 51132458688581) (lf 1026938369496268886) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040927409) (lf 6789149493632830849036) (lf 16040927409) (lf 16040927409))) (node (node (lf 1543675923) (lf 918836583665713157) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025196665124454420) (lf 1135002771931217966) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1728595) (lf 1022399588717477908) (lf 1728595) (lf 1728595)) (node (lf 1024097) (lf 8117396132835138928654) (lf 1024097) (lf 1024097))) (node (node (lf 12483518610) (lf 126452897726548) (lf 12483518610) (lf 12483518610)) (node (lf 9224218816401005428890) (lf 918834385582129206) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332555702301) (lf 1130512368859136032) (lf 53332555702301) (lf 53332555702301)) (node (lf 3440955) (lf 7674539171474529533974) (lf 3440955) (lf 3440955))) (node (node (lf 55528894308389) (lf 1035923578652311580) (lf 55528894308389) (lf 55528894308389)) (node (lf 13356277955) (lf 9372080998813587701818) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 1044959920737026108) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309929) (lf 6789194540624220913696) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 7674701306558673305632) (lf 1204359)) (node (lf 8486322021408760414342) (lf 100061598367772) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98530627489893313900199942) (lf 1035940071327088716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241481) (lf 1044959922616074328) (lf 15638241481) (lf 15638241481))) (node (node (lf 42333143932939) (lf 1008901982968873006) (lf 42333143932939) (lf 42333143932939)) (node (lf 105015105904783) (lf 810743596478529582) (lf 105015105904783) (lf 105015105904783)) (node (lf 990906280989769868) (lf 9371981940512506298464) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1859795) (lf 5903624714399380570126) (lf 1859795) (lf 1859795))) (node (node (lf 99516071190675) (lf 1135009369739460666) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855638) (lf 9297996781644673400884) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419557713788998) (lf 1022407285433204758) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3178773) (lf 7010456383720266088468) (lf 3178773) (lf 3178773))) (node (node (lf 33537050976269) (lf 126450683035653) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228341807) (lf 1135007169977729078) (lf 4228341807) (lf 4228341807)) (node (lf 17047486670) (lf 1130506871703568422) (lf 17047486670) (lf 17047486670)) (node (lf 3490125) (lf 7010609507207108591638) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1220741) (lf 126452897726469) (lf 7231916401692590342182) (lf 1220741)) (node (lf 11879653541) (lf 927853678659469340) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 8486466157483194499150) (lf 5436416069) (lf 5436416069)) (node (lf 1958059) (lf 8117234002149041668108) (lf 1958059) (lf 1958059))) (node (node (lf 113811198697611) (lf 963869285229969460) (lf 113811198697611) (lf 113811198697611)) (node (lf 11879702697) (lf 837765194242801710) (lf 11879702697) (lf 11879702697)) (node (lf 13893198023) (lf 1022420478901846028) (lf 13893198023) (lf 13893198023)) (node (lf 15638143161) (lf 5903651735997144842254) (lf 15638143161) (lf 15638143161))) (node (node (lf 1253401) (lf 1135019264605519877) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 98962086985780) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438467608) (lf 1130491477735243802) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3440927) (lf 8560009907512451268628) (lf 3440927) (lf 3440927))) (node (node (lf 4228079631) (lf 1035953265466703877) (lf 4228079631) (lf 4228079631)) (node (lf 8523341879) (lf 9298077849736501100602) (lf 8523341879) (lf 8523341879)) (node (lf 15101272225) (lf 1130507971886301232) (lf 15101272225) (lf 15101272225)) (node (lf 3473751) (lf 7305631313796454940698) (lf 3473751) (lf 3473751)))) (node (node (node (lf 598057) (lf 113254932381701) (lf 8117540266714912718896) (lf 598057)) (node (lf 11879669925) (lf 117653516222492) (lf 11879669925) (lf 11879669925)) (node (lf 1663051) (lf 126450683035732) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 6051252709085342334988) (lf 7449731119) (lf 7449731119))) (node (node (lf 5436219409) (lf 927841587856785462) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 95663552102446) (lf 12550824099) (lf 12550824099)) (node (lf 123709085573325) (lf 1130494775464869902) (lf 123709085573325) (lf 123709085573325)) (node (lf 8389369917) (lf 7231844330904412749838) (lf 8389369917) (lf 8389369917))) (node (node (lf 12416393365) (lf 1144027564110495822) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124557991190806554) (lf 9371972909123995729972) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725987057755) (lf 1130494776672829472) (lf 68725987057755) (lf 68725987057755)) (node (lf 3424565) (lf 8117450179329202356244) (lf 3424565) (lf 3424565))) (node (node (lf 15033704592) (lf 1144052852743716988) (lf 15033704592) (lf 15033704592)) (node (lf 4094107681) (lf 1035930175722438714) (lf 4094107681) (lf 4094107681)) (node (lf 57731139018789) (lf 1130524465097834552) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375461) (lf 8117450182627737239578) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1646761) (lf 126452763508764) (lf 8117540284307098763344) (lf 1646761)) (node (lf 34637904994343) (lf 138546787336220) (lf 34637904994343) (lf 34637904994343)) (node (lf 51132727140365) (lf 9298167937122211463254) (lf 51132727140365) (lf 51132727140365)) (node (lf 15973810352) (lf 7231916387398939181068) (lf 15973810352) (lf 15973810352))) (node (node (lf 10134659219) (lf 102260219002885) (lf 10134659219) (lf 10134659219)) (node (lf 103915996995733) (lf 9371954891426951331886) (lf 103915996995733) (lf 103915996995733)) (node (lf 5704933395) (lf 1022408384810631188) (lf 5704933395) (lf 5704933395)) (node (lf 3416479) (lf 7231979438893234110478) (lf 3416479) (lf 3416479))) (node (node (lf 18143888236565) (lf 139646433132549) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094124061) (lf 7896134305132256542774) (lf 4094124061) (lf 4094124061)) (node (lf 68725718556701) (lf 1130524463487221792) (lf 68725718556701) (lf 68725718556701)) (node (lf 3350935) (lf 6493974572352735019030) (lf 3350935) (lf 3350935))) (node (node (lf 12148088997) (lf 837768490630152220) (lf 12148088997) (lf 12148088997)) (node (lf 14161633475) (lf 9298086866831360507980) (lf 14161633475) (lf 14161633475)) (node (lf 128108608413863) (lf 1022435875420307518) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506539) (lf 7674638256163890004000) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1335435) (lf 3539325) (lf 7305793446681575456800) (lf 1335435)) (node (lf 3288670247) (lf 1135007169977434140) (lf 3288670247) (lf 3288670247)) (node (lf 127007486173379) (lf 9371954907919625748556) (lf 127007486173379) (lf 127007486173379)) (node (lf 893027) (lf 7010402336126691033100) (lf 893027) (lf 893027))) (node (node (lf 9887797112474236461060) (lf 1135002772535476270) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 8781505959783715651750) (lf 9297969756748374245422) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523106831) (lf 9372081021903331885156) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389566565) (lf 8117234003248553295886) (lf 8389566565) (lf 8389566565))) (node (node (lf 98966046916740) (lf 112155823800325) (lf 98966046916740) (lf 98966046916740)) (node (lf 101717107957911) (lf 7896125296833490157620) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748119) (lf 1022420479572934678) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162391) (lf 8117261028144852451348) (lf 3162391) (lf 3162391))) (node (node (lf 85837127663781805736280084) (lf 138547525812314) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516151) (lf 9371954895824997842998) (lf 516151) (lf 516151)) (node (lf 53332555800657) (lf 1022425978204897318) (lf 53332555800657) (lf 53332555800657)) (node (lf 3490127) (lf 7969849206241004863510) (lf 3490127) (lf 3490127)))) (node (node (node (lf 122887) (lf 95666437472284) (lf 8560118003799113007142) (lf 122887)) (node (lf 15637815465) (lf 1008918473160097820) (lf 15637815465) (lf 15637815465)) (node (lf 7047094345) (lf 1035941170838716494) (lf 7047094345) (lf 7047094345)) (node (lf 2056363) (lf 6124994649384040972300) (lf 2056363) (lf 2056363))) (node (node (lf 927837190414786694) (lf 1008905281637974068) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1466419) (lf 9371783754641110941742) (lf 1466419) (lf 1466419)) (node (lf 131405532684431) (lf 1022431474018287628) (lf 131405532684431) (lf 131405532684431)) (node (lf 15571026104) (lf 6936669404126758780942) (lf 15571026104) (lf 15571026104))) (node (node (lf 5972893719) (lf 1144026464598868044) (lf 5972893719) (lf 5972893719)) (node (lf 12416639145) (lf 1144013269855010868) (lf 12416639145) (lf 12416639145)) (node (lf 14564384921) (lf 1022418280818081818) (lf 14564384921) (lf 14564384921)) (node (lf 3195173) (lf 7010510426915794632724) (lf 3195173) (lf 3195173))) (node (node (lf 1288063580436086798) (lf 1135032459349426276) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 140200551866543) (lf 8486430117691059191866) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709890896033) (lf 1022431476434206768) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227993) (lf 8560009910810986151962) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1253511) (lf 5637373959) (lf 7231979464182001549372) (lf 1253511)) (node (lf 12684976269) (lf 126450682986524) (lf 12684976269) (lf 12684976269)) (node (lf 13893214411) (lf 1035951066443415636) (lf 13893214411) (lf 13893214411)) (node (lf 1958063) (lf 6936696424625011425292) (lf 1958063) (lf 1958063))) (node (node (lf 14026940559) (lf 1008906381015384118) (lf 14026940559) (lf 14026940559)) (node (lf 29140480991253) (lf 1144009971320127534) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101206735) (lf 1022421578547707918) (lf 15101206735) (lf 15101206735)) (node (lf 139104999932092) (lf 8117288046444081840142) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 14564139161) (lf 8926216276) (lf 14564139161) (lf 14564139161)) (node (lf 103916399648939) (lf 837769592289312822) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398294557) (lf 1130504672277626912) (lf 51133398294557) (lf 51133398294557)) (node (lf 3408183) (lf 5903651740395191353366) (lf 3408183) (lf 3408183))) (node (node (lf 11208532131) (lf 837765192095219740) (lf 11208532131) (lf 11208532131)) (node (lf 499745) (lf 8486511182484352008250) (lf 499745) (lf 499745)) (node (lf 107598678058756990325784612) (lf 1022424880169648188) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3506533) (lf 8117540254620284813338) (lf 3506533) (lf 3506533)))) (node (node (node (lf 5033287691) (lf 139646432673797) (lf 5033287691) (lf 5033287691)) (node (lf 91276186993368266130636814) (lf 1135030259721961500) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939109294114947084) (lf 1026943867054456922) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 974965) (lf 7231970430594467725324) (lf 974965) (lf 974965))) (node (node (lf 10403111059) (lf 102260621656069) (lf 10403111059) (lf 10403111059)) (node (lf 846777897163571364) (lf 7527091336166825705524) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14430134419) (lf 1022420479438716948) (lf 14430134419) (lf 14430134419)) (node (lf 3383707) (lf 8117459183229922230286) (lf 3383707) (lf 3383707))) (node (node (lf 15944730714125) (lf 117656804606038) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860061) (lf 9371873831031705026614) (lf 68723570860061) (lf 68723570860061)) (node (lf 15034196172) (lf 1130504672546062372) (lf 15034196172) (lf 15034196172)) (node (lf 3547567) (lf 7231844335302459260950) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 963869282075574300) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 1008918473160163404) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071983720075411622) (lf 1022431477776384068) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359091) (lf 7010591498306157215776) (lf 3359091) (lf 3359091)))))))
set_option maxRecDepth 524288 in
private def p29641 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36ce5f491650da236cc8bd8379121a242c8be517b8d9e1b44375917501ce0ae46b183d3079237726d9cbe9137e27048be4daf97d2459436786bb0c3a186c6d78dc707c60f946d9917b1ac536be5f486bb0c3a186c36783dd07be0f646d78d5f22f7039c8ba86eb137e270403c517390e601e25f4cc210c2a2fa2589c38306f22c4a610c6b902be1aea5f4d1650c662fa433d8c21232e0ad41a0815b0d9e1b441e2919322cf359c1ef8ddc98431b3c64f91670da22f9c3678c9f22ca0d141a08b5506ea0e6c1e38ddc97d31b445f48be722f60d140ad815f16aa1ae4339837522e630828bdc6cf17d2327c8b3c6bd0a86459a5f4c6cf0dd62fa42a1918e97d31b4436786eb17d21ae435e8673068a056c5ab837d22f336cc8b9c3e71ac545968b9916522f645e48cbc6bd0a861b3c375918f8dde324a8bcd18f22f61aec30d861d0d7a45cc8b286cf0c66465c33d917901ce1bac3678c890dde324c633855d0b5e35da8cbc6bb0c3618748c65195932a264c03c518fa2f61af48b991650dd61b3c64483e50dde324c633855d0b5e375a8bdd18f22f6186c120917322ca1b3c319918d0cf60af48bc518d8d9e46328c7c6d1231d464e36786d10dd62fa41cb8af8a3231cfc381518f868a0e428c6c6eb22ea1bbc2758c92a317012c85782150682004486651898a721c1e02c87070f81461e02c84d322ff45fc3825185887a05242d385392307134c8c0c7bf22ff202c3d1517d857a01e28bdd17322ca1b3c31986770cea1ae411e80eb08a2057c8bcc6eb22e945de31f8633219a01e402382a6a2eb27144e38078a2e71a4431986150cee09842f3517181be01e28b7c07909d6459a610cc870d9e327c3768c9109ca30842d88dc30ab631928b6c829229e451a8b5c15f00f1459664386d117ce2a140b387cd22ca45ac64885b3038a34da8b5c6cf0dda327a3e6c6d102dd05c635684f90a921f343ea877310560d4c31386e282df05bc0b8516989b216428b2c6cf193e45948b3c6ed1921459664386d117ce2a140b391651842158c6a7916702df00740b751678da205c28b2c63d0c66139433d8265092d458e15a91618cbe0a8a8afc35322b2153a8aec335065a03fc0a8812ea2431b3c3349120a2b71b241628169211615248acc7750efe1f3a8abc6cf0cc21b9a8aac80d0f691e7e3ea879ea2a7057c11e80eb00f1429636581670ac642928a8c77f0ee91d8e3b1914f8ffa1f9a880c62f22021dc2210c4210bf5453684b8812a1ff1b2c1ca90fea1471b2c1cc816922920d4431690a2a2971b2c0b4854aa2930e6483e479990461e62883c5c9220d451e20a85f0a28b05f40c78f16a2873d4c0c6901aa28302c40e281bca27f136426147f3889e01e2344c7c70fe61a2289ec6010ce944ee27c8546a2731c1c02c47698fa21da289bc4f90a3144d63fa862ea267197c14f4815838a049c05881be8def1bdc40a5131849e190a37dc6fb04f21ce40de512f90461f12896c07100ea074a895c0ff026944a62988518a24f1974321512588ce119401445f58b9217d2891c45f21a144861df86e6a23f0f04373511d8b9a174410a46898a8e1a2431746ff8dfe1fc4317511b89ca11a288cc6fb0f99445e40b87c688c7118c2308028a12b42543e35115804a05b2889c09107ee041c0145111a212209a887c5cf0ba200a23cac7fd0f294436279855b0a8d43c62e590d08ea3172431787f30dee209437146fd8dfa1d4237cc6c70dc6209c37c8761104a1bdc3b68245058a43c41a783d50629442e2f9874d221320343f25107882a17d2882c7e70ffa1eda878c6e321e20a02881c62f0f9644063fe87f4a1ff0b141a750fd89e2145a87dc47f21f31f144118790a1ef13e422e854ea1eb1f144118812a1e71ff43a750f18e9e1ff441450ef8426199410b47078ff61c1a876c3ef084943ae01c822f03be07f2874c323068d439e07381daa1cb012c118828d0425438e07e80fb0d3943861668368a1bf0b2c19750dd8b7219ea86dc51d0d39436601b815700f1431e2fb8449218d17e62e685f90c85435e02683f308be108a86ad015086a4072869c4b707e6108a83cd07921a610a421384af07de124a869c443088a124a83cc4b720f14346368824b0c85431e02590c6a19f0c8414683c2a19b012c1198078823303e408c50cb878619a41e350c981f2055c08c50c7842e009c21345278a4e1a72862c15b03a1430e026844900f1430636883c6a17f1734367869ca17b0c141a350bb85f20d1a85cc35d02d542de07081d0a16b205c3f1473f90221cfa858c22f216142ce0ad81d8a163012c0ef8216a15f012c11882188f0f203c3c350ad8eda205c39a50ab8d8a42a42a583510f8a1a0c37f88130db142a6362876b0ee61bfc37d88130f9a15242a586810c421b62853c3af016206f2852c35521471a342a646dd8d9a1b72850c45300f1427e84f86d910261bfc3b587ff069e18ac347509f8c3e188c347834f213b200c406876ea13703dc08f509980da151284bc8230ed5425637b8824a1270b3418250918f8a13cc1ff86ff0f4e142a847c6fd0ef9423622686b8a11705a41ab5089824e06ea843c825210b205c3b6508385860d3a840c2d105ae085a83fc6c909e615742a3507d8d9205a41a948219046208283dc5670a15075e2e68665042217fa0eac1d500da075a83cc3f30855) (ReplayFast.packedGroup 6 0xf3629788ed11ba238c46b864d182614ec46d84f9082a145a1d6c63d008e18cc02684c30096012434a83ad06620f346f28dc719ba365c6f08d21061e15f624f88d6879b0de436786d107990eb636786d10d6e0eb41bc83cd8dd6246a1d6c69300920134296863d008e18cc2618de51bd233746f08d21093e14544a241c397d20064610918f0afa0eb4339860f0c3a070c36786930c7e18cc6ad8049008e012c0269199054214b43758df1134a26344bd88a709be15741e689570b7e10546b74d5b8d7a01e41a2815b1ab61b441ee839122f1070e1d686bd0ce61a7c307861d0ba6370c272840d1b7601e41a281c30da20e446d450af9bae04443de8df990221c626ddc6cf0dd60f9c49f897b07fe36ea6e1c6cf0d861b446e18df18dd61bbc4da4dc380f20d141a08dc30b461d44375855d1905370e37787510dd60f4c1ef8c8317c6325c5a98b9f09e60b0c359909e8ea31bac631457d9842006433980e909d6139c2be87511b860f9c6bb4dd7887214e26d4c3df22f133ae02c809b0d131c3438143ad8d6e0eb407484eb09ce15f434447518ea216462ab8590875b1adc339860f0c3a18042da83ac9827238437488ec879b370c67582791b510eb632285c7075a15f41e6807902ba1a263448df10ea31d443f3cc530ae6304a3a8c6cf0ada1ba460d46898dde37c42c8c5610aba2ffa1e6c6cf0d2a18fc31986d10092011c0258331054216441e686890ea226d4483896511c20ec4122855d09e6456a3a8c0490d2a012c19886cf0aae1ba46fc8da91bae0c2c47646898d9e1d421d6c6cf0d861a5431f86330da213641d68049008e012c19882a10d121d464c886e913491a262c88689136a26b44a4890707621954355845d048a1d42344c5570dd2274c476891b12ae194410286b3048a11742f990b50d11164645386e911310eb636780790a7e164200ccc210c1e18743008be9231e1b3c36186950c7e18cc3f3867b00321af41d690af219a45dc03c853f02ba45a48b6517781d2139c8b6c57d1be2459e8b3916d183a156c630516d8aa615546015167990230642b38c58a223054c09650cd8a8643062758078a15f171c0248047009627644e682a10662193435588a111d2081488885f2875b1b3c34a86d107260eb4860807902a60cbc85750c1872618fc31990cc803318cc3f3867b184218748c7863f00320e4c1d690c1068201e4866c0df05461b3c36890cd17de0e9455e50cd87360e5c57d50c18d9e1b44857d16d17de0e545d343ad87261b3c34a86d10092012c4ec8917066a0eb44744db7904e1d8640687609b371b3c860401998421adc31987e70cf6183c30e8be90ba6463c31f8db71b360394136801904d5366e35b85c70d9e1b0c349863f0c661b4403c90c3219a0124023899f13b2245c4e6852d05421934355898b1b3613e419e86e31196209c16186a718ef2034401c8030d1d0066367869305f207f4013801900f203a427584e118ee1094874852d0b2136de31f86d100be0d140ad83411b6e42bc10b81df072209a23dfc80b0f7d42be367863f0c661b441e3829e9b6f1b3c36883c518ef36dc1f38d668fcf3084307861d17d2463c36786d10fce1af463b90af068a056c1a0916d056a0f14368839122cd45b61cd83a116c9444688886e2a2cb1aac32684c3081e1b8c88885f0a15f187430786bd18ee19cc30085c70d861a4c31e8633215e0ae48bb807921860e4c1488049139a14b4261864d0d5645944c550af8c3a183c35e8c7722da0cf4857917d1b371b3c36883c5139a228447483a51b3545b633986010b8e1b0c349863d0c661b4415e8079218601240238917139a2284465852d0986193435583a5048a0dd4161898b12a60d3c8a38dcba29e1dc263bc6cf13b20ad48be86cf15f632843688bef00da0d048c58ba7078a0e5c6cd47e7984218743f3918f0d9e27646d98c770d6e372a28bc6b10a2e44142f84dcb8d9e323c6368c990aa616046f84c77a31e308430e86cf0fce27646d986b70ce6150c03c8c6d01c616bc3678c8f0c7a125c6f8855b18511f9e61086b70ce6183c30e860117d2171c8c787e70a8614ec63b8dcb0d5a1b0c31e86330da2011c0268917139a0e6c261864d22cb1b8c8b689529b9736cc03c82b91b951e863d0870d90221c326e5c6cf0da2372c6af83cf0792359a6e5c6cf0da20f941e983c91b9537c66eb83e51aed31de4c5917c8fcf1f9c3768c808fcf308435b860f0c3a18045f485c7231e1b0c34a86d10dda2f8464a864d0d5637c429f815318ee318427c86a507361b8c41488270ffa20343f388030be61a3c0ff82c506622e726f8c9b122f936ce0ae8daf81ce01e2610d18f0d9e18cc33b86750d721aec610823d01d636bc6d9807913b216d437689b09b671ae436789d70dda16d44d74daf8d721b3c6d786eb0dde16d44d94daf81d61aec11e8c2100f21ae436786eb0dde16d44da4d9b840a366a5f4d18f0d2218cc8b28be91b5e185433b86750bca1aec2f3823d01d600ec03c90cd1be218cc34885fd009a1b3c36891971b66466637589d2a32f0e0c1bc81fb115d37c631986910bfa013436889cd122e36cc1ba81fb119536ce6f88d970bde37826d7d18f0c6636bc6d99193847a187433b518f8c66463630d867522df114435c4db397d21b3c3198db30cf6463464f89bf138245ba8bdc0e900f1)) (q (ReplayFast.packedGroup 6 0x267433d45d980760eb44df877b19a623242ec8019113e31e41fe860f13961944034805b002208542e38065001a0aa46b58da110761df405c8ed48efb227c3288cd3119235ac34e84ef00ca00dc006805b0f6a02e44eb8e9719a21aac66d82df0efa1a3c3bf88089b4336bc35e4d6b857e0b4448a86cb048a0dd41a7828319d743cc3b8480387fa00d401c867304d609c41258802935f3b441728e969007334c1c8477b8032227c63c806900b60ff43078011042a272c01d83ad137e004c0358ceb1b421dec33d8da50cba09e44a8842520a2127c827477b913e0aa44018cd30ef61a9c4644803806e00d401d88e7040a3d0473989af1fd91dee30085c7006e00ec66988c91b7620ec7978d6b20261ed466d82df0636275c3bd869d0d56203427788029b77334c35e88c90b8e00d401c803b1b5e0afc16889150d9609141ba834f0ed6208c3eb85db0c8e24e424a8641072209ba6d7c067001e016c34e83310a3e04ba6d4d09d0d1d3686034805b07fa183c0088215113e272c01d83ad137e19cc6d2820511ce334c46486a71b4136967f683e7206d368644f801918f20ff4300803b075a26fc2e38035007219cc13582710486092c1b989150d960b0c1a7876b10461f5c2ed8647127235be26c8d1781622542675c05b00760194006883b01723b5a669c037007218ce1658632998f1944359820522160a1241dc1c510f51d2641187488e3300dc01a803904d609c4121824b06e6245436590ff069e239c15f82c3119218ce19e830287fb019c03286330c6219d435c83fd0d1317040ed43fd8c661aec2e689cb00760eb44df883b00ce00dc01a802b007201a41fe8d8f1aa632bc67a8d850c0a180c06681410316016438188110e320f4c3448d83022a044416d80ef21d2345a1fec6330c6219d433b803b075a26fc15a83fc935f062c43d46898c6618c433a803b075a26fc1ff893909ca072c4d743fd92e617344e5806900b6004410a868910760ff46b746898c0a08746d543fd99a600dc01a802b19d60ff41ff85d7198e35e4687814103161a22675c037006a00ac01d8cbb1ad2340c702807b0282062c3018cea9adf17344e58065001a016c6b783ff0bae24e467684d9017935be034805b0b9a004410a8065001a00ec6708e051b3a02f42f784b11bf9357e145829106e11a2602c8689013d355e32e84df0ce93456033806503a1336e17282e707d1334e01a803b018e031473185d71cd531e61c983a513ae308632d86e697d300d401c8677133b18dc1354989806e00d401d8e390bae38c23f8d1570a420c8436047dd807200ec818903f0bae40f23e2c6590bf91a5601c803b1fc2401c2eb90008c6700ec1d689bf00ce0194007805b00d2006431989d70cb61ae435d86770cea1b9c2da82a9135e07640e587b511ce0d1c0968695024e262486d82cd056a0f0a3dac393066e0ef41e0833d122a227c46486cb048a0b0c1ba83e9069e1e6e84b87788d2b00e401d8f891efe175c7b946338d2a254432e867509be18ca361c53b0d711a5637689af0ca61b1c36186590cbe272c44f86ab074a1b8c413880d0f6a1ae429d86950f891b0e37689af0ca619d426284e51272116436184a10f3620343da86b90f8b14bc29d898912e61ab487e46c3881e1ae42fd853b13961a5620a8988875b172c1d6463d8fca20343cd46338dda26ba1d6c6150bc9006631f86cf17d23084300860f003200e401a863313ae272c355864d075a1b4448a899d006a00ec2e386c30c7a125449c864708b625cc35284f307fe156c2ed87d710461f143f887ff0a9a18bc1a6868e8c67006401a803b184218045f486cf0d8618f43688633092a1bac34f86450b8e268c48c893d12f215841bc83ff0db234a42ed4633803200d401c8c210c7e0eb6339826a83871ff43ee401998f2463c610861d0c66070c33d8be900320eb447186cf0d2a1b443758cd31ace336c1e383c90d7a0ae4146807902a60cc2669c61d11c6183c36883cf1abe345466981b71add345636786d101ba01e40a883411a2a0ad48c580b91aae02241898d37173205a45b34d978d9e1b4414883c89adf05bc69b4c7997d2308400c81c3075a18cc33d869f231e35bc1f28c789aff19342f84d6fa31e308430e8633038619ec5f48019075a1af41ef83d3056a35ba382c80b0e0a01626b7c6cf0da20af403c834506820f141c88ddc9ab7134467ed17f00b131e6307861d0d6e45f46e985ab0d9e14fc2a181590ea233f436786c30d2a1b4437583df07a631e464b8be31906371c27c86b10aba098484f83031afe0b7c5a94d2d80b246440f84d298fb6203440c4d2182a201e266ec28d0429336e1e483c70572335e1a0807891c736cc47186bc99971eec38fc80f0e3d304e2a18078928b453c3e548e382b636ba1e6c6eb18090eb6319869f0c8a183c30085c70d9e1b0c349863d0092011c02684c3075a0dcc1e686b70a5a304c8cc864f11c610547048e0d0d62451c3f088230fae204c2ed86d907f2154423985030926248a188c64f0d66451c3f183111003205c400868e91c71bac4c643cd8c7a011c319804d0986012c02486cf0d2a1af419883cd11c634b46658d29093e2512471c63d008e18cc02684c311c6304e36789458dd6255a471c8e30096011c4a2830f1b4a127c66b49459ba6127c66d48e3809a012c6e7830f1b41) (ReplayFast.packedGroup 6 0xdc01c87f1115126ae0e28fad1e4e05fc72d4887806e00e446787f1859a0e2418247dd99a6233c2ec876d0cb6016c009806b0c1e17f42fd86750fe212bc211476d801a019402d80b9110a1db437788bc8edb2314456800f001a016c009806b0b16163445d8175084e22dc459816901621054762446f87fa1bac02d8069002211bc109898900760eb40338065006a003400980190eda1f7432d8c2103b216cc2dc858d093611a486883c28fbb019c16d8069068e016c008821311d6228c4e289d1073a0b0419c85c70ca21acc10287dd062a18043b285f30efe1faa3b6c05b00d2004423782131312019c16d83470032221c4ce88eb078a228c4e8839d0ed926761e18c2092e7091487f4951848a420a46fcfab1cb205fc792488780b601a4008846f0426262403382db068e0ff400c884980b601a4008821300ce019401a800f001a00e4125826f12a230841ae812d01722124443883f067225ca424c00f00ce016c09688490672237c43b8973838a23567bc8ed103663eba424c037006a00e442481c50dde23544b948df867208147f48fc503523b8a46ac03711be21242c681c511aa02c44d7495180b601a4008821311d6228c44089d1067208144a849898c1e1f124a8c037006a3cf47f4818b1cdd239e12c864288df34541fe803b075a0064237889b11ce1bac4e2493990f607fc154828091cf0e0c3628c210bb20e4c485824505860d3c3ba877f0f9e239c37789a691cf019c032806900d6162c2c69195130625340b490f69193197426f867a90f7183c3cec6590ced17661de8c2088df00641fe846f0bb20b6c032800f001a016c01c8383017205b41c88fc11fc606a477045d9806a00e4125826f0bb21bac61088a311020e8c01b8035007233422ecc3bd06ba1bac01b803500722674440446f87fa00642ec846e8e3313e42a4446f88de308438c860f0dd6274238cc6eb18421c623a7c7fd0f3911be1c18c210d461d3c37588a3123221ec1cb8be90c0211ba44fc3a50736222243dc3830c8a171c362803b114624641cb889f08de09642eb905e8e9f1914362803500720b44125837104d6058437588810e3219bc34e90d109de115c4d185650db243d42a64719914622041d18037006a1c642eb8f551d12062c80e4719806e00d401d8f512026062c74245d980b617641c983fd05b6019400686eb0e3202e41c88383006e00d4007800d007200ec138826f0ce6090c320849502d61d3c78a8f2b03523a6a3a7c00f001a05ac1c1803505be1d3c3fac76b1cbe05fc7d8476b82ee062c726474f8d8a213c429834f10ce05a42b090a888df19142e386a30d8a00d401d891910f6228c12282c3069e115c3b588230fae204c2ed86d90aa211bc24c893c8e3300d401c824b077a09bc1ae8881038a1c6401b8f0d02ca268a38cc10d12f11a5601b803500763cbc731817f1f6917661fe80190bb21c642eb8be905520e4c16d86c500ca01ac1c186950e9e24e234ac0350072092c1de826f06ba1bac44089d111ce1a543e2471997d20aa41c986c500ca01ac1c187190fea1d3e12c86eb0dde1d3c32d86750c8612ac46489ab09da17ec3e287f121ad1d3e48c89d111460914161834f0cb217ec3e285f90ee219d425481ff0ffa25543a7865705011fd601b80350076402c73f8f4b07ca062c82d83210f8a21da38cc0350072092c1de826f06ba1bac4e888810f8a1c6434ac1c506420b9434a45d987fa17643fa83fd05b60e0c1c88938913f00d401d887b08ae190c32e867112aa125444f493980ce00dc01a802b007200ec034826f202241947a78e830c6e0f940a0818b0dde19d482e90e91f3603bc48a90690b6a21b248ac507215d1fd61de87f491cf00dc4c48f3702f23c823fac6eb006e25e4440810d038a3cda2ecc3fd0bae1764034805b002217ac10a83fd07061fd416d8390919312ac00680132235227e22c893c90f72464451824505860d3c32891008feb17ac01a805b002600e401d806b04de410431b85ef0cea418c25784248bb3175c1de85d88e3300dc01d89891e5e05e478c45d98dd600dc01d888112f207140868f2e87fb200c2ec83fd0c1e272c300803b075a26fc2e3805b002201a400c889f042a31e438c88c90fea227c32886390c7618042e38035007200ec135826f0ce60dcc24a893908da245468a887b12a211c23fac8c900ce01a44738347040a0ce46c94471806e00d46808cb903163592236c6470d4e171c365824505860d3c3b5877110461ff43eb87f50bb618bc238846d197d254644f86310c720194006805b077a275c05c887b0d8e45940e289510162333a3f2c5bd21cd1db6102833920751c6644f865119a6239c35982050be61f8c3f28817101a1db43a687189a2f1d8c3bd45d99a2a1762668cf391fca062c736499d838a25ce72b8f2302fe3ea22ecc8030bb120ee363864d0dc5200e01a80390efb0ad4123826a8bb3176441d877d007200ec401483b80ca003402d8039017220ec765480390763f9a38cc719113e00d401c82a90502090c122826f071224523bdc2c106720c522ecc5d90efa1dea3dac6370cf51df644f803b075a26fc01a897307fe24e43be8d6f09291df622f8d168bb3006444f8c7907fa183c4e586510c0200ec1d689bf0b8e176447386b3040a331c2f982a90fc6205c3b687188bb300d401c88030bb2))) (q (q (ReplayFast.packedGroup 6 0x1c6636387188ffb1b2489d47fb82a243a23f7c6c922191f8611c90ba8fb3020c85c43538d960d4a2edc5c70bb5043e017810e8be317242f841f3806207ca0f8c03103e110060198400880700cc201409d805a027204dc02d0135027e016809e825301040944113805e044a059c03f0165082602182088417010c10542078086081a08ac02f02290836021820c822300bc0884419808a106220bc045082d106e022841a8be717242f9472b902e1caa3d4c8170f511f5640b87d88e17208c385478b90461f823aec8230eb91cce41187328f071fec3c147418ff61d02387c7fb0e1d1c563fd87148e37202c38d477f90161e2a3b2c77f0ec91d6e3bf875a8e771dfc39d47318efe1cc23dcc7d50f711ebe3ea87ae8f2f1f543cb47398faa1ce2397c7d50e5d1f6e3fe91348eaf20343ab47ab901a1eaa3c2c80d0fb51dde3bb87848f871ddc3e1478f8eee1e3a3e8c7d10fdd1d4e3e887528e8f1f443a347ff8fa220c2005c81100151e0640887808de7203c3794743901e1d0a347c8090d1d1fe6403868e8fef2014347470b8ffe1a3a317c7f90c5d1c263fb862e80b31c2c02c47038e120162380c70300b11bd6380805880171bd40054f5587fe191c3528481012a09bc0f585e08eeb1dd43bf882d0dc51f1e1d9816906a21a3436383530c5a1a1c31386e3104a205c3e3854e869f1b2c1a743578d960d5a1a8c6cb06a10d5636583548db31b1436c46e38d8e1b8a2a5c6c90a95153e364854e8a8f1b242a345498d9215222a6c6c90a9917762e385dc8bbf171c2ef45e18b8e178272dc0471cb53d46024911098431b3c61047c58b9a1f1200cc6cd00313d3e12391629e97012c8774f3d809a43b279cc04922553cde36890e09e4b01348694f23806e4322790c235218d046601b81188427012c10942158096085210bc04b042d086e025821a884f0134213442b809a10aa212c04d0849108e02684228853013421446e78d9e1b9a10cc04b04313b8e025908086e31b441b840a7806a029a0f4c5d103d1047e01b811e823700dc08d40bd808e02f2060c047018117fe2e685fe9dc300dc84d412f809204ba098c049026104d602481348267012409940bf808e02fa05cc047017102ee02380ba823b00dc08e412d809204b2090c0370241179e2e585e68bfb17342fe45fb8b9a17ea0fec03903f9101e01d8406880b00ec202440b8076102a204c03b0811103601d840c86d31b441b4436b8da20daa1b6c6d106d90dbe368836e8bd3172c2f446df8d9a1b7a36dc6cd0db539b60238e6c9c731b1471c4e098d8a382276bc04b22393b2e0b490a920f91bce379800a9d17035c7454e9b8b6e1512745c4311ab53a2605c808b011a190a742c4270b9e0fd434e4df59aca16ac6fa4e838c760954129869d1cff13f427f8028922b051401989149ce739cc7fe83e31fe139ce1f283e7208d0fde1fb8469003a1402737c4ab0b6213b2736c0df095a396a735c24701be03941508e63a16209aa72dc08d0175396612783bb0545395e023804b054138e636486cb17b136962e585e70d7608e46d24e0d8c2a1ae2704c6c90d8e323a210c65d0b9a183c2104de98ca21aac3714de58ba218ec0fe826a9bc30f947fd4dd3857a221a6d0c3411b41179684685e49b9f304c2e14dcb9d0e3d4c0c5901a9b8f05740ed4c138a82304a2bac5751486300c2af8c189b8705dc0c58e549b77054c0a886bc9b5f14fc2964da58d721aec0af83469b430cfc03c4d6f8c3a0cfc35d4d6b9cc23cb40cc901a9a2b405476a849f202d3346024804b066931e675b8e1d02fe3a5a5f4ced71efe06cc7da49cb9f7a3e1c0d98ede937f005400b816c8aeb26fc2ba856318b126fe530855b14ed26267ab8fd702fe3a2a45bc1c5039629fa454c65d09b219ea443c65d09c219ea3fac5c90ca21acc10285f28fe3171c3eb87550bba0bac30083370d751db62e6898880b7200c02d446f8fea071479543fd806a00ec272849a80b70ff401d83ad003211bc02d87f10ed921263b088188edb17343b683c318421bac45b476d99a61bac3b688ce8fe311bc02d82db072218ec01a803904dd1f7622e907e80b711bc31d83fd00760eb401b803500321f7442486eb110e308468a88a900b622143f8835d107e26be0e28cf3195a23160bf8d34915300d401c837304dd016e2e688a900b601a488e8037118a26bc4dc835d040a33dc6aa8d3b02ee21c2462c00f00ce016c0968069223a173401b8035005600e401d88a9135e0d744df8205071223124dfccf7196236746bd8d551a3234ec37785d70276062c1f280f5122a36ac6c986b71b4d26be2e68d950fe20814462484999a6176437588ce8fbb11bc1fe80190fba1bac03382db00d20d1c35e85cd1092019c032899d8b6e07623eec3fd08de00642ec86eb1a2a25e401b8881038a0434679446f87fa006423787dc8fe300dc01c90928fbb1bac3f8805b00d200443ee8213131200ec1d6899d116f016c0348011042600e401d88eb114627144e883c512320e742e386510d660814821903306f209142eb90ff1b9617ca3f8c06700ca00d4006801300761fc4443865b03b216cc2dc858d093611a486847f18fba221c01b8039116e1fc444248b7801e019c02d812d00d200441098989006e00e445487f1118a08144d78f750dde049c45e858b116d26be0e288449153) (ReplayFast.packedGroup 6 0x125c29090d683e748547f9833301d6405c2189015083e40640f9842d083b14842a24333a42a3fcc1999013087610dc80e8673202d0cce90a8ff303e600ec1999017086210fc80a901d047e430a199c03b242a3fcc0f9842d083a435411f807900963fac20f901900923df480d85b50db61adc1998fff061e23640258049066e0c3c19988e10ad223a286ac41f203207cc21690d507de4894216921a883b107c80c81f3085a16ec247840d0a8a13b430a841c8e37453c3fb47138e361c4a90ac41f203207cc2169215203a435421f843b202e404c1f78405244b14842a284d708450416082869ca44703bc088521f821e4876001809aa43303e408d431f863e1a7290ac41f243240620f9c1f32032107e21c9013086640541f7843d202e110480e842d083e10222fbc083014d107e257860b084907ce02b842d02a6057c0ac8f7d1ffe3cb429f921d242a405c2188437087e4054809901d1ee6107c2fb85eb1fd60c3c20485d30bc63f9417281dd03e6082c3a1873ca42b48740af8fff242a487a910c3ef1ee61834204521f895e435290ec53f085a4874809843b085e407480a860f0851487629f921d202e057c7ff842d216a485486a521d885a10c421b9015216a404a90dc3ef08091076216901d21aa10ec20e8405202548563399214816701ec05952198d6e0f8c7ff52179ffe48561f18ff2a427020406c80baa4231a64198520f810a0394053520d846e07f2905c2c106720baa904c0e721651fce01d87f2a40f36a44045205805e00cc0188f3a899f087c10644c98992014c26752038a0a04426cbc0dd0522365c7355201864604ca304c7030fa2182285dc6a3217547fe12282829ee7110c7b951fd83ba07c28fdc03b006a1252146c321051a446a8fcc3af048a429c8568352a3731b448dc51f782b204828fad0e3023d47ce24f851aa3b70b448ed51f185b20dba8f7c14f026547b606d80bea3d7020c0b651e98caa1b8a8f3c1b31da947963ab82eca3c71aa419c82c1021a0bb28eac39f23a9478635686e2a2f31a848bc51bd85a20ef48de91be86d70b441de836aa343191c8d0470f8e1e1c728efc2c306ea0d428eec3770f8d476e1dd824f06e1476622d84808a6b44e429a51d7820e1404010816ca3ab049c35a91c88a6b1f0429a51d3857e0dba8e8c38d0db9473e1eb8316a39b0594895c1c5225547060b491c089a7034426987a18f4202728e5c0ff025d472619c82c1062d471e0b78fb2a38b0cf48da51c3848a45228e0c379073244ea8dfc3bd0dcd46f631b8370a3770f0c373512b874644aa8dcc2d10d39431e29790c6a36f0dec3e351b585960c02407c669101d46ce1d78245104546c619e86bca35f188c36c51ad848e09b28d5c247054546a61238642a34f05a41aa51a582ca468e2798548a3430ffc2f0519f83f60c128cec2cd1d063cda8cdc45d0cae129a8ccc3370d79465e1b0869ca32b116c8a55191a24a190a347c7650d1d1e963a987a4a31f02c4253518b9d060dba89bc4f3024e1ad429891370f66445c40091858c52151a8bfc0810051331e0588cc682e3059c0b847778d461dda8bcc6490db145de3249040a2db049c20a851aa2d30534096516583f6179a3b1c7630629458e05886570505424e8498feca253049c35a84f12251457e8ac854aa2bb049c35a9136a2b7117405886570945451e1628350a27742a41a8513582a604ca895c45d0162152c0de911f8e761f3a88ec45f0b25446e1198218a22319a4373510d8dee1cd2885c62d0a9d44060b18350a1ff0b3418050fd86ba05ba87bc1fb0bd143d61258368a1df0b3434e4cfd99fa1332876c08b018143a61258f36a1c307d413450d382b601e2866c3f1080943263548c768eff1dfc3d150c78c021ae285dc10d070e143436c87af103942d61f78422a15f069c28c50a58af61b6a84fc5cd0a42436c2fd85ff03ce427611a82128eef0e1c36c405988021ddc02c509b888e112435c46178f7225422f2c6170bc9424e88c87f8a1170ffc82d5083811202e2840c6bb08aa1af283dc38b078541e607f815102591fa611e83468f73117427c87e30fd2445c3cf87b90a9e129c0d9851aa0d3055c08e5065849e0da2831d0410a951dd61d987750f8d417e7db85151f75417604480c09f8b191c7e2505b8ab63f9c3f7504f83f60bfa823c825222e1fba821c5430d79410687a86d8a07f0ffc29884f10d4a41ea81ec00b0e211bd6094871f0de940ee04480baa06f180429786c08ffb155422d87fca06715547fe50318bb6142c3d787dea02315fc36d500b81be02fa7f8c45d1fe241fa803c74f0f95400627c85611ffb116c2a34ff18f961d3c2514fed89e63fa622e85469fcf142c7f1c7ab0f913f8630085da9f8b0ffc2ed4fc18a761af27cdc6450db13e2612283569eff037405f4f7387de109a379c6f30de91fbe22d87ee8fe31a9c3f843118b920c42745c0451d1520561cf88149d131b2c8af46f987621be2737c6c5213d39ae0238e889bd30acc7354de58b96379228bc5c90a2d370e27490cc9aff116c8524d5f99a245720b8c6cb02e117962e585e4998f17246634cdd81aa46124a8c6b1228d20c6026907890471b2c8454817890a39ba408c6c71bd1176636785d8901f1b3c88f480d831e370a405c6d11abd1dae0c6876a90131b2c4a848078b9235fa402c04b19b9)) (q (ReplayFast.packedGroup 6 0x1fd41028d168b8b172c2e8861d03fa18c431d867b0b8a09aa1f6c61d0c36180431885cb10e228bc50282c307da19ec6f285c5892215fa1f6c5cb10e6173454188710ba20af415a8079042a27b46dd8245072e0d3c3b8914f0fea286c175c3412421002e1b986310c7617142e585cd0d761ae433a8677066e11c48c9815f08a20aa413282bd056a01fc0e7820305d60fb4005887122e50fb60e58d7885d72144427929080170e5c005420390ee21e403c41cf908a211c03c407f907e210403c400b8d4e0b0c30286030d96091432888090ee21dbc84b90f30eae1de414091ff05da0bac1f48043040617b401781410baa073c63b87db0e0203cc1f6807f001549be1878d12a4d700dc9374d8f9b1e343c1728dd8a31b019403381daa103055c09042b1856249aa37cc6f91986062c68546f9831e064c6534471a4f2056c03281da85630e3c93a82b108e21be4132839b1b6a0f8c1f38dc924f2359237cc631231a0ac493a838f0d321734840929324f626b4668889911c21aac32682050df14a4e238806f057a379293dd08124ea0ac4238838f0c764a1c93d9291073635941f28dc8a523057c03c823d252149ee23885cd0ba21ae435e82411b4208541cd927b1b3229f44f5820514314a3e1028d98a4f70e6c93d5287a4f24a0e6e386bc88e3019403381db08e14206158838f056a18c431d85cb04d643ac14f447190da0e6c23842b1871e18ec2e585d121024a3c15881fd056a09aa840c6e1071a0f2413286310c76395c84086e1071a0e3c0ea83c7250e49fa158c63b25060ac4948c23904d54a3e370838d07914a3607284eca5171a642e685d100e6057c10a8330a1031b841c6838f00c601ac03a80772102426c86a87fb25161ae429e81210b3218c431c86970d32130c0b783c9021202dc887528b871e01dc84087fb21361b8434b86b70a5a1652944c61b0ce94a1e2e585d106420cfc0fe82b50c6218ec13582a1006a03646d05285847207f2941c6bd0d7601bc11f8dc724fd4a066ae8d5305ca33ca93fd27d1aba0f8c6ac527d87ca0f9c6d6527ba4f235941f38db504ca32e40bc818b1a8a3c8c6805275871a0e3c93a5279a4da42ca93bc2b50ced49d64838905145a1b8431881c5074e07546b283c9078e0ad46b7867b0cee186c6ac8de501ca36841f18d5ca4d70e349358a2d03aa05bc0e28d3524e705945e9526b871e18c49358a0315021b9c36d83930aa229c40b491df0ee644642a484f314b549ae0b1926a9d17127c745527184820d1a937c0f90106443a936c06f01ce03846f2526b83aa0e340b781c51a6949a63e7915106a1499e22e854a8e0f1c1c299477f8efe132a932c3ef08111e0e3c187c0a4c708cc10b509d8bfe42742fd526181c603ac24a525f89ce038424b525981b6420a338c6710c85427e0738dc68c2f185c325c64b13e5424e32c860f0ce9185e30b89e713d21b242c589eb0b1e278c32d867f0da246fc4ee86ef13e2427c36d86dd13de15441c585c90d66276c16089e509e6424a921c38b0db9192e89b864aa2ef40042b09176a26f3f8437589f08c971bb44f54617a26e3f844f892430c2e192c92c913713d213e43128fe113e216348df89e313ba193c09389ef0c1e17ec207851b0f66445c83f89e4a4b31ab435a89f3237e277230bc61713d244dc7f089f10dd627cc32d858d237e278c4ee86b5024e497c207841524b1497e22e84f90a361edc3a784a1098a19d230bc9e9226e3f844f886010dd627cc32d91bf0c1e27744f786b50c2d4976272867492a317244a851378a2227ac4f485930b2a199c364867f237e277437789f10db61b742a8838b13b60b0489b89e4a4b706e476946178b9216344f184150c2d49662fd89eea4af054409952558f16204a84fc6610c1e427c35c52539fc227c2928c2d106d1493e30586590ce9416e2c589f28fef1f6c3fb4fe1a14a27844f28fe107f20ffc1d689ec9fc342944f089e913ca13cc33f8fe10c8e27b482d852f1c193f8636d89e90aa2279485289e108b613cc33f854720b61f2c29781c31fc149361d086e29fc319fc70686b91fc227b2925c1c30f9549262ed847b0f2f1e5c3ef5247881a113c8465245889e103233fc67f13da1a944f2467f8cfe27ac92289f10dba1b6c4f286a913b618542f382f90b5e1b02922c6a113c9490e37589f28cff19fc37789f08cff1b7433f9241871e276a33fc6a913c91466341867f0d021d848aa83170a320cdc29786bc8a2f105428b523f85961a7291ec1df042548ee0ae923981d2076286fc33d21bd46760ac85448a3f1b448ce4329a466054c0978f510a3e0ca434e52378c3a016c03c5215a1c6485291ac27d040d48ce08181010d3948c604080d9014e484c05c922f88be19ac8d4522d8cca0a7a915c0db03a148a60778112a44f18d424a5225891a190a90dc2d704a60dba90ac15502351d0e2f7820888071d0c103811584e602e204fc18b013d0446336864280af03c40bb8110800f1e046fc805700aa044408a800703de100a3c7c78f0e4d1d4e3818753055d45be1d28397073a2d9a86ac45322dd4076224842891b318d424b47e182b61f82243c64104d1107e2438642866705140778515025107ce21692151fe60ccc0759017086210dc80a901307de101420f901903e616bc216841f203248547f9833301d6405c218901501c6) (ReplayFast.packedGroup 6 0xdec1a852d7a5ae154c2ac855714c14b765388c530aee320296dc5790aee2ffa96cc6590bf54b5e96b8a7f0aba296a96bc5650abe3182911c13924454b560a8832302594b4e05d81330b12076274dc27d1d354b4612e8642a59f01cc03781d0a59b107c05352cb802e003c0ac845100f14b262238078a58f16e40e952c5a2721f0429b52c38b66075242fc0e510bd4b0625980df01753a6e2f7820c820f111c0ae85211d35041608381048f1f04a43c784188f071e0c29952bf889e102295ec449084d0fbe1f7844308094aee1208078a573164c2ca86670dcd4ade1198346a56b185433b52b3a46604ba958c08101b2029a18dc31b0d3908ee11d90c2a55f03e495052ad859a436a955c00f002e01e28b3c00d002a01e2871d0e302350bd617a869c88171c342054f23a466054a3f3d0e30239016602283eb00b11e8617a81fc810f0bec7914085810a021c3214781806a038403c44cd886e032c23a807b0f421332256c4ad096a190a2c8c42f07d6105c20087810f1115d61ba8397101115b625f91670fce15a42b68bfc897f16448b344b98aea12e425f85770ae628f225fc4b914b215e45fe44b98aca15742b08a38852b12e425f864285170a2c14a8642a55303c4172810ea54f16cc0e9415382a6148c09752a58e8e082a081c529020604ba951c4bb1cb53d4607f8f50a543056408d529f897a108a84cc07121314a7600f80b8a53712f481d50a181d6428294cc033087244e23b5c76b1c4a05ec7164007800e1b7265bccb7032205ec6554db184d209bc07180a687af0f5c6d883e11b89027e066809e87af0f5c1ed8daca52f022488752758c7649d2949c33d22e54a1e024804b242135f65cf839517c52f1e5e38d7d1b8a0b9c67d527584de34bc136521f99e605146b94e13887e381421b8e12a43b0b9c8fe520d82920504684520581b243ee04080b8996f35040bc8cb69baf37140c88cb49b0303346a5c07d013534be2e585d1241934160a680f7023533be0aa81da99ab0c3c5804bc7978e33fc1708cf4978f0b8c1728d8083ef01cc0fb812090bf1244053443f887e10ec6ff47fb83ba34b22f6c5ed031a05ec67845ed99fe05dc6a0440b9bf2487a17ec02f0066340a0f7c1ef196e062c67f41ef831a07ba175c01500ba029a174c2fd22e5080e021803f19a902f604080bc83df0644653400b888e080a003c007001616bc36d40579ad205dc6a44007a50e0e3c93a800b0b3a0e3436d90a521021ae4120800700ae05bc67881a719de06ac3fd8d0081e7341428a8cee80af015c120816f1a96069c69781ab0ff637da02bc1410b96173c205917300ae03cc6c28caf0a0e375c06687bd03161c3490e8914822705dc078891481e703cc02bc5cb0b9e102c1328141022617dc2f685071bae1ef46fc805705d503ce12086012102172c2e7840b01e6141c1e98df30ff64a4c0d3816f1a9103ce2a891732102172c2e7840b240a2f1c52e8a2710be27f451c8a5905d207bc32380f30bb60f4c3eb8df3212e1fec8ef81a71a4903ce22d81410872375c48a87c101e203cc89c854d019a035487d4bc7831605dc0b78caa8bdb0f9c6dc42eb87ce34f2089c6310bda0ac2003c6b922e642042e585cf081648146a98d731ad233cc28382eb022610e40a285070a721f043de891510c2217442f800701da03c488791391a6a020c0448cad018a333a089c5cb0b9e102c6b48439210233cc0a285070a721ef46fc87c122e6354c120920502de34d40bf80f1195a044c13281ef1ab20f446b287fb1a26010489c80c30192029c0408cce85d7172c52e8c55178e059c1755295829e0742949ccef0a0e3492936c06524d94a4668085071be54a2e1a8819f0e5e1dca943c00b250b16cc36d527b81f2047a93cc0c5227149d600586db0b5e1af28c6c4310e0145ce2e585d1250940c684b87549beb00740534d399a7e34e41728cf09a2f175c6b44a83808a01046934a0d8d2e17342e7852d0c0712bc21244718c0611c24f6c3550c5a15324eec5cb0ba208ec0fe49db8c8e0ffc818483f9ad2141c6b947f399e616a468447d189f21522158c2bd0cf5002e36d82b1071a0e3c00546058b96173c20445ed80ca01bc07280eb1bc911c66b885a51ae50fb63e88702840717342e78521084d002e318800b039a080c35d86b90cee11c48fb826519e60fb465642038c6218741018065057a3794236c0e50cf5080e2e585d10c3a07f430d81cd0c6218ec2e685cf0406354c018846d24fe19ec1358d590d6e00d424880a7044a35cc2038015010235a46d08079199e10e410b8137007e03246aa85c584f21d4a236c1cd04ca19cc6568d710b4a35cc8fb8cf307db05fc175c16f1a69080e8c6928680170dcc2e6800b0c02186c30e83ed0b8a0aa413282bd056a19cc175820308da281c4fa89db058a0e543fa82450fc642141a7446d85d617b441f89dd250e0e5423645ed858609141cb834f212e1de42f686bd066e18122f6cdc708db0f0c6fa42038ba2173410a87f313da11b443b88790bda080a4f6c845108e17b40e747f3907e210403f85ed9b4236ec94586bc88db0b0c3008245072e19441a7846d212e1de42f69211066e1adc302c3e90c0716a42d58e0e8bdb18e40248dbb0fe601e424a885285d717442e6821510a2277c4fb8a31109e01e46dd85d505d628322eac6b3073a)))) (q (q (q (ReplayFast.packedGroup 6 0x1dbc9af854ea7d71d3c33d84c522b54fa6262867ca7cf194c37153e58cae116437f53e182d2157483e877322a2446440f93e0a72311749c853e38dce199c2c953e18db2188499b53df8c6e09b29eec1692152470a9edd097234d4f6606d80baa6d70b4c9b54d7d873635f2997c247265d4f5e0b19374a7ab28fc1ff8a7aa7a7058c9e8c1c51f794f3e8799388a66700e401b8304829b05349994b4f87fe2d3a9bec39926f9112e922840d089619d29e6d1590a914f269e48b1107062f829e5c3851459425684a8fe8a7930de41ba8b50a263197c89853c78cbe46a29e2c6cf0cd244c29e1c375278504860368120a7870ddc50151f982c647e29e0c3850706280a9dfc24b06e10d4e1cc8352a6a713649a953bda2b2468a9ddcefb1f4206b480d53b989b2117c24a53b788ba05a41cc8e88a76b112c20653b382d24d129d8c1631f614ebe0e28fb08f8b023c3e253ad832e39129d5c16f1f7946b612591aca753154c7f653a7800e46a22f4c03b007217a2845c4f321154e960588edea747197c1e553a18ae6157460d4e6f82c607140d0468b858a1a84737462b8c561a2c1a74e6f89e239ba9cfc16902c629e29cecd0521bd4e6e2ae91a2a66f157499b51f3824e1ad48f981c0a73307148445395a72a406a9cbc17f1cd14e561ae900ea7270ffc97453918cae1f6a737c6b51cdd153684b912f09e6059c2a6538fa12e44bc1bc855d21454e36025804d0bfd4e2e12383c2a7130e8c8b142838352151c3168282a70f07140b2819ea70b05849a541df83be08529c1c033005a120a9c0c02f006614329bfc1a305de1d5c396534982d24d229aec5c926b937d60368df4a6fb05a49a2937ba2b2477a9bcc4c508f51d663d78758a6ef059c9bac397048a0d4a9b9d14f12a14dc6283902ca6df0e548a3536d8f2e47629b1c377072e09149b147f98a161ebc3fc536382ce4d8c8ac8352a3b3156c8ec536b85aa00a29b4d117210a15362a6862d06a54d9e0418172a6cb102424d536382ce4d124f6d12f212e27b29b0c1771f9d4d7e3148c76a6bb1ac463b5329859e4ca21abc6cb0f921f3c63b91510c560d5a9adc44d08094d162ad9344a6b305a474447b9882a1ee44a8532984924ca29abc16302d229da9aac3f1089e10129a9c45f092d1f160828174841f083c3e253519e9a3a040c5900ea69f03fc96a534d832e0664807521982ae48629a5c24b059a0e241b750e9871243a29a4c4f308ba153a9a3cf451f9a05fc73d448b8916190a9a2c4f326853d560e187951ea94d0e22d854ca6830214053533d9b62020c1374f998c6a124a788c44d0811372e99e8f11031e372a77acef5201e06b47cc50658776419288ac02122294cfe0d38ffa9e4f01c403a81d09b973c440c18fac9ad7372c6b5818f032638ba788cf1102fa3c9a99ecffb1e8a05dc7e64e7d9e8e3f3c0bf8e7ca67708cc10a522d81ce0742108c21124594ce6082816ca66f13cc2a65335804202ea16bc2d726420dc22fad14f0be935fe82b8f450a0e414a317c45b0c5e1f6c8a887cb1afd438612490e0a66703dc0975331858a05a427c8da9228d4cbe32f82b50cee09a4996c60103d61776322869f0bb94cae01c8069006e019c85e8306a65307d40f45327a642486a992c24b24a124e649c876ca5c3195405892e10dc54c8e168836ea643007c011816ca0c7116c2b09062a63b116c98e531f8d8e195412283b10fb61dc43e583570d1a153298dcb3708b62c72860c4e921814c4e161837b220148de30d9236a3171b448c544018872100202cc42f00b13a0e3688e829d0b013474252ad8da24ab274dc2231d35422e352908aa60b04fc982517b809245ea954c14325510276067809ca43b087490e474384461d0a910c44f24411e8611c87a0a3fb08748fe4d8182f236024a8c64f12a102ce06280b2a403054490048078d56201a402c2311009277e30b89dea47b08bc91e526582aa4862221c44324c902f606c80bca61f113430250b5888642d279ec4431e7946b61de925097ff0ad48d6435594b64c4c5ff8bc5261e2ce4161931b18c2296c311816306aa314c96b90a8a63b059c2a5531b97fe2f149878b390586296c98986210c461b6c2a88c5302ce457c1aa531984c24ad2987d30f262f318498ac38f0db94c3e3228c5d21e318548b24bffa61e318c32d824b23a23184322864918ba2ffc8789315071207ec87b848b04dd4c568e8930f18c631843228c5d184218541de8da4a61f296c987931386ee0e145e291d118c14c3e52d86eb18c247445e286db0aa24c3c62953118c2a19d2987c6210c460e6c0b3915f06a54c3684a86e2a2d708f48b5530b90021d7c18a5309864243923c1c15721c5167e2cf8782a0630dd48185307888a12bc21453058a2a03d40944705808204fc382530381be12cc81d53018cd6130a901c0f1028a060c90152ff81ba420a97ec0e5092217da97dc5c124754be600d8408a5ef18dc13452f5a5ae29c452c856914ed4bce36e8586a14308fc850408f8122023c32152f18cba117c3215031858615d481882eca5df192422d856108f545ee0a7917a8f0710dc281847308031e0c20050ef8da243ba976c28b25d7037473552e988b211ea973c44508490a960aa81d0853b0a9431b829ca5cb2df42c68b9ca0cb0b4483252e1a5c206f2971c07508114b8639c882aa5bf) (ReplayFast.packedGroup 6 0x18ec13582b505763b5a97aca8d038e3262950ccf90a0e36e294bc5cd0b9e50e28f2c1cb192546ce34c8291051e0cb21ebc3d71ac235741ea8d58a2e3127405f4ced836206ac6768d51227f03fc94b50af9b9236d41f08d64a0ef17342e7849d016210542158ce2a097172c2e78d790d6e4afc41f502ba05616ac2d49076a05740b42d2902a9f4f18dc33b451fa666147a72cc65f1cb1269e2289170921b46cc96b92f50ad6316247ec6eb0dda318247ac8cf0dda22f2479c9c50dda269a413c3d320951dde8f286d88de70bec1a34663a6d61a7227bc61b0c3a01e20bac4f7121a05d447a860d11e614bc47d908b1205183632e804d008e117c89f44f782ea23d400d80630c2a0eb49f7840482eb183448b84f702ea1314483852f11f61b6c2a8890310a24ea489787d3286905d60ba89170c1b13dc2fdc6ef120d05d62fd891b0a5e13dc483805f009a005c00a80470cb61b7433d90e704ca23ec48181752752072c897885125421f4ca1b816518f2127c7db45fb89ee1bb4483450f8cc24e3227bc4f70b5e240c47d855d0db6245a27bc5b70b5e14bc28788f50b1223f448184f909ee243c331938c8a1f16d42d7850f0b6e013400b8015008e14bc2fd9433034e05d476445fb835a409c24f902a8a1f013402380491f4a3e9c24f8eb489ef1ac400b8015008e01242c681751206246c4e5864d09ee1b8c38c882722aa42ba27bc1af03563dc227ac60f0bf508ee0af854483db00e411d4097821a1ddc40e872f0346025c04c819f10321eac40d81c30d4219241ff8bd7230a42ec2878229088207b427a84f702921bca2fec60d0bf94f3e1458e6aa5c30ee49705169827204ec78640f781ee45a2964c04d259141fe2b3907ea5bf0b0c96f462782a2472a142c55f070204349c3427f850a189c13f530b85821aa419c930a8a9f0e647c4845d048a05a49db854f07b64f3c3e542818ca20a02803c45d274e401c253460b8c16179aa23d42d105151162228426a20f1ac488343158d660c52864c4f3219120ee355883a890709148b18ceb20f911f6241862108f9510e8ab821492e70e6498943a981d242ca140c3a912e6081467582809de33bc480481ad1f2d189689788210a96152431286850dc5441e3279106a3e313bc2a7519f823e49ec8f847778af219243bb504f87124d2c166919f2432413aa20c083005150fe1d986e2a87b505c51a838517dd507e01c8037060517f6330941f0bf93b7676e81b91f0950ee2b591a48ff7010c3fd50a78d96429a986c65b0ce946ce2b892f4a14f05a422e930d0ee21f2c8d9868d0a9d3e260b4845d214e1cd488b90850a9e1a347c45395a72a3ef25e4c0b117923fb2a1cc449084950de2b59435838e16b23cbc6470f42159c3cb46298d9618a2276c6750cee03ac27654339dbe16dc7805431855a44e2a17c5670ad6290aa16c1c30f4150ae329865515614ba632f94208f2f1e5c974536d8cbe0ad4a10530d848a4e428cdc7dd0aba41028acc56506fe42aa3b4c769067545068ac934886af1ad41ab4bed89e60ffc2ad850c97d74bdc33d4be587fe4db48c245f58bea146a5efc6b10f7128c651887ee97af15cc3d08d290db12f263e5874f23352efe2ae8a729463401c8ad4719a61a1c62488c3a32281243e58a8beb121e24443758bed24462f9458a8beb0dde2f7c3758bed0b1a2efc5eb8bc90fba446440e855d0d42191436c838514612ed630a867c962b1b6c36e8bc9176a2f7c2a88a3117ae46943e7873102ca071c1b98b15033d488e32d85e4976b15442bd8a31176a488c5eb43ed87da181a911cbc90fde1f3c39886dd06e64e1c58ac10d071e2c528a9c7ef249646122f2c615256a38342f2867522a61aea387c70f24454aee04481748513114c95d41e5846207941448212a8531d3c2535427874e28d23fdc21d0ff54bae06e92eb0cba02faa12d2330259508e22f84d909254e9e27c8fe8a69b059c2ac92669b53197c12382b51b520a828d0c45b0fb5464e15d9192a2631b4489842d783164d32129c25305ad461635291a09f8b1b349d347a18d4a3f120f1c1e30f4141fe32392e8862b0b1418a897291b313cc2ae91850db2187c3108c770f9241fa24dc4e5092e126c46c8461257e4972a10c4e50cf5507e91e85e6a83b13cc2788c74a5d30ffc26392e8a8370b141d591009df340640d68ef8a83309141a7541786ee0de45465415a62a282aa09d315169950461bb837513f9503e1bb83751401451e1bb9146a81b0ddc1ba8a08a4ef197c93b53f98cba130a8c8c65d23214b7e0b392dea7cf1b349fc5047a08e1b8a84ad09527cd19ae33591aaa817091c32f82b5053d502632f82a0a28f059c8a35343856a23222b1c1670ac64d0a9f7c65d27dd501e06b8700a80b091c15054038c6a19daa00c5c90e361fd23fcc5c707fe1fe29ffcf2d032a3d229fec0b123354fee122914ca7f319ac9d353f7a12e20229fac101026945361a7914d0db14fce1028898a3cb479440c53f182ce15228c9c23925ee464a18ac2050ede1d8418a51859032204c63b912f23094fbe26c8674a7cb48cc09a45f58bea1eda92ad2550fe936a6958826a904742c41344629848a4f9210cc23504310d5e1d582c50d9613cc0b483570a9e18b43148da910450d5e1d582c502d20d5a9f6c08f02d53f8e7f18546a6bf05a436591b306ae)) (q (ReplayFast.packedGroup 6 0x32c2413cda30c7200ec01a91fb127a36743e0c4751961101e17e87c1056a209c17e861b0d6e0904300832d0b96173c45188e3257e101c56f482785fa19cc30d82410c620ac486c47c185fa0904196863b0d3209cc413806d01ce1f0437983cb06d245bc6b283df1bb51f0617e86b7104e039c2e6832d04e618042e585cf257e2744203c4070f81209e2e6832d04e6186c12090d9000e48dc0ad882713a331ac1028b88904f1adc30085cb0b9e1f0495f84068f83412c679440787a6101c1e58df6880f0f2c94842fd8c360ea42ce86b70b9a0cb42e88241042e18c42e585cf0cf6508446484eb080e4a5c4138b7f21b20bf45c789d1040a2e944758b890f822dd24e8c5cb0b9e186c1d486312842101c120867b09d6173419685d1042e1adc4649297104e2dfc64e89d118d61f046134b8f8b96173c30d83a90c62508420382410cf613ac2e6832d0ba2085c35b88c9252e209c5bf8af911462b2456f87c189ee0ffc0ad8db90a730f9c6b442fd85fa369c6c88d9d1b3e33dc21c8045028a141c56f8539055650c43e04b7f865a173402488ed13a6229c5068205131a369c68c85151b3d209e1d48631048219ec31d8e57104e200c8604827875218c4a1082410b9a0cb42e88217068a27746d443a98b9a0cb42e88241042e18c431d83a9104e26cc4da8ad509ee0d144ee82b504d60a8495888a924252b56318863b0572513c150482787521adc2e6832d0ba2090410b86310c76209c14f82a701ba42cc3398470904f186c35b8827048218ec31885cd065a174410b83a90ce60a8406f8ae7141a4c0c56a4ae782a24aac96a4ad58c36090431d86310752209c3398e570b9a0cb42e882170542037c86c86970d3248040848599016e200c88748278d6e11c490494488fe737c44ec4797873e2ab21d4c3a9065a0f2a1d4c5cd065a174412082170752325c57b8b9f073a4a3a1d4c7f3068a1adc19682410c02172c41383a908e2114c3398ad5174a23b44758b8900f2221c2738b7f0f2e2dd256ac39d1b6a0f9c6b243a98c622b541d4867a95ab0d140738007246e1bbc4ec48278fe60d1435b88a315be229c41384710c36275e12088e32891209e45388a30b962be412086012142114c03c888709ce2b543cb8ac88fe71adc2e6832d0ba2090410b8601068e01d46dd815b02ae275c23887f30ce628346768b8f18fa2b7c4138ae6971f1adc3f98601065a2e245c78827a09614c41f3882698fb17341028c6b18fa0e742988df699db369c2d48d5493af2d4c64b8af70baa2e7a196c00706592316462818b02f233c248dccbb08ee37fa196c91b13b233b4196863113ae5144236c0e308d9275e48d89d69b070e0c1bc8b1892370cb448d833d2101335e31d869924d60dbca1e491b9236335c67682652865335e6768cd70c621a646f78383070a282c18282630ced246e6768035065a18c431d86990482246c908906524a20dbc191833d0c3641dc33d80e51b0636841c188d0a0ef1adc30d8341048200d431886390d2e1734071867325fe368486184c313a6229c296895720ee2632908c32d048233b431883730c36360c72cc2650cf5360e1968341067a33b401a8cd70b9603946d0917511a225ec353864517ae37c4272893e9237246c196833d0721246e6768d8301c60ad448d4d83865a4a4c31d82689a6719145eb4ced865a33b49498d330c7609ac15a891b1b0627646a8491b865a0cf466b86310c721a5c2e686b728a219cc0248047009a23444e988a71236130c296857512ae26349b987709b070cb431d929304d650d46a8c05b242133b61968ced252634ce15e863b04d533b602d832d067a0cb46c18ced0646335c93a835d1a660d0427b81c5110534ce69981a71aa133b61968cd70c761a6466890e922e609ac999823d066a054403c861b19da37ea6c1c32d0d32360c1dd8cd11cb243141968cd71af251461a092369cb318c415c8e59289f037c33d4d83a89e0dcc6c1544f865a50e631d929304dd360e1968d83287251360ad922ca87318c486e81d49b070cb466b863b0b9617446bc8d6104820e246c181fd04d5360e196834119ae35e412086310c720af4339805b09ee430c02388a70986333c0588956865b360c196927ea86f34f469f83e11a694dae5ad8a0b0aca2d32666cd11199a06b469a4d8f846a0852196cd83286e20141968d8e85c3354c6ae82e11ac1363e34c82ff1dc22f1c5058b5b070a50e46b0432d900a360ca1b8cd70d320dcc1329333065a4dac1c4835d1dc2363c4d78a0a918b23146794d8f8c72172c2e792811b1e19cc0e28a8d289a291495f8494a89b172c54386450d462f5c531536ba86e4daa6c1cd83100a512e0a7922c9b074a1c6c1815d0d79360e318867b0cee03a491b4d019b0637241728d00a89318c433d543987ca3712a1bd4370d7600e494386310c361874158867b00f236ec40254378d7a4bec35d867324fd335e3008cd70d7545f664b81cd151508de01c823722f914962e685cf0a4a109a6bdcd7b0bae36729b5c699056a0aec1328ed726d60cb2a19c6310ced335e30086310cee335c300943500b650caa1ac6311be219d42da86b8a8671804908c6310cea43540758da099af18044ebc63113b2275c33a86771ade1aec86a80eb19ad201634c85cd0ba20cbc40292109a2f345c6a9536b8c7609ac15a83c8a667) (ReplayFast.packedGroup 6 0x37f215bc221061e081a14fc3e11ad1080610081a70352332208cc29f073e0462159c6bb0d7a056427b429f853e0cb41598aad056e0cb40038ba7053e04641c986310c7613241598aad054e037447588ed05fa1bbc2898b9e853f04641c982fd065a18c431d82b3155a31ac14f42b387460466003832d02322e9c196811905fa0acc3d2927f0c621bbc5cf87770cf50ace196811906e61b741598ba68f4b046419687a5000e2e9a3d2c2fd0d760cb42e58119174a1a7c32288eb11da0bf431c85cf0c0208fc3778b9f0d7a304c5c492bf24c22f5c5ba42b3870a288208cc119000e1fcc15982b515f61bbc57b42b3800e046419684c905660dcc3f982fd0b96173c35d86bd0ce608fc30d8543257e229c3d28af915aa45d2453c63904ca12523d2c2fd0d76180415a8afb1592101c56f44c98b9a17441188216855f274c6ae4119865a31f41578ca1078e0acc1968c7d055e32841ae811909911dde2e086bc89930bf41c48a0b169a059469f83e31a790abe30089d0854b036c15242019a2606cc66741198b9a0cb42e8863b0c6231f408c82a1042e01cc03781d106720bf493e8d5c8233046415782010eee0ce40ea82c1000e0acc1b982fd0b96357497a86a3099247923bbc2db05fa49fc30082fd24da07442a186be855f173454581651919080616d87f318fa229c14c82fd0b960abc5438339038a08040ea8d5c855f001c15987f318fa0464453829905820dcc17e86a7055e075419c8d5d25ea13260e586450eee2a02157c2db05fa0ce4100c59d0c7636b46ec8d9313ba080413592b1242611ac26b849d1ba2035c26487a5055d229e08c816105b6001c159863b0d320dc41c8411985b618ec3188c7d1cae0bf419685cd0ba2335c77088a70542085c0398119067234fa453ccdf1a8a0a644534cdf806e17442e7808901f200a266bc2db18fa001c15985cb0ba2335c671807303fa337a66bc2db05fa0cb4318863b0b9a0a8c15090b119ad338e31d863118fa395c15982fd065a33dc6718cf099ef17340968cf7007242c48878089114d33de6808d3906ba4aea678d21305b6003c00e80bb00de3792671c2db18fa001c159832d0c6218ec2e680b519be42c414f82fd072207441ae943699bf0b6c00382b305fa340466bcd3919470d741c84ca18c6218ec14f88811bf532760b485572275325e29d813298fb31f43f9832d05660bf41c48aa106720f2c6e4477782fa05dc3bb4c7d865a0bf41e28dc907c636d2635c8810d75274617e86ba931b062c65748818b9a174411a821685670acc36e82fd1b8a0ce419682fd1102282c9b581c51bd635840ea85bd8b7a1af2440c6991b8a173417f830121622202159c2b3000e26345ad8381151926361c283831415229e69d8d11061e34fa289cc130d790ace19685cd05fa1a6417f90b10fe618c431d82b3008e229c15a82a085670bf434c83010fe618ec159836f0a261b4c1bc8cd717fe2afa289c6990c761fcc159836f0a26001c5f742b3931a0acc289c007282d0ace34c832d0c760acc2898abe85670bf434c941f060203e48878089065a173417f90b10c6218ec15082b3000e2a3407b82a5038a27444e9d26f1aa9263617e8699060249ac1c28bff13e5220607b898c8fe70cb42e685d104e6086c4e983c51b3208143f988811bb60de463548818b9a174419682730436274c1e28d99040a0dcc4408c6b800e3282440c5cd065a1744139821b13a60f146cc820511021fca4e9c5cd0ba20cb4139821b13a60f2c6cc49d393a609cc17e832d0b9a08141e58a8b1b9207141878d652896348a4e9c27305fa0cb44e98c6b079642bc6da925904f2337a635c32d04e618ec34c83cb06e1274e2e685d1065a09cc10d8d910b9a1744196827304360bf41f18d9293a337146ae818d1bae49ac67d498d9a3e0c3c6ca48818b9a172c64e8245058a1a7c322914d065a1734646855d13a11fce4878205157d01de03a8077068d0bf63f986050fe60bf4846483f9ada35542f78d78907b10ec2208e00905f17342e892628fe71fcc41e82fd065a18c42e585cd0ba219d433b90d5047a03ac130821713a61b6c417883f02be16ec8ba8d7b1a2e45f42f7898d259226cc0e68880971f145496249d385fa274c35c4b7f884a37f24e9c5cd065a174417e86310cee08f410b87f304c219d407590d5107a172c0af92ab22ce45d402d910f1af64b244e985ef131b37f42eb8d8692af32ec6608507194d1fce41f82fd0c621fcc2da86748fe7057c17e86310ba2173c33a86770dba435411e80eb2556459c02d87f3005120f600382fd24ee20f241fc2fd0d7120f617e85cd065a17443188677047a085c6d5867521aa03ac702883d21b2343c41f8e170a0e274456f483f85fa18c433b867521aa03ac02d916a907b23b44e98205114d20be85985c10d71209e41f8cf28e0b0bec84046f39a2e35e2289c3cb06d1101e3528d3287534a846e04311892a161217ec3a90b3a1adc2e6832d0ba2090410b860105fa19cc203832d0c6218e434b85cb0b9a0124023804d107a23b44e389d3098614b44ab898d082a328c7038d9f19c6382c693843d0402032c2898705062220bc34f86f0880f0bf4339861b0d6e173419685d10482085c2038da71b46209c4718d5516fe055c37983df1b292dfe2e585cf19ee4afc6ce850719ba0f7c23a8d9504ca))) (q (q (ReplayFast.packedGroup 6 0x4d3c6a4409f80121cfc02a8d9d015637e402380b51b0a51346b48141013e00d4040910f01da09946ef82e7031a043a04fc009289a35a4386863919761254003809f1236161470140b5808e0024386803922e6098c17c82db1976377c0cb840b1a9604e46a4913f1a4902ae6ff80d701a236e465d826504c6377c90e8d8480ab20bc1908df3051a082a004c02f0c6218ec3908009105e08cc1928321051a0c242be8ed71a4a081c6f98db9054604e40d781b51ad2352406d9303253637fc6fe80d706661c04700822d04190026085802f1b3a010c02a80b51a4a04e40f682070e0200246ff80d105fa32ea004c0091b3a02d4692813903da00bc02182070e02030c104827301861e24228844508a638046fe8e050a2a17bc055841b22e23382004cd9d016a349409c81ed005e010c103870101860154085815319760bf40048dfe85fb1a6406b80d51b7235a411e826304ca056c85e4009816a081c6928d9d0e8a1e241048451088a114c7008dfd1c0a14543a185ef00121062104cd9d016a349409c81ed005e010c39082070e021a6434885cd041238045068e851bfa0ccc1898df3155a36e40698a8a8413367405a8d25027207b401780430e42081c380815f041214442da85448413057c077813902520c4c6f98aad1b72034c3448d68840f17342e7842d040e082435b8e05086a180c6fe4209885a1a6434885cd05fa38020a9cd9d016a349409c81ed008600bc34c86910b9a08240a9807502be056c7008d69019a1c0410382fd8866283417e420981861c0410380df01d22e22103c52b1bfd054e6ce80b51a4a04e40f68043005e054c3bb8db882a702d4692815313a633820a9c05502a604c46f941539b3a02d4692813903da010c3a2802f0626081c0ee81b51b0a352401c843f260623ac3804131847a0a441a383c321064d2a05ac0550e2205442678df3026202d46dc852502a632ec2098ce1052202e400e812c82a71c442678df3026202d46dc8607085a01ac2928151009236740218745005e098c6c281dd043a082427b8e050bde37f422384451c0237fc0a281530e01104e38884cf1be604c405a8db90c0e10b40a880551b3a010c01780c5026614f470081450825181e292823d15cd14962e685cf00e2037407580e319c237fc65d80b3093a127c5bf40b582a201546ce8043005e18c431d85cd0b9e0aa410f8607054204b400e87a50a4a01c405a80db01be10946b48dff1bfa05048c6452580aa05442678df30c7618c41548607054204b400e87a51b3a087c021802f0fda35a40a085250e011fb60a880550c7618c41548607054204b400e92d28f4b030c06b80bb096637fa303c6070186033c06489d11975181e6ce821f099e37cc0a88055008600bc30385250e0205040a28d691c02325c0ec4525885a1494702824115cd181e032806f00e20aa4a24917b0a7104c60a880551b3a010c0178273026236e410f827919c204b400e80b90186036c06f8d691bfe0504380852b887a384c35b8e00899f04c4105c3d11b7104c60a880551b3a010c3f6802f026237fc0a9820b1c02051421e841383da1c02105c00b0d6e37f47028e130bde088c303413182a208f433990d501d61ae495585230261054e06a80d11ad2045685b8cba80ab367402a8412820f03443804055864637cc1848745041601540a081451ad2380408381531bfa007408a820d8d6e381208ace9b0bde338410680db0229082e1918df306121d1401784cf03da23b470285250f7a082c0ee8d85007245cc17c90e91bbe14ac67080c9018a1e92295c0490b9a173c89f8d490696243c2f78dfd097a14ac215420ba46a082c1038ce10bde09cc05f84bd1bf923b626783231be6054418480430e8a09049498d8503ba48d41038ce104e609dc05c8db9001a02048b38cbb085a23b438047a59976098c6dc41ed843a087c1118d851b72381413082630ce607b465d44cf82a2012403884cf043a087c6c282371b71133e06183231be60c2402187450e02149470292930d6e361470081dd087a48d46ff80df19c1104e1848d9d00861d14390802f0d321a442e68d25066a04e407781290a222ab46dc821f16ea1ddc03880c30f4a3a143808ce11bfa09e420984ce8eef1ddc56a8b8999c206b46b44b75827203bc09485110d321a442e6807502be3a1470083331bf91e9634c86910b9a01c406180df1d0a1e94380477795aa35a406981a70e0235249818dff25361dda56ac1d90b6e16e47008dff087a501a556c9d319c2037414890831a92069c545d0c51ad1274e0d6883da89a35a2146c23d0b9a174410b828d1dae0c941478df31a4a06e467047bd8086088c380457d808601046ce83251a4907b608581ed012a50e20f6cdff047a1ef46ef869907be35a40ad80e7068e42f499581ed087e1adc6fe8e010b4a14dc28885150266349221fc2390c6210fc7028673056237fc0f68776887f20f421f843501d64b246fe432d81ce15f4187832c8afb039c2be81d1066e1f960ae86be8afb08fc2be807500ce017c471457d866e18c431c87e50ce6011c02692871bfe3384261857d1bf9274687d8ce08fcb039c35e92370fca1b6a476c0d1018a37fc6708047214123ae0688dfe8fe7055491647a59bfe1dde2188dfc8a4b10b441e84350a2714946fe43e18d3209841808d2e865b4a5469242fd9d0a) (ReplayFast.packedGroup 6 0x4a6c2cf8caa888b11145064607880232f42e685cf0d120024303842a8d13100465e800b039232b42e685cf225a10945068607897a32fc0658ca48b3f030c0da81b3197232942e084bd197e02fc06b8291196510062cf800107d632a40e48cad009e0fe43038ca50d1232fc06b8cb3046632c438086d70b3a16cc2db8cc312ae3304239851508011c066538ca900020fe434c815b02ba0f8465a880512ae32bc18182e519a91b5e0e4860319591a260e48cad0b720752303c1c9195a030c06580c9197e32cc2dc81db0ce6056c3f2459f99520724656859f0a2a33042db81c9195a0554301c0c303b1167e00083eb0c0632fc0e48cad02aa013c06180010c0e330c2cf899d1981181e0aa92a68c070724656815501864b1a2bec0810af9171602880c30626100a2e0c4b10b9a173c973457d852202e220bc3eb082d15c6684818b198114e665f818b1a0d14ae0f78261131a33d2292c0dd013d102e20582a31505144e52e8bbf1509133e52b8a5f082a291a224cd4d02ee342a21fce15031e342220dc41b02fa05ec6f5442d81020ad405c441b9a9a06546a04413887a132c8c08532881701140218d9e86671a642e685d1042a085c14c832e865b28ec6078565180d03666b28d53046635540ee808101b233cc689831304ca100c6b0873d24390c9612090d885fb2f1c42342e38dd629b2151c325105d0a7e278850c851b1b5c6b0420d8dd63102105c05f03a508260aa90b6840f012407f80f0828733cc6ba81991959043e02f922c8003000498780010c0a113c35c40018002340c6828d25040e043c0a185b91ad1081e10386390926380c36d84b8840f043c10385b31ad1081e08785af233237340008d0307be1c146ef41f18d2e0124026852c83db011c8bf41538922161a0a1c0011a06069c0d68d4901563382087c1ed0002340c0a98d69021e050c36e410f8b02043c96b8e0283db18c40f686db0dba19ec453857e83db043c31c85811c06124c25f415382aa48e2087c10f1c06001c2c041438e0a07b2087c0b5021e4b7208ac56f0ae23062087c90d016b154436d40ab808e337a004c5cd0b9e5112001c15501c2076a000c0091b9a02ac6dc829f03aa02d465d80e10006000431c85b30b72380c2498114816b000c05a80008157000c00080ab197602d60c58199016a35a2055c0091b9a17342e880e3021e0cb46ce8231042e02ac40282a3029e4b1c6ff410f800600046b4818d04ca377a055c0ab0012373408583e11b0a0b940018143005e17342e8804b0462085c1848805021e44e43b3833a821f038c01a842d1b7601e2055c043007e0a32001c0091b9a042c11582271b720f846c24001840e37fc0048dcd0286000469280ef02a632ec0f8810f0e3a000c3a080d7015636e46ce8805099107c60048dcd05ca0b8c6c282671bbd054e0008d2501de081c6ff80091b9a050c08580d10006043c17282091b09000e07780411bfe00246e68143005e17342e787170e3a1c7c89c842d1c2610c46fe84270a2204a4184830f11023672000c2071bfe00246e68143005e082c106871d05460004670803f0e021cfc0018d8505ca043c00281f081e317442e780352881000e1038dff054600bc10580091b9a050c0008ce1007e1c04386820d0e3a01242e885cf0072054c16d810f01da000c07880291a92020c04d8cba82a7002408583e11b7200fc6e68143005e172c87585c51b3900061038dff0546083438e820b009200246e68143005e172c17e8db90002361401c913f1a9203c408782db05c643ac4ee8ddf1b3a381413387bd19761c340a94001841a1c741038dff0546082c0048dcd028600bc172810f0002001469642fd809200246e6814302160f846c282e52552043c6a480ed227e019c97f91b302590a8e0048dcd0186035c06580d101aa36e46708cbb1ad20cb40408d9d051e02e2106c2071bfe1d0410680d7019602ac6dc828d99c23674119c231051e3b5a106c2071bfe082c0048dcd028600bc89c80451bfa083422384490d7d083601782071bfe082c0048dcd028644e401f8ce1008a37f42e685cf097a1092105c42d087a10c42898e0084130f841f18db8840f08241038d68841300246e680e904120cb46ce84c9100a053c96342099b7200241f18dcc840f00240f6c3e51b9901561028840801300246dc80550a71015e323924880ab015407485b921650026004883d00ae01540c5818f19764bf4701400980aa015c0048df902161a640f68cbb006a020c13182651b0a377c18282e7040e35a40a0810f01da03bc88780491a49081e13292fd0dbe19cc11e815b068e211c6a841ed80aa03ac0f680cd151507b602a805700121c3404d807b2606338204fc2912105015e02a80090e1a352402b8cbb02fe054c6dc86731c0a00243868d4900ae32ec0bf8153013e36e20a9c0cf1a95027e04f8d690c0201540ad86b90b82439a04fcd4900ae32ec004870d1b01015e6a4805700aa03940048df9216617042df8e012406380a02bcd4901e200246fc8d6900ae050408782db22e636141738ddf0a7209946dc4055813e36e402a8538822b060c0cc8d490bee32ea05ad2c31c05015602a90c501c232ec0ea8199016901560ad80090e7e01546ce80ab0e1a045404d807b19c2036c862409f813e20f205ac5b31c05027e04f8ce1036237cc55681a91a4a)) (q (ReplayFast.packedGroup 6 0x17a4401806700ca01a40358275113601fc44688930d4e04345f691d10f4e1534444427580b61b6c1fe85e9006e00d4007800d007609d4433899312be043435383ff1c6247440b989011e3240c40bc83370b7a3cba13ac05b0db615442f4845b04ea25a442e85c70c8e474424c88f884eb016c8e884f307fa1aa422d865500b61b741b986db0bd21b34363800f001a01ac0b9842b04ea21c443b884f0b8e191c355824505861fda13ac01100d2200c10a84f30d52116c32a805b0d8e00dc01a8039007604349b181c9162a171c32383ff17da1aac78c8e311e763d043d687a70f6205e43ed870b211e09d416e83e887fb016c37084c9262a22c41fe88f489db1aac82344c980b61b741b984c90c8e171c3638803262a47444428845115a1954122862f1175132602d85e9262a2302254c57b12510ff62bd83fc8933059c98f447788ee4142215c6590c1e21ec3b684f52126096435c85f90b7612a424284ec8833196427a44038aba1a8432490410fdd0eee27990948423093c1dd821088031bb44b143eb8c1e1ae21bfc2c3054d0b7e16f850c8697010437a43339e66399c0bf8fba80b31924831402b806e00d40158fb71d6e39147af9169018a0162189c37928190b867d991e71ef90ade0e581c510d90abe0b482a7a4d21522146c5190f9108d679a93971f7907de81293711e6907767dd85071e1907262f4890a82631a944ed40d9a71e4f8440991ae81af012c02386410c6a0a9a055c3e90f36477a04fc02d007e49e204cc3a707322afa028c6cd0da20e42027c6b3280100263758a34800b002400281c903aa344a002c1c90012344c002800107f218e42dc8d2b0196332495885b30925002600480510b72013a040c90d25ae4b72028c00500a200041fc863909264ac400384b91c22032c6744051801216cc027c1d5001300140e486970c761a64004809f00a235c406580d7199e35640408233009e098c132810906de04c48408d61100a0b841578afd06fe27d2028c1c9013e0024369800501861a5c34c8099002e04240558d5903ee03642298325055a07240028009013e34d404c86970d320424061801d0da602ac6ac80c9199e07dc6a9801701b208d46aa81dd0b8235b40288d5d055e0adc20187470e7a1c948fe930505b647dc6b940d9839200041fc86f301b108d6229823521b20cca0fbc01d10be35d4133828c81b30724002801d10be35d42e580d90aee159462a40d99aea1b4c2e585128157007442f8d751a6a00041fc85cb04c619cc13286f31ac20624289409983920264002409f800a072400083f90b96173404f8d71015603c4027804b009a333c0648d5904c619cc379883f137502ae0e4809f1ae2001407c80d9199e03246ac8263015503660e4809f260635c2055c00125fa35d4679850907f2172c13286731ac21bcc0cd8a5c813f00140e480510186027a004c0050392014406181f7001235c404fc0cb01ae333c6ac80ab04c6027c06c4009800a07dc00381c900020fe434c85cb25fa35d418980f919e614240048c6514c2066c6b082670de61adc181928116790c4e0e485cd01e2013c025804d139a333c41f80c90ce635620fbc005039207dc04cc04f013107de18981c91a6a001400083f90d2e1a6400e810910be001c6ba81f700120d2c379867307c31adc93f4009800235cc22285030012313c28a8d6c83ef072400e885f1aea030c003800104ce07dc6b092cb031235cc2818a608697172c5428c870ab216d46484313839234d400280c30c761a646b880cb01ae333c6ac823304ca35540038d6106de15f46b2833506260d2c5b241318392354c1198d5503ba0144061869905b60bfc08b91fd0e7a100c2e28309026235920f6cb210aba2c7204cc2011a69013e01a85d10b9e07b2002c401019e10ac24c83e1088a00240028dbd1a36033c6e08515039235640618cef019e031466c80c300020fe467c83a914ae05fc04c8d3d0b22127481d400587c2126422280090856100406281c9018600041fc85cb0b9a19cc2998005061213248598d13199e35cc6bc8d55107e35b418985151aca31ec1488d1721060ba44628a6a800b14cc2158401018a07240618005046642cc66740058a660f843398499088a002421581c9009e014c02880c30002167c8598d731aaa20fc6b683eb0a2a10643c7878d000a4a922cfc5330856072406190b31a2514ce1f0867309321afa222c697088a14b21f0c4990856100406780c501a2072406180010d3235c46958ce51b7e383c1198da321663744402830f03b2055468383e10606141c6c482e51601126624c840101a207246b8842b0a651266061842b1b8e1262299c15d0c0512662288401019e03140e480c300020fe42e585cd199e356402385c10ce608cc41f86bb22d600e437989b88857100421585b501a207242db8d7088571a5c2e685cf085614b42c4909b084910ae20081c90856167c24c86070a6616e468946078b7235ca24cc00107f218e42d884988a67167406780c50392013c02980010b9617342dc8ccf1ab235b4339823307d6145441f8419181a31ec3c383ff0f7614ca2cfc42b080203440e4800107f218e424a8d711a56381c70785150b66383c0008e1108f2140c5fd442b8802031406885cd0b9e002421584bd19c910066548401197a181c0e48cad018616e465f80cb194a) (ReplayFast.packedGroup 6 0x34a43ed44bf8fca1fe425f87f6847f4a2411f87428ff320dc32287f88fef1fec40d81c30fb626dc41b87f68ff720dc37a87f9936e1fde3dc86eb139d1fb6350855d09e64e043d68795005a00cc32491d88fcb0e1443a47db806200cc34f85e0897f265c2b2887483b30e0c1bc8b0a82a305440ec42b3897e0454640400d801a0aca3dec00d134d1eee00689d689ef003427b4663801a198a3dcc00d2445179600685e48f6f00348c847a7801a43023d2c00d22f51e7600690a08f3700348c5478f801a39fa3c6c00d1d051e260068de48f0f00348894777801a373a3a3c00d1b411d160068c128e8700344714741801a36ca39fc00d1b851cf6006912488c700342314721801a443a014c00d005101e600680788e3f499438f44778e4211dc82a847520a511de23c84768e4339ec73c84731ced1c7e87e91c50e221c6638c871d81d20ac238cd0c503aa410c0e8471780be0742388c65b27451c0604884688deb1a7c7cd46f38b8e1a9c16088008d271a5c34993e48daf203ca214413827e145424f84128d7f059c8ac46958d8a2362344c6c921910ff61fe923c806b0b0c01a451f859a147a241c3af090518f61d78f888c5f00c43fd46138c8e4e4a308c6ad0e31181e350919a822b156408a46038ca650fa2fcc569285d17c63528bec8bd3193c5ef44678c8e2f92217c37727ad105e21784168393119c0e445d782ae0564360428383560a0a2e2c6cb2661170635287f88b7b0ebc9af459f811e05b22bec6a127c1159e36493908a9b0ddc737453382ca2442289c577217514361ca914689eb003422a823f1b6513361e08669235512663a787b6885b126427a842d125625842b3850d10d110b624c84f5085a15542a98922885b006c27a8063080a1264286805f00ba011c02481d3137e0bac42a842d139613347ee84751ca9143602f805d008e01240e381d3137e272a266c0470092069c264c1a91d69126627a85970932011c0268991125a197426184cd0ac21322266d38d135a116c2868899077220444129117099a152a286d38d135a1aac32680d70726411c4b244f58c1a165a266c16510dd132636d89b0895312a42ab855312e912a64b08569133d126624c84a18cba165a24cc9b5008e01342cb84c308be24fc4d28555136a017c02e80470092074c4df8883038e272a216c0470092409477e81ad1f4510ae3f7924b0f41109e9f788a909b2117c32e85cf0b9a000495e83f909864ee4930842c8803136432e845f09260fe4000912287fb42c41a8c60f24ed0c7e26084bb0c850796291913482070544081831f284900e620c876d0b9a006443d90930072079486b8670864f184c3ce408b9cda02fc05d808b0cbe190a144c00d05110c562f8863d09410ade00686b90d7a0904869428182b2438a13ac3892389094613d8279208907867758ee704ee3bea0ecc3232849072612880b7012504be0f081fc81d744bc84b90a280d7003403c916b047e1aea034c00d01d642848b586ba80cf18542f34065801a0124690405ba0de3a1c23a906a80771a842ae9041266d00e632c84e30c2219d201bce3b035a386a01ac6a306fa4fea015c64109290036006805a80271db43078c2106421aea006c6dd0026334c0064013801a200c1c5807f007500461ca8314801f0914140400da3a20034366806b08561b6a006c32706e60ff400386db0aa20034007816b002201a4401821500ce019413a81d9017200dc01a8039002600ac44481c9120a213c48081c70d2a31e40b280b11f523eac72285d704f23efc7d684cd0ce63ee2015c39300ce019413a81d9001a200c05c86cd006e00d401c82b70056219c449931302c631e484b8fa91f563c343bc827919b500ae1618393006e00e40b48fa906a23c3417287731f5e446418d84ef0a91004e006800f02d60e4c008806910060854033806504ea076405c803b002600e40358885117a22b445d81cf038e4f5c0b38f890d2a1dcc7d48fab1166446410e858f234a4c74213812f00550ff6610803a864f00ec401807f8786308201dc07f12f201fc4d1807f006a00ec193893d07fa4ee44aa43fd80fe09d44d9880311464ea43e79151262a4744467857512310c9e279807f04ea26cc2f489c520660ffc27985530d4a1f2c3e481c30f561e84863850a85bb41fc87c93a884eb01fc85282750db60b74193893d13460dfe2d787ef0d721f2c300942c864f1b6c36e90a50d9a0034009865b0b1a16c4234867b000e239a16ec6db00fe200c446897912be196c2c5858d05ba16c433a895b128225b430086b10cae1ee216ec58d1006003c008801300d619848ab858b0a02108c85f909d064e17fa13ac5e900fe01a4033806500d645d42c6894d12d2429449889930ab6200c44d858b0db616c44c19093179210544dc41db8b6219ea03fc05b0dda200c03f827505ba076c44b90a511150b7603f805b0bd21b8447990a5126109d603f805b0802429449041db87fa1a9c02d91d10dda019c0328037001e003413a886d03b624140869031131e05cc1f281671e1909d61fe805b00fe0e9436e83730db615448e890a50952214c47884f302ce0dfa03fc6ed00fe258c1fe86e100b617a447986a700ce01940ed86ed10da200c44b803700760ffc0868f2f23a20f94818890480ff016c401807f23a2227a03fc05b0db6154436e837307fa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18ec13748c784b6190a243d0b1090d231624980a685af231c46282d71c4e067479a48c7918e06440c681951c6d231e9a8818f032638b216bc19b05ae39a2462ce5f05ae3caa461c447085123060bf8e64917b062c0c78e228bb70234060405982d2016218ec6a70bb64fdc3eb4043808a010c01f8ee483cf0c740f3489b808a226a436c3650d391c867828f2d03723a5a170c86d05c104260848720917706d47d848679d8606b47b542e185c2219c75b81b91ebd22d602088b491733bb40d78ea6915b00fc75a48a3915a228a45ac03f1d45210642080b28fdb011c3f648b3818603540238078916319a43e248ad915a06a40d38e92915b3c140d98e9690db219c43681b1035e3a82445c6e70b29035606a888b01a2032c70e488b9cca031476d40d5819a03540638e209113222c4448e928b8b1ad42e247658eca1f3a455c6672375229e1ee8e729127050444948a39d2a3c340d68f02913f06b47b7487f89f221fa44dc03f1d5d225e07781289127051409c8f84911b04ec0a48f08911706b40d88f06911306bc74e488584ee09ec74c48818c7212520a8cd9b02a11a4e2948692846308c4109476b88de06443b5487f88b64d6243bced31f6206cc7bd4875830206147134871838a0f8c7d7486d9ed23ecc0d68ec090cf219c0db81ab036a3a8a433c2e10352069c755486583960714501407d80fa01ec75b485d867a41ea387d0b32505026e387809a90b7038442bd0c50d79214e94281d4909f4d5434e484d94a21fd44f147d58aa61f52422c5552329210e2359010908309cc1e1483f82d244bc84b910b20f9118e23190d0907b056c07482888f7b011c3de48398c7218c4261429584b20a5205cc01d017120de06d929f097a4cd22f1c5e303c6113c34e483582ba1512419c399229605a49bd404f93f629444f18a110d52013a417cebb1f5a06b47b14829a626421c8f0481189e21ad48b648059e2e3ecc0c58e4e9003406c7a981771fa9079e0f382168ff7048c4e581a7035a3b223fccfdb0b563eea3fbc17f02f23cb23f6c0dd00f11f963f2927314591f960b1816914e11f7e3ef8e3301aa389a3efc0d1019a3cc23edc6ab0ee91f560b493bd234d1ec622e9102809f0b0402747af8d4a42449a24793a53a084a3c8cfff1fca0b94796478587fe3cba3adc75b0b5216ac836475ba032169480b4759a2ce4aac0b94755961e0b045af45478a8e116c2a4816514451cfe14b8e6d0c851a2634487c88e5b07547d9468389f2153a312c33d0d750d3e1618375069d157e2af83a7050a059431287288d0301b41a345e1873e0b0436484f9024e20043af91c88bbb320c28bc6ef191d12fe2078418889f113c1f8840889030214966447d827e10cc28a853685b30dbc90d869905b21eda233c5cb0d39100621590c721150a7e1d891e8845f183c43d9093271a1aec35c845102be01a20efc22f03bd059e36491a08063059c018829e85e314ec7064031897e0bc423e84670c02100492e865b006111f623e80318dd600c4019887f13860e142b286450d3e178469486f488fb00c4019802f0b1a215c4a583850aca191434f85e1270e1cbc3ef44678dd61174233847d12ee162c4ac447d8d4215742798fe30fed119e01889510fc6445c3ea87dd0bba259a200c47d125e191434f87db0fbe1ebc3fc891e85e30bc41c2846685e3119c23e848109ca185498684010aca00b4018802f0d421fdc3d887310eb606941f286eb05e24594466446790661ee42334481906a019c30a8e0d0e1607e43a2447d8c9212043c987850fb61fb423e838312ce43c445a447d8c9212043ca881b0f2244bc22d85610db21a042a3429f82ce0a7c1c28864853f059c14f88650aee257214fc29f10c9119e375887e853f059c14f895c88031bac4bb429f805a00bc14f81c503490a7e3508033005e1cb43d5829f0dd625f42c589a085df19143f286f4834718042f441678802145c36e83730db615448528031005e4c548e881671172219447f86a905860bbc3aa909712e5059e1b98031005e059c42687591085059e1b9802d006200cc0b388ef1156119c35489090fee1eb43ca80670c2a11f413093e882cf00b401781670d061fec0d14517805a00c4017931523a21b6c36e88b511ee15441b982c310b625740b3868326fd0e861d090948803100425f88390a2e1c2c3a282bb0b6a19f2385c4eb057a19f228bc8390a86177c4a789710a76261c278852f0c02187427b85170e7e0ac432d89d48bbf374c27b8d56880312fc4028971080216244c34401880220a40e180310066200c32e89bd0d4a46142ef89370c024972200c4f10b1a275435586c70b9200c4019802f1022239440191b1137a231c3528d570c02177c3eb87df0e161ebc161829f12261544200899b22a624da408c58d13aa1934355924c900b1ae425f894f0c0218544de88050c9e00cc018858b13aa1aac1d386e31052070c2ef86a512e120164c385e91335145e3268516900718546ab4481805a00cc22d856109011fe62ae87f68eb30b0c3ac44bf932e12fc4b5855f10e912fe25f88748eb313cc35493810eb20bba25fc4bf13921fe498a838111851fee39684f30f564e023fcc4bf13921fe44b58683121e1aa492188c28d071a0c340802d005e059c0d189ed0e511fe6016802f02ca068c39687ab12d61fde27993808fcb) (ReplayFast.packedGroup 6 0x160413e81670a7e14f42cb865d0a164344255842c86bf1b44978860d06be1e32254c6b3040a4c2a13ec167055214fc29e83730a2e1b3c32d8c210b1e0e4c148852321ce12a436d90db0f8a154415f82b5057a142c4738175102e09f44b089430906223a13ec27d0f5e16ac434889523f2251a254c5171842059c29f83930d9e14f41b9850b02ea12a4276852f12ea32744b0452f8f5e1bbc4cf451782ce14fc29e909f05760ad415e850b0fda459c95583c9009205ac170450b85760af403c416782ce148c28e8c210cb614fc33b867b0d6e187491d89110f7a1fec1f183e711a913b615f90da898f0b0c3d7442187461e5a108c6350cf5059e29f84c702ce23f436d857f115208443768c52842321ec376896514b6317c617894f02ca0714355865f25c22b620b3c7ad098e059c376894a82cf131c37683a702ce1bac62284211152325460e864d09d9059e0b384c70dda02041d386eb09e60e8484a8b9d0d563254108841915ea103c5e444c792b60dcc3d685dd0a5e13cc2638c990d4215742858c471152258a285c55d0d4213cc7f486070f9219143d58c930a160fe41d644c78a5e072c26386ef0b81131e2b493a9225e1bbc3e985ad098a131c5da8c2912ba0fe4485867a82cf0dcc28b816710f61bb45e28c530fb6317a343c6eb18b1059e28b853f06e6059c36d855112d61a1c4c8857d110e30ea343c87b09e60e9c343909512da05a49e687c692db05d44438bbc8d0f1a1c35587af121d1f6e32687da92d71bb428b41678dda252c363853f0a7a0dcc297896d12d615b40b3496d8dd62f848a087c68a2f145c4adcc630dde1eb463645178a2e1eb636d857f1152165a2bec49d0b2d145e1b9852f0afa145c64c8be319060366350855d0732036228bc5170dde14bc2e0cc490cba22a4614908b256a327a2bec3730b8232645f18c830c0e0e64311857c8b83256c2b4851709e64ea489787d30dde072c2a785ad15f6131432f867a8ab71a8c59c43a18d5e0e82242c6151b490d36242867a83f31bac63041678dd630745f089b1188a19742108c950b9219343558167192218540fc867909c201e20b3c4f30d4a0ffc323855b0b82142c1a681670f5925ae45486eb1889252e3758c808ad315a44a54969872e50624aecc8f193e1a944ae4967a44e19ea4b1cc1f0c921b6440c87ab0a160fe41ff83ad1925257e1a1807892bb13cc7f393a892b71bbc5f748878cba221c27b867692b30b141618b0292af1914303494f8cee19ec27384f6853f421c14f49058c2a4be427b44979cb60a2a230c49708c24d9244bc53f00d10f4e1f383d2901b203476c8f8103663eda406c80d1d8a06b47b6480d8352069c757403782ee00da3d7c16912090c8e88d880c82a30c8c0a8455b8ab61eba446c38123c5186609c922885df04e444b4141828222320fcc61903f1025e177809680d3114403443158c9e0c52055c3750155198e4a7816e88cb05f40bc8cc2839320e41e483c703924c04232866281330e8c04c48659baa35d468588651b1924f61cc94268aaf24f456c8add0aae2b5a478c04511e125567ac8fd902fe3a32254c4a912ca26c42ae89908ad715642b7856b17f9253e3689196929b38f40cc8f049297154c64749419c3a066474b493d927a154c2b48aee927b2ba42ae8af483d319040f4873c818f031c0698eea91eb484c90292b108be4f9a476d3230795042649e810911da3cd40bd8f1e91db23d40c48f0c821324f4084818d11d924f649e8f2b11ea3d3249ec109201e05dc7e94937926e05ec0ca8d4e926f37b40be8d42901b48f410d82cf05fd179e6f5817b1a9908d611a880d0bce39140cc8f0c8bcf061c0c18e2683f307e42f3493197a615845f0492f9d3e388c0bf8ec89253058c0b28bd8924340bc1f39058923f2f041ba8b3291cb0e441338302914f229c472491b8e7e39aa48cc6db0721241627982a6909b21345084037831600da472c9051ce52306472817902ee38aa45ec8c11e3622f47dc48c1918222f40bc8e3291832304798491399d647fa488c6cf0dca1a741b287c4842f085c40782148213066c47a81831f61028e0518109121b097c321490b8b023e6234ac6a10d2924261008ccc901b203411a817d0326389244fc17f03060604740427d84fa24240d4889e92133b1c0d38eb0920b0f7c1ec8fee8b7b13e42de49019dd63e340d98fcc85230a447bf48d98322236480748ff81c601aa43ac4bb279d219e5f488670352069c756482f8a1211cc51c476b808e1daa3fdc82f0ff606a40d38ea48ff73b3c0d98f768ed7037403544c99f1a4cfc7e6427d9f063b6c0d98fb8846b1dac11a425190ea1fec26489ca83c309440f0827d20990f4e1e983e5209123e67ad8e8f02fe3f7247bc1af03623aa247ac18f032a05f478a48f39f0e06e476f48e3a61e0aca0c8c19111c63a040bc8fd2833b06240ce8e44832305ec0ca819091e301047d248bd82ee062c7284493917a3a7a159c639092509f613e9038822b045496d82b291df1b3c99c41098d321a5c08448ed83023ef2475c06300be1512183c301060e1a64968489b8082226a43ac7fb1ee11dae4068f1f02f238da237c76b08de21d49d68f0c91cb392c0c58f1290cb0b9443248e3832605f472641918322395246cce69030a3ef2467ccb7119b35d46b081891a69094612881e084df)) (q (ReplayFast.packedGroup 6 0x1c4c30c4905893e25f2249c65b097643b424948fd84224fe225dc4bb0cba12cc976867a8a5314a4877466f8cde190a45dc6cf0cb60d3237cc0bf05c10d361a686428c0b18dc31f86048bb73a444c78fde8a5f099445444818cb614ba185c481061a0c2c71f8f6102f23dd2240c481061e39c47f581791f8d124e321831f0bb512067be8e4102f23da21dac65d0c8612ac33d4335876a0cd476881b31ef10cd60d481a71d4d07be0f78cad1ac2065c679432f866a0cba048c09102d9050e37c8142829305246b581b1037225341ac4149892612044a04147828e052445d8f7a8ff323f43fc4517803e005400e824d0f6d11b632d846d268109de00e811e835f09dc0bb851683573d9c0d68ebe829306bc0d58f66828f40247cb81a71fa104f60a48147027a400a46fc0f926cd178e9dc845f1ee60d7a250c65b094116ae0408448852f0a5c18f4535887a460c4cb43339ff23fdc7678ff5093e132a13dc7b504f6178c13543278dba01ac35e418b83160cca10dc8bd0b4a16ac199421384260c9c10d44398b5214d42198439203d236636680e3000e4d0245fd14320c112060c9818f1c3105060728480827f050409f43b187020ec2340c9a111bd066674086811fa5060e73e8199030e060c71541999c960664789419d8002342c6ba8d4d022638520c8c8d90322067445f48939f66060c796413f9126241409f8f04934703bc1a5418b831638d40bc8f1c8317062c0bb8e529343268471481791e1d26860c581771c8d170629f90290872408229fc43d086e408a0a4c1490b81132e21e84cb2302265a29ec53f0a7a01e24ced0091fa205dc7a4499b996e35824c8c38113211c1e21e8706932f10f429b499384b64892340c17f1e9912360378680810b196c367810908de1234042885f118e19ea4c8c377070a2c5a105c05d0415263e0bf8f5c931b4c6403349878cbe3f1415a89868ec71d8c5d54987869a1b6a2b7c56f0ab2301a3b1cc050ec62b0a117c659045d1a263448fec9307424c5ac497d886233f24bcc65d08be1b3436e800711ce22a20bec97912fa063c0be8f1292fb4d847a349799f5e40140c18f288be31eac2f84977846a0d746b54971870a1bd2309c613098a424a4b6c38116b525ae98a8b3692cf1ab4823496385960c0a4afc7ad0d7925761ff865f056a49dc33d8601098a015a4adc6cb05861aa4903462b86ee4dda314d1b105024712305d097072e18ac31441fb83f6182a3b1c37b053d0e7635a8205073a1d8c8834335a6760cd24acc415062924b648c86de801f00441f1800e8e3713c438d455b8d42156a460c8c11259252e1c8846e9293457c2864943a232207437a4449889235d2498c5ed1ac1201632f82b50cf50ec69e18b10853f0ec414f88088fef20143fb8e6102ee38ba167c645072e00d20fac391059e07d4181492d9e5239740bf8fae92230f8c6f0490b8c6a19d2482c14111263cca440c00107f222020dbc3a307320e7c55141b5836a3bec7d081b31fa906d60db8ec9036a3ad247ec5a911f9033e06780c9018a3922067cebb019e386a447c88f1db923f62d28fb891e706a40d38ea891ab16a46ba475592b21d521acc35911e64eea45fce5f030e3ec244ccd7d17c60edc5b0489780e6472a21ac441086a41d22e0c13f02963de20a3c14702763e4a2d6c5c10b5917de07285f6911f06bc0d88eb2827b04f47c248878d421a7c3518b3a910b16a470a48659f0e409c28a902c8fdb0e645b347dba3620f1a3e9c6eb15011f169e08a7f07022d423dec37927951eb61a2895e8f2f0d141a182488ed713dc35c44e38c3a0d0c360424989ce138c03c4029849200a2302c0f927d9177630d89048b8316842d1900c8b5b419c2d4900e86bf197426c835f115115a66bb81791989124e2498ede8a5f107c33d451d9ea63f540bf8e8684f70294273896684ef147413b827b1d71147676082791f8d145e4428f3f04f23a7223cc00108f211cc65f408b81be022a276c931176112a632d867a836f06dc0dc8f70877710d421d9070876b3d9475e81ad1f5d0d661ac81af035a3bea1accfa103623ad20b9c1731ff6033c734417381a6033473d416788aa114433e406b82ce01ac02e8dc7002e0054023804902da242208cc3b50d560eea035c1190db614f40b386050c6218e429f857f00d6253a08cc1670002172c1b98173023226c44b289a90c8a0ffc496860d1292181c4c8411981020d640b381d51aea22dc3758119184243f42918d4d034e34c2216c1d510c90d662c381670a7a181429f863906b201ae930806a86b318c433b867b09ce48da13ece110b5635d20b9c1670b0202040ea81cb1ae9059e0b986d102ce0d6436d416784fa059c29f853d085a2594285442d84fa05cc216804b136226443b686c509e626b42e48df1184217648908393255a238444c84a9117d0d7e97684c2839326fc170417384fa059c1b9851d02e61b3436d869d0aa205bc15f81c918420e4c216817506be2642216c1670a7e14f428541c98a3a1a7415f85210a46165c0e489b502ea26441cd835f8f5e25920e4c53f0a7a1dac84f88ff112e0724170417384fa059c29f853d0b02142c00a801710de05cc132811b213e08d213ec42d04fa1b6c36883598afe0d7c86d83591842165a216c27d02ce14fc2c08081085a30842c7835d21ce0a442918250885b) (ReplayFast.packedGroup 6 0x18e4132871281e703b493f40f18d6e50ca076c00b014616ec03584510475028e00586b7030d020e2d7800b80161af202aca2f06f22a12005c05500160ba410384648017002c041805505d209ba041c00b00aa001c101400b80aa002c238821d02ae0014437876a80ab020c02a80a31ae616846ba40a38b46221202ac0070016161c051815301060014318863b0b9a174435c8673048203cc3c492630f2e33b443c8e5700aa212a041c00b000a296c04180a300020fe435c86730225028e23880a30016067411980050d3221bc0f8888104c603c418280ed000e1f1410042338016001400083f914b621bc0f88083075222041ed80f101da08020cec00b000a00041fc8a5b03e2020c440826502270f9c1d440a388e25124005800500020fe431c863b0d32028c1b786dd02264f241828263092a07c2051c6b92892002c00280a3009236ec0ce81f18002172c9ea8a5a833b00041fc863924c213da051c00b000a000431886390d22172c52d8a7b10de0ffc51f80a31101002e35e800b0b62067435c81f1134e19cc12083450f11067635e800b033a055c0f8c4c5000a173435c86010ce6090446484e50f4e21e40f8886310b22154358841508b20c52103c6b901ca055c08d828883df21cc43083ff10a90676005859d09ca16c436d819c80171af42e1800b0dba081c0f78157043a002c36e86b9023648da10ec63101c619ea0f7c1ef00161b742e1820780020fe431c831083df07bc35c4201800a00046f3891519fd07be100816f0b8608040059449000a16740008699056a038c36e858508d6081c2e685cf21ea47ac4df80ed28a20f2c2c592bd03de0f7c10e41ef83de35846f389b51bc508766b9891519e50806a2480e3048218c415a928900ca48144844113800235846f38cff022635020f7d20d243d067625c819c81e70cfc19e87888017001c005408380020fe4413400ba89200041fc85c30c7209941884005801600140ea400b810603cc0f7821d03de03cc0058083000a054c957841b119907be041800500d603cc04181590016114410040f3801603cc0f7800508924bf436f80811bd635d40c68d0a828719cc35d40f381e61b6c04180050016114403580f30476050c34c82670606020421640f3846626bc041800500d618c40794233800a054c005421da55e266a005c00b030f18c433a400b8016020c35b800500020fe431c8187092a0874193806b0b0e263c467421d8106002c0ac8455040300142a241878106056422a863102360b9a005c083000a18c400581ef135e01ac079d0fd1115002e04186b70d3203cc041800b0d6e001434b81870a460c9c6d782010b02238a100c08308aa18c4175418793ba001400083f90c6218ec33d81870db60acc2d589412679061e3188187084e164a0c3c8d90b0d020e35e81870d7a020c90c82010d79080e35c824105f641a400b81570f1219cc10e92368403020c002800704021c1404085e71199020e35e8083030f061c038805d01d21eec35c4187800a42ca079c30304ce0c02041c5cd010608040a18203040e111498385f701ca061c35c86bd21aa19cc079800107f21ae435e94230482001c318823305461b9a079c0050c7609a44ee87ad01e6168446a40f380022594079898085471f646518345255508ce0028598810708040a1820300020fe40418639118a087631882b08407001436d85aa82a7001c0a94201800e00142c04187887e35ca002c94d040600142d78997030d0016002898f0d7a0da4002c6b9040608044a6859d0c6217342e781ef028626bc1ae85b10dce51249448005252e162495e4005935e1af435c82410002102c0028dbb0c4e0a8c4598511043a32b46b88cf31ae611d40a28534843b14e4906852b0ae2000421b8033258a14d410e87c0800b000434b8005027e14b42cd849d107208cc2688cad1ae235b46b98d1308ea132a268c005000200cc29c852b086e13446ad87a3043a1efc6d38d1908fa367a101c201040614942e0d1f7255e4d2a292c203131e1af41018369840218ec34c870506dd080e00083f90c62080c2d785430a8216d415982eb85d60b9e47f867a8407253410189a90b6218ec10086990bda0dba101c007129a269c041885f040e04fc00286bd0d7200041fc82010b3a18ec34c85cd0ba2173c2c2846b12620da44df89a101c6098c9848525056a51441e5858b257a080c6b085c119e6354c6aa82e70c5d080e1018005000200cc4d989b51c16362c6738da7043a24124dac005000214d466e80f38a0e03ca4d9cd07031a378a4d0c94d134e020c42f9448926325344d3808310be17b63188e58899714542654201840216bc35e85b1134217b408d81572892038c3b545ed82de26844a6844904ca08042d89448889324c42f68d35030233ca100c16f1342253400083f90db626a42da82b3256212e42248d4d1a0a08024d4c6db0c621ae42e186bd08a6090433980e528420bac25c90d90891269e31886b90b8619cca1085f6934325340b781870b5e26824cdccb7133632b40c28d34934326bc35e82e908cb1c14137418788ca32b46ba81871a69265e0a1898fa55e486435e494d8b6e1af40ad85b9129925f60ad894d8c6248b433d411b802e017c08d493781c6264c9a04189926e35dc69b81891ac5250613281428e2712542c3446588ca35340c98caa8c33))) (q (q (ReplayFast.packedGroup 6 0xaa054c0010b36178c32e89931151021600080ad0b0a02a40b786cf036e46c41c88084836f02b42c286cf0152162c0b7936d078606dc00086bd24ae054c17092310fed02a605480ad065e16342c58c41000231cc62c831522422e5c57788150e6e1d5c4468b4b2696475c877432f815a08542c280ad015200042c5858d0d9e15448908333065e2e2c55381c501624c348498493203a2e5420a8ed8865f15442c691210666162c197865b18421ee4986909328420e4c30082a906d22b846638c7086d31a841888c8515da19141c28815221a1b62199cacf16f20e143dc930d212630f43008c3f24aa1bd2197cc4b185a2e0c197912115ad0cbe1cf86b5024e0e1440a87370e6a1d8437b91c90dea2cdc8278c54862320448828950834b18049864085810a1e0c35e40a9815a06940544215877a094c16883bd0b16203c8de91571abe0cbc44b8214815315440b2858b015246c418a816f06210c5640791bf237a0ef416886612642357c99d8368815300042c6816506661f3c39d87310b161b3c2ce83ab224219a40b786e70726071418a83a91f723eec0de81bb093e02a40918fb7216a219c11985070f064e1c1ec8334875705940e283a90a662b940c38aaa875330e40c392e4862b313c0c38b8685fb475c15141a582ca02b42c281a502de0bf48d8831193220c4217ed36d00fd06962c59121034a46fc1de91bd05a219841298d5f065e225c36b41a58b1616340d282fd0aa2473217ec55102ca499c88c881d0f9e1cec8908c210f720e4c1c281c50dea06ec571812715510a4e1c28606834b44840b28551034a1ee498690930c020a4c61b8b7718561fd44a291a285270e8c0b287d10f9e446439d881d273225c45bd41a582ca2b3417e8aa4820710545e440ad852602b41d4810317b20e6c1bb8929038a05bc7d88fb30fb60e42081c0010b0a02b414983a9062a162462083ab10561ce4412872b038a0e9c3688c590a2211ac2ce855105e209ec0818b4b070204340d2819f012a05848ed8aef016206fc09186bd0f0622f41eb818a87570e9c41d909319150ea62a885850526059405683150b120ccc88c882b04f60ea41d3883b0abe424c63443a9874e20ec4c143699b1e1b02199d267234630c2149c6eb0159040e0819093222a1af403b8409084a0c9c27f80ff81fe14b2092c1650a9102b600083690b0a31b464783150a2216742a88589189205940e28fed0f9e1cc439d9151211e0a142998b5b15f646c435e8ba7066e0e7c28681bd03762fbc05480ad024a1b4416690ef0a4e13fc68a83a900020714235833307d20a4c1b9932708c50da62c283150aa20da41c281c50b12310c62d851108d6167417890931912323437a881b1032204c40e881f229e1d5c84b87330e5e423c1d58b4d12e604344468bdb033e06945cc8161012a0b448ed93bf15e20e4c05881bf02461af48408f311e660f5e3ef813f0a690eae8d886b90d7a2e643008337073e1fd41f48af107530aa49744369862a16242c2855102ca0bc41b491a30f9e4464398881d04f60e1437a828516ad09ee00080190d721af430d83450f5a142c052827a86d305946198c67070a250c9334327812247ac24a4315800216142cd80191152197484989930bc50c461c893ae85d7059417542fd838a1f4488f818685d74e6c3e88c5085cf000432e864105cd0ba63b091d481e74ac407941038da220149a5810285cf12ec26142d98d6a049c28d841507d62a220d8c1b11f1d0ace013801f08d10a8e00086cf10d90a260ee8fb484fb50a440d4069849601a2137c2cb066109a61d3883a81e703cc170426398d21e8464d424187fe105480f410380020f2c35e8103091a1be211bc1c51f6508ce451850710cd08c6000859f269508765bc880f159d084e7da8fb908ea3912103d3f10a8d080e0938f5e84032c0c1028b4883e3448430b41ef9efe067600080dd092d061e1cf908882af0caca0283c882a700043c14143a822289a079c1331bea04d2078c8a701db000408140cb8462084a051cfc1064d025e2bc809681071ad42f040698da20b62006c6b10be9002e0658412800f0eac2e24005876620a2000c00b000e001400083f9001a16cc2dc82b301d90036005820b000d002e005800703aa16dc003400b8d72001c005883d0d79002e35e897d000f001c0348699001a0c0408d800a801b002c02f8017023a03c469780690016001c00282fc801703c403486bb0ce6002c22a8007000a028c0418d2f001a03cc0ac88ff04dd03ce00083f905662f1c079827d0b4633cc4178d7081071a6418082ff02b208da006c0a301e201a4003800500020fe431c8d2f010649840068bc70dba044e50486ef1405020e04180a381e201a435d800b08aa150c285406981e2001c005800502be1b7405180690226002c2da80a2822721bc377887c81e3001c1eb80f1001503ce00085cb16722d3c5914083a5e6001e0418007001601ac07988e30ce61aec22884e5047503ce0038083001601ac00286db01e623ac0a186bb02be01a40894143800e03cc36d8083000a19cc089c1f104ca09f42fc8479147103ce00580830a82150c002850b01db00042e581ee8107002c0798451010601ac076823b0d7503ce318867901db0f840054083801616d4a24406b8a7601aa003c0ed000e050c0794007810603cc003800107f2) (ReplayFast.packedGroup 6 0x1b342bd846d015e068c0e2858b179e196c117858d0f721ae4487901d17762f54225824083472f0c0a1c163038a0dea057c5870a6604942bd8551015e0a342998125015e162c2bd85510346050c27983528287050c52b858d101e13e41ab8a46834702bc0928587144e1ee41bf8a2e815f14cc366857b024a161c236816f0892196c2bd855102ca07147dd8e45015e068c1bb80eb0e524e1c2838fb50f72112a269d05f0375068e2c58bad045e163435c890f03462ea2057c1c502ca162c2bd86cd0b3a15445d58bfb06ee0e6427c9369054e1cd415f85b10b1a06f402a930d1f722fc405793550a7e134a224c5330d9a15ec092858708da05bc224437b8cb615ec1bd44498cb615ec0b281c506f716c43dc844b04250a365118a3909e60a342c6880f146e0d5e2a78fe0851b288c1cc81690b16283c51d812706ae0a343e84353a6fa4ecc3e487cf0ec21cec8a883530b1a203c7f0854f262a27ea1a9c39902d2162c98a89f513fe0b149b781270d6a473c0c341438b164c540a1429f8d721af41798448828728e44fe8a1314ae13e48ea87651ff904962998587024a050c5158a79262a2804a07822f14ea1aac14f859f1fc1050e2998587024a15ec2a8931506a605a41bd814323461f3c8a887c707670dcc36e414382d228e40a1845b22be1f1a1bdca4514c64df4a0a4353946a288c513893d0fde44644158562824b04940b7857b06a64c541bd8163076607147d983c90b3f16c4402437b97862c3c0e2810d0d9a2f0c5d7841f1c1a491c3c28bd486a715445ed8c5b273e0deca0941258aa20d4c092816523461f3c8a891dd02ca468c88c882b074e158e41d8598824b05942bd86cd0aa24c542b181250a961a1422b845b26360fe43b14563874e1f3c88c9151105620ec2b191b70b3308bc4874563a3ba2c321a9c1650af615442b1931506a62ee4595837b86f60b0c08681c507324a2a1a9d3150ac605940b78551268a1f3c398828502ca4d143e791510e621f2c3ca845b163207141bb936306a64e1c7dd8aa10c46141c9bc88048ac715ec2b18c048b0f47442994579838a0ddc9d845638aa207142b18c5b17b60ddc9cf8399282615c6161810d2515158e0e2816f0d9a15440b28fbb262a1b741b98563268a1f3c3989151050a4e1c58c850707323ed488082bf08921ae22b1c1c5179a2cfc1cc89731f661dcc1e391190ac61af4277831a8a9305848e9454786f21a2a29cd1150e0114ce2d8804e8a571ac44ac436984960da214dd00b0536111214bc1692155000600082968977000425d4529800214a228bc0010a2d044600081108a4f000449b4525800219ba0a0c00102810d36000834c8a17000445d448180021202268c0010bc511b6000846c899f000430243b580020ed2265c0010c510d7e000835e895b000446344978002449a24ac001247d124e00086628917000495944898002243223cc001123511c600088e688cb000443a4463800223ba22ac00111611126000884e82a300040a8444580021cfa14ac001052910fe000848a863f000418f408b8002022a140c001050110de0009340885b0004975442780021eda20fc00123e9106e0009130811f0004047441380024f12205c001245d0fe600093c687d7000497843e1800243ba1edc00109590a2e000828a87af00043f343ab80023c8a082c00102090bd600082f48637000418d43a98002438a1b4c0010ce10cce0009232865f000491843298002485218ac00106510c4600091b885fb00046cb42d98002107a141c0011cd507ee0008526834b000486d40ad80024342054c0010b3d0216000864280ab000434e404f8aa21614042804f14ee296402a858d0b16292c53280a914560de41cc868b142e203c4f486570162196c98694210c020aa48ff874d0e96442484286f712a2202437a8a75140207ec53940a98b1629942c68a4b042a285c98690930c020c4453a40558dd629e2027c001010a16142a880a90d9e013c53084f30b1a162c5298a6d1fda1f243e7915522a202b451981690732153c8ef89f11412203c33491a9143e12241ab936f21ee1a9402a40ad8b1629b42c68a5314c213cc10a82d9143d013e05480850b0a15442c6858b009e02b40d284f30506203c849930d0c020bf42f48a290a9e279a17ec90f0a9e27ba141cc21036f20141e141a58d4228940db837902d2203c854937513c502b65238a57144e0e6422e84f906f205a49db86232155013e2c583150aa216342c581f1015a13cc02787dd0cae2f2405887cb0f921f3c7f8914f0ec2455439d80390506285453581a50fe90a0e20a8a1d074647548f99385140d013e00085510b1a162c0f880ad09e644843648a491422049c32d8c21261a424ca10860104322944154804f109a194410290ef0fc61fac17e8693222e1bf47ba82831ec102b601c80ac836f28945248357142102b65238a5f0c9e291c52b84cf0162401a054c0850b0a06dc546832f14660e6c53084f30aa2006484980a9015a2a22197c6d114c213cc5468551212602a45448a530d5609ee1d39094836f1bac0db40a98b1202a20dbc0850aa206dc51a91c105860b1450591b1144106de2c2808514c615440db858914aa1f7488c881d04f60bc45058a8707061bd20dbc6d1015102b6355909514a502a6000859b0152117c978865d11520d7c92789930886)) (q (ReplayFast.packedGroup 6 0x7ae6dd848a820310c423a877f082d028615e80a109d64f7c15840a9866604d2042c397122625a2003c007178a4744008c1df18c630840ef8c6301520aa432d8677000e2f140ef8c6312ca004405482a915b2021459c83bd170a18042ea860f18bd0216368865b049602141c4934b21c21e1c15140a9800e2f140ef8c630da2196c0808b3926960414054410198c2077c6318007178a0ef45c2839307060ce4080877907d2071452d410183be318c0038bc5077a2e141c9801115b21d243ae879923aa31342c78c53185e02c49fe827f081e081408041df94b6077c36d81f883bf15fc2a88c5302ca001c5e286d103be209488b9267185e092c1f541df80222b641dc883b045e317a080c41918bd00460088101000e2f1412786d10db6059e2bf83eb0b2d04060039121178900466308007178a1bac8908c62801f015422e91f0800f07ac1f88c6306aa0e64003858f185e314c22e86bf14b5001e00780111672001c5c28625238a46c430d919c800f31340f58379001e0fc4631846d00222ce41848127020234740038c52801f059c0f5837303be183c62f83f118c6186c5c286cf00222ce40078ad9065a08ec17c8482847730bc62f86bd00d60eac4618c4d106a049c20a8f8107ca3e420efc16707e2318c0088b390476077a236c9650d3e1ee462e41df85961b3c4b291b11ade183c30d833d00d60eac84c8079066205660ac81df0c6508ee1f8880f18c5059e1f88c630cb61b3c35c86bb00d608ec86a8167121611c21f8c6eb03d7004498b8b38802307ac0088ad90db6261c2bf401183d60fc4631839b06ea0b0c32a896922a220b48f08c4d12ca08bc36e80a318be01ac19b86ab00221ae43018b850c3630bc6e9874683d70dd4161835512ca31843758c630f7231742e381eb101e2b641968969048a30bc3b8856718a507ae63086eb18c6308416d855b06ea0d245c2846d0ede1d5c90581eb0786120e00c82b5048e49dc402832d04d6186c240928c88db31843758c6318420e4c8ef816918a50fc61cc837505860fc4617858f189a314c27c8169016a0a9a1f8c3f10ee6446416d834918a605a4933855112590fc64b98a5a865b1d441cc837912ca1ee42c78c5d189a314c34f85cb10261b4c1aa80810db10b16476836c83830704060859a838307049a1819e83832b141628bad0182304409d8c0f0caa4c5458f8375045e070460642c58276474460740c18276303c06091d1175903060cf8c07124a0b14184880f0b1a2b145f980c101a50b160cf8c0716da28ec2868773223216345f9934917f504ee3758c11075e2eb4369813b101e2db460382c5065a47021d7c6eb1822067c493865b0b1a1ee45f98c071816191405683af163e0e0c3038bfa875f0fdc1f04287815e170a103c3ad08ce38341f8935a820304d40808562833f302451d82071822067c5628669050e2c7c603856f075e44845d6883308ae3f121d7cc090dde303a143ca3b0cd20b6c37383bf07822eb41bb8b6d28361dcc39c872f2232058c1c981cd180e15bc9a6943b270e15340dd81bd0c322102103c6ed1811067e103819f181d081e3778c08833f09cc610819f23a20f0a0cfc5d9175a0d2409d8ac50d9a249c36e822f0db60dcc60685510ca207046088853184243f42d18c090396249c3dc8c0b18420d2451d846d085e058c3b9909722321cbc603854b040e067c31084ef0d1a042c24a831b11822c7c17287f083831aac3ba8c0682772eb4607813b18162b1432285c70dd61bbc6088c090b1a2fcc8538c068277303c49386eb0f723042060c375163e0de498a8c0e811b43b404680c081a7117432b80b1238609141d78169090618f43b887731d12034c879874f0e7213ec14393fd22b6070410f843102760d2a2e8c5c90d621c6c4a845cf8b8a192a2e6c39903961cb22e2c5c513d627a461083930dde27c436d86dd0aa227941b989df0f5e0b0c920407f8c2e01fa2e5c4f9107d171689b89f313be494c1bc85c513ce19fc32d89e922ee2784272925d0c0216344f190930bd227ba2e2d13720b50f4e1e985c5079e0f447f745c587a6485a0bec3e302f909363758abc8053093401445aba73e28d40b28bda8a8f1ed41504395872a151a2d1c5af015d167e3758a0a8927475c249458785120764589913d08550a2620182890c4619147658bb285131a8420186d90512204a2b1c0f724ae0c02243c3c306e60ad41fc8479090e501229fc38315fd11261c1839f23aa151c3af8baf0dee45e2081c4490a662c6c58f8a9102062c9a299c2c107061a52224c6b50d66303218cd1550ec20e0c18c8b2d16862a541ee8205016209fa18cc6b5024e11244088a93040a0f6418c4449953a2cc405883df037d0dfe424877a86fb1bcc3af437b8b8e1a9c04143578d1e47521a9c6490c8a305214fc80507f239b47a7428d8dd6316a144d12f0fba4e3c5d4424182d21a84161837d0db200ec409862d27b5068e07686bc828710ac64f41318f1e0f82092c4c5146102360468084815f14cc057814314b204942c3858b14ca13c42bd8a3d0cb605bc366855118421ee435c86bd02a616c4539844b0c02480433d813105fa08ca0a1c0af0a66161c0b7857b0d9a15440a18baf17fa058c1cc81c506ee15e42b88b21053e1af40a98288828714cc366857b024a161c236816f028614cc092858702de) (ReplayFast.packedGroup 6 0x8045978b491606195c20a8127001902861c180a105d220648bc86f512561ee460a40a196de2de45ca8aa722f2116420a864f016209f202dc6a10d8a0074021801918ea4e84a0e8c1b169a19241c186d9103620640e187ab00b632349ae82bf040e32241ff82df2309016e60d8649134a2d3432c85e519120ffc2898a7880af2a6c56d8aeb04822aea00ec01d0d8500863758c02803f0f2c38882a0803b0074021858b003e306c01086eb1831007e06a853b003e015c00e860f008612e42c4805b184a300c5fb86ab09e609ea02dc6eb00af010c2c5801d05e2308c0108c290c8a3014522858905262fe2010c0d50a76007a00ec0d50a76007400fc6db0b6602ba00ec05701aa186c178858b0a76010c2c2801d003e170c050837310ae038425c861b081a161407884770c1e180433d83d100b6008407fd1b10e2103c622d87ef0a96059453186eb14c100863e5911903862074415809304c6008441d81428127192444386d8804331b441d8c68803f010c2c2801f0a76162406a861b0c3a0bc400c84eb0ce619b44af8437049602b413582b303f9007e06a861b0a760e444af86bd00da13ac15e82f90b861ed485b826a803b010c2c2853b0c36035400e801f0042170c04980a181ce0ada049c7b50126038413640938f6a029c1364021803a007c0b780430b0a162425c801909d619cc2dc80bb01e2094200fc01f02de010c2c282f10c36035430e853b0032008427586730cda257c21b81fd04e1008629d80d50b8600840ad86bc8043186c30e84f70f0248b406d82110f6a024a00ec0430b0a007401080d50a764c9c2c4861b0c1e1e3c07f819c8043035402185850a7600742e1861b01420ada00ed3270a76162430d860f003219b408c8021003a0954047842506de0db434d86bd25aa14b208cc53b008616142c480d50c36183c3c780ff033a19cc02184b90b0a04620cec53b0b12035430d861d0c1e162c2e193d90e86067207fd11502da109407f419d8f6a0dbc1b68ee305a20f2c3888546823303543c7853b0b12186c307801909d616e405d80f10a5a109488a825080af010c178861b081a183c300858b0032038c2c481190b661b6c7048057191e322453c8c5b070a101a02bc687033a015c106419d8dd6322a02bc0570dd6321a02bc6470d56172432984590c021a943d083ff0fae015c410878b0dfe20ec40385f304860e4c24f81ff1dfa47b40ce91328233035429d828701c6035430d82f10b1614ec02184eb0ce616c436d86bd081a0c9408c828d18b104660fb810f87ce35fa071c5510db6010c25c40d58c361874307860105e2162c02180190092011c00d801500ba017c2c4846901c603542dc85b102221b6c121810f023208642b0857312c10866128835906ce1d6208cc6c71246247449a8933125615747f686530b9219143d840d580860bc4300853b0b16038c024804d0a5a1a6c27785890c1e03542e185510232247449a892b0d5642541c983b719a2234a08cc53b01aa170c2a880430b160bc430080e30092013429684ef0c1e04641c982191ffa1f2c88c81c3105620ec4b787a1137508664ca899912c2511c41d411981aa012402381c881ab14ec06a86bc821f27044ba899f085624ea071c93f12f6269421589c681ab0174862404f88be197425688a88087010c00c832f01aa01fc08784e5214a038c02789bf100a01241e582e081c7035442d804281ab010c13f861b0a8614ec03f80d511fe22a42cd40d580fe14ec306859a80ff139413f861d0086196ca1080e301aa0d54610810f0c02424c00c89bf0a4e201412d85c3078610fc140934b07e201fa06ac65b2842010c11d80e30e2d010e087827f0c2a139484990a509361544193936d008616cc272804f0c1a046c06a8861109621e44348859110604642e740d589ca011c06a8049027e1834235859d0b3626fc28883aa8087043c272909304fe4db410c83270c2a126c30d86010062429423580190b3a196c610858b0b1a02342d9842901aa010c02783c30092006c00b805f023626fc09f850107c249c403f818b117a1a04460843d0442461a03fc07f109621e42ea8846864f09fc30a8332821f0c9c087827f0c2a139485284310666013a218c5b3021e09fc30d861509ca1182193c3270773017c02e81d0864f043c13f8615064e1af4199c5af09350c9e023810f09ca035430680170036012413f8615214a11ac00c859d0d6e0cf420f92bf064e04fc21885110b160ccc1d5c18b0a6a22f2087c3ab0c1a017c00b8015021e429400c83b923621af41d484310b1605b4199846d119625d44cf855f13b111b623686eb12f511b602380491146043437588d08863005c00d85010636105e610859a87730eac306804b002e006c024810f04fe185430084e52126429400c853b0d6e0a047888331057e0b4471c9367077216bc1f8c4e51f3204241329420877321f4431887910e6218442c869f0ba10eae13f90a509ca043c30e8355009e038ca10861500321adc1d58f99089e12541888919114d0eae08785a2809f013c2e14355a14a1ddc3a2804e821f09fc30d861d01c2043c3a287470d79043e2d9827f00be043ca1080e109ca17747cc410f84fe186c30e810f0e850cce11f887c865b47e4616427f8d864fbc272930d0b3508fe3758882847707e438e870e83f343742dc823f0ce9)))) (q (q (q (ReplayFast.packedGroup 6 0x258201ec061002e474400a816b038e012402e805f03a2058c7af804b1f56011c75b82e107261b741b986db0aa2013401e80eb0e521de49c381a1005e042c09c8095018a15fc30685930a2201ac051852d0316383435c8337089e08cc21c821f07d1086630681dd00d6164a106c38d06dd077e37681de840f3dd476681b31f55081612382b50cbe395a0a5c14b12a5035e1df80d6823304641028375122d08161c181188403266420a894683ff22844e6820511d106f61de81bc81af035c20941ed91b62244102898483b3158414b41c9809601240e441d79be21bb44ec41cf8cbe151a0dec2d119a1052e20a89cc80c30ee4030814b0dba21f20ddc6cd0db606de32f80c080c306dc00b801521720dcc0db814b10fa017c02e801b008e0124030806302b206f40e781d903da214416181d707821b942e7892d048a25a42a881bb0ee621bc88c81cb131a1024433886902d218f43ea88450fa216420ebc85106e606dc02688830792075c43c86ab0c9a1dd443441ed82960e3443e41d980ba018c02f8061039e011c024884b068e0ce419a41c9867a09ba0dec14b071e21f20ddc1b70726052c43e90a50b162154434887f10c506de0238049077207220cec04d009619642ff414b829608fa0acc04d008e0124406414b80be01740268017002a011c024850f10f2052c2c5886303a2163442c816d082a20320a5c6ef10dd050e1898143132228ca0a1c379070626444fb413b848e0ad45ff921322c104664658379115d040e18d86bc8183201493b83f9056a21ec6f48453102d02ce279854e8157110c17340778b66168a01acff31dd206a47e54001a62a00041a4892d0aa203541d881d502c605bc0e28fb321960f0c7e28457006a2d1c4a48b04806b058c2b8800680030d2449686cd083e0c2406a83b103aa00040b7803500ee4b7c31587c7020501de1a4892d0d9a107c0ea800101aa05bc01a8973168d00d60b181c51e1a3ecc184855106921dcc39787390a9a06f40dd82ef0e4a1c8c3ff8715006a0f24139857d016500d636986e10de1000606a816306921b34288816f0b2a1b849f1885303d6046419b8035262a1b6c20f855100020c244078321063613bc03b8b4715d24c4c0e2877301561bec7d5407786920ec40b182a70fa20b0c3e7810322a210ba000c34901aa14442ca931507624f8c37288530b2605bc0b186cd078601dc24680c127ce102c000843709f24da479288a3006e1cd426940c181e22e4201ac1190a220d240af859527c61b942c986cd262a1b7436d813b101e15fc01a85450182447414184d5098504ee1e192b70fd20004a02411981aa14441a481630b2a4f8c372885302de1b3498a86db083e15fc36e86cd223a122423888711355040e5828b53101e2a62078c377038a058ca0d90ad030d03560038a710dba02d48e887e5277a1f94516839923be0e3c50140cb8d9e30841e1833d059618948d8861b062a069419881590a89030622385af08390286229806d102e044202dc43d02961c0a01ac06b2131009e0d28592801b0074021800d0aba00d4013805700b62cac5a28b5708b6400420187cb06e6360c1258f5480b7015c279855d0086196c610858d0bb20e4c14481d91ffa1f2c3ca805b098a4bbc1ff8b1280b715742c34027806a003400e80430142196c610858d00b6030401384eb056103062018b1b12ae2c92013c65b0aba03041df802716362a4429f8bc9097e040a060c019036e0f0c1a88486804f0e4c32d83bf06e602b406080270e02486a060c4f30aba3ff43e7873b0f9643cc3e4845b06e6092c0658f550eda0c6458340a18aba2cac5a28b0920020e7c1ca86b5024e100c3e487cf16320dcc1ec83df0ec21cec0dd83170496152202bc615075a010c706848526b635bc00d870b0e8900d60068057006a016c61083930b1a1574350801d008604ec1c182890bb202843038b690d6a14ca050c61f0c8a020c5b8409384a20d7477a405b8cb638342da931080af00342ae801d0086015c09d805b075a185440183ef17f21064613841524ee2f24564405b8706157461186f5102644bc1758a4480af003401ac38308050036350801d0086016c610858d072600340508057018225fc5a08c35179e192422c87b9006a31bc4ae8ae080af015c5878b2f16420de41ca864922f22c0c409880f0c162a5a02bc4f107261a84362838300ae1d541e180d5072a23743dc80f101262dba078c81926ba0d445ca40d588922d7a02bc309101e03548bc881b10321e543a7805712062eec55b87b908b2195c0588bd5094e101c20784150c024b6448740578c9213c435086c5058600d49ae8895043a2bb43dc861300ad03564958baf158e1ee41a9803481431a84362857303da0e0c09d892b17ea2ebc27887b9058630542e380a116de203c56386570162256c04286b1055221ec60b40a18d6a0d5a006c6c5003a010c2ec800d0ae607b41d7892b16de13c43dc86b523aa0df460a400d8bb230841df83930b1a1a8400e8043001a10642fe840f014213c406a8a97165e2c0c59084590cae02c435a8127094e126428d40d586a60e0c36c881b10321d3c3b091d516de2a9c8ea8b7908b2195c8c740a181822d0461a8ae118de0e0c22c8657016209f437a400d8d4200340608c7116822b845c5864907061acc102837f0db1003627880a1152e) (ReplayFast.packedGroup 6 0x50ac0fc81df1566429455780cb157e007455a8967156d07e6065824d157d07b606581ed156a026455b85951566032c55f86eb157a429455789670c9a16620f6c0cb157e16240efc6ed1571032e0658ab10b1e077a0f4c60f0cce1b3c22f835f11521344293883083bf046455d80cb15622adc2c68ab9156a199c3678ab30a62422c557845f06be22a49f79221095a4ee2065cab701962ae408c807f15762abc2008ab283a7180430785e9121d032e55b8ab327521f3c398859d093a30842c980cb10f610643b6860f0a42433c36040cb95662adc2ce80cb151e0a142e241cd84be0b620c0ca2b275228920b8c3c9238d02d640091451125020e7d981811e59017608293668043037c23c4005839a00140418ac300422eac2c58bfb0b1a2fc4341808c804308bc04180050bb22dac32d80ad00422c741c490e926960c8c994805d05450086002858b17f6020c561822f18020b0419c85d5073a18046ab8bf0800b30140108083158630141178c010ca21b74002838f1639001600281d30381001651c800523a22eaa041c22f1802077c5fd8083180602340b88c050c9a28e41d38165016a18420b8c083180603c640781ba810703c458e817116d61a8c0ef8bfb045e30042e4808282e3203c1e640f181e205c48908c0482e303c4921802081e302340ef8bfb175603c460286eb0736300c36e86db14720dcc2a8817081e3077c5fd880f147203c45b541df803a073600390110399074e00e81de8107020c04641cd8dde300a0e4c4190c1e19640568d5721260fcc2748422811b023400380ab03d10236055808d03a62f0c0e68c5b0cb6162c021800b0926072452c84b927a5073634380ab83a62f0c0e68c5b015608bc00e8c5714b2312c326800512d502ae05581cd839a261c0e6880f1706074c5e181ed0b16312c0788a5883db214c0e98bc3000e072c52c816f0afe058c2b58fbc839b073456b41dd845e032a0e6c1cd000e072c046837303a62f0c1c78a59125a15fc4bc832c839b214c04681d3071e071c496408d839a02340ee81d30dd6316c2c68c210cb60f0c5ff82b5048e484c43d8823280902360ee81d317860de436586eb18b6163402181190032196c4078c2d17fa112c62a8353011a2b5c32b84590c16171c34f80b1048a1c2440986d91de61e7c23984a283bb1bbc00341a18f6a06847d341d394b2074c98a8c5903a61bac62d865b009d075e32d80ac83a7074c62c81dd0db9074e0e98c5b03ae17645c141d783a6316c59b86ef000e16342c58c2d03ae312a0e9c1d303bb077462d86eb071a31620eed1d103ba001c0f4c6ef18b1077652c81dd0b16312a0eec5d91706163461681d707122cda0ebc1d715ae20548ea87610e6d075e0eb912118b5075e0eb8b8323b64c8420d805d0621075e1db86af03ae2cdc3768007045e007462b8c4b0c9a47546db86e283af074c1c5868683a71bac0e6c6dd18b102ae00386ed18b5023e31b80df050501de9ce91c4809f4d2c367808f08c500ae1f584d9009e02ac015400b801601da0e4c00b03f100a600580288263002c09840af801602ba0e3c00b0b4501a60058068837b002c4af41a1801620f20cfc00b0a790676005876a8317002c3d64175801609220b6c00b129d05ae00581e882b3002c2f2414b8016177a08ec00b09e9046e00594508233002c3dc40eb8016109a06bc00b0f4d01e6005879c80c7002c28f406180161e6a02fc00b0f1901760058786809b002c3a3404b80161d02024c00b0e79011e0058078807b1bbc5364037809e134200dc59d0fa2152c22d819e802f135c2cd400b80ba1c5c005401585020c02005c9bf008e012400582e1002a08141e5400b80be005c03081c9023a012402380151146002c468810d12f5002e375800a802b002c369806100be017400a81d3137e006c0de81c9006e17ec1c881192761006e00a803700be01740e9850f0016081400d803c806f0714030401b8dde26b49f988e0802b00dc00a8061002e05b400586d300be0174102801b03a201fc0e480a7023a252a00dc58d0b16143c00d40378b1a162c28781bd01ae006e02e806100be074400a801702da01240ac81c5007a07b4100801b02ca080c46b401b802a018400b816d02b2011c100841502ca22740588eb6801726fc01b800b009a106400d89b1009617640eb404b808e0184005801b13620734024820b007a0b840ff83bf03ad00f602580470092081a01bc00b00c2006c1058017002a011c024891702d615e41708391040a07241e1401b8016005c00a80470092006c1dc816b02b20b8410283c9033a162c01b401b80be01740e889bf003500de4c5858d0295006e0058061008e012408d8975114604349a588ca8017018402f805d002e005400d80470092018c8e881d102d61b6c01e857b0236029c202800b02ea23ec119818a8017006c0318405002a0174053811b00be07442ce8061008e01240ac88a310ce058c2d885af006e22f41098fbb03ba3adc0058f5e807b005c8e8801502d6017402f81d1008e01241708393007a0004483403d80c2071c02e805f03a2011c00b91d1002a05ac024801b00c600f40ba89031c1a05942048fbb023608cc47d403d80c2071c02e805f03a2005c8e8801502d6056402684190dba1b6c025801b00c6058c7d5803d133217bc7df861508123ed408d857f0432)) (q (ReplayFast.packedGroup 6 0x353c113807311f203443b4805a807f036c94a403b812a042c01f892f018a00ea01fc10b012a05fc11a80db06124b3c0e890c5029e060c7b8830f061a3f2428e82990f2500ee0858095046a035401d85b70bb500ee085809502fe0c2406a859d125e01ec01f823501a6039401d8f710b7223e404f8083268d00ee0858095046a4b3c7938145005e053c0a8812d0f4a48b40c1802511f24d1c115803b0e0e1c342838989080a11ac04e40e5873e147206ac1d50469034e2888309024e47bc7b8409f82160254497803f01a2065c0cc823502fe00bc073922d218a075409b814f02ba060c2ce8f710bb610f406992c5024e027a069c227017b09847e1409f807e00bc04f91890ece043419d4083812a042c0bf892f024606d421e80d101063f2406980bd06420f8c0c140bd82fe020c7e4809502160aa411a8197033207542ce80d1098a03bc09c802f017a19f4745834b12aa144479040d3812a042c0bf8235032e06640ea859d027200bc0208309024e4b1405ec235045608940c187e11f85020e04a810b018a08d409c83e3030609e410f802f0082075486280e90b6e23e42ed843d0ea501fe1ed80bc80e712cc045403d8cbe0a2c33b403b828a00bc21e8106806b114c26d8046804703940234021a7fe063c0cd90088027089c01d8fe480070754001400f827200bc0208433171d000e00182370021000e008800303aa1fdc07b8021028e008c00787051ffd003e00781d50022000c3fb80f70042051c01a8163066e0f4c170842d10160a3c009403b845609847f9403580221fdc00782f7083d008e0d381791c8100860c2817b1cc1004e1858b60800700440b181d5001e0cbc001801105c2008400993f524ae04cc09a899d01e601cc011826504ce44742448035060618dc7a58371053a077c58881af0f21000e07b800305c1003e368800e8027004c0ea82e10a4600ec6b381a28077004401d817703523a7201dc1d505c2148c6a381a28043020c0bd818d1e2d004e00083a707460e641cf8af717c6476c5cf400f8fca351a000c00f0b1e000404081d50cb609cc00885810026059461d80b1038a3b7c7bf900b0cf5004e0008581010200840ea8c210726004400981c5070a4e52009c001002500862c0816f0fca00440ea93d0800330841c9865b001e09cc367801110a61b7401090fd014603b442e8153000e4744451810d00022c42009cc81001e00442c7808122563112007c1d500220714009800f0da602042c091210fca4eaa009c00f0022163c5748ad102ca15949339119103a00441c281190dea2bca007c00f15ea30841c9800123a2077a007c0f1002232040b281d518420efc1e0816f17c22e742bc850d072201ac3b991190d9e163c35e8c4505e6003a008c0130b9e29c406a803d00fe2a043678c2102320fe41df8a7b08ae1ef43f2864500760042009c19f002628b432d804f14e2004c51685d91432280c08c8a7b007a0e0c32280d506f6299c2c78a4d0c0e0042009c19f0026144401e8379069209cc4358c210b1e0f0c5388a4d0612034a009c03d0fa6299c1228349074609cc06a8c2102320f0c53d8013140606f41a786b10ee229f487984191272424c32b84af1499004e36782cb23620cf40098d6f03d60054140833103ea085a0dec03d0d3e280c16185bd14e1067e540807f8dd600f202cc0af0b8500f606a8a7e8037006c53681bd14de28a41bc803d14ce046403f8a6914ca070434f8058807b00f400dca29037a29bc0558a670d9e08bc36d86dd0aa20dcc0e985cf048a067c5248a65229205a43b99119003614bc26841d3837a03c453741bd85c61bb40558a66833f09141cb931513fe15d43b890f30e9e458c15484a9098a456c53241258b7e02ba08dc38512d900ae0158596808b01142c6811a808b0494022819e824b04940cfcbb70086046e5f0811b17b104960ef8bc10cb6067c5e88bd903a62f2c0928674833f04642c581f882371674610865b03d22f042c981bd03be0f0c0f68bcb27521f2c3a7915b098a0ac415d930d033e046c35e41bd83d22f042ce859302322f9c2e38c210cb601144078bb716ca07fc48786b3056a19dc33d861b0c3a139c0cf81bd162e0b045e585530d1107fe307820f0eda439443d41e98b1e07fc5db81e927dd07fe2c78bd102322f9c3fe87c90f5640fc5e541ed83be2f2c9d493eb0f95061e30a8678808b0464022800b030e01142dc8804830f01140c385b51009061e235880f008a162c05586cf0152170c35c86bd0c02061c35c845302de12e448c81bd01be09420c3c15302de04245158a27085628ba055c853038e1b6a022c46b008a001c055901117c102ae5e987bd080501160228843023202ac2c786ef03f102ae3778bd0808b04640228bdd101e2d842358bd309f20dec588931509da2f847fe869f22ee1f2c1b981c3265d011640781ff093a07b45ae880f0cd207b43738187008a1bbc0558bd8808b191c2e381270d6a0e4c364845b09f21ff42aa87cb0f921f3c3ca91550a3231dc39d915d0a360b2416385a50b5201149c1847f08f606fc1fd807b207a21020c3cbd503961ff43e7873b145e05940c341ed8a6207b489487b3222e1ea43f7903f17a907fe2888592833b06f403a819c83f32f045ec8be117ce0b745e5402185fa008433d41ed96be2d748458b6283bf032c55f809903da) (ReplayFast.packedGroup 6 0x9c15e928903150186166830500c2095c1b74061859a0c1403082571e6d018603091b107960ae40ce406180c20b3436881a480c30b34368805fa3ae0152023c6d11cda037c20d80bc804f009c1a290ff0bae009c1a290ff022e1b443368230804f009c2718027059a1b440ba80d7008e017c030806300aa13f403c8097060a47140fd93030942106485882a10796163c35c87010221025e36883a880f301e435c404781ae025c02384dd0b25025e2708592804f0b3436884510b820c04182815f0472011c06b84e1004d01fe1c0838516a100ce0ad803280e31b3c11780d480cb003c36040418a0a001a01fc1d5007b16dc35e4033a45a074407481d5001e1adc33e40318d7a003e01880e30032007400784df0b1a4314038806f01ce036c33e88fd0c1e4af400580ed1d0a0fd488a81e7039e06d418d83ca801f002c018810101c60064021801d0b3a00cc03784eb01ce038406d867d01da183c00781e700aa475c01e8321036900f633e860f0f6a398a007c0e7176a19f4923860f203a036c0708019039e00f4007803f0082105a01fc8f9012e25544c4849f15962b041ff8ad2801f03b406d80e101ce030c0f08041268e003c01f8fc8807b03b406d80e70186173c0f0803d00831c7c8eb831b091900f6480800f1f163b9c0d98fc8801f087c13c8f011dfe3a7c0078eb480674314018c05909d600c43368043003210dc27480af09be007433986db0316185430e8033072209c4097826c8067185412580ad04d60fdc0f18054806300c401980590086006426f816f0a720da2019c05909d613a40578031047a019401980e304a100ce02c84df003207ba018c05909d613a402680af02020074019930324ae038c0128fa7280600c402c80190086167409f8041018e40b47fd902f1f0e08b40778915204a02fc0b9803d00fd031e07183e70991010679a83e71e8900ce080805909d613a402680af0062031c020403181c6010c017803300623d5c1f78418818f016427584e9009a007492b4041815e038c49080af01c601041168229044640d41fe90388083038c0578041027e0164021801d0b3a032406380bf020e4c1c2f583ed088210ec8394041808222b2083c0af018e04fc2ce88f10776041c0879188820f0f9c82b40bf87de02fc47885d3086a1822064c13f205a22d47fd8edf08820324962918910ca0fbc0fb41018032054a07ec0fd0a0603d207ecf9d1dee06b480940f59df23e7a072ce1f1c8206b473040dd80320a0206ac0370b25034e04789f701ba282c1cd86eb01fa2822047c08f01a6282485280e481a7023c06e8a0b0086034a047c08f13fe0074072408f940213e4288808f01aa173c4fd80dd141603d4504841b0db60fdc2a883a1062227d206ac0dd1416035406e8a0b074a03f606e8a0b011e27ec3298a010dda0044852801d13f227f44b389fe811f039407e808f1402197407a8a090af619d44fe89f90c0210ac4018a0481fb03d436d8a0881f71bb400840f58b3e037606e89fb0b1a039206ec9fd01ba282424e80f50dc200342c940dd8156037207ac58b01c903ce377801081cb044c06ec9fd0db60374072858f140247442bf89fb09e627dc2a789870b9d039600886ed1415037636d857f12f2164a06ac6eb1411034e374801081a340647be85152029033646484a90b35000e44c8002817f49149da867c817b02fc32e828281770a048da409f8c92116c0ec4021804222fa04ec97705ad01ee260807a812f0094497409580161602047c5bb0249020e890845480f70374232407589120c1a029c387012d00ee35e811d0d750096012803b065e23d436886cf0b561bac494403b804a353c197402580760a94029803b0322009417d8fcf07ca3ef2012c03b04ee00ec08f80530076353c01280fd01f601d47eb83d708ce4b8a03ac05325823f747de80751fbe169c01d8e55019a34147b8807b024202ea03dc49d097a3f6428a810080eb47dc01d40538076014c0c887050d7a014c2b48281007501ce25a8445011e0f6a02dc06b0d79014e152803a807f39d40bf8f42807700ec11a803f00b6036c0e88f2702ba176c02980950469014e11a80db218a060c029803b02ca058c0398bcf06724d2c5a04073846a075406d90c50306014c01d803f00b60c3428e858907c60a449a3405b9e1605fc7214053807608d406d929503a207540ae859d0bb601cc0bf8e4300a63a349828ccb08f9014e11a80db00a6147401d807302fe331444f90c500b6060a039c23501b607440ae85db026e3c9c94a803b1e1603d40398129260a14440414073807638dc0c28199046a036c029851d252a3c2c68690c5030607440ae85db03aa167439387c308fa255402dc073052a0a42029c23500a6056c1e7818280a748ac11a403b846a036c0e8823503aa04dc11a814f1ee23c7c72a803b01de01d409487270f8605742ed815b0306065c0cc805300f6016a03ac23502ba176c0a78f7100ea02562888515010720dc4aa407b8456089c05e8fcc80a71674029853680b704dc11a814f1ee23c7c72a803b01de04a4391805b008205742ed8197033200b41a59299087a10cc4c48fdd12aa39b42588f3d1232402c33280ac80b708d40ad81831e3e39540cb819900b63f0c130807387c64d1a02dc2db046a053c7b8804102ba176c0ad8183026e3c7c72a803b005a))) (q (q (ReplayFast.packedGroup 6 0x2ea033c6ed01a9018e0b781211f61016632f801b00320ad440283f9048e051443d814117fe01c417c805b00aa0ff46f492a32809006e018801a8097003c35b83430a824bec025867c8037006c26f80590a86052a00dc057003a006c02180e30012018c52080e1146e191434f83790db2204c89793a71479018e00e801b0012018c07380670b9e11644029277098a1804307852b01d1019e341810080c7038c004806306f2019c2e78397013e292a033c00906f2006432f8159149e1bd440d81c3028a4cb493b40638dd6018c02b809b150d015e0218019075a019c30a8e0d089a1aec02b90cd05e9026e03186eb00120de400e801b0d3e45dc53c406380120de432481c7003a038c00c8c2102320e4c0b781eb00c60944539921305221bd448884c910260f9c305900f200a173c03882f90ef900260778147002200240a781c702a6006c0a88a350d9e30840718043023228ac0b781eb04a2026c51782910d3e13241ee917682a7051c00e801082a31bac077414f828e0044018c5b7006100260a3801101de163400441478dde03ba0a1c14320ba0dc20a2c65f048e20140a0877c813705140e0809b02322ecc34f86450dde2ec42c680e317522ebc9d39119103a1b641c28a22828b026c2c586ef176104fe012813f0469008e97b827117d6464c33b84530045050e12790ec827f34141284137a0560042001c003125101fe001807e808b000c022412f80060c4a096c0030285046e001811a8253000c2ab41278006247a092c00311c9048e001856c822b000c08a408180060202090c00326ad047e00192e4823b000c96b4117800622da089c0031921043e0018b968217000c577410780062a7a082c0031665040e0018c808203000c53b40ff8006287a078c00314d903be0018a3281db000c53040e980062a22073c00314a503860018a4281bf000c2c040dd8006322a06dc0031739035e0018b5081ab000c54640cf80062aaa065c00316f9031e0018be08187000c62240af80062bd2055c00315f502960018c408147000c5a540a180062dca04ec0031651026e0018bb6812b000c5aa409380062a12045c003170d01f60018b3c80f3000c61840738006160a038c00307210176084805d05ad0186001809480ab0cf402a91b5071203242ca405581ba46c2026c09306b101260128250806b0e4c04e810523d500ae03591b0805301cc14d4003a62a474449680ab000625e42bf40038156164c8e88029009202ac008802b000600d43768a34806b05bc05581690b9a00d42cb402b815600440158a2a809302ac98a802901a600448e8804900c228aa024c0ab03aa4c540388029002247440b780030d3603542c786dd00d624b435c86cd034615fc2968049081e028c19b855102d2289451384f3179201e402a40498d9a3c343fc8fbb1ebe1244247867301163914067807d0466026a014c0db0dba000c98a80710d360354014838d0d9a01ac6108103018500a61c680ab005209942cb802911ea02ac0ea80350cd6037a014c0ab03aa035c01a87f7018e00a404c403587920f1c014d3e705a60b540244003a62a000c0558001015e4744366841f01461b74035803503aa032c27f84fd00521ae4496857f02de013493880a104360994240404d809a0294273821a8197186c35c40af800602ac0009315006a163c05184ef09fe13f419b802900ab02ac8e8892d0afe15441d980d300e2015451381810f9e423c05783930746444406540af87d20aa42854055858601841cc82ae806b1b3402a40038156404406d80e101561b3400183c90816165a001c0db0006038403880ab03aa1b3436e80a300d60d0419f86b901ae102c01a809902e21d6c3f2400381c201c405581d5078e031c00180af1f650386125820c81bf02640b885ab0dda1f9206dd1d102dd035e055859681ab1b3420f4071815601c2063c39f074e1fb205fd20f0281025e04b8f791da206e47ff403f874e411a019c033007d01c60e281cb002100ae2ce81cb06920e6436686db017e01c41e4865f02b200ac2bf407186920e640e580bf018e05a406186db0dba16740ea816f1ade15fc038806b01461fe41a08174818f1b741b9834903961b6c2ce80c700c2203c0648a970afe25e406991f9165d032640781dc818f0d241cc81cb018602fa060d0cb01820f0a061c1bb078502fe2ce81d502de3ecc61080af8dda16aa030c1cb06ea0e6436d8551015e018404640af86ea167416183490db60e64610865b01e20f0c2e7824528321dc4879857f12f201c452580a327120d04154816c812f22e40d681b080f3091c2e7402f805e268a030c1630ae1009e0578ba5004e286c04b8ba300f201845c640af9436025c5d18079171a162c0304097812e1bbc5cd409780f200745c64079812e2e8c3778078812f01e42ce851120221bb40388ba480f32e6c03c80ab174501e60138ba50a22010c610858d16e20e4c5bd8b9320021f2c3a7806316c6448455493fd082a07245d0406386f2027a030cb9b00c21bb45d240618b1e2dec5c9845d02ca15642a591cd0f9e2aa48a8912116c625cc98a8b06804f00740718043171a2dc45c984f91ffa4464415822f04d22e8200ac02700c219ec01380610f6a3cdc07f8027059a19f436886b70029018603082cd0da2018c1b7825702a60bfa031c98f00c30b34030865b0602) (ReplayFast.packedGroup 6 0x25447e8f21003d000e001800702de00ac99287cd003a475c24a8028800f006c0078037001e006c038802b00060754030859505a21f3400381a50b59001e00d8071049600ac8cf81d500c2003c0318007021a3cac7a68577022d00de03f86ed0235006e00187cd0056132a007c003005646b40b74003803600ac1b58071001e000c265401b801e00ac00d824b0589006e015800f00e20f2403b40038da21b3c04c83c91a8e377402c8002801f00ac007813b07820252007c00f0cbe00ac5ff82b523b601c4123803722c25014190801b066a026c1ea87fa801f00ac5ff91db001e00dc909400f856a13340074037816e4b044024031804a06d2015c02b006200dc02a8070806f00c401592b9077a1652018c031006e0b44015803f277e475c188403f806e002c1c4802b06ba00fc11a82651b96038c0be9201009100fe770803981c6012201bc02b00e246c42d7816f000a16d440283c90132437c0a680b48057007401580710bb20754038824b05a201441b980df0102025424b831f009a3b8409580eb00a6094c133832b02d5005e05080b306b1004e1a680728013004c1b840018012005c08086d1006e0354002865b03ae000408c804f00f6045c0ea81f10126034c1bd80f10b1e047406f93a501cd00de00b810104961b4401b849707d612dc20c80e90d56193400b80e1007e03b201bc017020200dc07380fb003a03c435684f904f500de071811c802f1bac0798059000a010c5228a790806298a009d3f505c100462da87cd0b72004401c80f90122004c088806480270d9c26740118b72002c00880370b724c0c0088d05017248641ec80968023007498185b50b72002c2ce80111a0a021c04b8017079e004a00bc7cd11be43a420f40119842007400880170bed00462dc800b002235aa01cd0fd001600de16b80430bed00be00592af0b8500a603883650da2007402f400f8cbe0ad404f8f4e801b091c0a282b5100a0a7c01483fd281100060078005184200bc006800101b6011408780cb077e033c0458553239a03fa000c00f000a164c0028000801b003c0028593000200bc00280db0396043c0b4800501b630841a483c30cb61b3c05d855301061c640068fbc805f003c00285930a2230841c981190cb6019c40785d9007200dc01780c3011e001a017c1cb005e015c02e80ab00b501760e5845d0c7a20cc083405b80f2131c082402f814a023408580a30162195c16183750d5215d404287710ede1dcc15483e305560ab43a787570e7219ec43d82ed037e131406e802f0822129202bc1290aa618f403c4037910e0164002865b0dde001c01b805702521b5461d8b4718fe195c05882c30aea02143b782a907c61d5c33b82ed0c02142418e40398232001402280590dde2f745e9800712ae2ef2007c00f0bb216340338070806f00dc01c82c30f5e2ba4167810280732a6406b93dd168d00de579811327ba31fa007cc210d9e003c1da824b2715003e15a88ab0b1a308408c800f0d9e145c6e980a703ae12ac12586cf0976145c33381d5024601cc02780371b620dcc1ae804d027e079409b4037857602bc034400f8b1e1b3c01c8036800b162c32d86cf000a0854005800f00b60014367865b042a002c194800e80b716e402d944d0199016e03882cb12c60c04130867a801f01c4004816f236216d414082351cb20172002c58b0d9e038c0058031000a05bc00480a900910016890800b00861634071858b18421b3c007806d000a0f8400a86bb07ee0d6c2928910801f038c00786b72402057c2da867d05221fa402d804c80db401405e8eef20ba01b47e781a71f2902f60d481ad1f9e3ce47ca40bb8dde022a03dc07b1cda0842037c88f01e900b6444872080270b840a48087012e04f41ac80e500de00b40c984af216a3b540f988b52032004c07e80c5231101be04b813d11360d64072802d0326004c76a81f32032034406292c4808f0d741b0838904961b44023832f017618d405f80bd25fe01bc0c380af04d502fe15a877d2816061c87540bb84961b4424b83f90285018e03180d681733bc4050c8f7014101c60b78070816706540cd87208143496c7bd407180e20184019812d0012064408481891dc20cbc04d409d8422497a04ac597003a166a03ec109046a073405f4027876a165a006c0c1184100162c586e1008604640598027001a221c002805922ee2cd419c8b80804f02cc2ce811901c6010c19b807d0672022c08f802701423fb48a987c905ca17c203ec095013a01f48459037085502ce370808d001a028c19c810e80db04cc09a806d017102be99081fc805f04e401740ab80b2049a04fc157078d020e367808280af016406c4053a64208d2008c011074e308400c83a3053e2bdc37780aa80230e8c1d38c21008602bc0b080b300ae027c04c80ab0b9e22945648af900222a840298ade816700641d380b2815f00641d38c21015e02ce14f8420815f308404f809905a24efa04fc019053d01ee03d81ee80d30984034409b90ee23cc0d5408f818e040c05980ae80031bbc00040678bb20322031c6ef0dd62d4a02cc38300b20e14047805b86e6005202cc3850011006e1658209236a08240924011a362170413a400980b2019c61083c30012006c00886ef00b6075408b8071025e018a033c01b00221bbc033405b803201548d8833d00b6)) (q (ReplayFast.packedGroup 4 0xc00680610016001c001800f0022004c7a890790d79004e003801306e601ac023806f009a00b42d080408027001c3e682d700420cbc00b401180161652007c00f24f6001a007c00f000e00541b1800b000e1f342cb859526420fac2948131022a02241ac400f800e00541b187cd02ce002e0058007001e0044017400f800e000c00486d101c6007479c800f06b2003600683ca801f001c00e86d1065e0b5c1b0805e801305bc003c0092696004c002800301c60074005800723de0f1c01840078026002c004934b000a006c003400980260014007800300e2002c00e80e3004a00cc00d83cb0011004e0ea8012800f001c0018099078a02d2009c013000e037c08482650469004e00c8013001e009a00dc019000e000c32f81b700fa2012009c00f000e196c254801300f9003e0078637000e006c12f8259046a076c06f401b8c8218dc0568071001e18fc003846f04b6097403a83450045003e3208637015a01c4007801b241200ea00dc7b503424bec35e400f809600f2003c061001e0824003400f8006003c07b8038801f000c07b801a800f001c9a9800301ee003c00d81550fe633bc91c809c80370204024400f800a0252003c007022a001c00180f703aa0122003c00301ee038c02487f3003a00140018049006200942dc867d0f6a) (ReplayFast.packedGroup 1 0x4019800b0006001406f800724f6002436880351841002e01980030012001c00a835d1841000e00480070f9a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29641 : (runProg 6 (evenMask 217) (s29641,get4 s29641 0) p29641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6043 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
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
  have Z6128 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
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
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h79 h86 h96 h106 h109 h111 h120 h122 h123 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u86 Z2783 86) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29641 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3835,Z7436,(R u1 Z9 1)⟩,⟨Z926,(R (R Z4791 u78 78) u109 109),Z926,Z926⟩,⟨Z1734,(R Z5667 u106 106),Z1734,Z1734⟩,⟨Z2666,Z6610,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z202 65),(R Z4046 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1151,(R Z4888 u78 78),Z1151,Z1151⟩,⟨Z1949,(R Z5821 u109 109),Z1949,Z1949⟩,⟨(R u57 Z2917 57),Z6844,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4390 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1337 u122 122),(R Z5317 u106 106),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R Z2131 u106 106) u109 109),Z6134,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨Z3351,Z7027,Z3351,Z3351⟩⟩,⟨⟨Z658,Z4596,Z658,Z658⟩,⟨(R u32 Z1512 32),(R Z5464 u106 106),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z6362,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3633,Z7195,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,Z7462,(R u65 Z30 65)⟩,⟨(R u4 Z978 4),(R Z4812 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1808,Z5696,Z1808,Z1808⟩,⟨(R u53 Z2724 53),Z6725,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u86 Z257 86),Z4248,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨Z1178,Z5207,Z1178,Z1178⟩,⟨(R Z1998 u47 47),Z5868,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2952 57),Z6901,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4474 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1372,(R Z5355 u109 109),Z1372,Z1372⟩,⟨(R u111 Z2220 111),Z6196,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3424,Z7066,Z3424,Z3424⟩⟩,⟨⟨Z676,(R Z4645 u109 109),Z676,Z676⟩,⟨(R u32 Z1560 32),Z5494,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u64 Z2466 64),Z6424,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3690,Z7261,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3984 u78 78),Z7589,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4843 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1838 4),(R Z5730 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2751 117),Z6755,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z333 u79 79),Z4290,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u57 Z1239 57),Z5247,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2023 111),Z6010,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z6923,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4514 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u124 Z1430 124),(R Z5382 u109 109),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u124 Z2285 124),Z6254,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3493,Z7099,Z3493,Z3493⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4688,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1597,Z5540,Z1597,Z1597⟩,⟨Z2498,Z6474,Z2498,Z2498⟩,⟨Z3729,Z7310,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4012 u78 78) u106 106),Z7737,(R u68 Z162 68)⟩,⟨(R u86 Z1113 86),(R (R Z4866 u78 78) u106 106),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u117 Z1903 117),(R Z5772 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2843 117),Z6784,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4344,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1299,(R Z5277 u109 109),Z1299,Z1299⟩,⟨(R u120 Z2066 120),Z6070,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z3211,Z6949,Z3211,Z3211⟩⟩,⟨⟨Z599,(R (R Z4560 u106 106) u109 109),Z599,Z599⟩,⟨Z1479,Z5424,Z1479,Z1479⟩,⟨Z2356,Z6310,Z2356,Z2356⟩,⟨Z3575,Z7175,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z843 65),(R Z4772 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1623 32),Z5570,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2585,Z6544,Z2585,Z2585⟩,⟨Z3784,Z7400,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3841,Z7444,(R u1 Z17 1)⟩,⟨Z940,(R Z4797 u78 78),Z940,Z940⟩,⟨(R Z1762 u106 106),Z5673,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2692 u56 56) u60 60),Z6632,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z212 65),Z4198,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1156,(R Z4896 u78 78),Z1156,Z1156⟩,⟨Z1955,(R Z5827 u109 109),Z1955,Z1955⟩,⟨(R u57 Z2926 57),Z6854,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z436,Z4397,Z436,Z436⟩,⟨Z1341,Z5326,Z1341,Z1341⟩,⟨Z2154,Z6150,Z2154,Z2154⟩,⟨Z3357,Z7048,Z3357,Z3357⟩⟩,⟨⟨Z662,Z4614,Z662,Z662⟩,⟨(R u86 Z1531 86),(R Z5472 u106 106),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u111 Z2432 111),Z6378,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3644,Z7200,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3884,Z7474,(R u65 Z34 65)⟩,⟨(R u4 Z986 4),(R Z4817 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1816,Z5707,Z1816,Z1816⟩,⟨(R u53 Z2731 53),Z6735,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z281,Z4254,Z281,Z281⟩,⟨Z1182,Z5216,Z1182,Z1182⟩,⟨Z2004,Z5962,Z2004,Z2004⟩,⟨(R u57 Z2956 57),Z6907,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z517,(R Z4482 u109 109),Z517,Z517⟩,⟨Z1379,Z5361,Z1379,Z1379⟩,⟨(R u111 Z2228 111),Z6208,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3451,Z7071,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z707 15),Z4652,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1564,Z5521,Z1564,Z1564⟩,⟨(R u64 Z2473 64),Z6436,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3708,Z7293,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3990 u78 78),Z7634,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4850 u78 78),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u68 Z1854 68),Z5752,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2761 53),Z6767,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4306,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1251 57),Z5257,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2051 u56 56),Z6034,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6928,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4528,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1447,(R Z5392 u109 109),Z1447,Z1447⟩,⟨(R Z2318 u47 47),Z6262,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3536,Z7128,Z3536,Z3536⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4701,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5546 u106 106),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6498,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3737,Z7328,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4020 u78 78) u109 109),Z7761,(R u68 Z166 68)⟩,⟨(R (R u86 Z1124 86) u118 118),(R Z4870 u78 78),(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨(R Z1919 u109 109),(R Z5781 u106 106),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2847 117),Z6789,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4364,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1308,(R Z5285 u109 109),Z1308,Z1308⟩,⟨(R u120 Z2073 120),Z6086,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u64 Z3267 64),Z6973,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4566 u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1495,Z5443,Z1495,Z1495⟩,⟨Z2360,Z6318,Z2360,Z2360⟩,⟨Z3586,Z7179,Z3586,Z3586⟩⟩,⟨⟨Z859,(R (R Z4776 u78 78) u109 109),Z859,Z859⟩,⟨(R u32 Z1627 32),Z5576,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6552,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3791,Z7412,Z3791,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,Z7451,(R u65 Z22 65)⟩,⟨Z961,(R Z4802 u78 78),Z961,Z961⟩,⟨Z1771,Z5679,Z1771,Z1771⟩,⟨(R u120 Z2698 120),Z6658,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u65 Z219 65),Z4220,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1163,Z5196,Z1163,Z1163⟩,⟨Z1965,Z5841,Z1965,Z1965⟩,⟨(R u121 Z2939 121),Z6874,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z462,Z4404,Z462,Z462⟩,⟨Z1355,Z5333,Z1355,Z1355⟩,⟨Z2189,Z6170,Z2189,Z2189⟩,⟨Z3384,Z7056,Z3384,Z3384⟩⟩,⟨⟨Z666,(R Z4624 u109 109),Z666,Z666⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5481 u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u111 (R Z2448 u109 109) 111),Z6402,(R u111 (R Z2448 u109 109) 111),(R u111 (R Z2448 u109 109) 111)⟩,⟨Z3671,Z7241,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3891,Z7490,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4821 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1825 4),(R Z5715 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2742 117),Z6740,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u15 Z301 15),Z4266,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u86 Z1209 86),Z5224,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2010,Z5978,Z2010,Z2010⟩,⟨(R u57 Z3013 57),Z6911,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z543,Z4490,Z543,Z543⟩,⟨(R Z1391 u123 123),Z5368,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2243,Z6218,Z2243,Z2243⟩,⟨Z3458,Z7076,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z713 15),Z4668,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1568,Z5525,Z1568,Z1568⟩,⟨(R u111 Z2482 111),Z6454,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3715,Z7297,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3996 u78 78),Z7661,(R u4 Z153 4)⟩,⟨(R u117 Z1065 117),(R Z4854 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1862 68),(R Z5760 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2819 53),Z6773,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4312,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1274 121),Z5261,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2055 u56 56),Z6043,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6935,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4546,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1470,Z5401,Z1470,Z1470⟩,⟨Z2348,Z6286,Z2348,Z2348⟩,⟨Z3543,Z7137,Z3543,Z3543⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4706,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u64 (R u32 Z1615 32) 64),Z5557,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6510,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3756,Z7353,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4026 u78 78),Z7799,(R u68 Z170 68)⟩,⟨(R (R u86 Z1128 86) u118 118),(R (R Z4876 u78 78) u109 109),(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,⟨Z1931,(R Z5791 u109 109),Z1931,Z1931⟩,⟨(R u120 Z2895 120),Z6809,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4374,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1314,(R Z5291 u109 109),Z1314,Z1314⟩,⟨(R u57 Z2086 57),Z6106,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 (R (R Z3285 u56 56) u60 60) 64),Z6992,(R u64 (R (R Z3285 u56 56) u60 60) 64),(R u64 (R (R Z3285 u56 56) u60 60) 64)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4581 u106 106),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1499,Z5448,Z1499,Z1499⟩,⟨Z2364,Z6326,Z2364,Z2364⟩,⟨Z3594,Z7184,Z3594,Z3594⟩⟩,⟨⟨(R Z885 u22 22),(R Z4782 u78 78),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u65 Z1694 65),(R Z5653 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,Z6564,Z2634,Z2634⟩,⟨Z3801,Z7424,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,Z7456,(R u65 Z26 65)⟩,⟨Z968,(R Z4806 u78 78),Z968,Z968⟩,⟨Z1789,(R Z5685 u109 109),Z1789,Z1789⟩,⟨(R u124 Z2707 124),Z6713,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z243,Z4228,Z243,Z243⟩,⟨Z1172,Z5201,Z1172,Z1172⟩,⟨(R Z1975 u118 118),Z5852,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2943 121),Z6888,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4418,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1366,Z5339,Z1366,Z1366⟩,⟨(R Z2212 u47 47),Z6182,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3413,Z7060,Z3413,Z3413⟩⟩,⟨⟨Z670,(R Z4632 u109 109),Z670,Z670⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5487 u109 109),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u111 (R Z2452 u79 79) 111),Z6414,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨Z3680,Z7253,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3966,Z7574,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4839 u78 78) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),Z5723,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2747 117),Z6746,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4281 u109 109),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u120 Z1218 120),Z5228,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2016,Z5994,Z2016,Z2016⟩,⟨(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z6919,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u4 Z548 4),Z4506,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1395 32),(R Z5375 u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2268 u60 60),Z6238,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3465,Z7086,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z722 15),Z4674,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u15 Z1573 15),Z5531,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u111 Z2489 111),Z6462,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3722,Z7301,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4008 u78 78),Z7683,(R u4 Z158 4)⟩,⟨(R u86 Z1104 86),(R (R (R Z4860 u78 78) u106 106) u109 109),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u53 Z1874 53),(R (R Z5766 u106 106) u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6780,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4332 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1280 121),(R Z5270 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u120 Z2059 120),Z6054,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3183,Z6939,Z3183,Z3183⟩⟩,⟨⟨(R u68 Z587 68),(R Z4553 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1474,Z5410,Z1474,Z1474⟩,⟨Z2352,Z6302,Z2352,Z2352⟩,⟨Z3569,Z7154,Z3569,Z3569⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4732,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u64 (R u32 Z1619 32) 64),(R Z5564 u109 109),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨Z2580,Z6526,Z2580,Z2580⟩,⟨Z3776,Z7379,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4032 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1135,(R (R Z4882 u78 78) u109 109),Z1135,Z1135⟩,⟨Z1942,Z5801,Z1942,Z1942⟩,⟨(R u120 (R Z2908 u118 118) 120),Z6823,(R u120 (R Z2908 u118 118) 120),(R u120 (R Z2908 u118 118) 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4382 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1325,Z5302,Z1325,Z1325⟩,⟨(R u57 Z2095 57),Z6122,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3333,Z7004,Z3333,Z3333⟩⟩,⟨⟨Z654,(R Z4586 u106 106),Z654,Z654⟩,⟨(R u32 Z1504 32),(R Z5456 u109 109),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2368,Z6342,Z2368,Z2368⟩,⟨Z3614,Z7191,Z3614,Z3614⟩⟩,⟨⟨(R u86 Z903 86),(R Z4787 u78 78),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1712,Z5662,Z1712,Z1712⟩,⟨Z2658,Z6588,Z2658,Z2658⟩,⟨Z3809,Z7429,Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3837,Z7439,(R u1 Z12 1)⟩,⟨Z930,(R Z4792 u78 78),Z930,Z930⟩,⟨Z1736,(R Z5670 u106 106),Z1736,Z1736⟩,⟨Z2669,Z6614,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z206 65),(R Z4048 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1153,(R Z4889 u78 78),Z1153,Z1153⟩,⟨Z1950,(R Z5822 u109 109),Z1950,Z1950⟩,⟨(R u57 Z2918 57),Z6846,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4392 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1338 u122 122),(R Z5319 u109 109),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2147,Z6138,Z2147,Z2147⟩,⟨Z3352,Z7037,Z3352,Z3352⟩⟩,⟨⟨Z659,Z4598,Z659,Z659⟩,⟨(R u32 Z1513 32),(R (R Z5465 u106 106) u109 109),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2398 u78 78) u109 109),Z6366,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3637,Z7196,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,Z7463,(R u65 Z31 65)⟩,⟨(R u4 Z980 4),(R Z4814 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1813,Z5697,Z1813,Z1813⟩,⟨(R u53 Z2725 53),Z6727,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u86 Z264 86),Z4250,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1179,Z5208,Z1179,Z1179⟩,⟨(R Z2001 u47 47),Z5927,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2953 57),Z6902,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z493,(R Z4476 u106 106),Z493,Z493⟩,⟨Z1373,Z5356,Z1373,Z1373⟩,⟨(R u111 Z2222 111),Z6198,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3427,Z7068,Z3427,Z3427⟩⟩,⟨⟨Z677,(R Z4646 u109 109),Z677,Z677⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5497,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u64 Z2470 64),Z6426,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3691,Z7268,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3985 u78 78),Z7597,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1023,(R Z4847 u78 78),Z1023,Z1023⟩,⟨(R u68 Z1848 68),(R Z5731 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R u117 Z2752 117) u118 118),Z6760,(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩⟩,⟨⟨Z334,Z4293,Z334,Z334⟩,⟨(R u57 Z1242 57),(R Z5248 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2026,Z6014,Z2026,Z2026⟩,⟨Z3105,Z6924,Z3105,Z3105⟩⟩,⟨⟨(R u4 Z560 4),(R Z4516 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u124 Z1435 124),Z5385,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u124 Z2287 124),Z6256,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3498,Z7103,Z3498,Z3498⟩⟩,⟨⟨Z758,Z4689,Z758,Z758⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z5543 u106 106) u109 109),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R Z2506 u128 128),Z6480,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3732,Z7316,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4016 u78 78),Z7741,(R u68 Z163 68)⟩,⟨(R u86 Z1114 86),(R (R Z4867 u78 78) u106 106),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u117 Z1907 117),(R Z5773 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2844 117),Z6785,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4352,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1300,Z5279,Z1300,Z1300⟩,⟨(R u120 Z2068 120),Z6074,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z3237 u47 47),Z6960,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u15 Z602 15),(R Z4562 u106 106),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨Z1481,Z5425,Z1481,Z1481⟩,⟨Z2357,Z6312,Z2357,Z2357⟩,⟨Z3577,Z7176,Z3577,Z3577⟩⟩,⟨⟨(R u65 Z845 65),(R Z4773 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u64 (R u32 Z1624 32) 64),Z5571,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2602,Z6546,Z2602,Z2602⟩,⟨Z3786,Z7401,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,Z7445,(R u1 Z18 1)⟩,⟨Z941,(R Z4798 u78 78),Z941,Z941⟩,⟨(R Z1763 u106 106),Z5674,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u120 Z2693 120),Z6634,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u65 Z213 65),Z4206,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1158,(R Z4897 u78 78),Z1158,Z1158⟩,⟨Z1957,(R Z5830 u109 109),Z1957,Z1957⟩,⟨(R u57 Z2927 57),Z6859,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z440,Z4398,Z440,Z440⟩,⟨Z1346,Z5328,Z1346,Z1346⟩,⟨Z2157,Z6154,Z2157,Z2157⟩,⟨Z3359,Z7049,Z3359,Z3359⟩⟩,⟨⟨Z663,Z4616,Z663,Z663⟩,⟨Z1533,(R Z5473 u109 109),Z1533,Z1533⟩,⟨(R u111 Z2433 111),Z6382,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3645,Z7223,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,Z3885,Z7475,Z35⟩,⟨(R u4 Z987 4),(R (R Z4818 u78 78) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1817,(R Z5708 u106 106),Z1817,Z1817⟩,⟨(R u53 Z2732 53),Z6737,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u15 Z289 15),Z4257,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u32 Z1187 32),Z5220,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u111 Z2005 111),Z5966,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u57 Z3010 57),Z6908,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z535,(R Z4484 u109 109),Z535,Z535⟩,⟨Z1384,Z5362,Z1384,Z1384⟩,⟨(R u111 Z2233 111),Z6210,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3452,Z7072,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z708 15),Z4654,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u15 Z1565 15),(R Z5522 u106 106),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u64 Z2474 64),Z6442,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3710,Z7294,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3992 u78 78),Z7655,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z4851 u78 78) u109 109),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u68 Z1857 68),(R (R Z5753 u106 106) u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2806,Z6768,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z341 4),Z4308,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1265 121),(R Z5258 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2052,Z6036,Z2052,Z2052⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6932,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4529,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1450,(R Z5395 u109 109),Z1450,Z1450⟩,⟨(R Z2319 u47 47),Z6274,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3538,Z7129,Z3538,Z3538⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4702,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5549 u106 106),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6500,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3738,Z7334,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4021 u78 78),Z7772,(R u68 Z167 68)⟩,⟨(R (R u86 Z1125 86) u118 118),(R Z4871 u78 78),(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨Z1924,(R Z5782 u106 106),Z1924,Z1924⟩,⟨(R u117 Z2848 117),Z6791,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4366,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1310,(R Z5286 u109 109),Z1310,Z1310⟩,⟨(R u120 Z2076 120),Z6088,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u64 (R u32 Z3268 32) 64),Z6978,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4569 u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1496,(R Z5444 u106 106),Z1496,Z1496⟩,⟨Z2361,Z6319,Z2361,Z2361⟩,⟨Z3589,Z7180,Z3589,Z3589⟩⟩,⟨⟨Z864,(R Z4777 u78 78),Z864,Z864⟩,⟨(R u1 Z1663 1),Z5579,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z6554,Z2613,Z2613⟩,⟨Z3792,Z7414,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,Z7453,(R u65 Z23 65)⟩,⟨Z964,(R (R Z4803 u78 78) u106 106),Z964,Z964⟩,⟨Z1773,(R Z5680 u109 109),Z1773,Z1773⟩,⟨(R u120 Z2699 120),Z6666,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z225,(R Z4222 u109 109),Z225,Z225⟩,⟨Z1164,Z5197,Z1164,Z1164⟩,⟨(R Z1971 u118 118),Z5842,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2940 121),Z6884,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z464,Z4413,Z464,Z464⟩,⟨Z1358,Z5334,Z1358,Z1358⟩,⟨Z2193,Z6174,Z2193,Z2193⟩,⟨Z3385,Z7057,Z3385,Z3385⟩⟩,⟨⟨Z667,(R Z4626 u109 109),Z667,Z667⟩,⟨Z1553,(R Z5482 u109 109),Z1553,Z1553⟩,⟨(R u111 (R (R Z2449 u79 79) u109 109) 111),Z6406,(R u111 (R (R Z2449 u79 79) u109 109) 111),(R u111 (R (R Z2449 u79 79) u109 109) 111)⟩,⟨Z3674,Z7243,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3894 u78 78),Z7492,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4824 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1827 4),(R Z5716 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2743 117),Z6742,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z304,Z4270,Z304,Z304⟩,⟨(R u86 Z1211 86),(R Z5225 u106 106),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u111 Z2012 111),Z5982,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u57 Z3014 57),Z6912,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z544 u79 79),Z4492,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1392 u123 123),Z5371,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2264,Z6226,Z2264,Z2264⟩,⟨Z3460,Z7077,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z716 15),Z4670,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u15 Z1569 15),Z5526,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u111 Z2484 111),Z6456,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3718,Z7298,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4002 u78 78),Z7663,(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),(R Z4857 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1863 68),(R (R Z5761 u106 106) u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2820 53),Z6774,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4324,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1276 121),Z5262,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2056 u56 56),Z6044,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3158,Z6936,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z581 68),Z4548,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1471,Z5402,Z1471,Z1471⟩,⟨Z2349,Z6294,Z2349,Z2349⟩,⟨Z3550,Z7141,Z3550,Z3550⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4708,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z5559 u109 109),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2560,Z6512,Z2560,Z2560⟩,⟨Z3758,Z7358,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4028 u78 78),Z7808,(R u68 Z171 68)⟩,⟨Z1129,(R (R Z4877 u78 78) u109 109),Z1129,Z1129⟩,⟨Z1935,(R Z5794 u109 109),Z1935,Z1935⟩,⟨(R u120 Z2904 120),Z6810,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u1 Z396 1),Z4376,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1315,Z5292,Z1315,Z1315⟩,⟨(R u57 Z2089 57),Z6110,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3317,Z6993,Z3317,Z3317⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4582 u106 106),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1500,Z5452,Z1500,Z1500⟩,⟨Z2365,Z6330,Z2365,Z2365⟩,⟨Z3595,Z7188,Z3595,Z3595⟩⟩,⟨⟨Z888,(R Z4783 u78 78),Z888,Z888⟩,⟨(R u65 Z1698 65),Z5654,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,Z6570,Z2635,Z2635⟩,⟨Z3803,Z7425,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3877,Z7457,(R u65 Z27 65)⟩,⟨Z969,(R Z4807 u78 78),Z969,Z969⟩,⟨Z1790,(R Z5686 u109 109),Z1790,Z1790⟩,⟨(R u124 (R u120 Z2709 120) 124),Z6715,(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩⟩,⟨⟨(R Z249 u22 22),Z4230,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1175,Z5202,Z1175,Z1175⟩,⟨(R Z1976 u118 118),Z5855,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2944 121),Z6891,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4420,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1368,Z5352,Z1368,Z1368⟩,⟨(R Z2215 u47 47),Z6186,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3415,Z7062,Z3415,Z3415⟩⟩,⟨⟨Z671,(R Z4641 u109 109),Z671,Z671⟩,⟨(R u32 Z1557 32),Z5488,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u111 (R (R Z2453 u79 79) u109 109) 111),Z6416,(R u111 (R (R Z2453 u79 79) u109 109) 111),(R u111 (R (R Z2453 u79 79) u109 109) 111)⟩,⟨Z3683,Z7255,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3967,Z7579,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4840 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1834 4),(R Z5725 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2748 117),Z6748,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4282 u109 109),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u120 (R u86 Z1221 86) 120),Z5229,(R u120 (R u86 Z1221 86) 120),(R u120 (R u86 Z1221 86) 120)⟩,⟨(R u111 Z2018 111),Z5998,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z6920,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u4 Z551 4),Z4508,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1418 u60 60),(R Z5376 u106 106),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u124 Z2274 124),Z6242,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3467,Z7087,Z3467,Z3467⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4676,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z1590,(R Z5534 u109 109),Z1590,Z1590⟩,⟨Z2491,Z6464,Z2491,Z2491⟩,⟨Z3725,Z7302,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4009 u78 78) u106 106),Z7689,(R u68 Z159 68)⟩,⟨(R u86 Z1105 86),(R (R Z4861 u78 78) u106 106),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u53 Z1879 53),(R (R Z5767 u106 106) u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6781,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u68 Z365 68),Z4336,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1288,(R Z5271 u106 106),Z1288,Z1288⟩,⟨Z2060,Z6060,Z2060,Z2060⟩,⟨(R (R (R Z3205 u118 118) u122 122) u128 128),Z6940,(R (R (R Z3205 u118 118) u122 122) u128 128),(R (R (R Z3205 u118 118) u122 122) u128 128)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4554 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1475,Z5417,Z1475,Z1475⟩,⟨Z2353,Z6304,Z2353,Z2353⟩,⟨Z3570,Z7159,Z3570,Z3570⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4768 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u32 Z1620 32),(R Z5565 u109 109),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2581,Z6534,Z2581,Z2581⟩,⟨Z3778,Z7383,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4042 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1137,(R Z4883 u78 78),Z1137,Z1137⟩,⟨Z1945,Z5802,Z1945,Z1945⟩,⟨(R (R u120 (R Z2909 u118 118) 120) u128 128),Z6825,(R (R u120 (R Z2909 u118 118) 120) u128 128),(R (R u120 (R Z2909 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4384 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1326,Z5312,Z1326,Z1326⟩,⟨(R u57 Z2102 57),Z6126,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3337,Z7005,Z3337,Z3337⟩⟩,⟨⟨Z655,(R Z4588 u106 106),Z655,Z655⟩,⟨Z1506,Z5458,Z1506,Z1506⟩,⟨Z2388,Z6350,Z2388,Z2388⟩,⟨Z3616,Z7192,Z3616,Z3616⟩⟩,⟨⟨(R u86 Z908 86),(R Z4788 u78 78),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1718,(R Z5663 u106 106),Z1718,Z1718⟩,⟨(R Z2660 u123 123),Z6594,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3823,Z7430,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3839,Z7440,(R u1 Z15 1)⟩,⟨Z935,(R Z4793 u78 78),Z935,Z935⟩,⟨(R Z1760 u106 106),(R Z5671 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2670,Z6622,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z207 65),Z4190,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1154,(R Z4892 u78 78),Z1154,Z1154⟩,⟨Z1952,(R Z5823 u109 109),Z1952,Z1952⟩,⟨(R u57 Z2921 57),Z6848,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4394,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1339 u122 122),Z5320,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2149,Z6142,Z2149,Z2149⟩,⟨Z3353,Z7038,Z3353,Z3353⟩⟩,⟨⟨Z660,Z4604,Z660,Z660⟩,⟨(R u32 Z1516 32),(R Z5466 u106 106),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z6370,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3641,Z7197,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,Z7464,(R u65 Z32 65)⟩,⟨(R u4 Z982 4),(R Z4815 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1814,Z5700,Z1814,Z1814⟩,⟨(R u53 Z2728 53),Z6732,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u86 Z270 86),Z4251,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1180,Z5211,Z1180,Z1180⟩,⟨(R Z2002 u47 47),Z5954,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z2954 57),Z6905,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z499 15),Z4477,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1375,Z5357,Z1375,Z1375⟩,⟨Z2224,Z6202,Z2224,Z2224⟩,⟨Z3428,Z7069,Z3428,Z3428⟩⟩,⟨⟨Z678,(R Z4648 u109 109),Z678,Z678⟩,⟨(R u32 Z1562 32),Z5498,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u64 Z2471 64),Z6428,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3694,Z7274,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3986 u78 78),Z7601,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4848 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1851 68),Z5736,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2758 53),Z6764,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4294,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1248 57),Z5249,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2030,Z6016,Z2030,Z2030⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6925,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4520,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u124 Z1436 124),Z5389,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2290 u106 106),Z6258,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3500,Z7114,Z3500,Z3500⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4690,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1601 u96 96),(R Z5544 u106 106),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2507,Z6494,Z2507,Z2507⟩,⟨Z3733,Z7321,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4017 u78 78) u109 109),Z7746,(R u68 Z164 68)⟩,⟨(R u86 Z1116 86),(R (R Z4868 u78 78) u109 109),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u117 Z1909 117),(R Z5777 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2845 117),Z6787,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4361,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1302,Z5283,Z1302,Z1302⟩,⟨(R u120 Z2070 120),Z6078,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u111 Z3257 111),Z6964,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u15 Z603 15),(R Z4564 u106 106),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨Z1485,Z5429,Z1485,Z1485⟩,⟨Z2358,Z6314,Z2358,Z2358⟩,⟨Z3579,Z7177,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4774 u78 78) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u64 (R u32 Z1625 32) 64),Z5572,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R (R Z2607 u118 118) u122 122),Z6548,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3787,Z7402,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,Z7448,(R u65 Z20 65)⟩,⟨Z942,(R Z4799 u78 78),Z942,Z942⟩,⟨(R Z1764 u106 106),Z5675,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u124 Z2694 124),Z6636,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4214 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1160,(R Z4903 u78 78),Z1160,Z1160⟩,⟨Z1959,(R Z5831 u109 109),Z1959,Z1959⟩,⟨(R u57 Z2928 57),Z6865,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z459,Z4400,Z459,Z459⟩,⟨Z1347,(R Z5330 u106 106),Z1347,Z1347⟩,⟨Z2161,Z6156,Z2161,Z2161⟩,⟨Z3373,Z7053,Z3373,Z3373⟩⟩,⟨⟨Z664,Z4620,Z664,Z664⟩,⟨(R u86 Z1535 86),Z5475,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u111 Z2435 111),Z6386,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3649,Z7234,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3886,Z7479,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z989 4),(R Z4819 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1818,(R (R Z5709 u106 106) u109 109),Z1818,Z1818⟩,⟨(R u53 Z2735 53),Z6738,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u15 Z290 15),Z4258,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u32 Z1190 32),Z5221,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2007,Z5970,Z2007,Z2007⟩,⟨(R u57 Z3011 57),Z6909,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4488,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1389 u123 123),Z5364,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2239 u123 123),Z6212,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3454,Z7073,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z710 15),Z4656,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1566,Z5523,Z1566,Z1566⟩,⟨(R Z2476 u47 47),Z6450,(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨Z3712,Z7295,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3993 u78 78),Z7656,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4852 u78 78),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u68 Z1859 68),(R Z5754 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2817 53),Z6769,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4309,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1268 121),Z5259,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2053 u56 56),Z6038,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6933,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4530,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1464,(R Z5396 u109 109),Z1464,Z1464⟩,⟨Z2320,Z6278,Z2320,Z2320⟩,⟨Z3539,Z7133,Z3539,Z3539⟩⟩,⟨⟨(R u32 Z774 32),Z4704,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1605 u79 79),(R Z5550 u106 106),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6502,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3739,Z7339,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4022 u78 78),Z7782,(R u68 Z168 68)⟩,⟨(R (R u86 Z1126 86) u118 118),(R Z4874 u78 78),(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,⟨Z1925,(R Z5788 u106 106),Z1925,Z1925⟩,⟨(R u120 Z2891 120),Z6797,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z387,Z4368,Z387,Z387⟩,⟨Z1311,(R Z5287 u109 109),Z1311,Z1311⟩,⟨Z2078,Z6094,Z2078,Z2078⟩,⟨(R u64 (R u32 Z3274 32) 64),Z6983,(R u64 (R u32 Z3274 32) 64),(R u64 (R u32 Z3274 32) 64)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4570 u106 106),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1497,Z5445,Z1497,Z1497⟩,⟨Z2362,Z6322,Z2362,Z2362⟩,⟨Z3591,Z7181,Z3591,Z3591⟩⟩,⟨⟨Z873,(R Z4778 u78 78),Z873,Z873⟩,⟨(R u1 Z1677 1),Z5580,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2622,Z6556,Z2622,Z2622⟩,⟨Z3794,Z7415,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,Z7454,(R u65 Z24 65)⟩,⟨Z966,(R Z4804 u78 78),Z966,Z966⟩,⟨Z1782,(R Z5681 u109 109),Z1782,Z1782⟩,⟨(R u124 (R u120 Z2703 120) 124),Z6674,(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩⟩,⟨⟨Z228,(R Z4224 u109 109),Z228,Z228⟩,⟨Z1165,Z5199,Z1165,Z1165⟩,⟨(R Z1973 u118 118),Z5845,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2941 121),Z6885,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z466,Z4414,Z466,Z466⟩,⟨Z1363,Z5335,Z1363,Z1363⟩,⟨Z2198,Z6176,Z2198,Z2198⟩,⟨Z3386,Z7058,Z3386,Z3386⟩⟩,⟨⟨Z668,(R Z4628 u109 109),Z668,Z668⟩,⟨(R u32 Z1554 32),(R Z5483 u109 109),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u111 (R (R Z2450 u79 79) u109 109) 111),Z6410,(R u111 (R (R Z2450 u79 79) u109 109) 111),(R u111 (R (R Z2450 u79 79) u109 109) 111)⟩,⟨Z3675,Z7244,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3926,Z7508,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4825 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1828 4),(R Z5717 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2744 117),Z6743,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z317,(R Z4273 u106 106),Z317,Z317⟩,⟨(R u120 (R u86 Z1212 86) 120),Z5226,(R u120 (R u86 Z1212 86) 120),(R u120 (R u86 Z1212 86) 120)⟩,⟨Z2013,Z5986,Z2013,Z2013⟩,⟨(R u57 Z3015 57),Z6913,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4496,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1393 u123 123),(R Z5373 u106 106),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2266 u60 60),Z6234,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3462,Z7078,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z717 15),Z4672,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1571,Z5527,Z1571,Z1571⟩,⟨(R u111 Z2485 111),Z6458,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3719,Z7299,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4004 u78 78),Z7674,(R u4 Z155 4)⟩,⟨(R u117 Z1069 117),(R Z4858 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1864 68),(R (R Z5762 u106 106) u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2821 53),Z6775,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4326,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1277 121),Z5267,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2057,Z6050,Z2057,Z2057⟩,⟨(R u64 Z3172 64),Z6937,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4550,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1472,Z5406,Z1472,Z1472⟩,⟨Z2350,Z6298,Z2350,Z2350⟩,⟨Z3563,Z7143,Z3563,Z3563⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4729,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1617 32),(R Z5560 u109 109),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2573,Z6518,Z2573,Z2573⟩,⟨Z3763,Z7366,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4029 u78 78),Z7823,(R u68 Z172 68)⟩,⟨Z1130,(R (R Z4878 u78 78) u109 109),Z1130,Z1130⟩,⟨Z1937,(R Z5795 u109 109),Z1937,Z1937⟩,⟨(R (R u120 (R Z2906 u118 118) 120) u128 128),Z6814,(R (R u120 (R Z2906 u118 118) 120) u128 128),(R (R u120 (R Z2906 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4380,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1316,Z5296,Z1316,Z1316⟩,⟨(R u57 Z2091 57),Z6114,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3319,Z6997,Z3319,Z3319⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4584 u106 106),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u32 Z1501 32),Z5453,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2366,Z6334,Z2366,Z2366⟩,⟨Z3596,Z7189,Z3596,Z3596⟩⟩,⟨⟨(R u86 Z895 86),(R Z4784 u78 78),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u65 Z1700 65),(R Z5655 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2639,Z6578,Z2639,Z2639⟩,⟨Z3806,Z7427,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3878,Z7459,(R u65 Z28 65)⟩,⟨(R u4 Z973 4),(R Z4808 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1802,Z5691,Z1802,Z1802⟩,⟨(R u124 (R u120 Z2710 120) 124),Z6716,(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩⟩,⟨⟨(R Z251 u22 22),Z4236,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1176,Z5203,Z1176,Z1176⟩,⟨Z1977,Z5856,Z1977,Z1977⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z6892,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R Z490 u106 106),Z4472,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1369,(R Z5353 u106 106),Z1369,Z1369⟩,⟨(R u111 Z2216 111),Z6193,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3417,Z7063,Z3417,Z3417⟩⟩,⟨⟨Z672,(R Z4642 u109 109),Z672,Z672⟩,⟨(R u32 Z1558 32),Z5492,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2454,Z6418,Z2454,Z2454⟩,⟨Z3684,Z7257,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z88,Z3970,Z7580,Z88⟩,⟨(R u68 Z1013 68),(R (R Z4841 u78 78) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1836 4),(R Z5726 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2749 117),Z6749,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z330,Z4286,Z330,Z330⟩,⟨(R u120 (R u86 Z1224 86) 120),Z5233,(R u120 (R u86 Z1224 86) 120),(R u120 (R u86 Z1224 86) 120)⟩,⟨(R u111 Z2021 111),Z6002,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z6921,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u4 Z554 4),Z4510,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u124 Z1424 124),(R Z5380 u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u124 Z2276 124),Z6246,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3488,Z7096,Z3488,Z3488⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4685,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1592,Z5535,Z1592,Z1592⟩,⟨Z2493,Z6466,Z2493,Z2493⟩,⟨Z3726,Z7303,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4010 u78 78) u106 106),Z7695,(R u68 Z160 68)⟩,⟨(R u86 Z1108 86),(R (R Z4862 u78 78) u106 106),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u53 Z1885 53),(R Z5768 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6782,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4340 u109 109),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1290,(R Z5275 u106 106),Z1290,Z1290⟩,⟨(R u120 Z2062 120),Z6064,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R (R Z3206 u118 118) u122 122) u128 128),Z6941,(R (R (R Z3206 u118 118) u122 122) u128 128),(R (R (R Z3206 u118 118) u122 122) u128 128)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4557 u106 106) u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1476,(R Z5421 u106 106),Z1476,Z1476⟩,⟨Z2354,Z6306,Z2354,Z2354⟩,⟨Z3572,Z7163,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z814 1),(R Z4769 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u64 (R u32 Z1621 32) 64),Z5566,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2582,Z6536,Z2582,Z2582⟩,⟨Z3780,Z7384,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4044 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1146,(R Z4884 u78 78),Z1146,Z1146⟩,⟨Z1946,Z5810,Z1946,Z1946⟩,⟨(R (R u120 (R Z2911 u118 118) 120) u128 128),Z6835,(R (R u120 (R Z2911 u118 118) 120) u128 128),(R (R u120 (R Z2911 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4388,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1328,Z5313,Z1328,Z1328⟩,⟨(R u121 Z2123 121),Z6128,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3339,Z7012,Z3339,Z3339⟩⟩,⟨⟨Z656,(R Z4589 u109 109),Z656,Z656⟩,⟨Z1507,Z5462,Z1507,Z1507⟩,⟨(R (R Z2395 u106 106) u109 109),Z6358,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3619,Z7193,Z3619,Z3619⟩⟩,⟨⟨Z914,(R (R Z4789 u78 78) u106 106),Z914,Z914⟩,⟨Z1726,(R (R Z5664 u106 106) u109 109),Z1726,Z1726⟩,⟨(R Z2661 u123 123),Z6602,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3830,Z7434,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3840,Z7442,(R u1 Z16 1)⟩,⟨Z938,(R Z4794 u78 78),Z938,Z938⟩,⟨Z1761,(R Z5672 u109 109),Z1761,Z1761⟩,⟨(R (R Z2691 u56 56) u60 60),Z6630,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z208 65),Z4194,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1155,(R Z4893 u78 78),Z1155,Z1155⟩,⟨Z1954,(R Z5826 u109 109),Z1954,Z1954⟩,⟨(R u57 Z2922 57),Z6852,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4396,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1340 u122 122),Z5321,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2151,Z6146,Z2151,Z2151⟩,⟨Z3355,Z7044,Z3355,Z3355⟩⟩,⟨⟨Z661,Z4613,Z661,Z661⟩,⟨Z1519,(R Z5471 u106 106),Z1519,Z1519⟩,⟨(R (R Z2400 u78 78) u106 106),Z6374,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3642,Z7198,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3883,Z7470,(R u65 Z33 65)⟩,⟨(R u4 Z984 4),(R (R Z4816 u78 78) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1815,Z5701,Z1815,Z1815⟩,⟨(R u53 Z2729 53),Z6733,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z276 u78 78),Z4252,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1181,(R Z5214 u109 109),Z1181,Z1181⟩,⟨(R Z2003 u47 47),Z5958,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2955 57),Z6906,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4480,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1378,Z5358,Z1378,Z1378⟩,⟨(R u111 Z2226 111),Z6206,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3430,Z7070,Z3430,Z3430⟩⟩,⟨⟨(R u15 Z706 15),Z4650,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5508,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2472,Z6430,Z2472,Z2472⟩,⟨Z3707,Z7279,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3988 u78 78),Z7633,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z4849 u78 78) u106 106),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u68 Z1853 68),Z5737,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2759 53),Z6766,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4305,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1250 57),(R Z5250 u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2032,Z6022,Z2032,Z2032⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6926,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4524 u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1441 u96 96),(R Z5390 u109 109),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2316 u47 47),Z6260,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3505,Z7124,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z762 15),Z4692,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5545 u106 106),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6496,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3735,Z7323,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4018 u78 78) u109 109),Z7759,(R u68 Z165 68)⟩,⟨(R u86 Z1119 86),(R Z4869 u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u117 Z1913 117),(R Z5778 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2846 117),Z6788,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4362,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1305,Z5284,Z1305,Z1305⟩,⟨(R u120 Z2072 120),Z6082,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R Z3259 u123 123) u128 128),Z6967,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z609,(R Z4565 u106 106),Z609,Z609⟩,⟨Z1487,Z5430,Z1487,Z1487⟩,⟨Z2359,Z6316,Z2359,Z2359⟩,⟨Z3585,Z7178,Z3585,Z3585⟩⟩,⟨⟨(R u65 Z851 65),(R Z4775 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5575,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6550,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3789,Z7403,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,Z7449,(R u65 Z21 65)⟩,⟨Z956,(R Z4801 u78 78),Z956,Z956⟩,⟨Z1765,Z5678,Z1765,Z1765⟩,⟨(R u124 (R u120 Z2697 120) 124),Z6654,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4216 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1161,Z5194,Z1161,Z1161⟩,⟨Z1961,(R Z5837 u109 109),Z1961,Z1961⟩,⟨(R u57 Z2929 57),Z6870,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z461,Z4402,Z461,Z461⟩,⟨Z1349,(R Z5332 u109 109),Z1349,Z1349⟩,⟨Z2162,Z6162,Z2162,Z2162⟩,⟨Z3376,Z7055,Z3376,Z3376⟩⟩,⟨⟨Z665,(R Z4622 u109 109),Z665,Z665⟩,⟨(R u86 Z1544 86),Z5480,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u111 Z2444 111),Z6394,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3651,Z7239,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3889,Z7484,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),(R Z4820 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1822 4),(R Z5710 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2736 53),Z6739,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u15 Z296 15),Z4260,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R (R Z1205 u22 22) u56 56),Z5223,(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨(R u111 Z2008 111),Z5974,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u57 Z3012 57),Z6910,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4489,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1390 u123 123),(R Z5365 u109 109),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2242,Z6214,Z2242,Z2242⟩,⟨Z3456,Z7074,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z711 15),Z4666,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u15 Z1567 15),(R Z5524 u109 109),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u111 Z2481 111),Z6452,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3713,Z7296,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3994 u78 78),Z7660,(R u4 Z152 4)⟩,⟨(R u117 Z1064 117),(R Z4853 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1860 68),(R Z5759 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2818 53),Z6770,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4310,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1270 121),(R Z5260 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2054 u56 56),Z6042,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6934,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4545,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1469,Z5397,Z1469,Z1469⟩,⟨(R Z2321 u47 47),Z6280,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3540,Z7135,Z3540,Z3540⟩⟩,⟨⟨(R u32 Z778 32),Z4705,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u64 (R u32 Z1613 32) 64),(R Z5551 u109 109),(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6508,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3741,Z7349,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4024 u78 78),Z7783,(R u68 Z169 68)⟩,⟨(R (R u86 Z1127 86) u118 118),(R Z4875 u78 78),(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨Z1929,(R Z5790 u109 109),Z1929,Z1929⟩,⟨(R u120 Z2892 120),Z6807,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4373,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1313,(R Z5290 u109 109),Z1313,Z1313⟩,⟨Z2083,Z6102,Z2083,Z2083⟩,⟨(R u64 (R u32 Z3280 32) 64),Z6988,(R u64 (R u32 Z3280 32) 64),(R u64 (R u32 Z3280 32) 64)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4572 u106 106),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1498,(R Z5446 u109 109),Z1498,Z1498⟩,⟨Z2363,Z6324,Z2363,Z2363⟩,⟨Z3593,Z7182,Z3593,Z3593⟩⟩,⟨⟨Z879,(R Z4779 u78 78),Z879,Z879⟩,⟨(R u65 Z1689 65),Z5586,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,Z6562,Z2623,Z2623⟩,⟨Z3799,Z7423,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,Z7455,(R u65 Z25 65)⟩,⟨Z967,(R (R Z4805 u78 78) u109 109),Z967,Z967⟩,⟨Z1787,(R Z5682 u109 109),Z1787,Z1787⟩,⟨(R u124 Z2706 124),Z6682,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z237,Z4226,Z237,Z237⟩,⟨Z1169,(R Z5200 u109 109),Z1169,Z1169⟩,⟨(R Z1974 u118 118),Z5846,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2942 121),Z6886,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z469,Z4416,Z469,Z469⟩,⟨Z1364,Z5338,Z1364,Z1364⟩,⟨(R Z2210 u47 47),Z6178,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3412,Z7059,Z3412,Z3412⟩⟩,⟨⟨Z669,(R Z4629 u109 109),Z669,Z669⟩,⟨(R u32 Z1555 32),(R Z5486 u109 109),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u111 (R (R Z2451 u79 79) u109 109) 111),Z6412,(R u111 (R (R Z2451 u79 79) u109 109) 111),(R u111 (R (R Z2451 u79 79) u109 109) 111)⟩,⟨Z3677,Z7248,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3954,Z7570,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4838 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),Z5720,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2745 117),Z6744,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z323,Z4278,Z323,Z323⟩,⟨(R u120 Z1215 120),(R Z5227 u109 109),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u111 Z2014 111),Z5990,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u124 Z3098 124),Z6917,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z546,Z4505,Z546,Z546⟩,⟨Z1394,(R (R Z5374 u106 106) u109 109),Z1394,Z1394⟩,⟨(R Z2267 u60 60),Z6236,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3463,Z7080,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z719 15),Z4673,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u15 Z1572 15),Z5530,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u111 Z2487 111),Z6460,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3721,Z7300,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4005 u78 78),Z7678,(R u4 Z157 4)⟩,⟨(R u86 Z1103 86),(R (R Z4859 u78 78) u106 106),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1871,(R (R Z5763 u106 106) u109 109),Z1871,Z1871⟩,⟨(R u53 Z2822 53),Z6779,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4328,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1279 121),(R (R Z5269 u106 106) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2058,Z6052,Z2058,Z2058⟩,⟨(R u64 Z3174 64),Z6938,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4552,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1473,Z5407,Z1473,Z1473⟩,⟨Z2351,Z6300,Z2351,Z2351⟩,⟨Z3566,Z7148,Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4730,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1618 32),(R Z5561 u109 109),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2576,Z6520,Z2576,Z2576⟩,⟨Z3775,Z7373,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4030 u78 78),Z7833,(R u68 Z173 68)⟩,⟨Z1134,(R (R Z4881 u78 78) u109 109),Z1134,Z1134⟩,⟨Z1939,Z5800,Z1939,Z1939⟩,⟨(R (R u120 (R Z2907 u118 118) 120) u128 128),Z6821,(R (R u120 (R Z2907 u118 118) 120) u128 128),(R (R u120 (R Z2907 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4381 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1320,Z5297,Z1320,Z1320⟩,⟨(R u57 Z2093 57),Z6118,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3331,Z7001,Z3331,Z3331⟩⟩,⟨⟨Z653,(R Z4585 u106 106),Z653,Z653⟩,⟨(R u32 Z1503 32),Z5455,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2367,Z6336,Z2367,Z2367⟩,⟨Z3613,Z7190,Z3613,Z3613⟩⟩,⟨⟨(R u86 Z901 86),(R Z4785 u78 78),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u65 Z1703 65),Z5661,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2649,Z6582,Z2649,Z2649⟩,⟨Z3808,Z7428,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3879,Z7461,(R u65 Z29 65)⟩,⟨(R u4 Z976 4),(R Z4811 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1803,Z5692,Z1803,Z1803⟩,⟨(R u53 Z2722 53),Z6722,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z254 u22 22),Z4246,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1177,Z5206,Z1177,Z1177⟩,⟨Z1984,Z5862,Z1984,Z1984⟩,⟨(R u57 Z2951 57),Z6897,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4473 u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1370,Z5354,Z1370,Z1370⟩,⟨Z2219,Z6194,Z2219,Z2219⟩,⟨Z3422,Z7064,Z3422,Z3422⟩⟩,⟨⟨Z675,(R Z4644 u109 109),Z675,Z675⟩,⟨(R u32 (R u15 Z1559 15) 32),Z5493,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2465,Z6422,Z2465,Z2465⟩,⟨Z3686,Z7260,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3982 u78 78),Z7586,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4842 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1837 4),(R Z5727 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2750 117),Z6751,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z332 u79 79),Z4288,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1235,Z5234,Z1235,Z1235⟩,⟨Z2022,Z6006,Z2022,Z2022⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),Z6922,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u4 Z555 4),Z4512,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u124 Z1429 124),(R Z5381 u106 106),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u124 Z2278 124),Z6250,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3489,Z7098,Z3489,Z3489⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z4686,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨Z1594,Z5537,Z1594,Z1594⟩,⟨Z2495,Z6470,Z2495,Z2495⟩,⟨Z3727,Z7305,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4011 u78 78) u106 106),Z7733,(R u68 Z161 68)⟩,⟨(R u86 Z1110 86),(R (R Z4863 u78 78) u106 106),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u117 Z1900 117),(R Z5769 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6783,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u68 Z367 68),Z4342,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1296,(R Z5276 u106 106),Z1296,Z1296⟩,⟨(R u120 Z2064 120),Z6066,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R Z3208 u118 118) u128 128),Z6942,(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4558 u106 106) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1478,(R Z5423 u109 109),Z1478,Z1478⟩,⟨Z2355,Z6308,Z2355,Z2355⟩,⟨Z3574,Z7173,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z840 65),(R Z4770 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u64 (R u32 Z1622 32) 64),Z5567,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨Z2584,Z6538,Z2584,Z2584⟩,⟨Z3782,Z7388,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z188 1),(R Z4045 u78 78),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1150,(R Z4887 u78 78),Z1150,Z1150⟩,⟨Z1948,(R Z5817 u109 109),Z1948,Z1948⟩,⟨(R u57 Z2914 57),Z6840,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4389 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1336 u122 122),Z5315,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 Z2125 121),Z6130,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3341,Z7018,Z3341,Z3341⟩⟩,⟨⟨Z657,(R Z4592 u109 109),Z657,Z657⟩,⟨Z1510,Z5463,Z1510,Z1510⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z6360,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3620,Z7194,Z3620,Z3620⟩⟩,⟨⟨Z917,(R Z4790 u78 78),Z917,Z917⟩,⟨Z1729,(R Z5665 u106 106),Z1729,Z1729⟩,⟨(R Z2665 u123 123),Z6606,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3833,Z7435,Z3833,Z3833⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29641 ok29641)
